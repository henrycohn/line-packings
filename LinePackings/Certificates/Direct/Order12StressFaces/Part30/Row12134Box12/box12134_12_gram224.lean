module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box12.Bounds

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram148_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_12_gram224_run0 : Option (Grid 12) := box12134_12_gram224_run0Rows.map Grid.ofRows
private theorem box12134_12_gram224_run0_eq : (box12134_12_gram148_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_12_gram224_run0 := by decide +kernel

private theorem box12134_12_gram224_run : box12134_12_gram148_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_12_gram224_run0 :=
  box12134_12_gram224_run0_eq

private def box12134_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram224_run0 0 0 3 9 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram224_left : Option (Grid 12) := box12134_12_gram224_leftRows.map Grid.ofRows
private theorem box12134_12_gram224_left_eq : splitChild? row12134Orientation.signs box12134_12_gram224_run0 0 0 3 9 (163089952817594) false = box12134_12_gram224_left := by decide +kernel

private def box12134_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram224_run0 0 0 3 9 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram224_right : Option (Grid 12) := box12134_12_gram224_rightRows.map Grid.ofRows
private theorem box12134_12_gram224_right_eq : splitChild? row12134Orientation.signs box12134_12_gram224_run0 0 0 3 9 (163089952817594) true = box12134_12_gram224_right := by decide +kernel

private def box12134_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram224_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_12_gram225_run0 : Option (Grid 12) := box12134_12_gram225_run0Rows.map Grid.ofRows
private theorem box12134_12_gram225_run0_eq : (box12134_12_gram224_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_12_gram225_run0 := by decide +kernel

private theorem box12134_12_gram225_run : box12134_12_gram224_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_12_gram225_run0 :=
  box12134_12_gram225_run0_eq

private def box12134_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram225_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram225_left : Option (Grid 12) := box12134_12_gram225_leftRows.map Grid.ofRows
private theorem box12134_12_gram225_left_eq : splitChild? row12134Orientation.signs box12134_12_gram225_run0 0 0 3 10 (-72088758595504) false = box12134_12_gram225_left := by decide +kernel

private def box12134_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram225_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram225_right : Option (Grid 12) := box12134_12_gram225_rightRows.map Grid.ofRows
private theorem box12134_12_gram225_right_eq : splitChild? row12134Orientation.signs box12134_12_gram225_run0 0 0 3 10 (-72088758595504) true = box12134_12_gram225_right := by decide +kernel

private theorem box12134_12_gram226_run : box12134_12_gram225_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram225_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram225_left

private def box12134_12_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram225_left 0 0 9 10 (163089952817594) false).map Grid.toRows)
private def box12134_12_gram226_left : Option (Grid 12) := box12134_12_gram226_leftRows.map Grid.ofRows
private theorem box12134_12_gram226_left_eq : splitChild? row12134Orientation.signs box12134_12_gram225_left 0 0 9 10 (163089952817594) false = box12134_12_gram226_left := by decide +kernel

private def box12134_12_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram225_left 0 0 9 10 (163089952817594) true).map Grid.toRows)
private def box12134_12_gram226_right : Option (Grid 12) := box12134_12_gram226_rightRows.map Grid.ofRows
private theorem box12134_12_gram226_right_eq : splitChild? row12134Orientation.signs box12134_12_gram225_left 0 0 9 10 (163089952817594) true = box12134_12_gram226_right := by decide +kernel

private def box12134_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram226_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_12_gram227_run0 : Option (Grid 12) := box12134_12_gram227_run0Rows.map Grid.ofRows
private theorem box12134_12_gram227_run0_eq : (box12134_12_gram226_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_12_gram227_run0 := by decide +kernel

private theorem box12134_12_gram227_run : box12134_12_gram226_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_12_gram227_run0 :=
  box12134_12_gram227_run0_eq

private def box12134_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram227_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram227_left : Option (Grid 12) := box12134_12_gram227_leftRows.map Grid.ofRows
private theorem box12134_12_gram227_left_eq : splitChild? row12134Orientation.signs box12134_12_gram227_run0 0 0 3 9 (140339654262071) false = box12134_12_gram227_left := by decide +kernel

private def box12134_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram227_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram227_right : Option (Grid 12) := box12134_12_gram227_rightRows.map Grid.ofRows
private theorem box12134_12_gram227_right_eq : splitChild? row12134Orientation.signs box12134_12_gram227_run0 0 0 3 9 (140339654262071) true = box12134_12_gram227_right := by decide +kernel

private def box12134_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram227_left.bind (run row12134Orientation.signs 3 0x8193a0939031))).map Grid.toRows)
private def box12134_12_gram228_run0 : Option (Grid 12) := box12134_12_gram228_run0Rows.map Grid.ofRows
private theorem box12134_12_gram228_run0_eq : (box12134_12_gram227_left.bind (run row12134Orientation.signs 3 0x8193a0939031)) = box12134_12_gram228_run0 := by decide +kernel

private theorem box12134_12_gram228_run : box12134_12_gram227_left.bind (run row12134Orientation.signs 3 0x8193a0939031) = box12134_12_gram228_run0 :=
  box12134_12_gram228_run0_eq

private def box12134_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram228_run0 0 0 3 10 (-94839057151027) false).map Grid.toRows)
private def box12134_12_gram228_left : Option (Grid 12) := box12134_12_gram228_leftRows.map Grid.ofRows
private theorem box12134_12_gram228_left_eq : splitChild? row12134Orientation.signs box12134_12_gram228_run0 0 0 3 10 (-94839057151027) false = box12134_12_gram228_left := by decide +kernel

private def box12134_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram228_run0 0 0 3 10 (-94839057151027) true).map Grid.toRows)
private def box12134_12_gram228_right : Option (Grid 12) := box12134_12_gram228_rightRows.map Grid.ofRows
private theorem box12134_12_gram228_right_eq : splitChild? row12134Orientation.signs box12134_12_gram228_run0 0 0 3 10 (-94839057151027) true = box12134_12_gram228_right := by decide +kernel

private def box12134_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram228_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_12_gram229_run0 : Option (Grid 12) := box12134_12_gram229_run0Rows.map Grid.ofRows
private theorem box12134_12_gram229_run0_eq : (box12134_12_gram228_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893)) = box12134_12_gram229_run0 := by decide +kernel

private theorem box12134_12_gram229_run : box12134_12_gram228_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893) = box12134_12_gram229_run0 :=
  box12134_12_gram229_run0_eq

def box12134_12_gram229 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847187a3a893
private theorem box12134_12_gram229_checked : box12134_12_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram229_run (by decide +kernel)

private def box12134_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram228_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893))).map Grid.toRows)
private def box12134_12_gram230_run0 : Option (Grid 12) := box12134_12_gram230_run0Rows.map Grid.ofRows
private theorem box12134_12_gram230_run0_eq : (box12134_12_gram228_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893)) = box12134_12_gram230_run0 := by decide +kernel

private theorem box12134_12_gram230_run : box12134_12_gram228_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893) = box12134_12_gram230_run0 :=
  box12134_12_gram230_run0_eq

def box12134_12_gram230 : Tree 12 := .close 10 0x80a1a081a031a19491838173a073708187a3a893
private theorem box12134_12_gram230_checked : box12134_12_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram230_run (by decide +kernel)

def box12134_12_gram228 : Tree 12 := .split 3 0x8193a0939031 3 10 (-94839057151027) box12134_12_gram229 box12134_12_gram230
private theorem box12134_12_gram228_checked : box12134_12_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram227_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram228_run box12134_12_gram228_left_eq box12134_12_gram228_right_eq box12134_12_gram229_checked box12134_12_gram230_checked

private def box12134_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram227_right.bind (run row12134Orientation.signs 32 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031a89043104398a09487a390a3a07370818471873190314031a890439891838173a0737081847187a3a89090a3a093a07370818731903181939183817387a3a893))).map Grid.toRows)
private def box12134_12_gram231_run0 : Option (Grid 12) := box12134_12_gram231_run0Rows.map Grid.ofRows
private theorem box12134_12_gram231_run0_eq : (box12134_12_gram227_right.bind (run row12134Orientation.signs 32 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031a89043104398a09487a390a3a07370818471873190314031a890439891838173a0737081847187a3a89090a3a093a07370818731903181939183817387a3a893)) = box12134_12_gram231_run0 := by decide +kernel

private def box12134_12_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram231_run0.bind (run row12134Orientation.signs 26 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031))).map Grid.toRows)
private def box12134_12_gram231_run32 : Option (Grid 12) := box12134_12_gram231_run32Rows.map Grid.ofRows
private theorem box12134_12_gram231_run32_eq : (box12134_12_gram231_run0.bind (run row12134Orientation.signs 26 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031)) = box12134_12_gram231_run32 := by decide +kernel

private theorem box12134_12_gram231_run : box12134_12_gram227_right.bind (run row12134Orientation.signs 58 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031a89043104398a09487a390a3a07370818471873190314031a890439891838173a0737081847187a3a89090a3a093a07370818731903181939183817387a3a893) = box12134_12_gram231_run32 :=
  run_from_eq row12134Orientation.signs 32 26 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031a89043104398a09487a390a3a07370818471873190314031a890439891838173a0737081847187a3a89090a3a093a07370818731903181939183817387a3a893 box12134_12_gram231_run0_eq (box12134_12_gram231_run32_eq)

def box12134_12_gram231 : Tree 12 := .close 58 0xa310a194a09490a39183a0737081403181a0a890a390a850a9404310439890a4a194a09487a390a391838173a073708184714031a89043104398a09487a390a3a07370818471873190314031a890439891838173a0737081847187a3a89090a3a093a07370818731903181939183817387a3a893
private theorem box12134_12_gram231_checked : box12134_12_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram227_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram231_run (by decide +kernel)

def box12134_12_gram227 : Tree 12 := .split 2 0x43bab4a9 3 9 (140339654262071) box12134_12_gram228 box12134_12_gram231
private theorem box12134_12_gram227_checked : box12134_12_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram226_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram227_run box12134_12_gram227_left_eq box12134_12_gram227_right_eq box12134_12_gram228_checked box12134_12_gram231_checked

private def box12134_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram226_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893))).map Grid.toRows)
private def box12134_12_gram232_run0 : Option (Grid 12) := box12134_12_gram232_run0Rows.map Grid.ofRows
private theorem box12134_12_gram232_run0_eq : (box12134_12_gram226_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893)) = box12134_12_gram232_run0 := by decide +kernel

private theorem box12134_12_gram232_run : box12134_12_gram226_right.bind (run row12134Orientation.signs 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893) = box12134_12_gram232_run0 :=
  box12134_12_gram232_run0_eq

def box12134_12_gram232 : Tree 12 := .close 15 0x319881a7a895a19487a381939183817395ba91a4a894a19487a391a3a893
private theorem box12134_12_gram232_checked : box12134_12_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram226_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram232_run (by decide +kernel)

def box12134_12_gram226 : Tree 12 := .split 0 0x0 9 10 (163089952817594) box12134_12_gram227 box12134_12_gram232
private theorem box12134_12_gram226_checked : box12134_12_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram225_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram226_run box12134_12_gram226_left_eq box12134_12_gram226_right_eq box12134_12_gram227_checked box12134_12_gram232_checked

private def box12134_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram225_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_12_gram233_run0 : Option (Grid 12) := box12134_12_gram233_run0Rows.map Grid.ofRows
private theorem box12134_12_gram233_run0_eq : (box12134_12_gram225_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_12_gram233_run0 := by decide +kernel

private theorem box12134_12_gram233_run : box12134_12_gram225_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_12_gram233_run0 :=
  box12134_12_gram233_run0_eq

private def box12134_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram233_run0 0 0 9 10 (160781088590628) false).map Grid.toRows)
private def box12134_12_gram233_left : Option (Grid 12) := box12134_12_gram233_leftRows.map Grid.ofRows
private theorem box12134_12_gram233_left_eq : splitChild? row12134Orientation.signs box12134_12_gram233_run0 0 0 9 10 (160781088590628) false = box12134_12_gram233_left := by decide +kernel

private def box12134_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram233_run0 0 0 9 10 (160781088590628) true).map Grid.toRows)
private def box12134_12_gram233_right : Option (Grid 12) := box12134_12_gram233_rightRows.map Grid.ofRows
private theorem box12134_12_gram233_right_eq : splitChild? row12134Orientation.signs box12134_12_gram233_run0 0 0 9 10 (160781088590628) true = box12134_12_gram233_right := by decide +kernel

private theorem box12134_12_gram234_run : box12134_12_gram233_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram233_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram233_left

private def box12134_12_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram233_left 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram234_left : Option (Grid 12) := box12134_12_gram234_leftRows.map Grid.ofRows
private theorem box12134_12_gram234_left_eq : splitChild? row12134Orientation.signs box12134_12_gram233_left 0 0 3 10 (-49338460039981) false = box12134_12_gram234_left := by decide +kernel

private def box12134_12_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram233_left 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram234_right : Option (Grid 12) := box12134_12_gram234_rightRows.map Grid.ofRows
private theorem box12134_12_gram234_right_eq : splitChild? row12134Orientation.signs box12134_12_gram233_left 0 0 3 10 (-49338460039981) true = box12134_12_gram234_right := by decide +kernel

private theorem box12134_12_gram235_run : box12134_12_gram234_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram234_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram234_left

private def box12134_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram234_left 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram235_left : Option (Grid 12) := box12134_12_gram235_leftRows.map Grid.ofRows
private theorem box12134_12_gram235_left_eq : splitChild? row12134Orientation.signs box12134_12_gram234_left 0 0 3 9 (140339654262071) false = box12134_12_gram235_left := by decide +kernel

private def box12134_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram234_left 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram235_right : Option (Grid 12) := box12134_12_gram235_rightRows.map Grid.ofRows
private theorem box12134_12_gram235_right_eq : splitChild? row12134Orientation.signs box12134_12_gram234_left 0 0 3 9 (140339654262071) true = box12134_12_gram235_right := by decide +kernel

private def box12134_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram235_left.bind (run row12134Orientation.signs 32 0xa09490a340314310a07343917081403191a481934391a13091a4a09490a3a073a130a09470848493a0934031431090a490a340314310a0737081403143a987a3a8938193a0939031))).map Grid.toRows)
private def box12134_12_gram236_run0 : Option (Grid 12) := box12134_12_gram236_run0Rows.map Grid.ofRows
private theorem box12134_12_gram236_run0_eq : (box12134_12_gram235_left.bind (run row12134Orientation.signs 32 0xa09490a340314310a07343917081403191a481934391a13091a4a09490a3a073a130a09470848493a0934031431090a490a340314310a0737081403143a987a3a8938193a0939031)) = box12134_12_gram236_run0 := by decide +kernel

private def box12134_12_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram236_run0.bind (run row12134Orientation.signs 4 0xa09490a340314310))).map Grid.toRows)
private def box12134_12_gram236_run32 : Option (Grid 12) := box12134_12_gram236_run32Rows.map Grid.ofRows
private theorem box12134_12_gram236_run32_eq : (box12134_12_gram236_run0.bind (run row12134Orientation.signs 4 0xa09490a340314310)) = box12134_12_gram236_run32 := by decide +kernel

private theorem box12134_12_gram236_run : box12134_12_gram235_left.bind (run row12134Orientation.signs 36 0xa09490a340314310a07343917081403191a481934391a13091a4a09490a3a073a130a09470848493a0934031431090a490a340314310a0737081403143a987a3a8938193a0939031) = box12134_12_gram236_run32 :=
  run_from_eq row12134Orientation.signs 32 4 0xa09490a340314310a07343917081403191a481934391a13091a4a09490a3a073a130a09470848493a0934031431090a490a340314310a0737081403143a987a3a8938193a0939031 box12134_12_gram236_run0_eq (box12134_12_gram236_run32_eq)

def box12134_12_gram236 : Tree 12 := .close 36 0xa09490a340314310a07343917081403191a481934391a13091a4a09490a3a073a130a09470848493a0934031431090a490a340314310a0737081403143a987a3a8938193a0939031
private theorem box12134_12_gram236_checked : box12134_12_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram235_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram236_run (by decide +kernel)

private def box12134_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram235_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193))).map Grid.toRows)
private def box12134_12_gram237_run0 : Option (Grid 12) := box12134_12_gram237_run0Rows.map Grid.ofRows
private theorem box12134_12_gram237_run0_eq : (box12134_12_gram235_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193)) = box12134_12_gram237_run0 := by decide +kernel

private theorem box12134_12_gram237_run : box12134_12_gram235_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193) = box12134_12_gram237_run0 :=
  box12134_12_gram237_run0_eq

private def box12134_12_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram237_run0 0 0 9 10 (139185222148588) false).map Grid.toRows)
private def box12134_12_gram237_left : Option (Grid 12) := box12134_12_gram237_leftRows.map Grid.ofRows
private theorem box12134_12_gram237_left_eq : splitChild? row12134Orientation.signs box12134_12_gram237_run0 0 0 9 10 (139185222148588) false = box12134_12_gram237_left := by decide +kernel

private def box12134_12_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram237_run0 0 0 9 10 (139185222148588) true).map Grid.toRows)
private def box12134_12_gram237_right : Option (Grid 12) := box12134_12_gram237_rightRows.map Grid.ofRows
private theorem box12134_12_gram237_right_eq : splitChild? row12134Orientation.signs box12134_12_gram237_run0 0 0 9 10 (139185222148588) true = box12134_12_gram237_right := by decide +kernel

private def box12134_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram237_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3))).map Grid.toRows)
private def box12134_12_gram238_run0 : Option (Grid 12) := box12134_12_gram238_run0Rows.map Grid.ofRows
private theorem box12134_12_gram238_run0_eq : (box12134_12_gram237_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3)) = box12134_12_gram238_run0 := by decide +kernel

private theorem box12134_12_gram238_run : box12134_12_gram237_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3) = box12134_12_gram238_run0 :=
  box12134_12_gram238_run0_eq

def box12134_12_gram238 : Tree 12 := .close 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3
private theorem box12134_12_gram238_checked : box12134_12_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram237_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram238_run (by decide +kernel)

private def box12134_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram237_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893))).map Grid.toRows)
private def box12134_12_gram239_run0 : Option (Grid 12) := box12134_12_gram239_run0Rows.map Grid.ofRows
private theorem box12134_12_gram239_run0_eq : (box12134_12_gram237_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893)) = box12134_12_gram239_run0 := by decide +kernel

private theorem box12134_12_gram239_run : box12134_12_gram237_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893) = box12134_12_gram239_run0 :=
  box12134_12_gram239_run0_eq

def box12134_12_gram239 : Tree 12 := .close 11 0xa09490a3a093a0737081403143bab4a943a987a3a893
private theorem box12134_12_gram239_checked : box12134_12_gram239.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram237_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram239_run (by decide +kernel)

def box12134_12_gram237 : Tree 12 := .split 7 0xb3a7a0737081903187a3a8938193 9 10 (139185222148588) box12134_12_gram238 box12134_12_gram239
private theorem box12134_12_gram237_checked : box12134_12_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram235_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram237_run box12134_12_gram237_left_eq box12134_12_gram237_right_eq box12134_12_gram238_checked box12134_12_gram239_checked

def box12134_12_gram235 : Tree 12 := .split 0 0x0 3 9 (140339654262071) box12134_12_gram236 box12134_12_gram237
private theorem box12134_12_gram235_checked : box12134_12_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram234_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram235_run box12134_12_gram235_left_eq box12134_12_gram235_right_eq box12134_12_gram236_checked box12134_12_gram237_checked

private def box12134_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram234_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_12_gram240_run0 : Option (Grid 12) := box12134_12_gram240_run0Rows.map Grid.ofRows
private theorem box12134_12_gram240_run0_eq : (box12134_12_gram234_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_12_gram240_run0 := by decide +kernel

private theorem box12134_12_gram240_run : box12134_12_gram234_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_12_gram240_run0 :=
  box12134_12_gram240_run0_eq

private def box12134_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram240_run0 0 0 3 9 (140339654262071) false).map Grid.toRows)
private def box12134_12_gram240_left : Option (Grid 12) := box12134_12_gram240_leftRows.map Grid.ofRows
private theorem box12134_12_gram240_left_eq : splitChild? row12134Orientation.signs box12134_12_gram240_run0 0 0 3 9 (140339654262071) false = box12134_12_gram240_left := by decide +kernel

private def box12134_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram240_run0 0 0 3 9 (140339654262071) true).map Grid.toRows)
private def box12134_12_gram240_right : Option (Grid 12) := box12134_12_gram240_rightRows.map Grid.ofRows
private theorem box12134_12_gram240_right_eq : splitChild? row12134Orientation.signs box12134_12_gram240_run0 0 0 3 9 (140339654262071) true = box12134_12_gram240_right := by decide +kernel

private def box12134_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram240_left.bind (run row12134Orientation.signs 7 0x94a3a943431040314310403143a9))).map Grid.toRows)
private def box12134_12_gram241_run0 : Option (Grid 12) := box12134_12_gram241_run0Rows.map Grid.ofRows
private theorem box12134_12_gram241_run0_eq : (box12134_12_gram240_left.bind (run row12134Orientation.signs 7 0x94a3a943431040314310403143a9)) = box12134_12_gram241_run0 := by decide +kernel

private theorem box12134_12_gram241_run : box12134_12_gram240_left.bind (run row12134Orientation.signs 7 0x94a3a943431040314310403143a9) = box12134_12_gram241_run0 :=
  box12134_12_gram241_run0_eq

def box12134_12_gram241 : Tree 12 := .close 7 0x94a3a943431040314310403143a9
private theorem box12134_12_gram241_checked : box12134_12_gram241.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram241_run (by decide +kernel)

private def box12134_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram240_right.bind (run row12134Orientation.signs 22 0xa04343a1a130431043a9a394a194a094a9439143904340314310a093904140314310403143a9439191749783))).map Grid.toRows)
private def box12134_12_gram242_run0 : Option (Grid 12) := box12134_12_gram242_run0Rows.map Grid.ofRows
private theorem box12134_12_gram242_run0_eq : (box12134_12_gram240_right.bind (run row12134Orientation.signs 22 0xa04343a1a130431043a9a394a194a094a9439143904340314310a093904140314310403143a9439191749783)) = box12134_12_gram242_run0 := by decide +kernel

private theorem box12134_12_gram242_run : box12134_12_gram240_right.bind (run row12134Orientation.signs 22 0xa04343a1a130431043a9a394a194a094a9439143904340314310a093904140314310403143a9439191749783) = box12134_12_gram242_run0 :=
  box12134_12_gram242_run0_eq

def box12134_12_gram242 : Tree 12 := .close 22 0xa04343a1a130431043a9a394a194a094a9439143904340314310a093904140314310403143a9439191749783
private theorem box12134_12_gram242_checked : box12134_12_gram242.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram242_run (by decide +kernel)

def box12134_12_gram240 : Tree 12 := .split 2 0x87a3a073 3 9 (140339654262071) box12134_12_gram241 box12134_12_gram242
private theorem box12134_12_gram240_checked : box12134_12_gram240.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram234_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram240_run box12134_12_gram240_left_eq box12134_12_gram240_right_eq box12134_12_gram241_checked box12134_12_gram242_checked

def box12134_12_gram234 : Tree 12 := .split 0 0x0 3 10 (-49338460039981) box12134_12_gram235 box12134_12_gram240
private theorem box12134_12_gram234_checked : box12134_12_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram233_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram234_run box12134_12_gram234_left_eq box12134_12_gram234_right_eq box12134_12_gram235_checked box12134_12_gram240_checked

private def box12134_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram233_right.bind (run row12134Orientation.signs 32 0xa095958090a4a09390a4a08140314310a09890a4a0939041403143108193439140314310a1949174439140819731a08591748193973197a5a895917497ba95ba84a997a595a491a4a194))).map Grid.toRows)
private def box12134_12_gram243_run0 : Option (Grid 12) := box12134_12_gram243_run0Rows.map Grid.ofRows
private theorem box12134_12_gram243_run0_eq : (box12134_12_gram233_right.bind (run row12134Orientation.signs 32 0xa095958090a4a09390a4a08140314310a09890a4a0939041403143108193439140314310a1949174439140819731a08591748193973197a5a895917497ba95ba84a997a595a491a4a194)) = box12134_12_gram243_run0 := by decide +kernel

private def box12134_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram243_run0.bind (run row12134Orientation.signs 5 0xa095958090a4a09390a4))).map Grid.toRows)
private def box12134_12_gram243_run32 : Option (Grid 12) := box12134_12_gram243_run32Rows.map Grid.ofRows
private theorem box12134_12_gram243_run32_eq : (box12134_12_gram243_run0.bind (run row12134Orientation.signs 5 0xa095958090a4a09390a4)) = box12134_12_gram243_run32 := by decide +kernel

private theorem box12134_12_gram243_run : box12134_12_gram233_right.bind (run row12134Orientation.signs 37 0xa095958090a4a09390a4a08140314310a09890a4a0939041403143108193439140314310a1949174439140819731a08591748193973197a5a895917497ba95ba84a997a595a491a4a194) = box12134_12_gram243_run32 :=
  run_from_eq row12134Orientation.signs 32 5 0xa095958090a4a09390a4a08140314310a09890a4a0939041403143108193439140314310a1949174439140819731a08591748193973197a5a895917497ba95ba84a997a595a491a4a194 box12134_12_gram243_run0_eq (box12134_12_gram243_run32_eq)

def box12134_12_gram243 : Tree 12 := .close 37 0xa095958090a4a09390a4a08140314310a09890a4a0939041403143108193439140314310a1949174439140819731a08591748193973197a5a895917497ba95ba84a997a595a491a4a194
private theorem box12134_12_gram243_checked : box12134_12_gram243.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram233_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram243_run (by decide +kernel)

def box12134_12_gram233 : Tree 12 := .split 1 0xa983 9 10 (160781088590628) box12134_12_gram234 box12134_12_gram243
private theorem box12134_12_gram233_checked : box12134_12_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram225_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram233_run box12134_12_gram233_left_eq box12134_12_gram233_right_eq box12134_12_gram234_checked box12134_12_gram243_checked

def box12134_12_gram225 : Tree 12 := .split 1 0xb398 3 10 (-72088758595504) box12134_12_gram226 box12134_12_gram233
private theorem box12134_12_gram225_checked : box12134_12_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram224_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram225_run box12134_12_gram225_left_eq box12134_12_gram225_right_eq box12134_12_gram226_checked box12134_12_gram233_checked

private def box12134_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram224_right.bind (run row12134Orientation.signs 3 0x539891839083))).map Grid.toRows)
private def box12134_12_gram244_run0 : Option (Grid 12) := box12134_12_gram244_run0Rows.map Grid.ofRows
private theorem box12134_12_gram244_run0_eq : (box12134_12_gram224_right.bind (run row12134Orientation.signs 3 0x539891839083)) = box12134_12_gram244_run0 := by decide +kernel

private theorem box12134_12_gram244_run : box12134_12_gram224_right.bind (run row12134Orientation.signs 3 0x539891839083) = box12134_12_gram244_run0 :=
  box12134_12_gram244_run0_eq

private def box12134_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram244_run0 0 0 3 10 (-72088758595504) false).map Grid.toRows)
private def box12134_12_gram244_left : Option (Grid 12) := box12134_12_gram244_leftRows.map Grid.ofRows
private theorem box12134_12_gram244_left_eq : splitChild? row12134Orientation.signs box12134_12_gram244_run0 0 0 3 10 (-72088758595504) false = box12134_12_gram244_left := by decide +kernel

private def box12134_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram244_run0 0 0 3 10 (-72088758595504) true).map Grid.toRows)
private def box12134_12_gram244_right : Option (Grid 12) := box12134_12_gram244_rightRows.map Grid.ofRows
private theorem box12134_12_gram244_right_eq : splitChild? row12134Orientation.signs box12134_12_gram244_run0 0 0 3 10 (-72088758595504) true = box12134_12_gram244_right := by decide +kernel

private def box12134_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram244_left.bind (run row12134Orientation.signs 6 0x81939031b3a7a19491a3a983))).map Grid.toRows)
private def box12134_12_gram245_run0 : Option (Grid 12) := box12134_12_gram245_run0Rows.map Grid.ofRows
private theorem box12134_12_gram245_run0_eq : (box12134_12_gram244_left.bind (run row12134Orientation.signs 6 0x81939031b3a7a19491a3a983)) = box12134_12_gram245_run0 := by decide +kernel

private theorem box12134_12_gram245_run : box12134_12_gram244_left.bind (run row12134Orientation.signs 6 0x81939031b3a7a19491a3a983) = box12134_12_gram245_run0 :=
  box12134_12_gram245_run0_eq

private def box12134_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram245_run0 0 0 9 10 (150623657887512) false).map Grid.toRows)
private def box12134_12_gram245_left : Option (Grid 12) := box12134_12_gram245_leftRows.map Grid.ofRows
private theorem box12134_12_gram245_left_eq : splitChild? row12134Orientation.signs box12134_12_gram245_run0 0 0 9 10 (150623657887512) false = box12134_12_gram245_left := by decide +kernel

private def box12134_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram245_run0 0 0 9 10 (150623657887512) true).map Grid.toRows)
private def box12134_12_gram245_right : Option (Grid 12) := box12134_12_gram245_rightRows.map Grid.ofRows
private theorem box12134_12_gram245_right_eq : splitChild? row12134Orientation.signs box12134_12_gram245_run0 0 0 9 10 (150623657887512) true = box12134_12_gram245_right := by decide +kernel

private def box12134_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram245_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894))).map Grid.toRows)
private def box12134_12_gram246_run0 : Option (Grid 12) := box12134_12_gram246_run0Rows.map Grid.ofRows
private theorem box12134_12_gram246_run0_eq : (box12134_12_gram245_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894)) = box12134_12_gram246_run0 := by decide +kernel

private theorem box12134_12_gram246_run : box12134_12_gram245_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894) = box12134_12_gram246_run0 :=
  box12134_12_gram246_run0_eq

private def box12134_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram246_run0 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box12134_12_gram246_left : Option (Grid 12) := box12134_12_gram246_leftRows.map Grid.ofRows
private theorem box12134_12_gram246_left_eq : splitChild? row12134Orientation.signs box12134_12_gram246_run0 0 0 3 9 (185840251373117) false = box12134_12_gram246_left := by decide +kernel

private def box12134_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram246_run0 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box12134_12_gram246_right : Option (Grid 12) := box12134_12_gram246_rightRows.map Grid.ofRows
private theorem box12134_12_gram246_right_eq : splitChild? row12134Orientation.signs box12134_12_gram246_run0 0 0 3 9 (185840251373117) true = box12134_12_gram246_right := by decide +kernel

private def box12134_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram246_left.bind (run row12134Orientation.signs 19 0xa094408181a0a8908490a19490a391838173a073a0817081408187a3a89384938193a0939031))).map Grid.toRows)
private def box12134_12_gram247_run0 : Option (Grid 12) := box12134_12_gram247_run0Rows.map Grid.ofRows
private theorem box12134_12_gram247_run0_eq : (box12134_12_gram246_left.bind (run row12134Orientation.signs 19 0xa094408181a0a8908490a19490a391838173a073a0817081408187a3a89384938193a0939031)) = box12134_12_gram247_run0 := by decide +kernel

private theorem box12134_12_gram247_run : box12134_12_gram246_left.bind (run row12134Orientation.signs 19 0xa094408181a0a8908490a19490a391838173a073a0817081408187a3a89384938193a0939031) = box12134_12_gram247_run0 :=
  box12134_12_gram247_run0_eq

def box12134_12_gram247 : Tree 12 := .close 19 0xa094408181a0a8908490a19490a391838173a073a0817081408187a3a89384938193a0939031
private theorem box12134_12_gram247_checked : box12134_12_gram247.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram246_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram247_run (by decide +kernel)

private def box12134_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram246_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a3a8938193a093))).map Grid.toRows)
private def box12134_12_gram248_run0 : Option (Grid 12) := box12134_12_gram248_run0Rows.map Grid.ofRows
private theorem box12134_12_gram248_run0_eq : (box12134_12_gram246_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a3a8938193a093)) = box12134_12_gram248_run0 := by decide +kernel

private theorem box12134_12_gram248_run : box12134_12_gram246_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a3a8938193a093) = box12134_12_gram248_run0 :=
  box12134_12_gram248_run0_eq

def box12134_12_gram248 : Tree 12 := .close 7 0x30a1a081a19491a3a8938193a093
private theorem box12134_12_gram248_checked : box12134_12_gram248.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram246_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram248_run (by decide +kernel)

def box12134_12_gram246 : Tree 12 := .split 8 0x43baa073b3a17081b19487a3b4a9a894 3 9 (185840251373117) box12134_12_gram247 box12134_12_gram248
private theorem box12134_12_gram246_checked : box12134_12_gram246.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram245_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram246_run box12134_12_gram246_left_eq box12134_12_gram246_right_eq box12134_12_gram247_checked box12134_12_gram248_checked

private def box12134_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram245_right.bind (run row12134Orientation.signs 10 0xa871a83181a7a895a395a19487a395a391a3a893))).map Grid.toRows)
private def box12134_12_gram249_run0 : Option (Grid 12) := box12134_12_gram249_run0Rows.map Grid.ofRows
private theorem box12134_12_gram249_run0_eq : (box12134_12_gram245_right.bind (run row12134Orientation.signs 10 0xa871a83181a7a895a395a19487a395a391a3a893)) = box12134_12_gram249_run0 := by decide +kernel

private theorem box12134_12_gram249_run : box12134_12_gram245_right.bind (run row12134Orientation.signs 10 0xa871a83181a7a895a395a19487a395a391a3a893) = box12134_12_gram249_run0 :=
  box12134_12_gram249_run0_eq

def box12134_12_gram249 : Tree 12 := .close 10 0xa871a83181a7a895a395a19487a395a391a3a893
private theorem box12134_12_gram249_checked : box12134_12_gram249.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram245_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram249_run (by decide +kernel)

def box12134_12_gram245 : Tree 12 := .split 6 0x81939031b3a7a19491a3a983 9 10 (150623657887512) box12134_12_gram246 box12134_12_gram249
private theorem box12134_12_gram245_checked : box12134_12_gram245.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram244_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram245_run box12134_12_gram245_left_eq box12134_12_gram245_right_eq box12134_12_gram246_checked box12134_12_gram249_checked

private def box12134_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram244_right.bind (run row12134Orientation.signs 2 0xa983a073))).map Grid.toRows)
private def box12134_12_gram250_run0 : Option (Grid 12) := box12134_12_gram250_run0Rows.map Grid.ofRows
private theorem box12134_12_gram250_run0_eq : (box12134_12_gram244_right.bind (run row12134Orientation.signs 2 0xa983a073)) = box12134_12_gram250_run0 := by decide +kernel

private theorem box12134_12_gram250_run : box12134_12_gram244_right.bind (run row12134Orientation.signs 2 0xa983a073) = box12134_12_gram250_run0 :=
  box12134_12_gram250_run0_eq

private def box12134_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram250_run0 0 0 9 10 (154861847946684) false).map Grid.toRows)
private def box12134_12_gram250_left : Option (Grid 12) := box12134_12_gram250_leftRows.map Grid.ofRows
private theorem box12134_12_gram250_left_eq : splitChild? row12134Orientation.signs box12134_12_gram250_run0 0 0 9 10 (154861847946684) false = box12134_12_gram250_left := by decide +kernel

private def box12134_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram250_run0 0 0 9 10 (154861847946684) true).map Grid.toRows)
private def box12134_12_gram250_right : Option (Grid 12) := box12134_12_gram250_rightRows.map Grid.ofRows
private theorem box12134_12_gram250_right_eq : splitChild? row12134Orientation.signs box12134_12_gram250_run0 0 0 9 10 (154861847946684) true = box12134_12_gram250_right := by decide +kernel

private theorem box12134_12_gram251_run : box12134_12_gram250_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram250_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram250_left

private def box12134_12_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram250_left 0 0 3 9 (185840251373117) false).map Grid.toRows)
private def box12134_12_gram251_left : Option (Grid 12) := box12134_12_gram251_leftRows.map Grid.ofRows
private theorem box12134_12_gram251_left_eq : splitChild? row12134Orientation.signs box12134_12_gram250_left 0 0 3 9 (185840251373117) false = box12134_12_gram251_left := by decide +kernel

private def box12134_12_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram250_left 0 0 3 9 (185840251373117) true).map Grid.toRows)
private def box12134_12_gram251_right : Option (Grid 12) := box12134_12_gram251_rightRows.map Grid.ofRows
private theorem box12134_12_gram251_right_eq : splitChild? row12134Orientation.signs box12134_12_gram250_left 0 0 3 9 (185840251373117) true = box12134_12_gram251_right := by decide +kernel

private def box12134_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram251_left.bind (run row12134Orientation.signs 4 0x9031a19481939183))).map Grid.toRows)
private def box12134_12_gram252_run0 : Option (Grid 12) := box12134_12_gram252_run0Rows.map Grid.ofRows
private theorem box12134_12_gram252_run0_eq : (box12134_12_gram251_left.bind (run row12134Orientation.signs 4 0x9031a19481939183)) = box12134_12_gram252_run0 := by decide +kernel

private theorem box12134_12_gram252_run : box12134_12_gram251_left.bind (run row12134Orientation.signs 4 0x9031a19481939183) = box12134_12_gram252_run0 :=
  box12134_12_gram252_run0_eq

private def box12134_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram252_run0 0 0 3 10 (-49338460039981) false).map Grid.toRows)
private def box12134_12_gram252_left : Option (Grid 12) := box12134_12_gram252_leftRows.map Grid.ofRows
private theorem box12134_12_gram252_left_eq : splitChild? row12134Orientation.signs box12134_12_gram252_run0 0 0 3 10 (-49338460039981) false = box12134_12_gram252_left := by decide +kernel

private def box12134_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram252_run0 0 0 3 10 (-49338460039981) true).map Grid.toRows)
private def box12134_12_gram252_right : Option (Grid 12) := box12134_12_gram252_rightRows.map Grid.ofRows
private theorem box12134_12_gram252_right_eq : splitChild? row12134Orientation.signs box12134_12_gram252_run0 0 0 3 10 (-49338460039981) true = box12134_12_gram252_right := by decide +kernel

private def box12134_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram252_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093))).map Grid.toRows)
private def box12134_12_gram253_run0 : Option (Grid 12) := box12134_12_gram253_run0Rows.map Grid.ofRows
private theorem box12134_12_gram253_run0_eq : (box12134_12_gram252_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093)) = box12134_12_gram253_run0 := by decide +kernel

private theorem box12134_12_gram253_run : box12134_12_gram252_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093) = box12134_12_gram253_run0 :=
  box12134_12_gram253_run0_eq

private def box12134_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram253_run0 0 0 9 10 (136225601826616) false).map Grid.toRows)
private def box12134_12_gram253_left : Option (Grid 12) := box12134_12_gram253_leftRows.map Grid.ofRows
private theorem box12134_12_gram253_left_eq : splitChild? row12134Orientation.signs box12134_12_gram253_run0 0 0 9 10 (136225601826616) false = box12134_12_gram253_left := by decide +kernel

private def box12134_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram253_run0 0 0 9 10 (136225601826616) true).map Grid.toRows)
private def box12134_12_gram253_right : Option (Grid 12) := box12134_12_gram253_rightRows.map Grid.ofRows
private theorem box12134_12_gram253_right_eq : splitChild? row12134Orientation.signs box12134_12_gram253_run0 0 0 9 10 (136225601826616) true = box12134_12_gram253_right := by decide +kernel

private def box12134_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram253_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3))).map Grid.toRows)
private def box12134_12_gram254_run0 : Option (Grid 12) := box12134_12_gram254_run0Rows.map Grid.ofRows
private theorem box12134_12_gram254_run0_eq : (box12134_12_gram253_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3)) = box12134_12_gram254_run0 := by decide +kernel

private theorem box12134_12_gram254_run : box12134_12_gram253_left.bind (run row12134Orientation.signs 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3) = box12134_12_gram254_run0 :=
  box12134_12_gram254_run0_eq

def box12134_12_gram254 : Tree 12 := .close 11 0x30a1a031a130a09440818493403143bab4a9b3a990a3
private theorem box12134_12_gram254_checked : box12134_12_gram254.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram253_left = true :=
  Tree.checkToFrom_close_eq box12134_12_gram254_run (by decide +kernel)

private def box12134_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram253_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893))).map Grid.toRows)
private def box12134_12_gram255_run0 : Option (Grid 12) := box12134_12_gram255_run0Rows.map Grid.ofRows
private theorem box12134_12_gram255_run0_eq : (box12134_12_gram253_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893)) = box12134_12_gram255_run0 := by decide +kernel

private theorem box12134_12_gram255_run : box12134_12_gram253_right.bind (run row12134Orientation.signs 4 0xa081a031a194a893) = box12134_12_gram255_run0 :=
  box12134_12_gram255_run0_eq

def box12134_12_gram255 : Tree 12 := .close 4 0xa081a031a194a893
private theorem box12134_12_gram255_checked : box12134_12_gram255.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram253_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram255_run (by decide +kernel)

def box12134_12_gram253 : Tree 12 := .split 5 0xa073708187a3a893a093 9 10 (136225601826616) box12134_12_gram254 box12134_12_gram255
private theorem box12134_12_gram253_checked : box12134_12_gram253.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram252_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram253_run box12134_12_gram253_left_eq box12134_12_gram253_right_eq box12134_12_gram254_checked box12134_12_gram255_checked

private def box12134_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram252_right.bind (run row12134Orientation.signs 18 0xa073a031a130a32070a3a031a09440314310403143104031a093439190319174978387a3))).map Grid.toRows)
private def box12134_12_gram256_run0 : Option (Grid 12) := box12134_12_gram256_run0Rows.map Grid.ofRows
private theorem box12134_12_gram256_run0_eq : (box12134_12_gram252_right.bind (run row12134Orientation.signs 18 0xa073a031a130a32070a3a031a09440314310403143104031a093439190319174978387a3)) = box12134_12_gram256_run0 := by decide +kernel

private theorem box12134_12_gram256_run : box12134_12_gram252_right.bind (run row12134Orientation.signs 18 0xa073a031a130a32070a3a031a09440314310403143104031a093439190319174978387a3) = box12134_12_gram256_run0 :=
  box12134_12_gram256_run0_eq

def box12134_12_gram256 : Tree 12 := .close 18 0xa073a031a130a32070a3a031a09440314310403143104031a093439190319174978387a3
private theorem box12134_12_gram256_checked : box12134_12_gram256.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram252_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram256_run (by decide +kernel)

def box12134_12_gram252 : Tree 12 := .split 4 0x9031a19481939183 3 10 (-49338460039981) box12134_12_gram253 box12134_12_gram256
private theorem box12134_12_gram252_checked : box12134_12_gram252.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram251_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram252_run box12134_12_gram252_left_eq box12134_12_gram252_right_eq box12134_12_gram253_checked box12134_12_gram256_checked

private def box12134_12_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram251_right.bind (run row12134Orientation.signs 17 0xa23121a0a130a320a210a031a094a04190314031439884a143a1a194819391839083))).map Grid.toRows)
private def box12134_12_gram257_run0 : Option (Grid 12) := box12134_12_gram257_run0Rows.map Grid.ofRows
private theorem box12134_12_gram257_run0_eq : (box12134_12_gram251_right.bind (run row12134Orientation.signs 17 0xa23121a0a130a320a210a031a094a04190314031439884a143a1a194819391839083)) = box12134_12_gram257_run0 := by decide +kernel

private theorem box12134_12_gram257_run : box12134_12_gram251_right.bind (run row12134Orientation.signs 17 0xa23121a0a130a320a210a031a094a04190314031439884a143a1a194819391839083) = box12134_12_gram257_run0 :=
  box12134_12_gram257_run0_eq

def box12134_12_gram257 : Tree 12 := .close 17 0xa23121a0a130a320a210a031a094a04190314031439884a143a1a194819391839083
private theorem box12134_12_gram257_checked : box12134_12_gram257.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram251_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram257_run (by decide +kernel)

def box12134_12_gram251 : Tree 12 := .split 0 0x0 3 9 (185840251373117) box12134_12_gram252 box12134_12_gram257
private theorem box12134_12_gram251_checked : box12134_12_gram251.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram250_left = true :=
  Tree.checkToFrom_split_eq box12134_12_gram251_run box12134_12_gram251_left_eq box12134_12_gram251_right_eq box12134_12_gram252_checked box12134_12_gram257_checked

private def box12134_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_gram250_right.bind (run row12134Orientation.signs 22 0x97212130321097ba21977295b76591749783758387a197a5a895a19481a3819395ba53a991a4a894a19492a3))).map Grid.toRows)
private def box12134_12_gram258_run0 : Option (Grid 12) := box12134_12_gram258_run0Rows.map Grid.ofRows
private theorem box12134_12_gram258_run0_eq : (box12134_12_gram250_right.bind (run row12134Orientation.signs 22 0x97212130321097ba21977295b76591749783758387a197a5a895a19481a3819395ba53a991a4a894a19492a3)) = box12134_12_gram258_run0 := by decide +kernel

private theorem box12134_12_gram258_run : box12134_12_gram250_right.bind (run row12134Orientation.signs 22 0x97212130321097ba21977295b76591749783758387a197a5a895a19481a3819395ba53a991a4a894a19492a3) = box12134_12_gram258_run0 :=
  box12134_12_gram258_run0_eq

def box12134_12_gram258 : Tree 12 := .close 22 0x97212130321097ba21977295b76591749783758387a197a5a895a19481a3819395ba53a991a4a894a19492a3
private theorem box12134_12_gram258_checked : box12134_12_gram258.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box12134_12_gram258_run (by decide +kernel)

def box12134_12_gram250 : Tree 12 := .split 2 0xa983a073 9 10 (154861847946684) box12134_12_gram251 box12134_12_gram258
private theorem box12134_12_gram250_checked : box12134_12_gram250.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram244_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram250_run box12134_12_gram250_left_eq box12134_12_gram250_right_eq box12134_12_gram251_checked box12134_12_gram258_checked

def box12134_12_gram244 : Tree 12 := .split 3 0x539891839083 3 10 (-72088758595504) box12134_12_gram245 box12134_12_gram250
private theorem box12134_12_gram244_checked : box12134_12_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram224_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram244_run box12134_12_gram244_left_eq box12134_12_gram244_right_eq box12134_12_gram245_checked box12134_12_gram250_checked

def box12134_12_gram224 : Tree 12 := .split 1 0x91a4 3 9 (163089952817594) box12134_12_gram225 box12134_12_gram244
theorem box12134_12_gram224_checked : box12134_12_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_12_gram148_right = true :=
  Tree.checkToFrom_split_eq box12134_12_gram224_run box12134_12_gram224_left_eq box12134_12_gram224_right_eq box12134_12_gram225_checked box12134_12_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
