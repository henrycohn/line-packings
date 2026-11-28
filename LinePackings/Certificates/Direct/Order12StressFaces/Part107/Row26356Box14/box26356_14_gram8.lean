module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Box14.Bounds

/-! # Gram checks for row 26356 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26356_14_gram8_run : box26356_14_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_14_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_14_gram0_right

private def box26356_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram0_right 0 0 4 7 (-121023470286590) false).map Grid.toRows)
private def box26356_14_gram8_left : Option (Grid 12) := box26356_14_gram8_leftRows.map Grid.ofRows
private theorem box26356_14_gram8_left_eq : splitChild? row26356Orientation.signs box26356_14_gram0_right 0 0 4 7 (-121023470286590) false = box26356_14_gram8_left := by decide +kernel

private def box26356_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram0_right 0 0 4 7 (-121023470286590) true).map Grid.toRows)
private def box26356_14_gram8_right : Option (Grid 12) := box26356_14_gram8_rightRows.map Grid.ofRows
private theorem box26356_14_gram8_right_eq : splitChild? row26356Orientation.signs box26356_14_gram0_right 0 0 4 7 (-121023470286590) true = box26356_14_gram8_right := by decide +kernel

private def box26356_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram8_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_14_gram9_run0 : Option (Grid 12) := box26356_14_gram9_run0Rows.map Grid.ofRows
private theorem box26356_14_gram9_run0_eq : (box26356_14_gram8_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_14_gram9_run0 := by decide +kernel

private theorem box26356_14_gram9_run : box26356_14_gram8_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_14_gram9_run0 :=
  box26356_14_gram9_run0_eq

private def box26356_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram9_run0 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box26356_14_gram9_left : Option (Grid 12) := box26356_14_gram9_leftRows.map Grid.ofRows
private theorem box26356_14_gram9_left_eq : splitChild? row26356Orientation.signs box26356_14_gram9_run0 0 0 0 7 (164191656871557) false = box26356_14_gram9_left := by decide +kernel

private def box26356_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram9_run0 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box26356_14_gram9_right : Option (Grid 12) := box26356_14_gram9_rightRows.map Grid.ofRows
private theorem box26356_14_gram9_right_eq : splitChild? row26356Orientation.signs box26356_14_gram9_run0 0 0 0 7 (164191656871557) true = box26356_14_gram9_right := by decide +kernel

private def box26356_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram9_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_14_gram10_run0 : Option (Grid 12) := box26356_14_gram10_run0Rows.map Grid.ofRows
private theorem box26356_14_gram10_run0_eq : (box26356_14_gram9_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_14_gram10_run0 := by decide +kernel

private theorem box26356_14_gram10_run : box26356_14_gram9_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_14_gram10_run0 :=
  box26356_14_gram10_run0_eq

private def box26356_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram10_run0 0 0 4 7 (-165176446014548) false).map Grid.toRows)
private def box26356_14_gram10_left : Option (Grid 12) := box26356_14_gram10_leftRows.map Grid.ofRows
private theorem box26356_14_gram10_left_eq : splitChild? row26356Orientation.signs box26356_14_gram10_run0 0 0 4 7 (-165176446014548) false = box26356_14_gram10_left := by decide +kernel

private def box26356_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram10_run0 0 0 4 7 (-165176446014548) true).map Grid.toRows)
private def box26356_14_gram10_right : Option (Grid 12) := box26356_14_gram10_rightRows.map Grid.ofRows
private theorem box26356_14_gram10_right_eq : splitChild? row26356Orientation.signs box26356_14_gram10_run0 0 0 4 7 (-165176446014548) true = box26356_14_gram10_right := by decide +kernel

private def box26356_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram10_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_14_gram11_run0 : Option (Grid 12) := box26356_14_gram11_run0Rows.map Grid.ofRows
private theorem box26356_14_gram11_run0_eq : (box26356_14_gram10_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_14_gram11_run0 := by decide +kernel

private theorem box26356_14_gram11_run : box26356_14_gram10_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_14_gram11_run0 :=
  box26356_14_gram11_run0_eq

def box26356_14_gram11 : Tree 12 := .close 1 0x8074
private theorem box26356_14_gram11_checked : box26356_14_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram11_run (by decide +kernel)

private theorem box26356_14_gram12_run : box26356_14_gram10_right.bind (run row26356Orientation.signs 0 0x0) = box26356_14_gram10_right :=
  run_from_zero row26356Orientation.signs 0 box26356_14_gram10_right

private def box26356_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram10_right 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box26356_14_gram12_left : Option (Grid 12) := box26356_14_gram12_leftRows.map Grid.ofRows
private theorem box26356_14_gram12_left_eq : splitChild? row26356Orientation.signs box26356_14_gram10_right 0 0 0 7 (141622774436082) false = box26356_14_gram12_left := by decide +kernel

private def box26356_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram10_right 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box26356_14_gram12_right : Option (Grid 12) := box26356_14_gram12_rightRows.map Grid.ofRows
private theorem box26356_14_gram12_right_eq : splitChild? row26356Orientation.signs box26356_14_gram10_right 0 0 0 7 (141622774436082) true = box26356_14_gram12_right := by decide +kernel

private def box26356_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130))).map Grid.toRows)
private def box26356_14_gram13_run0 : Option (Grid 12) := box26356_14_gram13_run0Rows.map Grid.ofRows
private theorem box26356_14_gram13_run0_eq : (box26356_14_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130)) = box26356_14_gram13_run0 := by decide +kernel

private theorem box26356_14_gram13_run : box26356_14_gram12_left.bind (run row26356Orientation.signs 17 0x90747490907490419174915454717194913292739253213052733270734071407130) = box26356_14_gram13_run0 :=
  box26356_14_gram13_run0_eq

def box26356_14_gram13 : Tree 12 := .close 17 0x90747490907490419174915454717194913292739253213052733270734071407130
private theorem box26356_14_gram13_checked : box26356_14_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram13_run (by decide +kernel)

private def box26356_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130))).map Grid.toRows)
private def box26356_14_gram14_run0 : Option (Grid 12) := box26356_14_gram14_run0Rows.map Grid.ofRows
private theorem box26356_14_gram14_run0_eq : (box26356_14_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130)) = box26356_14_gram14_run0 := by decide +kernel

private theorem box26356_14_gram14_run : box26356_14_gram12_right.bind (run row26356Orientation.signs 4 0x9253527332707130) = box26356_14_gram14_run0 :=
  box26356_14_gram14_run0_eq

private def box26356_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram14_run0 0 0 4 7 (-143099958150569) false).map Grid.toRows)
private def box26356_14_gram14_left : Option (Grid 12) := box26356_14_gram14_leftRows.map Grid.ofRows
private theorem box26356_14_gram14_left_eq : splitChild? row26356Orientation.signs box26356_14_gram14_run0 0 0 4 7 (-143099958150569) false = box26356_14_gram14_left := by decide +kernel

private def box26356_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram14_run0 0 0 4 7 (-143099958150569) true).map Grid.toRows)
private def box26356_14_gram14_right : Option (Grid 12) := box26356_14_gram14_rightRows.map Grid.ofRows
private theorem box26356_14_gram14_right_eq : splitChild? row26356Orientation.signs box26356_14_gram14_run0 0 0 4 7 (-143099958150569) true = box26356_14_gram14_right := by decide +kernel

private def box26356_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b571b195b18484719041b587b187b19571949174b57391328541714071302130b784b3848573847392737340))).map Grid.toRows)
private def box26356_14_gram15_run0 : Option (Grid 12) := box26356_14_gram15_run0Rows.map Grid.ofRows
private theorem box26356_14_gram15_run0_eq : (box26356_14_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b571b195b18484719041b587b187b19571949174b57391328541714071302130b784b3848573847392737340)) = box26356_14_gram15_run0 := by decide +kernel

private theorem box26356_14_gram15_run : box26356_14_gram14_left.bind (run row26356Orientation.signs 25 0xb195b571b195b571b195b18484719041b587b187b19571949174b57391328541714071302130b784b3848573847392737340) = box26356_14_gram15_run0 :=
  box26356_14_gram15_run0_eq

private def box26356_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram15_run0 0 0 0 7 (152907215653819) false).map Grid.toRows)
private def box26356_14_gram15_left : Option (Grid 12) := box26356_14_gram15_leftRows.map Grid.ofRows
private theorem box26356_14_gram15_left_eq : splitChild? row26356Orientation.signs box26356_14_gram15_run0 0 0 0 7 (152907215653819) false = box26356_14_gram15_left := by decide +kernel

private def box26356_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram15_run0 0 0 0 7 (152907215653819) true).map Grid.toRows)
private def box26356_14_gram15_right : Option (Grid 12) := box26356_14_gram15_rightRows.map Grid.ofRows
private theorem box26356_14_gram15_right_eq : splitChild? row26356Orientation.signs box26356_14_gram15_run0 0 0 0 7 (152907215653819) true = box26356_14_gram15_right := by decide +kernel

private def box26356_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram15_left.bind (run row26356Orientation.signs 25 0xb481b490b087b195847585b4b1845493b781b571857154715371b041934075b9b497b195b1849074b781b571847173407140))).map Grid.toRows)
private def box26356_14_gram16_run0 : Option (Grid 12) := box26356_14_gram16_run0Rows.map Grid.ofRows
private theorem box26356_14_gram16_run0_eq : (box26356_14_gram15_left.bind (run row26356Orientation.signs 25 0xb481b490b087b195847585b4b1845493b781b571857154715371b041934075b9b497b195b1849074b781b571847173407140)) = box26356_14_gram16_run0 := by decide +kernel

private theorem box26356_14_gram16_run : box26356_14_gram15_left.bind (run row26356Orientation.signs 25 0xb481b490b087b195847585b4b1845493b781b571857154715371b041934075b9b497b195b1849074b781b571847173407140) = box26356_14_gram16_run0 :=
  box26356_14_gram16_run0_eq

def box26356_14_gram16 : Tree 12 := .close 25 0xb481b490b087b195847585b4b1845493b781b571857154715371b041934075b9b497b195b1849074b781b571847173407140
private theorem box26356_14_gram16_checked : box26356_14_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram16_run (by decide +kernel)

private def box26356_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram15_right.bind (run row26356Orientation.signs 22 0xb640b195b571b041b195b571b195b571b384b184504186406140843080745493607254715371764073407140))).map Grid.toRows)
private def box26356_14_gram17_run0 : Option (Grid 12) := box26356_14_gram17_run0Rows.map Grid.ofRows
private theorem box26356_14_gram17_run0_eq : (box26356_14_gram15_right.bind (run row26356Orientation.signs 22 0xb640b195b571b041b195b571b195b571b384b184504186406140843080745493607254715371764073407140)) = box26356_14_gram17_run0 := by decide +kernel

private theorem box26356_14_gram17_run : box26356_14_gram15_right.bind (run row26356Orientation.signs 22 0xb640b195b571b041b195b571b195b571b384b184504186406140843080745493607254715371764073407140) = box26356_14_gram17_run0 :=
  box26356_14_gram17_run0_eq

private def box26356_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram17_run0 0 0 4 7 (-154138202082559) false).map Grid.toRows)
private def box26356_14_gram17_left : Option (Grid 12) := box26356_14_gram17_leftRows.map Grid.ofRows
private theorem box26356_14_gram17_left_eq : splitChild? row26356Orientation.signs box26356_14_gram17_run0 0 0 4 7 (-154138202082559) false = box26356_14_gram17_left := by decide +kernel

private def box26356_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram17_run0 0 0 4 7 (-154138202082559) true).map Grid.toRows)
private def box26356_14_gram17_right : Option (Grid 12) := box26356_14_gram17_rightRows.map Grid.ofRows
private theorem box26356_14_gram17_right_eq : splitChild? row26356Orientation.signs box26356_14_gram17_run0 0 0 4 7 (-154138202082559) true = box26356_14_gram17_right := by decide +kernel

private def box26356_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram17_left.bind (run row26356Orientation.signs 23 0x5041546065ba50b9b587b08785b4b78490748074b57385736072b781b68186715471537185418470764073407140))).map Grid.toRows)
private def box26356_14_gram18_run0 : Option (Grid 12) := box26356_14_gram18_run0Rows.map Grid.ofRows
private theorem box26356_14_gram18_run0_eq : (box26356_14_gram17_left.bind (run row26356Orientation.signs 23 0x5041546065ba50b9b587b08785b4b78490748074b57385736072b781b68186715471537185418470764073407140)) = box26356_14_gram18_run0 := by decide +kernel

private theorem box26356_14_gram18_run : box26356_14_gram17_left.bind (run row26356Orientation.signs 23 0x5041546065ba50b9b587b08785b4b78490748074b57385736072b781b68186715471537185418470764073407140) = box26356_14_gram18_run0 :=
  box26356_14_gram18_run0_eq

def box26356_14_gram18 : Tree 12 := .close 23 0x5041546065ba50b9b587b08785b4b78490748074b57385736072b781b68186715471537185418470764073407140
private theorem box26356_14_gram18_checked : box26356_14_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram18_run (by decide +kernel)

private def box26356_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram17_right.bind (run row26356Orientation.signs 12 0xb4818471b490b187b087b1957194b5749074b78154717140))).map Grid.toRows)
private def box26356_14_gram19_run0 : Option (Grid 12) := box26356_14_gram19_run0Rows.map Grid.ofRows
private theorem box26356_14_gram19_run0_eq : (box26356_14_gram17_right.bind (run row26356Orientation.signs 12 0xb4818471b490b187b087b1957194b5749074b78154717140)) = box26356_14_gram19_run0 := by decide +kernel

private theorem box26356_14_gram19_run : box26356_14_gram17_right.bind (run row26356Orientation.signs 12 0xb4818471b490b187b087b1957194b5749074b78154717140) = box26356_14_gram19_run0 :=
  box26356_14_gram19_run0_eq

def box26356_14_gram19 : Tree 12 := .close 12 0xb4818471b490b187b087b1957194b5749074b78154717140
private theorem box26356_14_gram19_checked : box26356_14_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram19_run (by decide +kernel)

def box26356_14_gram17 : Tree 12 := .split 22 0xb640b195b571b041b195b571b195b571b384b184504186406140843080745493607254715371764073407140 4 7 (-154138202082559) box26356_14_gram18 box26356_14_gram19
private theorem box26356_14_gram17_checked : box26356_14_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram17_run box26356_14_gram17_left_eq box26356_14_gram17_right_eq box26356_14_gram18_checked box26356_14_gram19_checked

def box26356_14_gram15 : Tree 12 := .split 25 0xb195b571b195b571b195b18484719041b587b187b19571949174b57391328541714071302130b784b3848573847392737340 0 7 (152907215653819) box26356_14_gram16 box26356_14_gram17
private theorem box26356_14_gram15_checked : box26356_14_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram15_run box26356_14_gram15_left_eq box26356_14_gram15_right_eq box26356_14_gram16_checked box26356_14_gram17_checked

private def box26356_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram14_right.bind (run row26356Orientation.signs 32 0xb187b195b590b740b0415041b187b19554935341b590b74054935341b0415041b07454935471534193407140b187b087b1957094b574b75454935471904193407194b574907491549054504354717140))).map Grid.toRows)
private def box26356_14_gram20_run0 : Option (Grid 12) := box26356_14_gram20_run0Rows.map Grid.ofRows
private theorem box26356_14_gram20_run0_eq : (box26356_14_gram14_right.bind (run row26356Orientation.signs 32 0xb187b195b590b740b0415041b187b19554935341b590b74054935341b0415041b07454935471534193407140b187b087b1957094b574b75454935471904193407194b574907491549054504354717140)) = box26356_14_gram20_run0 := by decide +kernel

private def box26356_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram20_run0.bind (run row26356Orientation.signs 8 0xb187b195b590b740b0415041b187b195))).map Grid.toRows)
private def box26356_14_gram20_run32 : Option (Grid 12) := box26356_14_gram20_run32Rows.map Grid.ofRows
private theorem box26356_14_gram20_run32_eq : (box26356_14_gram20_run0.bind (run row26356Orientation.signs 8 0xb187b195b590b740b0415041b187b195)) = box26356_14_gram20_run32 := by decide +kernel

private theorem box26356_14_gram20_run : box26356_14_gram14_right.bind (run row26356Orientation.signs 40 0xb187b195b590b740b0415041b187b19554935341b590b74054935341b0415041b07454935471534193407140b187b087b1957094b574b75454935471904193407194b574907491549054504354717140) = box26356_14_gram20_run32 :=
  run_from_eq row26356Orientation.signs 32 8 0xb187b195b590b740b0415041b187b19554935341b590b74054935341b0415041b07454935471534193407140b187b087b1957094b574b75454935471904193407194b574907491549054504354717140 box26356_14_gram20_run0_eq (box26356_14_gram20_run32_eq)

private def box26356_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram20_run32 0 0 4 7 (-132061714218580) false).map Grid.toRows)
private def box26356_14_gram20_left : Option (Grid 12) := box26356_14_gram20_leftRows.map Grid.ofRows
private theorem box26356_14_gram20_left_eq : splitChild? row26356Orientation.signs box26356_14_gram20_run32 0 0 4 7 (-132061714218580) false = box26356_14_gram20_left := by decide +kernel

private def box26356_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram20_run32 0 0 4 7 (-132061714218580) true).map Grid.toRows)
private def box26356_14_gram20_right : Option (Grid 12) := box26356_14_gram20_rightRows.map Grid.ofRows
private theorem box26356_14_gram20_right_eq : splitChild? row26356Orientation.signs box26356_14_gram20_run32 0 0 4 7 (-132061714218580) true = box26356_14_gram20_right := by decide +kernel

private def box26356_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram20_left.bind (run row26356Orientation.signs 13 0xb05150415490b14050b9b497b195b574b0749074b78154717140))).map Grid.toRows)
private def box26356_14_gram21_run0 : Option (Grid 12) := box26356_14_gram21_run0Rows.map Grid.ofRows
private theorem box26356_14_gram21_run0_eq : (box26356_14_gram20_left.bind (run row26356Orientation.signs 13 0xb05150415490b14050b9b497b195b574b0749074b78154717140)) = box26356_14_gram21_run0 := by decide +kernel

private theorem box26356_14_gram21_run : box26356_14_gram20_left.bind (run row26356Orientation.signs 13 0xb05150415490b14050b9b497b195b574b0749074b78154717140) = box26356_14_gram21_run0 :=
  box26356_14_gram21_run0_eq

def box26356_14_gram21 : Tree 12 := .close 13 0xb05150415490b14050b9b497b195b574b0749074b78154717140
private theorem box26356_14_gram21_checked : box26356_14_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram21_run (by decide +kernel)

private def box26356_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram20_right.bind (run row26356Orientation.signs 7 0xb781b741b1957194b57454717140))).map Grid.toRows)
private def box26356_14_gram22_run0 : Option (Grid 12) := box26356_14_gram22_run0Rows.map Grid.ofRows
private theorem box26356_14_gram22_run0_eq : (box26356_14_gram20_right.bind (run row26356Orientation.signs 7 0xb781b741b1957194b57454717140)) = box26356_14_gram22_run0 := by decide +kernel

private theorem box26356_14_gram22_run : box26356_14_gram20_right.bind (run row26356Orientation.signs 7 0xb781b741b1957194b57454717140) = box26356_14_gram22_run0 :=
  box26356_14_gram22_run0_eq

def box26356_14_gram22 : Tree 12 := .close 7 0xb781b741b1957194b57454717140
private theorem box26356_14_gram22_checked : box26356_14_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram22_run (by decide +kernel)

def box26356_14_gram20 : Tree 12 := .split 40 0xb187b195b590b740b0415041b187b19554935341b590b74054935341b0415041b07454935471534193407140b187b087b1957094b574b75454935471904193407194b574907491549054504354717140 4 7 (-132061714218580) box26356_14_gram21 box26356_14_gram22
private theorem box26356_14_gram20_checked : box26356_14_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram20_run box26356_14_gram20_left_eq box26356_14_gram20_right_eq box26356_14_gram21_checked box26356_14_gram22_checked

def box26356_14_gram14 : Tree 12 := .split 4 0x9253527332707130 4 7 (-143099958150569) box26356_14_gram15 box26356_14_gram20
private theorem box26356_14_gram14_checked : box26356_14_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram14_run box26356_14_gram14_left_eq box26356_14_gram14_right_eq box26356_14_gram15_checked box26356_14_gram20_checked

def box26356_14_gram12 : Tree 12 := .split 0 0x0 0 7 (141622774436082) box26356_14_gram13 box26356_14_gram14
private theorem box26356_14_gram12_checked : box26356_14_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram12_run box26356_14_gram12_left_eq box26356_14_gram12_right_eq box26356_14_gram13_checked box26356_14_gram14_checked

def box26356_14_gram10 : Tree 12 := .split 1 0x7340 4 7 (-165176446014548) box26356_14_gram11 box26356_14_gram12
private theorem box26356_14_gram10_checked : box26356_14_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram10_run box26356_14_gram10_left_eq box26356_14_gram10_right_eq box26356_14_gram11_checked box26356_14_gram12_checked

private def box26356_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320))).map Grid.toRows)
private def box26356_14_gram23_run0 : Option (Grid 12) := box26356_14_gram23_run0Rows.map Grid.ofRows
private theorem box26356_14_gram23_run0_eq : (box26356_14_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320)) = box26356_14_gram23_run0 := by decide +kernel

private theorem box26356_14_gram23_run : box26356_14_gram9_right.bind (run row26356Orientation.signs 4 0xb1a4a4b676407320) = box26356_14_gram23_run0 :=
  box26356_14_gram23_run0_eq

private def box26356_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram23_run0 0 0 4 7 (-164209067156772) false).map Grid.toRows)
private def box26356_14_gram23_left : Option (Grid 12) := box26356_14_gram23_leftRows.map Grid.ofRows
private theorem box26356_14_gram23_left_eq : splitChild? row26356Orientation.signs box26356_14_gram23_run0 0 0 4 7 (-164209067156772) false = box26356_14_gram23_left := by decide +kernel

private def box26356_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram23_run0 0 0 4 7 (-164209067156772) true).map Grid.toRows)
private def box26356_14_gram23_right : Option (Grid 12) := box26356_14_gram23_rightRows.map Grid.ofRows
private theorem box26356_14_gram23_right_eq : splitChild? row26356Orientation.signs box26356_14_gram23_run0 0 0 4 7 (-164209067156772) true = box26356_14_gram23_right := by decide +kernel

private def box26356_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram23_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_14_gram24_run0 : Option (Grid 12) := box26356_14_gram24_run0Rows.map Grid.ofRows
private theorem box26356_14_gram24_run0_eq : (box26356_14_gram23_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_14_gram24_run0 := by decide +kernel

private theorem box26356_14_gram24_run : box26356_14_gram23_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_14_gram24_run0 :=
  box26356_14_gram24_run0_eq

def box26356_14_gram24 : Tree 12 := .close 1 0x7043
private theorem box26356_14_gram24_checked : box26356_14_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram24_run (by decide +kernel)

private def box26356_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram23_right.bind (run row26356Orientation.signs 1 0x6072))).map Grid.toRows)
private def box26356_14_gram25_run0 : Option (Grid 12) := box26356_14_gram25_run0Rows.map Grid.ofRows
private theorem box26356_14_gram25_run0_eq : (box26356_14_gram23_right.bind (run row26356Orientation.signs 1 0x6072)) = box26356_14_gram25_run0 := by decide +kernel

private theorem box26356_14_gram25_run : box26356_14_gram23_right.bind (run row26356Orientation.signs 1 0x6072) = box26356_14_gram25_run0 :=
  box26356_14_gram25_run0_eq

private def box26356_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram25_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box26356_14_gram25_left : Option (Grid 12) := box26356_14_gram25_leftRows.map Grid.ofRows
private theorem box26356_14_gram25_left_eq : splitChild? row26356Orientation.signs box26356_14_gram25_run0 0 0 0 7 (186760539307031) false = box26356_14_gram25_left := by decide +kernel

private def box26356_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram25_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box26356_14_gram25_right : Option (Grid 12) := box26356_14_gram25_rightRows.map Grid.ofRows
private theorem box26356_14_gram25_right_eq : splitChild? row26356Orientation.signs box26356_14_gram25_run0 0 0 0 7 (186760539307031) true = box26356_14_gram25_right := by decide +kernel

private def box26356_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram25_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_14_gram26_run0 : Option (Grid 12) := box26356_14_gram26_run0Rows.map Grid.ofRows
private theorem box26356_14_gram26_run0_eq : (box26356_14_gram25_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_14_gram26_run0 := by decide +kernel

private theorem box26356_14_gram26_run : box26356_14_gram25_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_14_gram26_run0 :=
  box26356_14_gram26_run0_eq

private def box26356_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram26_run0 0 0 4 7 (-142616268721681) false).map Grid.toRows)
private def box26356_14_gram26_left : Option (Grid 12) := box26356_14_gram26_leftRows.map Grid.ofRows
private theorem box26356_14_gram26_left_eq : splitChild? row26356Orientation.signs box26356_14_gram26_run0 0 0 4 7 (-142616268721681) false = box26356_14_gram26_left := by decide +kernel

private def box26356_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram26_run0 0 0 4 7 (-142616268721681) true).map Grid.toRows)
private def box26356_14_gram26_right : Option (Grid 12) := box26356_14_gram26_rightRows.map Grid.ofRows
private theorem box26356_14_gram26_right_eq : splitChild? row26356Orientation.signs box26356_14_gram26_run0 0 0 4 7 (-142616268721681) true = box26356_14_gram26_right := by decide +kernel

private def box26356_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram26_left.bind (run row26356Orientation.signs 32 0xb1a6a185a8b485b4b18484b154b1b681b48186406140b195a165b571857165715471b195b18471849174b573607291325371546161408430813021307620b187b784b384718480749273607284713270764073407140))).map Grid.toRows)
private def box26356_14_gram27_run0 : Option (Grid 12) := box26356_14_gram27_run0Rows.map Grid.ofRows
private theorem box26356_14_gram27_run0_eq : (box26356_14_gram26_left.bind (run row26356Orientation.signs 32 0xb1a6a185a8b485b4b18484b154b1b681b48186406140b195a165b571857165715471b195b18471849174b573607291325371546161408430813021307620b187b784b384718480749273607284713270764073407140)) = box26356_14_gram27_run0 := by decide +kernel

private def box26356_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram27_run0.bind (run row26356Orientation.signs 11 0xb1a6a185a8b485b4b18484b154b1b681b48186406140))).map Grid.toRows)
private def box26356_14_gram27_run32 : Option (Grid 12) := box26356_14_gram27_run32Rows.map Grid.ofRows
private theorem box26356_14_gram27_run32_eq : (box26356_14_gram27_run0.bind (run row26356Orientation.signs 11 0xb1a6a185a8b485b4b18484b154b1b681b48186406140)) = box26356_14_gram27_run32 := by decide +kernel

private theorem box26356_14_gram27_run : box26356_14_gram26_left.bind (run row26356Orientation.signs 43 0xb1a6a185a8b485b4b18484b154b1b681b48186406140b195a165b571857165715471b195b18471849174b573607291325371546161408430813021307620b187b784b384718480749273607284713270764073407140) = box26356_14_gram27_run32 :=
  run_from_eq row26356Orientation.signs 32 11 0xb1a6a185a8b485b4b18484b154b1b681b48186406140b195a165b571857165715471b195b18471849174b573607291325371546161408430813021307620b187b784b384718480749273607284713270764073407140 box26356_14_gram27_run0_eq (box26356_14_gram27_run32_eq)

def box26356_14_gram27 : Tree 12 := .close 43 0xb1a6a185a8b485b4b18484b154b1b681b48186406140b195a165b571857165715471b195b18471849174b573607291325371546161408430813021307620b187b784b384718480749273607284713270764073407140
private theorem box26356_14_gram27_checked : box26356_14_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram27_run (by decide +kernel)

private theorem box26356_14_gram28_run : box26356_14_gram26_right.bind (run row26356Orientation.signs 0 0x0) = box26356_14_gram26_right :=
  run_from_zero row26356Orientation.signs 0 box26356_14_gram26_right

private def box26356_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram26_right 0 0 0 7 (175476098089294) false).map Grid.toRows)
private def box26356_14_gram28_left : Option (Grid 12) := box26356_14_gram28_leftRows.map Grid.ofRows
private theorem box26356_14_gram28_left_eq : splitChild? row26356Orientation.signs box26356_14_gram26_right 0 0 0 7 (175476098089294) false = box26356_14_gram28_left := by decide +kernel

private def box26356_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram26_right 0 0 0 7 (175476098089294) true).map Grid.toRows)
private def box26356_14_gram28_right : Option (Grid 12) := box26356_14_gram28_rightRows.map Grid.ofRows
private theorem box26356_14_gram28_right_eq : splitChild? row26356Orientation.signs box26356_14_gram26_right 0 0 0 7 (175476098089294) true = box26356_14_gram28_right := by decide +kernel

private def box26356_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram28_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130))).map Grid.toRows)
private def box26356_14_gram29_run0 : Option (Grid 12) := box26356_14_gram29_run0Rows.map Grid.ofRows
private theorem box26356_14_gram29_run0_eq : (box26356_14_gram28_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130)) = box26356_14_gram29_run0 := by decide +kernel

private theorem box26356_14_gram29_run : box26356_14_gram28_left.bind (run row26356Orientation.signs 5 0xb1879154547171407130) = box26356_14_gram29_run0 :=
  box26356_14_gram29_run0_eq

private def box26356_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram29_run0 0 0 4 7 (-131819869504136) false).map Grid.toRows)
private def box26356_14_gram29_left : Option (Grid 12) := box26356_14_gram29_leftRows.map Grid.ofRows
private theorem box26356_14_gram29_left_eq : splitChild? row26356Orientation.signs box26356_14_gram29_run0 0 0 4 7 (-131819869504136) false = box26356_14_gram29_left := by decide +kernel

private def box26356_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram29_run0 0 0 4 7 (-131819869504136) true).map Grid.toRows)
private def box26356_14_gram29_right : Option (Grid 12) := box26356_14_gram29_rightRows.map Grid.ofRows
private theorem box26356_14_gram29_right_eq : splitChild? row26356Orientation.signs box26356_14_gram29_run0 0 0 4 7 (-131819869504136) true = box26356_14_gram29_right := by decide +kernel

private def box26356_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram29_left.bind (run row26356Orientation.signs 17 0xb481b410b195b574b174b074b781b195b754b571b041b195b184b574847154717140))).map Grid.toRows)
private def box26356_14_gram30_run0 : Option (Grid 12) := box26356_14_gram30_run0Rows.map Grid.ofRows
private theorem box26356_14_gram30_run0_eq : (box26356_14_gram29_left.bind (run row26356Orientation.signs 17 0xb481b410b195b574b174b074b781b195b754b571b041b195b184b574847154717140)) = box26356_14_gram30_run0 := by decide +kernel

private theorem box26356_14_gram30_run : box26356_14_gram29_left.bind (run row26356Orientation.signs 17 0xb481b410b195b574b174b074b781b195b754b571b041b195b184b574847154717140) = box26356_14_gram30_run0 :=
  box26356_14_gram30_run0_eq

def box26356_14_gram30 : Tree 12 := .close 17 0xb481b410b195b574b174b074b781b195b754b571b041b195b184b574847154717140
private theorem box26356_14_gram30_checked : box26356_14_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram30_run (by decide +kernel)

private def box26356_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram29_right.bind (run row26356Orientation.signs 9 0xb17575b471b4b174b781b195b57454717140))).map Grid.toRows)
private def box26356_14_gram31_run0 : Option (Grid 12) := box26356_14_gram31_run0Rows.map Grid.ofRows
private theorem box26356_14_gram31_run0_eq : (box26356_14_gram29_right.bind (run row26356Orientation.signs 9 0xb17575b471b4b174b781b195b57454717140)) = box26356_14_gram31_run0 := by decide +kernel

private theorem box26356_14_gram31_run : box26356_14_gram29_right.bind (run row26356Orientation.signs 9 0xb17575b471b4b174b781b195b57454717140) = box26356_14_gram31_run0 :=
  box26356_14_gram31_run0_eq

def box26356_14_gram31 : Tree 12 := .close 9 0xb17575b471b4b174b781b195b57454717140
private theorem box26356_14_gram31_checked : box26356_14_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram31_run (by decide +kernel)

def box26356_14_gram29 : Tree 12 := .split 5 0xb1879154547171407130 4 7 (-131819869504136) box26356_14_gram30 box26356_14_gram31
private theorem box26356_14_gram29_checked : box26356_14_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram29_run box26356_14_gram29_left_eq box26356_14_gram29_right_eq box26356_14_gram30_checked box26356_14_gram31_checked

private def box26356_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram28_right.bind (run row26356Orientation.signs 16 0x7620b1956072b5719041b187b195b57491749154547176407140713076207320))).map Grid.toRows)
private def box26356_14_gram32_run0 : Option (Grid 12) := box26356_14_gram32_run0Rows.map Grid.ofRows
private theorem box26356_14_gram32_run0_eq : (box26356_14_gram28_right.bind (run row26356Orientation.signs 16 0x7620b1956072b5719041b187b195b57491749154547176407140713076207320)) = box26356_14_gram32_run0 := by decide +kernel

private theorem box26356_14_gram32_run : box26356_14_gram28_right.bind (run row26356Orientation.signs 16 0x7620b1956072b5719041b187b195b57491749154547176407140713076207320) = box26356_14_gram32_run0 :=
  box26356_14_gram32_run0_eq

private def box26356_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram32_run0 0 0 4 7 (-131819869504136) false).map Grid.toRows)
private def box26356_14_gram32_left : Option (Grid 12) := box26356_14_gram32_leftRows.map Grid.ofRows
private theorem box26356_14_gram32_left_eq : splitChild? row26356Orientation.signs box26356_14_gram32_run0 0 0 4 7 (-131819869504136) false = box26356_14_gram32_left := by decide +kernel

private def box26356_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram32_run0 0 0 4 7 (-131819869504136) true).map Grid.toRows)
private def box26356_14_gram32_right : Option (Grid 12) := box26356_14_gram32_rightRows.map Grid.ofRows
private theorem box26356_14_gram32_right_eq : splitChild? row26356Orientation.signs box26356_14_gram32_run0 0 0 4 7 (-131819869504136) true = box26356_14_gram32_right := by decide +kernel

private def box26356_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram32_left.bind (run row26356Orientation.signs 32 0x61b881b6b1a6a17586b1b6818671a761b640864061407620b195a175a1656072a762b571a761a261b041843081307620b784b18480742173607284713270764073407140))).map Grid.toRows)
private def box26356_14_gram33_run0 : Option (Grid 12) := box26356_14_gram33_run0Rows.map Grid.ofRows
private theorem box26356_14_gram33_run0_eq : (box26356_14_gram32_left.bind (run row26356Orientation.signs 32 0x61b881b6b1a6a17586b1b6818671a761b640864061407620b195a175a1656072a762b571a761a261b041843081307620b784b18480742173607284713270764073407140)) = box26356_14_gram33_run0 := by decide +kernel

private def box26356_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram33_run0.bind (run row26356Orientation.signs 2 0x61b881b6))).map Grid.toRows)
private def box26356_14_gram33_run32 : Option (Grid 12) := box26356_14_gram33_run32Rows.map Grid.ofRows
private theorem box26356_14_gram33_run32_eq : (box26356_14_gram33_run0.bind (run row26356Orientation.signs 2 0x61b881b6)) = box26356_14_gram33_run32 := by decide +kernel

private theorem box26356_14_gram33_run : box26356_14_gram32_left.bind (run row26356Orientation.signs 34 0x61b881b6b1a6a17586b1b6818671a761b640864061407620b195a175a1656072a762b571a761a261b041843081307620b784b18480742173607284713270764073407140) = box26356_14_gram33_run32 :=
  run_from_eq row26356Orientation.signs 32 2 0x61b881b6b1a6a17586b1b6818671a761b640864061407620b195a175a1656072a762b571a761a261b041843081307620b784b18480742173607284713270764073407140 box26356_14_gram33_run0_eq (box26356_14_gram33_run32_eq)

def box26356_14_gram33 : Tree 12 := .close 34 0x61b881b6b1a6a17586b1b6818671a761b640864061407620b195a175a1656072a762b571a761a261b041843081307620b784b18480742173607284713270764073407140
private theorem box26356_14_gram33_checked : box26356_14_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram33_run (by decide +kernel)

private def box26356_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram32_right.bind (run row26356Orientation.signs 28 0xb17575b4b574b174b781b187b195b783b587b39585b9b587987585b9b58793409830b38498749074b7548073857184715471537173407140))).map Grid.toRows)
private def box26356_14_gram34_run0 : Option (Grid 12) := box26356_14_gram34_run0Rows.map Grid.ofRows
private theorem box26356_14_gram34_run0_eq : (box26356_14_gram32_right.bind (run row26356Orientation.signs 28 0xb17575b4b574b174b781b187b195b783b587b39585b9b587987585b9b58793409830b38498749074b7548073857184715471537173407140)) = box26356_14_gram34_run0 := by decide +kernel

private theorem box26356_14_gram34_run : box26356_14_gram32_right.bind (run row26356Orientation.signs 28 0xb17575b4b574b174b781b187b195b783b587b39585b9b587987585b9b58793409830b38498749074b7548073857184715471537173407140) = box26356_14_gram34_run0 :=
  box26356_14_gram34_run0_eq

def box26356_14_gram34 : Tree 12 := .close 28 0xb17575b4b574b174b781b187b195b783b587b39585b9b587987585b9b58793409830b38498749074b7548073857184715471537173407140
private theorem box26356_14_gram34_checked : box26356_14_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram34_run (by decide +kernel)

def box26356_14_gram32 : Tree 12 := .split 16 0x7620b1956072b5719041b187b195b57491749154547176407140713076207320 4 7 (-131819869504136) box26356_14_gram33 box26356_14_gram34
private theorem box26356_14_gram32_checked : box26356_14_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram32_run box26356_14_gram32_left_eq box26356_14_gram32_right_eq box26356_14_gram33_checked box26356_14_gram34_checked

def box26356_14_gram28 : Tree 12 := .split 0 0x0 0 7 (175476098089294) box26356_14_gram29 box26356_14_gram32
private theorem box26356_14_gram28_checked : box26356_14_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram28_run box26356_14_gram28_left_eq box26356_14_gram28_right_eq box26356_14_gram29_checked box26356_14_gram32_checked

def box26356_14_gram26 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-142616268721681) box26356_14_gram27 box26356_14_gram28
private theorem box26356_14_gram26_checked : box26356_14_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram26_run box26356_14_gram26_left_eq box26356_14_gram26_right_eq box26356_14_gram27_checked box26356_14_gram28_checked

private def box26356_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram25_right.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b195718496747364916421736072703274307130762096747364b57360725471634061407620b384b184718460728430743081307130213076206310b1877184807460728471327076407340713076207320))).map Grid.toRows)
private def box26356_14_gram35_run0 : Option (Grid 12) := box26356_14_gram35_run0Rows.map Grid.ofRows
private theorem box26356_14_gram35_run0_eq : (box26356_14_gram25_right.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b195718496747364916421736072703274307130762096747364b57360725471634061407620b384b184718460728430743081307130213076206310b1877184807460728471327076407340713076207320)) = box26356_14_gram35_run0 := by decide +kernel

private def box26356_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_run0.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b19571849674736491642173607270327430))).map Grid.toRows)
private def box26356_14_gram35_run32 : Option (Grid 12) := box26356_14_gram35_run32Rows.map Grid.ofRows
private theorem box26356_14_gram35_run32_eq : (box26356_14_gram35_run0.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b19571849674736491642173607270327430)) = box26356_14_gram35_run32 := by decide +kernel

private def box26356_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_run32.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032))).map Grid.toRows)
private def box26356_14_gram35_run64 : Option (Grid 12) := box26356_14_gram35_run64Rows.map Grid.ofRows
private theorem box26356_14_gram35_run64_eq : (box26356_14_gram35_run32.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032)) = box26356_14_gram35_run64 := by decide +kernel

private def box26356_14_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_run64.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783))).map Grid.toRows)
private def box26356_14_gram35_run96 : Option (Grid 12) := box26356_14_gram35_run96Rows.map Grid.ofRows
private theorem box26356_14_gram35_run96_eq : (box26356_14_gram35_run64.bind (run row26356Orientation.signs 32 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783)) = box26356_14_gram35_run96 := by decide +kernel

private def box26356_14_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_run96.bind (run row26356Orientation.signs 16 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620))).map Grid.toRows)
private def box26356_14_gram35_run128 : Option (Grid 12) := box26356_14_gram35_run128Rows.map Grid.ofRows
private theorem box26356_14_gram35_run128_eq : (box26356_14_gram35_run96.bind (run row26356Orientation.signs 16 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620)) = box26356_14_gram35_run128 := by decide +kernel

private theorem box26356_14_gram35_run : box26356_14_gram25_right.bind (run row26356Orientation.signs 144 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b195718496747364916421736072703274307130762096747364b57360725471634061407620b384b184718460728430743081307130213076206310b1877184807460728471327076407340713076207320) = box26356_14_gram35_run128 :=
  run_from_eq row26356Orientation.signs 32 112 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b195718496747364916421736072703274307130762096747364b57360725471634061407620b384b184718460728430743081307130213076206310b1877184807460728471327076407340713076207320 box26356_14_gram35_run0_eq (run_from_eq row26356Orientation.signs 32 80 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b19571849674736491642173607270327430 box26356_14_gram35_run32_eq (run_from_eq row26356Orientation.signs 32 48 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032 box26356_14_gram35_run64_eq (run_from_eq row26356Orientation.signs 32 16 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783 box26356_14_gram35_run96_eq (box26356_14_gram35_run128_eq))))

private def box26356_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram35_run128 0 0 4 7 (-135222595346633) false).map Grid.toRows)
private def box26356_14_gram35_left : Option (Grid 12) := box26356_14_gram35_leftRows.map Grid.ofRows
private theorem box26356_14_gram35_left_eq : splitChild? row26356Orientation.signs box26356_14_gram35_run128 0 0 4 7 (-135222595346633) false = box26356_14_gram35_left := by decide +kernel

private def box26356_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram35_run128 0 0 4 7 (-135222595346633) true).map Grid.toRows)
private def box26356_14_gram35_right : Option (Grid 12) := box26356_14_gram35_rightRows.map Grid.ofRows
private theorem box26356_14_gram35_right_eq : splitChild? row26356Orientation.signs box26356_14_gram35_run128 0 0 4 7 (-135222595346633) true = box26356_14_gram35_right := by decide +kernel

private def box26356_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_left.bind (run row26356Orientation.signs 1 0x7210))).map Grid.toRows)
private def box26356_14_gram36_run0 : Option (Grid 12) := box26356_14_gram36_run0Rows.map Grid.ofRows
private theorem box26356_14_gram36_run0_eq : (box26356_14_gram35_left.bind (run row26356Orientation.signs 1 0x7210)) = box26356_14_gram36_run0 := by decide +kernel

private theorem box26356_14_gram36_run : box26356_14_gram35_left.bind (run row26356Orientation.signs 1 0x7210) = box26356_14_gram36_run0 :=
  box26356_14_gram36_run0_eq

def box26356_14_gram36 : Tree 12 := .close 1 0x7210
private theorem box26356_14_gram36_checked : box26356_14_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram36_run (by decide +kernel)

private def box26356_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram35_right.bind (run row26356Orientation.signs 1 0x7210))).map Grid.toRows)
private def box26356_14_gram37_run0 : Option (Grid 12) := box26356_14_gram37_run0Rows.map Grid.ofRows
private theorem box26356_14_gram37_run0_eq : (box26356_14_gram35_right.bind (run row26356Orientation.signs 1 0x7210)) = box26356_14_gram37_run0 := by decide +kernel

private theorem box26356_14_gram37_run : box26356_14_gram35_right.bind (run row26356Orientation.signs 1 0x7210) = box26356_14_gram37_run0 :=
  box26356_14_gram37_run0_eq

def box26356_14_gram37 : Tree 12 := .close 1 0x7210
private theorem box26356_14_gram37_checked : box26356_14_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram37_run (by decide +kernel)

def box26356_14_gram35 : Tree 12 := .split 144 0x71b8b175b573b7815371713075b971b8b1957364b7837032b571b34171307620321075b971b8b1957364b78321737032b571b3416340713021307620321075b9b1957364b783217360727032b571b341634071307620321075b9b1957364b783217360727032b571b3416340713021307620321075b9b19573649164b783217360727032b571b341634061407130213076203210b19573649164217360727032b541634061407130213076203210b1959674736491642173607270325471b5416340614074307130213076203210b195718496747364916421736072703274307130762096747364b57360725471634061407620b384b184718460728430743081307130213076206310b1877184807460728471327076407340713076207320 4 7 (-135222595346633) box26356_14_gram36 box26356_14_gram37
private theorem box26356_14_gram35_checked : box26356_14_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram35_run box26356_14_gram35_left_eq box26356_14_gram35_right_eq box26356_14_gram36_checked box26356_14_gram37_checked

def box26356_14_gram25 : Tree 12 := .split 1 0x6072 0 7 (186760539307031) box26356_14_gram26 box26356_14_gram35
private theorem box26356_14_gram25_checked : box26356_14_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram25_run box26356_14_gram25_left_eq box26356_14_gram25_right_eq box26356_14_gram26_checked box26356_14_gram35_checked

def box26356_14_gram23 : Tree 12 := .split 4 0xb1a4a4b676407320 4 7 (-164209067156772) box26356_14_gram24 box26356_14_gram25
private theorem box26356_14_gram23_checked : box26356_14_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram23_run box26356_14_gram23_left_eq box26356_14_gram23_right_eq box26356_14_gram24_checked box26356_14_gram25_checked

def box26356_14_gram9 : Tree 12 := .split 1 0xb784 0 7 (164191656871557) box26356_14_gram10 box26356_14_gram23
private theorem box26356_14_gram9_checked : box26356_14_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram9_run box26356_14_gram9_left_eq box26356_14_gram9_right_eq box26356_14_gram10_checked box26356_14_gram23_checked

private theorem box26356_14_gram38_run : box26356_14_gram8_right.bind (run row26356Orientation.signs 0 0x0) = box26356_14_gram8_right :=
  run_from_zero row26356Orientation.signs 0 box26356_14_gram8_right

private def box26356_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram8_right 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box26356_14_gram38_left : Option (Grid 12) := box26356_14_gram38_leftRows.map Grid.ofRows
private theorem box26356_14_gram38_left_eq : splitChild? row26356Orientation.signs box26356_14_gram8_right 0 0 0 7 (164191656871557) false = box26356_14_gram38_left := by decide +kernel

private def box26356_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram8_right 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box26356_14_gram38_right : Option (Grid 12) := box26356_14_gram38_rightRows.map Grid.ofRows
private theorem box26356_14_gram38_right_eq : splitChild? row26356Orientation.signs box26356_14_gram8_right 0 0 0 7 (164191656871557) true = box26356_14_gram38_right := by decide +kernel

private def box26356_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram38_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_14_gram39_run0 : Option (Grid 12) := box26356_14_gram39_run0Rows.map Grid.ofRows
private theorem box26356_14_gram39_run0_eq : (box26356_14_gram38_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_14_gram39_run0 := by decide +kernel

private theorem box26356_14_gram39_run : box26356_14_gram38_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_14_gram39_run0 :=
  box26356_14_gram39_run0_eq

private def box26356_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram39_run0 0 0 4 7 (-76870494558632) false).map Grid.toRows)
private def box26356_14_gram39_left : Option (Grid 12) := box26356_14_gram39_leftRows.map Grid.ofRows
private theorem box26356_14_gram39_left_eq : splitChild? row26356Orientation.signs box26356_14_gram39_run0 0 0 4 7 (-76870494558632) false = box26356_14_gram39_left := by decide +kernel

private def box26356_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram39_run0 0 0 4 7 (-76870494558632) true).map Grid.toRows)
private def box26356_14_gram39_right : Option (Grid 12) := box26356_14_gram39_rightRows.map Grid.ofRows
private theorem box26356_14_gram39_right_eq : splitChild? row26356Orientation.signs box26356_14_gram39_run0 0 0 4 7 (-76870494558632) true = box26356_14_gram39_right := by decide +kernel

private def box26356_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram39_left.bind (run row26356Orientation.signs 32 0xb07474b1b781b14071b8b19571b4b574b074b08380735471b741b341b04173b871b8b395b195b574b1745471b741534171b8b195b5745471b741b174b187b1957194b574b754915454717140713054977340))).map Grid.toRows)
private def box26356_14_gram40_run0 : Option (Grid 12) := box26356_14_gram40_run0Rows.map Grid.ofRows
private theorem box26356_14_gram40_run0_eq : (box26356_14_gram39_left.bind (run row26356Orientation.signs 32 0xb07474b1b781b14071b8b19571b4b574b074b08380735471b741b341b04173b871b8b395b195b574b1745471b741534171b8b195b5745471b741b174b187b1957194b574b754915454717140713054977340)) = box26356_14_gram40_run0 := by decide +kernel

private def box26356_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram40_run0.bind (run row26356Orientation.signs 9 0xb07474b1b781b14071b8b19571b4b574b074))).map Grid.toRows)
private def box26356_14_gram40_run32 : Option (Grid 12) := box26356_14_gram40_run32Rows.map Grid.ofRows
private theorem box26356_14_gram40_run32_eq : (box26356_14_gram40_run0.bind (run row26356Orientation.signs 9 0xb07474b1b781b14071b8b19571b4b574b074)) = box26356_14_gram40_run32 := by decide +kernel

private theorem box26356_14_gram40_run : box26356_14_gram39_left.bind (run row26356Orientation.signs 41 0xb07474b1b781b14071b8b19571b4b574b074b08380735471b741b341b04173b871b8b395b195b574b1745471b741534171b8b195b5745471b741b174b187b1957194b574b754915454717140713054977340) = box26356_14_gram40_run32 :=
  run_from_eq row26356Orientation.signs 32 9 0xb07474b1b781b14071b8b19571b4b574b074b08380735471b741b341b04173b871b8b395b195b574b1745471b741534171b8b195b5745471b741b174b187b1957194b574b754915454717140713054977340 box26356_14_gram40_run0_eq (box26356_14_gram40_run32_eq)

def box26356_14_gram40 : Tree 12 := .close 41 0xb07474b1b781b14071b8b19571b4b574b074b08380735471b741b341b04173b871b8b395b195b574b1745471b741534171b8b195b5745471b741b174b187b1957194b574b754915454717140713054977340
private theorem box26356_14_gram40_checked : box26356_14_gram40.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram40_run (by decide +kernel)

private def box26356_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram39_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_14_gram41_run0 : Option (Grid 12) := box26356_14_gram41_run0Rows.map Grid.ofRows
private theorem box26356_14_gram41_run0_eq : (box26356_14_gram39_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_14_gram41_run0 := by decide +kernel

private theorem box26356_14_gram41_run : box26356_14_gram39_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_14_gram41_run0 :=
  box26356_14_gram41_run0_eq

def box26356_14_gram41 : Tree 12 := .close 3 0x759454717140
private theorem box26356_14_gram41_checked : box26356_14_gram41.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram41_run (by decide +kernel)

def box26356_14_gram39 : Tree 12 := .split 2 0x71307340 4 7 (-76870494558632) box26356_14_gram40 box26356_14_gram41
private theorem box26356_14_gram39_checked : box26356_14_gram39.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram39_run box26356_14_gram39_left_eq box26356_14_gram39_right_eq box26356_14_gram40_checked box26356_14_gram41_checked

private def box26356_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram38_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_14_gram42_run0 : Option (Grid 12) := box26356_14_gram42_run0Rows.map Grid.ofRows
private theorem box26356_14_gram42_run0_eq : (box26356_14_gram38_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_14_gram42_run0 := by decide +kernel

private theorem box26356_14_gram42_run : box26356_14_gram38_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_14_gram42_run0 :=
  box26356_14_gram42_run0_eq

private def box26356_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram42_run0 0 0 4 7 (-76870494558632) false).map Grid.toRows)
private def box26356_14_gram42_left : Option (Grid 12) := box26356_14_gram42_leftRows.map Grid.ofRows
private theorem box26356_14_gram42_left_eq : splitChild? row26356Orientation.signs box26356_14_gram42_run0 0 0 4 7 (-76870494558632) false = box26356_14_gram42_left := by decide +kernel

private def box26356_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram42_run0 0 0 4 7 (-76870494558632) true).map Grid.toRows)
private def box26356_14_gram42_right : Option (Grid 12) := box26356_14_gram42_rightRows.map Grid.ofRows
private theorem box26356_14_gram42_right_eq : splitChild? row26356Orientation.signs box26356_14_gram42_run0 0 0 4 7 (-76870494558632) true = box26356_14_gram42_right := by decide +kernel

private def box26356_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram42_left.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_14_gram43_run0 : Option (Grid 12) := box26356_14_gram43_run0Rows.map Grid.ofRows
private theorem box26356_14_gram43_run0_eq : (box26356_14_gram42_left.bind (run row26356Orientation.signs 1 0x5497)) = box26356_14_gram43_run0 := by decide +kernel

private theorem box26356_14_gram43_run : box26356_14_gram42_left.bind (run row26356Orientation.signs 1 0x5497) = box26356_14_gram43_run0 :=
  box26356_14_gram43_run0_eq

private def box26356_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram43_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box26356_14_gram43_left : Option (Grid 12) := box26356_14_gram43_leftRows.map Grid.ofRows
private theorem box26356_14_gram43_left_eq : splitChild? row26356Orientation.signs box26356_14_gram43_run0 0 0 0 7 (186760539307031) false = box26356_14_gram43_left := by decide +kernel

private def box26356_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram43_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box26356_14_gram43_right : Option (Grid 12) := box26356_14_gram43_rightRows.map Grid.ofRows
private theorem box26356_14_gram43_right_eq : splitChild? row26356Orientation.signs box26356_14_gram43_run0 0 0 0 7 (186760539307031) true = box26356_14_gram43_right := by decide +kernel

private def box26356_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram43_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_14_gram44_run0 : Option (Grid 12) := box26356_14_gram44_run0Rows.map Grid.ofRows
private theorem box26356_14_gram44_run0_eq : (box26356_14_gram43_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_14_gram44_run0 := by decide +kernel

private theorem box26356_14_gram44_run : box26356_14_gram43_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_14_gram44_run0 :=
  box26356_14_gram44_run0_eq

private def box26356_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram44_run0 0 0 4 7 (-98946982422611) false).map Grid.toRows)
private def box26356_14_gram44_left : Option (Grid 12) := box26356_14_gram44_leftRows.map Grid.ofRows
private theorem box26356_14_gram44_left_eq : splitChild? row26356Orientation.signs box26356_14_gram44_run0 0 0 4 7 (-98946982422611) false = box26356_14_gram44_left := by decide +kernel

private def box26356_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram44_run0 0 0 4 7 (-98946982422611) true).map Grid.toRows)
private def box26356_14_gram44_right : Option (Grid 12) := box26356_14_gram44_rightRows.map Grid.ofRows
private theorem box26356_14_gram44_right_eq : splitChild? row26356Orientation.signs box26356_14_gram44_run0 0 0 4 7 (-98946982422611) true = box26356_14_gram44_right := by decide +kernel

private def box26356_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram44_left.bind (run row26356Orientation.signs 32 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574547171b8b740b074b083b3878073b04173b8b187b395b195b574b75453415497b574915454717140))).map Grid.toRows)
private def box26356_14_gram45_run0 : Option (Grid 12) := box26356_14_gram45_run0Rows.map Grid.ofRows
private theorem box26356_14_gram45_run0_eq : (box26356_14_gram44_left.bind (run row26356Orientation.signs 32 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574547171b8b740b074b083b3878073b04173b8b187b395b195b574b75453415497b574915454717140)) = box26356_14_gram45_run0 := by decide +kernel

private def box26356_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram45_run0.bind (run row26356Orientation.signs 23 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8))).map Grid.toRows)
private def box26356_14_gram45_run32 : Option (Grid 12) := box26356_14_gram45_run32Rows.map Grid.ofRows
private theorem box26356_14_gram45_run32_eq : (box26356_14_gram45_run0.bind (run row26356Orientation.signs 23 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8)) = box26356_14_gram45_run32 := by decide +kernel

private theorem box26356_14_gram45_run : box26356_14_gram44_left.bind (run row26356Orientation.signs 55 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574547171b8b740b074b083b3878073b04173b8b187b395b195b574b75453415497b574915454717140) = box26356_14_gram45_run32 :=
  run_from_eq row26356Orientation.signs 32 23 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574547171b8b740b074b083b3878073b04173b8b187b395b195b574b75453415497b574915454717140 box26356_14_gram45_run0_eq (box26356_14_gram45_run32_eq)

def box26356_14_gram45 : Tree 12 := .close 55 0x75b47594b57474b1b781547171b8b195b5745471b74171b8b187b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574b754547171b8b195b574547171b8b740b074b083b3878073b04173b8b187b395b195b574b75453415497b574915454717140
private theorem box26356_14_gram45_checked : box26356_14_gram45.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram45_run (by decide +kernel)

private def box26356_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram44_right.bind (run row26356Orientation.signs 10 0x73b8b387b795b3957594b574b754547173407140))).map Grid.toRows)
private def box26356_14_gram46_run0 : Option (Grid 12) := box26356_14_gram46_run0Rows.map Grid.ofRows
private theorem box26356_14_gram46_run0_eq : (box26356_14_gram44_right.bind (run row26356Orientation.signs 10 0x73b8b387b795b3957594b574b754547173407140)) = box26356_14_gram46_run0 := by decide +kernel

private theorem box26356_14_gram46_run : box26356_14_gram44_right.bind (run row26356Orientation.signs 10 0x73b8b387b795b3957594b574b754547173407140) = box26356_14_gram46_run0 :=
  box26356_14_gram46_run0_eq

def box26356_14_gram46 : Tree 12 := .close 10 0x73b8b387b795b3957594b574b754547173407140
private theorem box26356_14_gram46_checked : box26356_14_gram46.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram46_run (by decide +kernel)

def box26356_14_gram44 : Tree 12 := .split 2 0x71307340 4 7 (-98946982422611) box26356_14_gram45 box26356_14_gram46
private theorem box26356_14_gram44_checked : box26356_14_gram44.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram44_run box26356_14_gram44_left_eq box26356_14_gram44_right_eq box26356_14_gram45_checked box26356_14_gram46_checked

private def box26356_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram43_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_14_gram47_run0 : Option (Grid 12) := box26356_14_gram47_run0Rows.map Grid.ofRows
private theorem box26356_14_gram47_run0_eq : (box26356_14_gram43_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_14_gram47_run0 := by decide +kernel

private theorem box26356_14_gram47_run : box26356_14_gram43_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_14_gram47_run0 :=
  box26356_14_gram47_run0_eq

private def box26356_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram47_run0 0 0 4 7 (-98946982422611) false).map Grid.toRows)
private def box26356_14_gram47_left : Option (Grid 12) := box26356_14_gram47_leftRows.map Grid.ofRows
private theorem box26356_14_gram47_left_eq : splitChild? row26356Orientation.signs box26356_14_gram47_run0 0 0 4 7 (-98946982422611) false = box26356_14_gram47_left := by decide +kernel

private def box26356_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram47_run0 0 0 4 7 (-98946982422611) true).map Grid.toRows)
private def box26356_14_gram47_right : Option (Grid 12) := box26356_14_gram47_rightRows.map Grid.ofRows
private theorem box26356_14_gram47_right_eq : splitChild? row26356Orientation.signs box26356_14_gram47_run0 0 0 4 7 (-98946982422611) true = box26356_14_gram47_right := by decide +kernel

private def box26356_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram47_left.bind (run row26356Orientation.signs 7 0x607285417620b784607284717640))).map Grid.toRows)
private def box26356_14_gram48_run0 : Option (Grid 12) := box26356_14_gram48_run0Rows.map Grid.ofRows
private theorem box26356_14_gram48_run0_eq : (box26356_14_gram47_left.bind (run row26356Orientation.signs 7 0x607285417620b784607284717640)) = box26356_14_gram48_run0 := by decide +kernel

private theorem box26356_14_gram48_run : box26356_14_gram47_left.bind (run row26356Orientation.signs 7 0x607285417620b784607284717640) = box26356_14_gram48_run0 :=
  box26356_14_gram48_run0_eq

private def box26356_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram48_run0 0 0 0 7 (198044980524768) false).map Grid.toRows)
private def box26356_14_gram48_left : Option (Grid 12) := box26356_14_gram48_leftRows.map Grid.ofRows
private theorem box26356_14_gram48_left_eq : splitChild? row26356Orientation.signs box26356_14_gram48_run0 0 0 0 7 (198044980524768) false = box26356_14_gram48_left := by decide +kernel

private def box26356_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram48_run0 0 0 0 7 (198044980524768) true).map Grid.toRows)
private def box26356_14_gram48_right : Option (Grid 12) := box26356_14_gram48_rightRows.map Grid.ofRows
private theorem box26356_14_gram48_right_eq : splitChild? row26356Orientation.signs box26356_14_gram48_run0 0 0 0 7 (198044980524768) true = box26356_14_gram48_right := by decide +kernel

private def box26356_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram48_left.bind (run row26356Orientation.signs 4 0x9154547171407130))).map Grid.toRows)
private def box26356_14_gram49_run0 : Option (Grid 12) := box26356_14_gram49_run0Rows.map Grid.ofRows
private theorem box26356_14_gram49_run0_eq : (box26356_14_gram48_left.bind (run row26356Orientation.signs 4 0x9154547171407130)) = box26356_14_gram49_run0 := by decide +kernel

private theorem box26356_14_gram49_run : box26356_14_gram48_left.bind (run row26356Orientation.signs 4 0x9154547171407130) = box26356_14_gram49_run0 :=
  box26356_14_gram49_run0_eq

private def box26356_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram49_run0 0 0 4 7 (-109985226354601) false).map Grid.toRows)
private def box26356_14_gram49_left : Option (Grid 12) := box26356_14_gram49_leftRows.map Grid.ofRows
private theorem box26356_14_gram49_left_eq : splitChild? row26356Orientation.signs box26356_14_gram49_run0 0 0 4 7 (-109985226354601) false = box26356_14_gram49_left := by decide +kernel

private def box26356_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram49_run0 0 0 4 7 (-109985226354601) true).map Grid.toRows)
private def box26356_14_gram49_right : Option (Grid 12) := box26356_14_gram49_rightRows.map Grid.ofRows
private theorem box26356_14_gram49_right_eq : splitChild? row26356Orientation.signs box26356_14_gram49_run0 0 0 4 7 (-109985226354601) true = box26356_14_gram49_right := by decide +kernel

private def box26356_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram49_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b195b574b783b341b187b195b5749174b754547173407140))).map Grid.toRows)
private def box26356_14_gram50_run0 : Option (Grid 12) := box26356_14_gram50_run0Rows.map Grid.ofRows
private theorem box26356_14_gram50_run0_eq : (box26356_14_gram49_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b195b574b783b341b187b195b5749174b754547173407140)) = box26356_14_gram50_run0 := by decide +kernel

private theorem box26356_14_gram50_run : box26356_14_gram49_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b195b574b783b341b187b195b5749174b754547173407140) = box26356_14_gram50_run0 :=
  box26356_14_gram50_run0_eq

def box26356_14_gram50 : Tree 12 := .close 15 0xb781b74171b8b195b574b783b341b187b195b5749174b754547173407140
private theorem box26356_14_gram50_checked : box26356_14_gram50.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram50_run (by decide +kernel)

private def box26356_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram49_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140))).map Grid.toRows)
private def box26356_14_gram51_run0 : Option (Grid 12) := box26356_14_gram51_run0Rows.map Grid.ofRows
private theorem box26356_14_gram51_run0_eq : (box26356_14_gram49_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140)) = box26356_14_gram51_run0 := by decide +kernel

private theorem box26356_14_gram51_run : box26356_14_gram49_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140) = box26356_14_gram51_run0 :=
  box26356_14_gram51_run0_eq

def box26356_14_gram51 : Tree 12 := .close 8 0x721071b8b195b5749174b75454717140
private theorem box26356_14_gram51_checked : box26356_14_gram51.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram51_run (by decide +kernel)

def box26356_14_gram49 : Tree 12 := .split 4 0x9154547171407130 4 7 (-109985226354601) box26356_14_gram50 box26356_14_gram51
private theorem box26356_14_gram49_checked : box26356_14_gram49.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram49_run box26356_14_gram49_left_eq box26356_14_gram49_right_eq box26356_14_gram50_checked box26356_14_gram51_checked

private def box26356_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram48_right.bind (run row26356Orientation.signs 23 0xb587b18785b99875984185b9b19598759174916461409674b5746072857154717130762060727640734076207320))).map Grid.toRows)
private def box26356_14_gram52_run0 : Option (Grid 12) := box26356_14_gram52_run0Rows.map Grid.ofRows
private theorem box26356_14_gram52_run0_eq : (box26356_14_gram48_right.bind (run row26356Orientation.signs 23 0xb587b18785b99875984185b9b19598759174916461409674b5746072857154717130762060727640734076207320)) = box26356_14_gram52_run0 := by decide +kernel

private theorem box26356_14_gram52_run : box26356_14_gram48_right.bind (run row26356Orientation.signs 23 0xb587b18785b99875984185b9b19598759174916461409674b5746072857154717130762060727640734076207320) = box26356_14_gram52_run0 :=
  box26356_14_gram52_run0_eq

private def box26356_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram52_run0 0 0 4 7 (-109985226354601) false).map Grid.toRows)
private def box26356_14_gram52_left : Option (Grid 12) := box26356_14_gram52_leftRows.map Grid.ofRows
private theorem box26356_14_gram52_left_eq : splitChild? row26356Orientation.signs box26356_14_gram52_run0 0 0 4 7 (-109985226354601) false = box26356_14_gram52_left := by decide +kernel

private def box26356_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_14_gram52_run0 0 0 4 7 (-109985226354601) true).map Grid.toRows)
private def box26356_14_gram52_right : Option (Grid 12) := box26356_14_gram52_rightRows.map Grid.ofRows
private theorem box26356_14_gram52_right_eq : splitChild? row26356Orientation.signs box26356_14_gram52_run0 0 0 4 7 (-109985226354601) true = box26356_14_gram52_right := by decide +kernel

private def box26356_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram52_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140))).map Grid.toRows)
private def box26356_14_gram53_run0 : Option (Grid 12) := box26356_14_gram53_run0Rows.map Grid.ofRows
private theorem box26356_14_gram53_run0_eq : (box26356_14_gram52_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140)) = box26356_14_gram53_run0 := by decide +kernel

private theorem box26356_14_gram53_run : box26356_14_gram52_left.bind (run row26356Orientation.signs 7 0xb781b74171b8b195b78491747140) = box26356_14_gram53_run0 :=
  box26356_14_gram53_run0_eq

def box26356_14_gram53 : Tree 12 := .close 7 0xb781b74171b8b195b78491747140
private theorem box26356_14_gram53_checked : box26356_14_gram53.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box26356_14_gram53_run (by decide +kernel)

private def box26356_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram52_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140))).map Grid.toRows)
private def box26356_14_gram54_run0 : Option (Grid 12) := box26356_14_gram54_run0Rows.map Grid.ofRows
private theorem box26356_14_gram54_run0_eq : (box26356_14_gram52_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140)) = box26356_14_gram54_run0 := by decide +kernel

private theorem box26356_14_gram54_run : box26356_14_gram52_right.bind (run row26356Orientation.signs 8 0x721071b8b195b5749174b75454717140) = box26356_14_gram54_run0 :=
  box26356_14_gram54_run0_eq

def box26356_14_gram54 : Tree 12 := .close 8 0x721071b8b195b5749174b75454717140
private theorem box26356_14_gram54_checked : box26356_14_gram54.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram54_run (by decide +kernel)

def box26356_14_gram52 : Tree 12 := .split 23 0xb587b18785b99875984185b9b19598759174916461409674b5746072857154717130762060727640734076207320 4 7 (-109985226354601) box26356_14_gram53 box26356_14_gram54
private theorem box26356_14_gram52_checked : box26356_14_gram52.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram52_run box26356_14_gram52_left_eq box26356_14_gram52_right_eq box26356_14_gram53_checked box26356_14_gram54_checked

def box26356_14_gram48 : Tree 12 := .split 7 0x607285417620b784607284717640 0 7 (198044980524768) box26356_14_gram49 box26356_14_gram52
private theorem box26356_14_gram48_checked : box26356_14_gram48.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram48_run box26356_14_gram48_left_eq box26356_14_gram48_right_eq box26356_14_gram49_checked box26356_14_gram52_checked

private def box26356_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram47_right.bind (run row26356Orientation.signs 16 0xb187b195b5749174b783714373b8b395b574b754534154979154547173407140))).map Grid.toRows)
private def box26356_14_gram55_run0 : Option (Grid 12) := box26356_14_gram55_run0Rows.map Grid.ofRows
private theorem box26356_14_gram55_run0_eq : (box26356_14_gram47_right.bind (run row26356Orientation.signs 16 0xb187b195b5749174b783714373b8b395b574b754534154979154547173407140)) = box26356_14_gram55_run0 := by decide +kernel

private theorem box26356_14_gram55_run : box26356_14_gram47_right.bind (run row26356Orientation.signs 16 0xb187b195b5749174b783714373b8b395b574b754534154979154547173407140) = box26356_14_gram55_run0 :=
  box26356_14_gram55_run0_eq

def box26356_14_gram55 : Tree 12 := .close 16 0xb187b195b5749174b783714373b8b395b574b754534154979154547173407140
private theorem box26356_14_gram55_checked : box26356_14_gram55.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram55_run (by decide +kernel)

def box26356_14_gram47 : Tree 12 := .split 3 0x713073407320 4 7 (-98946982422611) box26356_14_gram48 box26356_14_gram55
private theorem box26356_14_gram47_checked : box26356_14_gram47.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram47_run box26356_14_gram47_left_eq box26356_14_gram47_right_eq box26356_14_gram48_checked box26356_14_gram55_checked

def box26356_14_gram43 : Tree 12 := .split 1 0x5497 0 7 (186760539307031) box26356_14_gram44 box26356_14_gram47
private theorem box26356_14_gram43_checked : box26356_14_gram43.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box26356_14_gram43_run box26356_14_gram43_left_eq box26356_14_gram43_right_eq box26356_14_gram44_checked box26356_14_gram47_checked

private def box26356_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_14_gram42_right.bind (run row26356Orientation.signs 12 0x745075405410507450415470745075405410507450415497))).map Grid.toRows)
private def box26356_14_gram56_run0 : Option (Grid 12) := box26356_14_gram56_run0Rows.map Grid.ofRows
private theorem box26356_14_gram56_run0_eq : (box26356_14_gram42_right.bind (run row26356Orientation.signs 12 0x745075405410507450415470745075405410507450415497)) = box26356_14_gram56_run0 := by decide +kernel

private theorem box26356_14_gram56_run : box26356_14_gram42_right.bind (run row26356Orientation.signs 12 0x745075405410507450415470745075405410507450415497) = box26356_14_gram56_run0 :=
  box26356_14_gram56_run0_eq

def box26356_14_gram56 : Tree 12 := .close 12 0x745075405410507450415470745075405410507450415497
private theorem box26356_14_gram56_checked : box26356_14_gram56.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box26356_14_gram56_run (by decide +kernel)

def box26356_14_gram42 : Tree 12 := .split 1 0x7320 4 7 (-76870494558632) box26356_14_gram43 box26356_14_gram56
private theorem box26356_14_gram42_checked : box26356_14_gram42.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram42_run box26356_14_gram42_left_eq box26356_14_gram42_right_eq box26356_14_gram43_checked box26356_14_gram56_checked

def box26356_14_gram38 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box26356_14_gram39 box26356_14_gram42
private theorem box26356_14_gram38_checked : box26356_14_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram38_run box26356_14_gram38_left_eq box26356_14_gram38_right_eq box26356_14_gram39_checked box26356_14_gram42_checked

def box26356_14_gram8 : Tree 12 := .split 0 0x0 4 7 (-121023470286590) box26356_14_gram9 box26356_14_gram38
theorem box26356_14_gram8_checked : box26356_14_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_14_gram8_run box26356_14_gram8_left_eq box26356_14_gram8_right_eq box26356_14_gram9_checked box26356_14_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
