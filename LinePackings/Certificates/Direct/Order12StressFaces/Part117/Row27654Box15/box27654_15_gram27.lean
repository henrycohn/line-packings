module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15.Bounds

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram26_left.bind (run row27654Orientation.signs 5 0x9180872042b7b2878072))).map Grid.toRows)
private def box27654_15_gram27_run0 : Option (Grid 12) := box27654_15_gram27_run0Rows.map Grid.ofRows
private theorem box27654_15_gram27_run0_eq : (box27654_15_gram26_left.bind (run row27654Orientation.signs 5 0x9180872042b7b2878072)) = box27654_15_gram27_run0 := by decide +kernel

private theorem box27654_15_gram27_run : box27654_15_gram26_left.bind (run row27654Orientation.signs 5 0x9180872042b7b2878072) = box27654_15_gram27_run0 :=
  box27654_15_gram27_run0_eq

private def box27654_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram27_run0 0 0 1 7 (-79321912108394) false).map Grid.toRows)
private def box27654_15_gram27_left : Option (Grid 12) := box27654_15_gram27_leftRows.map Grid.ofRows
private theorem box27654_15_gram27_left_eq : splitChild? row27654Orientation.signs box27654_15_gram27_run0 0 0 1 7 (-79321912108394) false = box27654_15_gram27_left := by decide +kernel

private def box27654_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram27_run0 0 0 1 7 (-79321912108394) true).map Grid.toRows)
private def box27654_15_gram27_right : Option (Grid 12) := box27654_15_gram27_rightRows.map Grid.ofRows
private theorem box27654_15_gram27_right_eq : splitChild? row27654Orientation.signs box27654_15_gram27_run0 0 0 1 7 (-79321912108394) true = box27654_15_gram27_right := by decide +kernel

private def box27654_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram27_left.bind (run row27654Orientation.signs 2 0x84719741))).map Grid.toRows)
private def box27654_15_gram28_run0 : Option (Grid 12) := box27654_15_gram28_run0Rows.map Grid.ofRows
private theorem box27654_15_gram28_run0_eq : (box27654_15_gram27_left.bind (run row27654Orientation.signs 2 0x84719741)) = box27654_15_gram28_run0 := by decide +kernel

private theorem box27654_15_gram28_run : box27654_15_gram27_left.bind (run row27654Orientation.signs 2 0x84719741) = box27654_15_gram28_run0 :=
  box27654_15_gram28_run0_eq

private def box27654_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram28_run0 0 0 0 7 (91967496342444) false).map Grid.toRows)
private def box27654_15_gram28_left : Option (Grid 12) := box27654_15_gram28_leftRows.map Grid.ofRows
private theorem box27654_15_gram28_left_eq : splitChild? row27654Orientation.signs box27654_15_gram28_run0 0 0 0 7 (91967496342444) false = box27654_15_gram28_left := by decide +kernel

private def box27654_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram28_run0 0 0 0 7 (91967496342444) true).map Grid.toRows)
private def box27654_15_gram28_right : Option (Grid 12) := box27654_15_gram28_rightRows.map Grid.ofRows
private theorem box27654_15_gram28_right_eq : splitChild? row27654Orientation.signs box27654_15_gram28_run0 0 0 0 7 (91967496342444) true = box27654_15_gram28_right := by decide +kernel

private def box27654_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b08480728790849098709740b07480724071))).map Grid.toRows)
private def box27654_15_gram29_run0 : Option (Grid 12) := box27654_15_gram29_run0Rows.map Grid.ofRows
private theorem box27654_15_gram29_run0_eq : (box27654_15_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b08480728790849098709740b07480724071)) = box27654_15_gram29_run0 := by decide +kernel

private theorem box27654_15_gram29_run : box27654_15_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b08480728790849098709740b07480724071) = box27654_15_gram29_run0 :=
  box27654_15_gram29_run0_eq

def box27654_15_gram29 : Tree 12 := .close 10 0x80b7b08480728790849098709740b07480724071
private theorem box27654_15_gram29_checked : box27654_15_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram29_run (by decide +kernel)

private theorem box27654_15_gram30_run : box27654_15_gram28_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram28_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram28_right

private def box27654_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram28_right 0 0 1 7 (-87562835467526) false).map Grid.toRows)
private def box27654_15_gram30_left : Option (Grid 12) := box27654_15_gram30_leftRows.map Grid.ofRows
private theorem box27654_15_gram30_left_eq : splitChild? row27654Orientation.signs box27654_15_gram28_right 0 0 1 7 (-87562835467526) false = box27654_15_gram30_left := by decide +kernel

private def box27654_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram28_right 0 0 1 7 (-87562835467526) true).map Grid.toRows)
private def box27654_15_gram30_right : Option (Grid 12) := box27654_15_gram30_rightRows.map Grid.ofRows
private theorem box27654_15_gram30_right_eq : splitChild? row27654Orientation.signs box27654_15_gram28_right 0 0 1 7 (-87562835467526) true = box27654_15_gram30_right := by decide +kernel

private def box27654_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram30_left.bind (run row27654Orientation.signs 3 0xa45154715071))).map Grid.toRows)
private def box27654_15_gram31_run0 : Option (Grid 12) := box27654_15_gram31_run0Rows.map Grid.ofRows
private theorem box27654_15_gram31_run0_eq : (box27654_15_gram30_left.bind (run row27654Orientation.signs 3 0xa45154715071)) = box27654_15_gram31_run0 := by decide +kernel

private theorem box27654_15_gram31_run : box27654_15_gram30_left.bind (run row27654Orientation.signs 3 0xa45154715071) = box27654_15_gram31_run0 :=
  box27654_15_gram31_run0_eq

private def box27654_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram31_run0 0 0 0 7 (96789819302138) false).map Grid.toRows)
private def box27654_15_gram31_left : Option (Grid 12) := box27654_15_gram31_leftRows.map Grid.ofRows
private theorem box27654_15_gram31_left_eq : splitChild? row27654Orientation.signs box27654_15_gram31_run0 0 0 0 7 (96789819302138) false = box27654_15_gram31_left := by decide +kernel

private def box27654_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram31_run0 0 0 0 7 (96789819302138) true).map Grid.toRows)
private def box27654_15_gram31_right : Option (Grid 12) := box27654_15_gram31_rightRows.map Grid.ofRows
private theorem box27654_15_gram31_right_eq : splitChild? row27654Orientation.signs box27654_15_gram31_run0 0 0 0 7 (96789819302138) true = box27654_15_gram31_right := by decide +kernel

private def box27654_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram31_left.bind (run row27654Orientation.signs 23 0x90a5a095a0b4b08490538072a05250715341842187908490987042704350974095404310b0745074407187212170))).map Grid.toRows)
private def box27654_15_gram32_run0 : Option (Grid 12) := box27654_15_gram32_run0Rows.map Grid.ofRows
private theorem box27654_15_gram32_run0_eq : (box27654_15_gram31_left.bind (run row27654Orientation.signs 23 0x90a5a095a0b4b08490538072a05250715341842187908490987042704350974095404310b0745074407187212170)) = box27654_15_gram32_run0 := by decide +kernel

private theorem box27654_15_gram32_run : box27654_15_gram31_left.bind (run row27654Orientation.signs 23 0x90a5a095a0b4b08490538072a05250715341842187908490987042704350974095404310b0745074407187212170) = box27654_15_gram32_run0 :=
  box27654_15_gram32_run0_eq

def box27654_15_gram32 : Tree 12 := .close 23 0x90a5a095a0b4b08490538072a05250715341842187908490987042704350974095404310b0745074407187212170
private theorem box27654_15_gram32_checked : box27654_15_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram32_run (by decide +kernel)

private def box27654_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram31_right.bind (run row27654Orientation.signs 10 0x9180435098529253b0729540b287507185212170))).map Grid.toRows)
private def box27654_15_gram33_run0 : Option (Grid 12) := box27654_15_gram33_run0Rows.map Grid.ofRows
private theorem box27654_15_gram33_run0_eq : (box27654_15_gram31_right.bind (run row27654Orientation.signs 10 0x9180435098529253b0729540b287507185212170)) = box27654_15_gram33_run0 := by decide +kernel

private theorem box27654_15_gram33_run : box27654_15_gram31_right.bind (run row27654Orientation.signs 10 0x9180435098529253b0729540b287507185212170) = box27654_15_gram33_run0 :=
  box27654_15_gram33_run0_eq

private def box27654_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram33_run0 0 0 1 7 (-91683297147092) false).map Grid.toRows)
private def box27654_15_gram33_left : Option (Grid 12) := box27654_15_gram33_leftRows.map Grid.ofRows
private theorem box27654_15_gram33_left_eq : splitChild? row27654Orientation.signs box27654_15_gram33_run0 0 0 1 7 (-91683297147092) false = box27654_15_gram33_left := by decide +kernel

private def box27654_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram33_run0 0 0 1 7 (-91683297147092) true).map Grid.toRows)
private def box27654_15_gram33_right : Option (Grid 12) := box27654_15_gram33_rightRows.map Grid.ofRows
private theorem box27654_15_gram33_right_eq : splitChild? row27654Orientation.signs box27654_15_gram33_run0 0 0 1 7 (-91683297147092) true = box27654_15_gram33_right := by decide +kernel

private def box27654_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram33_left.bind (run row27654Orientation.signs 32 0x90b8b9a580b4b0a4b084b983a451b32184b084903270b170a150b940b5409540b0a5a095b175b9749053b071534198709740b5409540b287b17584938432547143715071974173418721327021707310))).map Grid.toRows)
private def box27654_15_gram34_run0 : Option (Grid 12) := box27654_15_gram34_run0Rows.map Grid.ofRows
private theorem box27654_15_gram34_run0_eq : (box27654_15_gram33_left.bind (run row27654Orientation.signs 32 0x90b8b9a580b4b0a4b084b983a451b32184b084903270b170a150b940b5409540b0a5a095b175b9749053b071534198709740b5409540b287b17584938432547143715071974173418721327021707310)) = box27654_15_gram34_run0 := by decide +kernel

private def box27654_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram34_run0.bind (run row27654Orientation.signs 8 0x90b8b9a580b4b0a4b084b983a451b321))).map Grid.toRows)
private def box27654_15_gram34_run32 : Option (Grid 12) := box27654_15_gram34_run32Rows.map Grid.ofRows
private theorem box27654_15_gram34_run32_eq : (box27654_15_gram34_run0.bind (run row27654Orientation.signs 8 0x90b8b9a580b4b0a4b084b983a451b321)) = box27654_15_gram34_run32 := by decide +kernel

private theorem box27654_15_gram34_run : box27654_15_gram33_left.bind (run row27654Orientation.signs 40 0x90b8b9a580b4b0a4b084b983a451b32184b084903270b170a150b940b5409540b0a5a095b175b9749053b071534198709740b5409540b287b17584938432547143715071974173418721327021707310) = box27654_15_gram34_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0x90b8b9a580b4b0a4b084b983a451b32184b084903270b170a150b940b5409540b0a5a095b175b9749053b071534198709740b5409540b287b17584938432547143715071974173418721327021707310 box27654_15_gram34_run0_eq (box27654_15_gram34_run32_eq)

def box27654_15_gram34 : Tree 12 := .close 40 0x90b8b9a580b4b0a4b084b983a451b32184b084903270b170a150b940b5409540b0a5a095b175b9749053b071534198709740b5409540b287b17584938432547143715071974173418721327021707310
private theorem box27654_15_gram34_checked : box27654_15_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box27654_15_gram34_run (by decide +kernel)

private def box27654_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram33_right.bind (run row27654Orientation.signs 16 0xa095a0b4b08484939053b071507184909870435097409540b175507454714071))).map Grid.toRows)
private def box27654_15_gram35_run0 : Option (Grid 12) := box27654_15_gram35_run0Rows.map Grid.ofRows
private theorem box27654_15_gram35_run0_eq : (box27654_15_gram33_right.bind (run row27654Orientation.signs 16 0xa095a0b4b08484939053b071507184909870435097409540b175507454714071)) = box27654_15_gram35_run0 := by decide +kernel

private theorem box27654_15_gram35_run : box27654_15_gram33_right.bind (run row27654Orientation.signs 16 0xa095a0b4b08484939053b071507184909870435097409540b175507454714071) = box27654_15_gram35_run0 :=
  box27654_15_gram35_run0_eq

def box27654_15_gram35 : Tree 12 := .close 16 0xa095a0b4b08484939053b071507184909870435097409540b175507454714071
private theorem box27654_15_gram35_checked : box27654_15_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram35_run (by decide +kernel)

def box27654_15_gram33 : Tree 12 := .split 10 0x9180435098529253b0729540b287507185212170 1 7 (-91683297147092) box27654_15_gram34 box27654_15_gram35
private theorem box27654_15_gram33_checked : box27654_15_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram33_run box27654_15_gram33_left_eq box27654_15_gram33_right_eq box27654_15_gram34_checked box27654_15_gram35_checked

def box27654_15_gram31 : Tree 12 := .split 3 0xa45154715071 0 7 (96789819302138) box27654_15_gram32 box27654_15_gram33
private theorem box27654_15_gram31_checked : box27654_15_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram31_run box27654_15_gram31_left_eq box27654_15_gram31_right_eq box27654_15_gram32_checked box27654_15_gram33_checked

private def box27654_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram30_right.bind (run row27654Orientation.signs 20 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b0745074547150714071))).map Grid.toRows)
private def box27654_15_gram36_run0 : Option (Grid 12) := box27654_15_gram36_run0Rows.map Grid.ofRows
private theorem box27654_15_gram36_run0_eq : (box27654_15_gram30_right.bind (run row27654Orientation.signs 20 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b0745074547150714071)) = box27654_15_gram36_run0 := by decide +kernel

private theorem box27654_15_gram36_run : box27654_15_gram30_right.bind (run row27654Orientation.signs 20 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b0745074547150714071) = box27654_15_gram36_run0 :=
  box27654_15_gram36_run0_eq

def box27654_15_gram36 : Tree 12 := .close 20 0x80b7b0a5a095b0848072a052507184218790849098704270215097409540b0745074547150714071
private theorem box27654_15_gram36_checked : box27654_15_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram36_run (by decide +kernel)

def box27654_15_gram30 : Tree 12 := .split 0 0x0 1 7 (-87562835467526) box27654_15_gram31 box27654_15_gram36
private theorem box27654_15_gram30_checked : box27654_15_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27654_15_gram30_run box27654_15_gram30_left_eq box27654_15_gram30_right_eq box27654_15_gram31_checked box27654_15_gram36_checked

def box27654_15_gram28 : Tree 12 := .split 2 0x84719741 0 7 (91967496342444) box27654_15_gram29 box27654_15_gram30
private theorem box27654_15_gram28_checked : box27654_15_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram28_run box27654_15_gram28_left_eq box27654_15_gram28_right_eq box27654_15_gram29_checked box27654_15_gram30_checked

private def box27654_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram27_right.bind (run row27654Orientation.signs 22 0x80b7b084b072847585938071849098709740954097308720731085b7b0745074738280728471547140718710))).map Grid.toRows)
private def box27654_15_gram37_run0 : Option (Grid 12) := box27654_15_gram37_run0Rows.map Grid.ofRows
private theorem box27654_15_gram37_run0_eq : (box27654_15_gram27_right.bind (run row27654Orientation.signs 22 0x80b7b084b072847585938071849098709740954097308720731085b7b0745074738280728471547140718710)) = box27654_15_gram37_run0 := by decide +kernel

private theorem box27654_15_gram37_run : box27654_15_gram27_right.bind (run row27654Orientation.signs 22 0x80b7b084b072847585938071849098709740954097308720731085b7b0745074738280728471547140718710) = box27654_15_gram37_run0 :=
  box27654_15_gram37_run0_eq

def box27654_15_gram37 : Tree 12 := .close 22 0x80b7b084b072847585938071849098709740954097308720731085b7b0745074738280728471547140718710
private theorem box27654_15_gram37_checked : box27654_15_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_15_gram37_run (by decide +kernel)

def box27654_15_gram27 : Tree 12 := .split 5 0x9180872042b7b2878072 1 7 (-79321912108394) box27654_15_gram28 box27654_15_gram37
theorem box27654_15_gram27_checked : box27654_15_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_15_gram27_run box27654_15_gram27_left_eq box27654_15_gram27_right_eq box27654_15_gram28_checked box27654_15_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
