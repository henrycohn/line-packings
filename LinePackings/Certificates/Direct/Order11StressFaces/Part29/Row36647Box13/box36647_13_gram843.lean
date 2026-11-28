module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram843_run : box36647_13_gram801_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram801_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram801_right

private def box36647_13_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram801_right 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram843_left : Option (Grid 11) := box36647_13_gram843_leftRows.map Grid.ofRows
private theorem box36647_13_gram843_left_eq : splitChild? row36647Orientation.signs box36647_13_gram801_right 0 0 5 6 (76457783358413) false = box36647_13_gram843_left := by decide +kernel

private def box36647_13_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram801_right 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram843_right : Option (Grid 11) := box36647_13_gram843_rightRows.map Grid.ofRows
private theorem box36647_13_gram843_right_eq : splitChild? row36647Orientation.signs box36647_13_gram801_right 0 0 5 6 (76457783358413) true = box36647_13_gram843_right := by decide +kernel

private def box36647_13_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram843_left.bind (run row36647Orientation.signs 8 0x615221a66194915442a661a5a465a2659564))).map Grid.toRows)
private def box36647_13_gram844_run0 : Option (Grid 11) := box36647_13_gram844_run0Rows.map Grid.ofRows
private theorem box36647_13_gram844_run0_eq : (box36647_13_gram843_left.bind (run row36647Orientation.signs 8 0x615221a66194915442a661a5a465a2659564)) = box36647_13_gram844_run0 := by decide +kernel

private def box36647_13_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram844_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_13_gram844_run8 : Option (Grid 11) := box36647_13_gram844_run8Rows.map Grid.ofRows
private theorem box36647_13_gram844_run8_eq : (box36647_13_gram844_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_13_gram844_run8 := by decide +kernel

private theorem box36647_13_gram844_run : box36647_13_gram843_left.bind (run row36647Orientation.signs 9 0x615221a66194915442a661a5a465a2659564) = box36647_13_gram844_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615221a66194915442a661a5a465a2659564 box36647_13_gram844_run0_eq (box36647_13_gram844_run8_eq)

private def box36647_13_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram844_run8 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram844_left : Option (Grid 11) := box36647_13_gram844_leftRows.map Grid.ofRows
private theorem box36647_13_gram844_left_eq : splitChild? row36647Orientation.signs box36647_13_gram844_run8 0 0 4 6 (-163102426405526) false = box36647_13_gram844_left := by decide +kernel

private def box36647_13_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram844_run8 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram844_right : Option (Grid 11) := box36647_13_gram844_rightRows.map Grid.ofRows
private theorem box36647_13_gram844_right_eq : splitChild? row36647Orientation.signs box36647_13_gram844_run8 0 0 4 6 (-163102426405526) true = box36647_13_gram844_right := by decide +kernel

private def box36647_13_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram844_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656154))).map Grid.toRows)
private def box36647_13_gram845_run0 : Option (Grid 11) := box36647_13_gram845_run0Rows.map Grid.ofRows
private theorem box36647_13_gram845_run0_eq : (box36647_13_gram844_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656154)) = box36647_13_gram845_run0 := by decide +kernel

private theorem box36647_13_gram845_run : box36647_13_gram844_left.bind (run row36647Orientation.signs 6 0x54626542425121a642656154) = box36647_13_gram845_run0 :=
  box36647_13_gram845_run0_eq

def box36647_13_gram845 : Tree 11 := .close 6 0x54626542425121a642656154
private theorem box36647_13_gram845_checked : box36647_13_gram845.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram844_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram845_run (by decide +kernel)

private def box36647_13_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram844_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_13_gram846_run0 : Option (Grid 11) := box36647_13_gram846_run0Rows.map Grid.ofRows
private theorem box36647_13_gram846_run0_eq : (box36647_13_gram844_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_13_gram846_run0 := by decide +kernel

private theorem box36647_13_gram846_run : box36647_13_gram844_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_13_gram846_run0 :=
  box36647_13_gram846_run0_eq

def box36647_13_gram846 : Tree 11 := .close 2 0x65416154
private theorem box36647_13_gram846_checked : box36647_13_gram846.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram844_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram846_run (by decide +kernel)

def box36647_13_gram844 : Tree 11 := .split 9 0x615221a66194915442a661a5a465a2659564 4 6 (-163102426405526) box36647_13_gram845 box36647_13_gram846
private theorem box36647_13_gram844_checked : box36647_13_gram844.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram843_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram844_run box36647_13_gram844_left_eq box36647_13_gram844_right_eq box36647_13_gram845_checked box36647_13_gram846_checked

private def box36647_13_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram843_right.bind (run row36647Orientation.signs 2 0x9276a265))).map Grid.toRows)
private def box36647_13_gram847_run0 : Option (Grid 11) := box36647_13_gram847_run0Rows.map Grid.ofRows
private theorem box36647_13_gram847_run0_eq : (box36647_13_gram843_right.bind (run row36647Orientation.signs 2 0x9276a265)) = box36647_13_gram847_run0 := by decide +kernel

private theorem box36647_13_gram847_run : box36647_13_gram843_right.bind (run row36647Orientation.signs 2 0x9276a265) = box36647_13_gram847_run0 :=
  box36647_13_gram847_run0_eq

private def box36647_13_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram847_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram847_left : Option (Grid 11) := box36647_13_gram847_leftRows.map Grid.ofRows
private theorem box36647_13_gram847_left_eq : splitChild? row36647Orientation.signs box36647_13_gram847_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram847_left := by decide +kernel

private def box36647_13_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram847_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram847_right : Option (Grid 11) := box36647_13_gram847_rightRows.map Grid.ofRows
private theorem box36647_13_gram847_right_eq : splitChild? row36647Orientation.signs box36647_13_gram847_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram847_right := by decide +kernel

private def box36647_13_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram847_left.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9a465a9649154a496a465986495648654))).map Grid.toRows)
private def box36647_13_gram848_run0 : Option (Grid 11) := box36647_13_gram848_run0Rows.map Grid.ofRows
private theorem box36647_13_gram848_run0_eq : (box36647_13_gram847_left.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9a465a9649154a496a465986495648654)) = box36647_13_gram848_run0 := by decide +kernel

private def box36647_13_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram848_run0.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9))).map Grid.toRows)
private def box36647_13_gram848_run8 : Option (Grid 11) := box36647_13_gram848_run8Rows.map Grid.ofRows
private theorem box36647_13_gram848_run8_eq : (box36647_13_gram848_run0.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9)) = box36647_13_gram848_run8 := by decide +kernel

private def box36647_13_gram848_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram848_run8.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265))).map Grid.toRows)
private def box36647_13_gram848_run16 : Option (Grid 11) := box36647_13_gram848_run16Rows.map Grid.ofRows
private theorem box36647_13_gram848_run16_eq : (box36647_13_gram848_run8.bind (run row36647Orientation.signs 8 0x516461545462615265424251429692a4a964a462546242a6a465a265)) = box36647_13_gram848_run16 := by decide +kernel

private def box36647_13_gram848_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram848_run16.bind (run row36647Orientation.signs 6 0x516461545462615265424251))).map Grid.toRows)
private def box36647_13_gram848_run24 : Option (Grid 11) := box36647_13_gram848_run24Rows.map Grid.ofRows
private theorem box36647_13_gram848_run24_eq : (box36647_13_gram848_run16.bind (run row36647Orientation.signs 6 0x516461545462615265424251)) = box36647_13_gram848_run24 := by decide +kernel

private theorem box36647_13_gram848_run : box36647_13_gram847_left.bind (run row36647Orientation.signs 30 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9a465a9649154a496a465986495648654) = box36647_13_gram848_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9a465a9649154a496a465986495648654 box36647_13_gram848_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9 box36647_13_gram848_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x516461545462615265424251429692a4a964a462546242a6a465a265 box36647_13_gram848_run16_eq (box36647_13_gram848_run24_eq)))

def box36647_13_gram848 : Tree 11 := .close 30 0x516461545462615265424251429692a4a964a462546242a6a465a265654242512154425142a621a6618481a9a465a9649154a496a465986495648654
private theorem box36647_13_gram848_checked : box36647_13_gram848.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram847_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram848_run (by decide +kernel)

private def box36647_13_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram847_right.bind (run row36647Orientation.signs 8 0x526454626542425121a942a6a9649154a4659564))).map Grid.toRows)
private def box36647_13_gram849_run0 : Option (Grid 11) := box36647_13_gram849_run0Rows.map Grid.ofRows
private theorem box36647_13_gram849_run0_eq : (box36647_13_gram847_right.bind (run row36647Orientation.signs 8 0x526454626542425121a942a6a9649154a4659564)) = box36647_13_gram849_run0 := by decide +kernel

private def box36647_13_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram849_run0.bind (run row36647Orientation.signs 2 0x52645462))).map Grid.toRows)
private def box36647_13_gram849_run8 : Option (Grid 11) := box36647_13_gram849_run8Rows.map Grid.ofRows
private theorem box36647_13_gram849_run8_eq : (box36647_13_gram849_run0.bind (run row36647Orientation.signs 2 0x52645462)) = box36647_13_gram849_run8 := by decide +kernel

private theorem box36647_13_gram849_run : box36647_13_gram847_right.bind (run row36647Orientation.signs 10 0x526454626542425121a942a6a9649154a4659564) = box36647_13_gram849_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x526454626542425121a942a6a9649154a4659564 box36647_13_gram849_run0_eq (box36647_13_gram849_run8_eq)

def box36647_13_gram849 : Tree 11 := .close 10 0x526454626542425121a942a6a9649154a4659564
private theorem box36647_13_gram849_checked : box36647_13_gram849.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram847_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram849_run (by decide +kernel)

def box36647_13_gram847 : Tree 11 := .split 2 0x9276a265 4 6 (-163102426405526) box36647_13_gram848 box36647_13_gram849
private theorem box36647_13_gram847_checked : box36647_13_gram847.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram843_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram847_run box36647_13_gram847_left_eq box36647_13_gram847_right_eq box36647_13_gram848_checked box36647_13_gram849_checked

def box36647_13_gram843 : Tree 11 := .split 0 0x0 5 6 (76457783358413) box36647_13_gram844 box36647_13_gram847
theorem box36647_13_gram843_checked : box36647_13_gram843.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram801_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram843_run box36647_13_gram843_left_eq box36647_13_gram843_right_eq box36647_13_gram844_checked box36647_13_gram847_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
