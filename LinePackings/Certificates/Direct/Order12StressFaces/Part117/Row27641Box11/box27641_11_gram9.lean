module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

/-! # Gram checks for row 27641 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram8_left.bind (run row27641Orientation.signs 3 0x8531a1948193))).map Grid.toRows)
private def box27641_11_gram9_run0 : Option (Grid 12) := box27641_11_gram9_run0Rows.map Grid.ofRows
private theorem box27641_11_gram9_run0_eq : (box27641_11_gram8_left.bind (run row27641Orientation.signs 3 0x8531a1948193)) = box27641_11_gram9_run0 := by decide +kernel

private theorem box27641_11_gram9_run : box27641_11_gram8_left.bind (run row27641Orientation.signs 3 0x8531a1948193) = box27641_11_gram9_run0 :=
  box27641_11_gram9_run0_eq

private def box27641_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram9_run0 0 0 5 9 (-65084246517412) false).map Grid.toRows)
private def box27641_11_gram9_left : Option (Grid 12) := box27641_11_gram9_leftRows.map Grid.ofRows
private theorem box27641_11_gram9_left_eq : splitChild? row27641Orientation.signs box27641_11_gram9_run0 0 0 5 9 (-65084246517412) false = box27641_11_gram9_left := by decide +kernel

private def box27641_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram9_run0 0 0 5 9 (-65084246517412) true).map Grid.toRows)
private def box27641_11_gram9_right : Option (Grid 12) := box27641_11_gram9_rightRows.map Grid.ofRows
private theorem box27641_11_gram9_right_eq : splitChild? row27641Orientation.signs box27641_11_gram9_run0 0 0 5 9 (-65084246517412) true = box27641_11_gram9_right := by decide +kernel

private def box27641_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram9_left.bind (run row27641Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box27641_11_gram10_run0 : Option (Grid 12) := box27641_11_gram10_run0Rows.map Grid.ofRows
private theorem box27641_11_gram10_run0_eq : (box27641_11_gram9_left.bind (run row27641Orientation.signs 1 0x75a9)) = box27641_11_gram10_run0 := by decide +kernel

private theorem box27641_11_gram10_run : box27641_11_gram9_left.bind (run row27641Orientation.signs 1 0x75a9) = box27641_11_gram10_run0 :=
  box27641_11_gram10_run0_eq

private def box27641_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram10_run0 0 0 1 9 (91906655816543) false).map Grid.toRows)
private def box27641_11_gram10_left : Option (Grid 12) := box27641_11_gram10_leftRows.map Grid.ofRows
private theorem box27641_11_gram10_left_eq : splitChild? row27641Orientation.signs box27641_11_gram10_run0 0 0 1 9 (91906655816543) false = box27641_11_gram10_left := by decide +kernel

private def box27641_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram10_run0 0 0 1 9 (91906655816543) true).map Grid.toRows)
private def box27641_11_gram10_right : Option (Grid 12) := box27641_11_gram10_rightRows.map Grid.ofRows
private theorem box27641_11_gram10_right_eq : splitChild? row27641Orientation.signs box27641_11_gram10_run0 0 0 1 9 (91906655816543) true = box27641_11_gram10_right := by decide +kernel

private def box27641_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram10_left.bind (run row27641Orientation.signs 15 0x86b9b8a9918484938193a051a841403165b9a19491848491439196419041))).map Grid.toRows)
private def box27641_11_gram11_run0 : Option (Grid 12) := box27641_11_gram11_run0Rows.map Grid.ofRows
private theorem box27641_11_gram11_run0_eq : (box27641_11_gram10_left.bind (run row27641Orientation.signs 15 0x86b9b8a9918484938193a051a841403165b9a19491848491439196419041)) = box27641_11_gram11_run0 := by decide +kernel

private theorem box27641_11_gram11_run : box27641_11_gram10_left.bind (run row27641Orientation.signs 15 0x86b9b8a9918484938193a051a841403165b9a19491848491439196419041) = box27641_11_gram11_run0 :=
  box27641_11_gram11_run0_eq

private def box27641_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram11_run0 0 0 5 9 (-84878384573569) false).map Grid.toRows)
private def box27641_11_gram11_left : Option (Grid 12) := box27641_11_gram11_leftRows.map Grid.ofRows
private theorem box27641_11_gram11_left_eq : splitChild? row27641Orientation.signs box27641_11_gram11_run0 0 0 5 9 (-84878384573569) false = box27641_11_gram11_left := by decide +kernel

private def box27641_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram11_run0 0 0 5 9 (-84878384573569) true).map Grid.toRows)
private def box27641_11_gram11_right : Option (Grid 12) := box27641_11_gram11_rightRows.map Grid.ofRows
private theorem box27641_11_gram11_right_eq : splitChild? row27641Orientation.signs box27641_11_gram11_run0 0 0 5 9 (-84878384573569) true = box27641_11_gram11_right := by decide +kernel

private def box27641_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram11_left.bind (run row27641Orientation.signs 7 0x7398a89797a871a5a84175a98593))).map Grid.toRows)
private def box27641_11_gram12_run0 : Option (Grid 12) := box27641_11_gram12_run0Rows.map Grid.ofRows
private theorem box27641_11_gram12_run0_eq : (box27641_11_gram11_left.bind (run row27641Orientation.signs 7 0x7398a89797a871a5a84175a98593)) = box27641_11_gram12_run0 := by decide +kernel

private theorem box27641_11_gram12_run : box27641_11_gram11_left.bind (run row27641Orientation.signs 7 0x7398a89797a871a5a84175a98593) = box27641_11_gram12_run0 :=
  box27641_11_gram12_run0_eq

private def box27641_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram12_run0 0 0 1 9 (73827369148813) false).map Grid.toRows)
private def box27641_11_gram12_left : Option (Grid 12) := box27641_11_gram12_leftRows.map Grid.ofRows
private theorem box27641_11_gram12_left_eq : splitChild? row27641Orientation.signs box27641_11_gram12_run0 0 0 1 9 (73827369148813) false = box27641_11_gram12_left := by decide +kernel

private def box27641_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram12_run0 0 0 1 9 (73827369148813) true).map Grid.toRows)
private def box27641_11_gram12_right : Option (Grid 12) := box27641_11_gram12_rightRows.map Grid.ofRows
private theorem box27641_11_gram12_right_eq : splitChild? row27641Orientation.signs box27641_11_gram12_run0 0 0 1 9 (73827369148813) true = box27641_11_gram12_right := by decide +kernel

private def box27641_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram12_left.bind (run row27641Orientation.signs 32 0xa08770a550a4a054a092706254918091509176819261506140319280826021609230612032107598a2876094968491848654849371838691859154914391a091809182616051a8418641549021606120a1948194609491848493869143915091409196419041))).map Grid.toRows)
private def box27641_11_gram13_run0 : Option (Grid 12) := box27641_11_gram13_run0Rows.map Grid.ofRows
private theorem box27641_11_gram13_run0_eq : (box27641_11_gram12_left.bind (run row27641Orientation.signs 32 0xa08770a550a4a054a092706254918091509176819261506140319280826021609230612032107598a2876094968491848654849371838691859154914391a091809182616051a8418641549021606120a1948194609491848493869143915091409196419041)) = box27641_11_gram13_run0 := by decide +kernel

private def box27641_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram13_run0.bind (run row27641Orientation.signs 19 0xa08770a550a4a054a09270625491809150917681926150614031928082602160923061203210))).map Grid.toRows)
private def box27641_11_gram13_run32 : Option (Grid 12) := box27641_11_gram13_run32Rows.map Grid.ofRows
private theorem box27641_11_gram13_run32_eq : (box27641_11_gram13_run0.bind (run row27641Orientation.signs 19 0xa08770a550a4a054a09270625491809150917681926150614031928082602160923061203210)) = box27641_11_gram13_run32 := by decide +kernel

private theorem box27641_11_gram13_run : box27641_11_gram12_left.bind (run row27641Orientation.signs 51 0xa08770a550a4a054a092706254918091509176819261506140319280826021609230612032107598a2876094968491848654849371838691859154914391a091809182616051a8418641549021606120a1948194609491848493869143915091409196419041) = box27641_11_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 19 0xa08770a550a4a054a092706254918091509176819261506140319280826021609230612032107598a2876094968491848654849371838691859154914391a091809182616051a8418641549021606120a1948194609491848493869143915091409196419041 box27641_11_gram13_run0_eq (box27641_11_gram13_run32_eq)

def box27641_11_gram13 : Tree 12 := .close 51 0xa08770a550a4a054a092706254918091509176819261506140319280826021609230612032107598a2876094968491848654849371838691859154914391a091809182616051a8418641549021606120a1948194609491848493869143915091409196419041
private theorem box27641_11_gram13_checked : box27641_11_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram13_run (by decide +kernel)

private def box27641_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram12_right.bind (run row27641Orientation.signs 15 0x7183739897a884918091a841403150a9a1956394609481934391a0919031))).map Grid.toRows)
private def box27641_11_gram14_run0 : Option (Grid 12) := box27641_11_gram14_run0Rows.map Grid.ofRows
private theorem box27641_11_gram14_run0_eq : (box27641_11_gram12_right.bind (run row27641Orientation.signs 15 0x7183739897a884918091a841403150a9a1956394609481934391a0919031)) = box27641_11_gram14_run0 := by decide +kernel

private theorem box27641_11_gram14_run : box27641_11_gram12_right.bind (run row27641Orientation.signs 15 0x7183739897a884918091a841403150a9a1956394609481934391a0919031) = box27641_11_gram14_run0 :=
  box27641_11_gram14_run0_eq

private def box27641_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram14_run0 0 0 5 9 (-94775453601648) false).map Grid.toRows)
private def box27641_11_gram14_left : Option (Grid 12) := box27641_11_gram14_leftRows.map Grid.ofRows
private theorem box27641_11_gram14_left_eq : splitChild? row27641Orientation.signs box27641_11_gram14_run0 0 0 5 9 (-94775453601648) false = box27641_11_gram14_left := by decide +kernel

private def box27641_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram14_run0 0 0 5 9 (-94775453601648) true).map Grid.toRows)
private def box27641_11_gram14_right : Option (Grid 12) := box27641_11_gram14_rightRows.map Grid.ofRows
private theorem box27641_11_gram14_right_eq : splitChild? row27641Orientation.signs box27641_11_gram14_run0 0 0 5 9 (-94775453601648) true = box27641_11_gram14_right := by decide +kernel

private def box27641_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram14_left.bind (run row27641Orientation.signs 7 0x549071a5509175a950a9a9b5a195))).map Grid.toRows)
private def box27641_11_gram15_run0 : Option (Grid 12) := box27641_11_gram15_run0Rows.map Grid.ofRows
private theorem box27641_11_gram15_run0_eq : (box27641_11_gram14_left.bind (run row27641Orientation.signs 7 0x549071a5509175a950a9a9b5a195)) = box27641_11_gram15_run0 := by decide +kernel

private theorem box27641_11_gram15_run : box27641_11_gram14_left.bind (run row27641Orientation.signs 7 0x549071a5509175a950a9a9b5a195) = box27641_11_gram15_run0 :=
  box27641_11_gram15_run0_eq

private def box27641_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram15_run0 0 0 1 9 (82867012482678) false).map Grid.toRows)
private def box27641_11_gram15_left : Option (Grid 12) := box27641_11_gram15_leftRows.map Grid.ofRows
private theorem box27641_11_gram15_left_eq : splitChild? row27641Orientation.signs box27641_11_gram15_run0 0 0 1 9 (82867012482678) false = box27641_11_gram15_left := by decide +kernel

private def box27641_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram15_run0 0 0 1 9 (82867012482678) true).map Grid.toRows)
private def box27641_11_gram15_right : Option (Grid 12) := box27641_11_gram15_rightRows.map Grid.ofRows
private theorem box27641_11_gram15_right_eq : splitChild? row27641Orientation.signs box27641_11_gram15_run0 0 0 1 9 (82867012482678) true = box27641_11_gram15_right := by decide +kernel

private def box27641_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681a841612070a96094a964a654965486548193a6918691859184915491a09196419031))).map Grid.toRows)
private def box27641_11_gram16_run0 : Option (Grid 12) := box27641_11_gram16_run0Rows.map Grid.ofRows
private theorem box27641_11_gram16_run0_eq : (box27641_11_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681a841612070a96094a964a654965486548193a6918691859184915491a09196419031)) = box27641_11_gram16_run0 := by decide +kernel

private theorem box27641_11_gram16_run : box27641_11_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681a841612070a96094a964a654965486548193a6918691859184915491a09196419031) = box27641_11_gram16_run0 :=
  box27641_11_gram16_run0_eq

def box27641_11_gram16 : Tree 12 := .close 21 0xa087706280917681a841612070a96094a964a654965486548193a6918691859184915491a09196419031
private theorem box27641_11_gram16_checked : box27641_11_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram16_run (by decide +kernel)

private def box27641_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram15_right.bind (run row27641Orientation.signs 22 0x70627681612071a997a870a8a897a987609496545491a0918091a841549070a9a195a0958193719386919031))).map Grid.toRows)
private def box27641_11_gram17_run0 : Option (Grid 12) := box27641_11_gram17_run0Rows.map Grid.ofRows
private theorem box27641_11_gram17_run0_eq : (box27641_11_gram15_right.bind (run row27641Orientation.signs 22 0x70627681612071a997a870a8a897a987609496545491a0918091a841549070a9a195a0958193719386919031)) = box27641_11_gram17_run0 := by decide +kernel

private theorem box27641_11_gram17_run : box27641_11_gram15_right.bind (run row27641Orientation.signs 22 0x70627681612071a997a870a8a897a987609496545491a0918091a841549070a9a195a0958193719386919031) = box27641_11_gram17_run0 :=
  box27641_11_gram17_run0_eq

def box27641_11_gram17 : Tree 12 := .close 22 0x70627681612071a997a870a8a897a987609496545491a0918091a841549070a9a195a0958193719386919031
private theorem box27641_11_gram17_checked : box27641_11_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram17_run (by decide +kernel)

def box27641_11_gram15 : Tree 12 := .split 7 0x549071a5509175a950a9a9b5a195 1 9 (82867012482678) box27641_11_gram16 box27641_11_gram17
private theorem box27641_11_gram15_checked : box27641_11_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram15_run box27641_11_gram15_left_eq box27641_11_gram15_right_eq box27641_11_gram16_checked box27641_11_gram17_checked

private def box27641_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram14_right.bind (run row27641Orientation.signs 22 0xa950a94050a9a08770627681612071a5609496548654869154915490965075a8759865b38593859153915091))).map Grid.toRows)
private def box27641_11_gram18_run0 : Option (Grid 12) := box27641_11_gram18_run0Rows.map Grid.ofRows
private theorem box27641_11_gram18_run0_eq : (box27641_11_gram14_right.bind (run row27641Orientation.signs 22 0xa950a94050a9a08770627681612071a5609496548654869154915490965075a8759865b38593859153915091)) = box27641_11_gram18_run0 := by decide +kernel

private theorem box27641_11_gram18_run : box27641_11_gram14_right.bind (run row27641Orientation.signs 22 0xa950a94050a9a08770627681612071a5609496548654869154915490965075a8759865b38593859153915091) = box27641_11_gram18_run0 :=
  box27641_11_gram18_run0_eq

def box27641_11_gram18 : Tree 12 := .close 22 0xa950a94050a9a08770627681612071a5609496548654869154915490965075a8759865b38593859153915091
private theorem box27641_11_gram18_checked : box27641_11_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram18_run (by decide +kernel)

def box27641_11_gram14 : Tree 12 := .split 15 0x7183739897a884918091a841403150a9a1956394609481934391a0919031 5 9 (-94775453601648) box27641_11_gram15 box27641_11_gram18
private theorem box27641_11_gram14_checked : box27641_11_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram14_run box27641_11_gram14_left_eq box27641_11_gram14_right_eq box27641_11_gram15_checked box27641_11_gram18_checked

def box27641_11_gram12 : Tree 12 := .split 7 0x7398a89797a871a5a84175a98593 1 9 (73827369148813) box27641_11_gram13 box27641_11_gram14
private theorem box27641_11_gram12_checked : box27641_11_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram12_run box27641_11_gram12_left_eq box27641_11_gram12_right_eq box27641_11_gram13_checked box27641_11_gram14_checked

private def box27641_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a69154906350531050616394609465b3718396506350739865b35061605197a8a89761a463946094a6915091964150a997a861a4a691a091a841a341a195))).map Grid.toRows)
private def box27641_11_gram19_run0 : Option (Grid 12) := box27641_11_gram19_run0Rows.map Grid.ofRows
private theorem box27641_11_gram19_run0_eq : (box27641_11_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a69154906350531050616394609465b3718396506350739865b35061605197a8a89761a463946094a6915091964150a997a861a4a691a091a841a341a195)) = box27641_11_gram19_run0 := by decide +kernel

private def box27641_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram19_run0.bind (run row27641Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27641_11_gram19_run32 : Option (Grid 12) := box27641_11_gram19_run32Rows.map Grid.ofRows
private theorem box27641_11_gram19_run32_eq : (box27641_11_gram19_run0.bind (run row27641Orientation.signs 1 0x61a4)) = box27641_11_gram19_run32 := by decide +kernel

private theorem box27641_11_gram19_run : box27641_11_gram11_right.bind (run row27641Orientation.signs 33 0x61a465b3a69154906350531050616394609465b3718396506350739865b35061605197a8a89761a463946094a6915091964150a997a861a4a691a091a841a341a195) = box27641_11_gram19_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x61a465b3a69154906350531050616394609465b3718396506350739865b35061605197a8a89761a463946094a6915091964150a997a861a4a691a091a841a341a195 box27641_11_gram19_run0_eq (box27641_11_gram19_run32_eq)

private def box27641_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram19_run32 0 0 1 9 (73827369148813) false).map Grid.toRows)
private def box27641_11_gram19_left : Option (Grid 12) := box27641_11_gram19_leftRows.map Grid.ofRows
private theorem box27641_11_gram19_left_eq : splitChild? row27641Orientation.signs box27641_11_gram19_run32 0 0 1 9 (73827369148813) false = box27641_11_gram19_left := by decide +kernel

private def box27641_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram19_run32 0 0 1 9 (73827369148813) true).map Grid.toRows)
private def box27641_11_gram19_right : Option (Grid 12) := box27641_11_gram19_rightRows.map Grid.ofRows
private theorem box27641_11_gram19_right_eq : splitChild? row27641Orientation.signs box27641_11_gram19_run32 0 0 1 9 (73827369148813) true = box27641_11_gram19_right := by decide +kernel

private def box27641_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram19_left.bind (run row27641Orientation.signs 6 0x506465915491509140919651))).map Grid.toRows)
private def box27641_11_gram20_run0 : Option (Grid 12) := box27641_11_gram20_run0Rows.map Grid.ofRows
private theorem box27641_11_gram20_run0_eq : (box27641_11_gram19_left.bind (run row27641Orientation.signs 6 0x506465915491509140919651)) = box27641_11_gram20_run0 := by decide +kernel

private theorem box27641_11_gram20_run : box27641_11_gram19_left.bind (run row27641Orientation.signs 6 0x506465915491509140919651) = box27641_11_gram20_run0 :=
  box27641_11_gram20_run0_eq

def box27641_11_gram20 : Tree 12 := .close 6 0x506465915491509140919651
private theorem box27641_11_gram20_checked : box27641_11_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram20_run (by decide +kernel)

private def box27641_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram19_right.bind (run row27641Orientation.signs 32 0x9261962192a0216092303210a287a0876195a095a9647062a6918091768192818261a65196516051a8412160612086b971a5b895a195a1946094a96465b385938193a653a691869153915091965190316350))).map Grid.toRows)
private def box27641_11_gram21_run0 : Option (Grid 12) := box27641_11_gram21_run0Rows.map Grid.ofRows
private theorem box27641_11_gram21_run0_eq : (box27641_11_gram19_right.bind (run row27641Orientation.signs 32 0x9261962192a0216092303210a287a0876195a095a9647062a6918091768192818261a65196516051a8412160612086b971a5b895a195a1946094a96465b385938193a653a691869153915091965190316350)) = box27641_11_gram21_run0 := by decide +kernel

private def box27641_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram21_run0.bind (run row27641Orientation.signs 9 0x9261962192a0216092303210a287a0876195))).map Grid.toRows)
private def box27641_11_gram21_run32 : Option (Grid 12) := box27641_11_gram21_run32Rows.map Grid.ofRows
private theorem box27641_11_gram21_run32_eq : (box27641_11_gram21_run0.bind (run row27641Orientation.signs 9 0x9261962192a0216092303210a287a0876195)) = box27641_11_gram21_run32 := by decide +kernel

private theorem box27641_11_gram21_run : box27641_11_gram19_right.bind (run row27641Orientation.signs 41 0x9261962192a0216092303210a287a0876195a095a9647062a6918091768192818261a65196516051a8412160612086b971a5b895a195a1946094a96465b385938193a653a691869153915091965190316350) = box27641_11_gram21_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x9261962192a0216092303210a287a0876195a095a9647062a6918091768192818261a65196516051a8412160612086b971a5b895a195a1946094a96465b385938193a653a691869153915091965190316350 box27641_11_gram21_run0_eq (box27641_11_gram21_run32_eq)

def box27641_11_gram21 : Tree 12 := .close 41 0x9261962192a0216092303210a287a0876195a095a9647062a6918091768192818261a65196516051a8412160612086b971a5b895a195a1946094a96465b385938193a653a691869153915091965190316350
private theorem box27641_11_gram21_checked : box27641_11_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram21_run (by decide +kernel)

def box27641_11_gram19 : Tree 12 := .split 33 0x61a465b3a69154906350531050616394609465b3718396506350739865b35061605197a8a89761a463946094a6915091964150a997a861a4a691a091a841a341a195 1 9 (73827369148813) box27641_11_gram20 box27641_11_gram21
private theorem box27641_11_gram19_checked : box27641_11_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram19_run box27641_11_gram19_left_eq box27641_11_gram19_right_eq box27641_11_gram20_checked box27641_11_gram21_checked

def box27641_11_gram11 : Tree 12 := .split 15 0x86b9b8a9918484938193a051a841403165b9a19491848491439196419041 5 9 (-84878384573569) box27641_11_gram12 box27641_11_gram19
private theorem box27641_11_gram11_checked : box27641_11_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram11_run box27641_11_gram11_left_eq box27641_11_gram11_right_eq box27641_11_gram12_checked box27641_11_gram19_checked

private def box27641_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091))).map Grid.toRows)
private def box27641_11_gram22_run0 : Option (Grid 12) := box27641_11_gram22_run0Rows.map Grid.ofRows
private theorem box27641_11_gram22_run0_eq : (box27641_11_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091)) = box27641_11_gram22_run0 := by decide +kernel

private theorem box27641_11_gram22_run : box27641_11_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091) = box27641_11_gram22_run0 :=
  box27641_11_gram22_run0_eq

private def box27641_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram22_run0 0 0 5 9 (-84878384573569) false).map Grid.toRows)
private def box27641_11_gram22_left : Option (Grid 12) := box27641_11_gram22_leftRows.map Grid.ofRows
private theorem box27641_11_gram22_left_eq : splitChild? row27641Orientation.signs box27641_11_gram22_run0 0 0 5 9 (-84878384573569) false = box27641_11_gram22_left := by decide +kernel

private def box27641_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram22_run0 0 0 5 9 (-84878384573569) true).map Grid.toRows)
private def box27641_11_gram22_right : Option (Grid 12) := box27641_11_gram22_rightRows.map Grid.ofRows
private theorem box27641_11_gram22_right_eq : splitChild? row27641Orientation.signs box27641_11_gram22_run0 0 0 5 9 (-84878384573569) true = box27641_11_gram22_right := by decide +kernel

private def box27641_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195))).map Grid.toRows)
private def box27641_11_gram23_run0 : Option (Grid 12) := box27641_11_gram23_run0Rows.map Grid.ofRows
private theorem box27641_11_gram23_run0_eq : (box27641_11_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195)) = box27641_11_gram23_run0 := by decide +kernel

private theorem box27641_11_gram23_run : box27641_11_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195) = box27641_11_gram23_run0 :=
  box27641_11_gram23_run0_eq

private def box27641_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram23_run0 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27641_11_gram23_left : Option (Grid 12) := box27641_11_gram23_leftRows.map Grid.ofRows
private theorem box27641_11_gram23_left_eq : splitChild? row27641Orientation.signs box27641_11_gram23_run0 0 0 1 9 (110690392624151) false = box27641_11_gram23_left := by decide +kernel

private def box27641_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram23_run0 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27641_11_gram23_right : Option (Grid 12) := box27641_11_gram23_rightRows.map Grid.ofRows
private theorem box27641_11_gram23_right_eq : splitChild? row27641Orientation.signs box27641_11_gram23_run0 0 0 1 9 (110690392624151) true = box27641_11_gram23_right := by decide +kernel

private def box27641_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram23_left.bind (run row27641Orientation.signs 16 0x7193739897a8a89797a8a9876094a8418641a341403181934391a09180919031))).map Grid.toRows)
private def box27641_11_gram24_run0 : Option (Grid 12) := box27641_11_gram24_run0Rows.map Grid.ofRows
private theorem box27641_11_gram24_run0_eq : (box27641_11_gram23_left.bind (run row27641Orientation.signs 16 0x7193739897a8a89797a8a9876094a8418641a341403181934391a09180919031)) = box27641_11_gram24_run0 := by decide +kernel

private theorem box27641_11_gram24_run : box27641_11_gram23_left.bind (run row27641Orientation.signs 16 0x7193739897a8a89797a8a9876094a8418641a341403181934391a09180919031) = box27641_11_gram24_run0 :=
  box27641_11_gram24_run0_eq

private def box27641_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram24_run0 0 0 5 9 (-94775453601648) false).map Grid.toRows)
private def box27641_11_gram24_left : Option (Grid 12) := box27641_11_gram24_leftRows.map Grid.ofRows
private theorem box27641_11_gram24_left_eq : splitChild? row27641Orientation.signs box27641_11_gram24_run0 0 0 5 9 (-94775453601648) false = box27641_11_gram24_left := by decide +kernel

private def box27641_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram24_run0 0 0 5 9 (-94775453601648) true).map Grid.toRows)
private def box27641_11_gram24_right : Option (Grid 12) := box27641_11_gram24_rightRows.map Grid.ofRows
private theorem box27641_11_gram24_right_eq : splitChild? row27641Orientation.signs box27641_11_gram24_run0 0 0 5 9 (-94775453601648) true = box27641_11_gram24_right := by decide +kernel

private def box27641_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram24_left.bind (run row27641Orientation.signs 25 0x80a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9ba95b895b195a195a09585935091))).map Grid.toRows)
private def box27641_11_gram25_run0 : Option (Grid 12) := box27641_11_gram25_run0Rows.map Grid.ofRows
private theorem box27641_11_gram25_run0_eq : (box27641_11_gram24_left.bind (run row27641Orientation.signs 25 0x80a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9ba95b895b195a195a09585935091)) = box27641_11_gram25_run0 := by decide +kernel

private theorem box27641_11_gram25_run : box27641_11_gram24_left.bind (run row27641Orientation.signs 25 0x80a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9ba95b895b195a195a09585935091) = box27641_11_gram25_run0 :=
  box27641_11_gram25_run0_eq

def box27641_11_gram25 : Tree 12 := .close 25 0x80a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9ba95b895b195a195a09585935091
private theorem box27641_11_gram25_checked : box27641_11_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram25_run (by decide +kernel)

private def box27641_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram24_right.bind (run row27641Orientation.signs 32 0x87608620762070a980a7a087609460727062978176819671a940762071a970a9a087719370627691978171a973987193978171bab7a97398a987719386919781a84173ba71ba86b9b7a9ba95b895b195a1958593))).map Grid.toRows)
private def box27641_11_gram26_run0 : Option (Grid 12) := box27641_11_gram26_run0Rows.map Grid.ofRows
private theorem box27641_11_gram26_run0_eq : (box27641_11_gram24_right.bind (run row27641Orientation.signs 32 0x87608620762070a980a7a087609460727062978176819671a940762071a970a9a087719370627691978171a973987193978171bab7a97398a987719386919781a84173ba71ba86b9b7a9ba95b895b195a1958593)) = box27641_11_gram26_run0 := by decide +kernel

private def box27641_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram26_run0.bind (run row27641Orientation.signs 10 0x87608620762070a980a7a0876094607270629781))).map Grid.toRows)
private def box27641_11_gram26_run32 : Option (Grid 12) := box27641_11_gram26_run32Rows.map Grid.ofRows
private theorem box27641_11_gram26_run32_eq : (box27641_11_gram26_run0.bind (run row27641Orientation.signs 10 0x87608620762070a980a7a0876094607270629781)) = box27641_11_gram26_run32 := by decide +kernel

private theorem box27641_11_gram26_run : box27641_11_gram24_right.bind (run row27641Orientation.signs 42 0x87608620762070a980a7a087609460727062978176819671a940762071a970a9a087719370627691978171a973987193978171bab7a97398a987719386919781a84173ba71ba86b9b7a9ba95b895b195a1958593) = box27641_11_gram26_run32 :=
  run_from_eq row27641Orientation.signs 32 10 0x87608620762070a980a7a087609460727062978176819671a940762071a970a9a087719370627691978171a973987193978171bab7a97398a987719386919781a84173ba71ba86b9b7a9ba95b895b195a1958593 box27641_11_gram26_run0_eq (box27641_11_gram26_run32_eq)

def box27641_11_gram26 : Tree 12 := .close 42 0x87608620762070a980a7a087609460727062978176819671a940762071a970a9a087719370627691978171a973987193978171bab7a97398a987719386919781a84173ba71ba86b9b7a9ba95b895b195a1958593
private theorem box27641_11_gram26_checked : box27641_11_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram26_run (by decide +kernel)

def box27641_11_gram24 : Tree 12 := .split 16 0x7193739897a8a89797a8a9876094a8418641a341403181934391a09180919031 5 9 (-94775453601648) box27641_11_gram25 box27641_11_gram26
private theorem box27641_11_gram24_checked : box27641_11_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram24_run box27641_11_gram24_left_eq box27641_11_gram24_right_eq box27641_11_gram25_checked box27641_11_gram26_checked

private def box27641_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram23_right.bind (run row27641Orientation.signs 22 0x70627681612086b9b8a971a970a997a8a897a987ba9560947193a8414031a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_11_gram27_run0 : Option (Grid 12) := box27641_11_gram27_run0Rows.map Grid.ofRows
private theorem box27641_11_gram27_run0_eq : (box27641_11_gram23_right.bind (run row27641Orientation.signs 22 0x70627681612086b9b8a971a970a997a8a897a987ba9560947193a8414031a1958493819396b14391a0919031)) = box27641_11_gram27_run0 := by decide +kernel

private theorem box27641_11_gram27_run : box27641_11_gram23_right.bind (run row27641Orientation.signs 22 0x70627681612086b9b8a971a970a997a8a897a987ba9560947193a8414031a1958493819396b14391a0919031) = box27641_11_gram27_run0 :=
  box27641_11_gram27_run0_eq

def box27641_11_gram27 : Tree 12 := .close 22 0x70627681612086b9b8a971a970a997a8a897a987ba9560947193a8414031a1958493819396b14391a0919031
private theorem box27641_11_gram27_checked : box27641_11_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram27_run (by decide +kernel)

def box27641_11_gram23 : Tree 12 := .split 3 0x71a575a9a195 1 9 (110690392624151) box27641_11_gram24 box27641_11_gram27
private theorem box27641_11_gram23_checked : box27641_11_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram23_run box27641_11_gram23_left_eq box27641_11_gram23_right_eq box27641_11_gram24_checked box27641_11_gram27_checked

private def box27641_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram22_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a897b895b195a1958593))).map Grid.toRows)
private def box27641_11_gram28_run0 : Option (Grid 12) := box27641_11_gram28_run0Rows.map Grid.ofRows
private theorem box27641_11_gram28_run0_eq : (box27641_11_gram22_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a897b895b195a1958593)) = box27641_11_gram28_run0 := by decide +kernel

private theorem box27641_11_gram28_run : box27641_11_gram22_right.bind (run row27641Orientation.signs 8 0x7398a89797a8a897b895b195a1958593) = box27641_11_gram28_run0 :=
  box27641_11_gram28_run0_eq

private def box27641_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram28_run0 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27641_11_gram28_left : Option (Grid 12) := box27641_11_gram28_leftRows.map Grid.ofRows
private theorem box27641_11_gram28_left_eq : splitChild? row27641Orientation.signs box27641_11_gram28_run0 0 0 1 9 (110690392624151) false = box27641_11_gram28_left := by decide +kernel

private def box27641_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram28_run0 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27641_11_gram28_right : Option (Grid 12) := box27641_11_gram28_rightRows.map Grid.ofRows
private theorem box27641_11_gram28_right_eq : splitChild? row27641Orientation.signs box27641_11_gram28_run0 0 0 1 9 (110690392624151) true = box27641_11_gram28_right := by decide +kernel

private def box27641_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram28_left.bind (run row27641Orientation.signs 32 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a5719386b1869186b997a87598b895609485918091a841403181934391a0919031))).map Grid.toRows)
private def box27641_11_gram29_run0 : Option (Grid 12) := box27641_11_gram29_run0Rows.map Grid.ofRows
private theorem box27641_11_gram29_run0_eq : (box27641_11_gram28_left.bind (run row27641Orientation.signs 32 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a5719386b1869186b997a87598b895609485918091a841403181934391a0919031)) = box27641_11_gram29_run0 := by decide +kernel

private def box27641_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram29_run0.bind (run row27641Orientation.signs 32 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a571939781))).map Grid.toRows)
private def box27641_11_gram29_run32 : Option (Grid 12) := box27641_11_gram29_run32Rows.map Grid.ofRows
private theorem box27641_11_gram29_run32_eq : (box27641_11_gram29_run0.bind (run row27641Orientation.signs 32 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a571939781)) = box27641_11_gram29_run32 := by decide +kernel

private def box27641_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram29_run32.bind (run row27641Orientation.signs 6 0x7064607270627681867174a0))).map Grid.toRows)
private def box27641_11_gram29_run64 : Option (Grid 12) := box27641_11_gram29_run64Rows.map Grid.ofRows
private theorem box27641_11_gram29_run64_eq : (box27641_11_gram29_run32.bind (run row27641Orientation.signs 6 0x7064607270627681867174a0)) = box27641_11_gram29_run64 := by decide +kernel

private theorem box27641_11_gram29_run : box27641_11_gram28_left.bind (run row27641Orientation.signs 70 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a5719386b1869186b997a87598b895609485918091a841403181934391a0919031) = box27641_11_gram29_run64 :=
  run_from_eq row27641Orientation.signs 32 38 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a5719386b1869186b997a87598b895609485918091a841403181934391a0919031 box27641_11_gram29_run0_eq (run_from_eq row27641Orientation.signs 32 6 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a571939781 box27641_11_gram29_run32_eq (box27641_11_gram29_run64_eq))

def box27641_11_gram29 : Tree 12 := .close 70 0x7064607270627681867174a07490762071a970a9a08770629781768171a9a18771a571939781a84175a97398a897a18771a57193978175a97398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a57193978175a9739871939781739871a5719386b1869186b997a87598b895609485918091a841403181934391a0919031
private theorem box27641_11_gram29_checked : box27641_11_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram29_run (by decide +kernel)

private def box27641_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram28_right.bind (run row27641Orientation.signs 32 0x90646072968176818671864176217620612071a970a997a8a897a08771a560947193706286919641612075a970a997a8a98760948091a84140317621216086b9a195609484938193719396b14391a0919031))).map Grid.toRows)
private def box27641_11_gram30_run0 : Option (Grid 12) := box27641_11_gram30_run0Rows.map Grid.ofRows
private theorem box27641_11_gram30_run0_eq : (box27641_11_gram28_right.bind (run row27641Orientation.signs 32 0x90646072968176818671864176217620612071a970a997a8a897a08771a560947193706286919641612075a970a997a8a98760948091a84140317621216086b9a195609484938193719396b14391a0919031)) = box27641_11_gram30_run0 := by decide +kernel

private def box27641_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram30_run0.bind (run row27641Orientation.signs 9 0x906460729681768186718641762176206120))).map Grid.toRows)
private def box27641_11_gram30_run32 : Option (Grid 12) := box27641_11_gram30_run32Rows.map Grid.ofRows
private theorem box27641_11_gram30_run32_eq : (box27641_11_gram30_run0.bind (run row27641Orientation.signs 9 0x906460729681768186718641762176206120)) = box27641_11_gram30_run32 := by decide +kernel

private theorem box27641_11_gram30_run : box27641_11_gram28_right.bind (run row27641Orientation.signs 41 0x90646072968176818671864176217620612071a970a997a8a897a08771a560947193706286919641612075a970a997a8a98760948091a84140317621216086b9a195609484938193719396b14391a0919031) = box27641_11_gram30_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x90646072968176818671864176217620612071a970a997a8a897a08771a560947193706286919641612075a970a997a8a98760948091a84140317621216086b9a195609484938193719396b14391a0919031 box27641_11_gram30_run0_eq (box27641_11_gram30_run32_eq)

def box27641_11_gram30 : Tree 12 := .close 41 0x90646072968176818671864176217620612071a970a997a8a897a08771a560947193706286919641612075a970a997a8a98760948091a84140317621216086b9a195609484938193719396b14391a0919031
private theorem box27641_11_gram30_checked : box27641_11_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram30_run (by decide +kernel)

def box27641_11_gram28 : Tree 12 := .split 8 0x7398a89797a8a897b895b195a1958593 1 9 (110690392624151) box27641_11_gram29 box27641_11_gram30
private theorem box27641_11_gram28_checked : box27641_11_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram28_run box27641_11_gram28_left_eq box27641_11_gram28_right_eq box27641_11_gram29_checked box27641_11_gram30_checked

def box27641_11_gram22 : Tree 12 := .split 9 0x7183739897a8a051a841a195819396b15091 5 9 (-84878384573569) box27641_11_gram23 box27641_11_gram28
private theorem box27641_11_gram22_checked : box27641_11_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram22_run box27641_11_gram22_left_eq box27641_11_gram22_right_eq box27641_11_gram23_checked box27641_11_gram28_checked

def box27641_11_gram10 : Tree 12 := .split 1 0x75a9 1 9 (91906655816543) box27641_11_gram11 box27641_11_gram22
private theorem box27641_11_gram10_checked : box27641_11_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram10_run box27641_11_gram10_left_eq box27641_11_gram10_right_eq box27641_11_gram11_checked box27641_11_gram22_checked

private theorem box27641_11_gram31_run : box27641_11_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_11_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_11_gram9_right

private def box27641_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram9_right 0 0 1 9 (91906655816543) false).map Grid.toRows)
private def box27641_11_gram31_left : Option (Grid 12) := box27641_11_gram31_leftRows.map Grid.ofRows
private theorem box27641_11_gram31_left_eq : splitChild? row27641Orientation.signs box27641_11_gram9_right 0 0 1 9 (91906655816543) false = box27641_11_gram31_left := by decide +kernel

private def box27641_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram9_right 0 0 1 9 (91906655816543) true).map Grid.toRows)
private def box27641_11_gram31_right : Option (Grid 12) := box27641_11_gram31_rightRows.map Grid.ofRows
private theorem box27641_11_gram31_right_eq : splitChild? row27641Orientation.signs box27641_11_gram9_right 0 0 1 9 (91906655816543) true = box27641_11_gram31_right := by decide +kernel

private def box27641_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram31_left.bind (run row27641Orientation.signs 17 0x619565a491a461a4a194a96496a1a691a6515490a195a19465915091409196419041))).map Grid.toRows)
private def box27641_11_gram32_run0 : Option (Grid 12) := box27641_11_gram32_run0Rows.map Grid.ofRows
private theorem box27641_11_gram32_run0_eq : (box27641_11_gram31_left.bind (run row27641Orientation.signs 17 0x619565a491a461a4a194a96496a1a691a6515490a195a19465915091409196419041)) = box27641_11_gram32_run0 := by decide +kernel

private theorem box27641_11_gram32_run : box27641_11_gram31_left.bind (run row27641Orientation.signs 17 0x619565a491a461a4a194a96496a1a691a6515490a195a19465915091409196419041) = box27641_11_gram32_run0 :=
  box27641_11_gram32_run0_eq

def box27641_11_gram32 : Tree 12 := .close 17 0x619565a491a461a4a194a96496a1a691a6515490a195a19465915091409196419041
private theorem box27641_11_gram32_checked : box27641_11_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram32_run (by decide +kernel)

private def box27641_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram31_right.bind (run row27641Orientation.signs 14 0x7183739897a8a89797a85061a841a3416094819396b1549143919031))).map Grid.toRows)
private def box27641_11_gram33_run0 : Option (Grid 12) := box27641_11_gram33_run0Rows.map Grid.ofRows
private theorem box27641_11_gram33_run0_eq : (box27641_11_gram31_right.bind (run row27641Orientation.signs 14 0x7183739897a8a89797a85061a841a3416094819396b1549143919031)) = box27641_11_gram33_run0 := by decide +kernel

private theorem box27641_11_gram33_run : box27641_11_gram31_right.bind (run row27641Orientation.signs 14 0x7183739897a8a89797a85061a841a3416094819396b1549143919031) = box27641_11_gram33_run0 :=
  box27641_11_gram33_run0_eq

private def box27641_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram33_run0 0 0 5 9 (-45290108461255) false).map Grid.toRows)
private def box27641_11_gram33_left : Option (Grid 12) := box27641_11_gram33_leftRows.map Grid.ofRows
private theorem box27641_11_gram33_left_eq : splitChild? row27641Orientation.signs box27641_11_gram33_run0 0 0 5 9 (-45290108461255) false = box27641_11_gram33_left := by decide +kernel

private def box27641_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram33_run0 0 0 5 9 (-45290108461255) true).map Grid.toRows)
private def box27641_11_gram33_right : Option (Grid 12) := box27641_11_gram33_rightRows.map Grid.ofRows
private theorem box27641_11_gram33_right_eq : splitChild? row27641Orientation.signs box27641_11_gram33_run0 0 0 5 9 (-45290108461255) true = box27641_11_gram33_right := by decide +kernel

private def box27641_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram33_left.bind (run row27641Orientation.signs 11 0x7598739897a886b1a051a84186b9b895b195a1958593))).map Grid.toRows)
private def box27641_11_gram34_run0 : Option (Grid 12) := box27641_11_gram34_run0Rows.map Grid.ofRows
private theorem box27641_11_gram34_run0_eq : (box27641_11_gram33_left.bind (run row27641Orientation.signs 11 0x7598739897a886b1a051a84186b9b895b195a1958593)) = box27641_11_gram34_run0 := by decide +kernel

private theorem box27641_11_gram34_run : box27641_11_gram33_left.bind (run row27641Orientation.signs 11 0x7598739897a886b1a051a84186b9b895b195a1958593) = box27641_11_gram34_run0 :=
  box27641_11_gram34_run0_eq

private def box27641_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram34_run0 0 0 1 9 (110690392624151) false).map Grid.toRows)
private def box27641_11_gram34_left : Option (Grid 12) := box27641_11_gram34_leftRows.map Grid.ofRows
private theorem box27641_11_gram34_left_eq : splitChild? row27641Orientation.signs box27641_11_gram34_run0 0 0 1 9 (110690392624151) false = box27641_11_gram34_left := by decide +kernel

private def box27641_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram34_run0 0 0 1 9 (110690392624151) true).map Grid.toRows)
private def box27641_11_gram34_right : Option (Grid 12) := box27641_11_gram34_rightRows.map Grid.ofRows
private theorem box27641_11_gram34_right_eq : splitChild? row27641Orientation.signs box27641_11_gram34_run0 0 0 1 9 (110690392624151) true = box27641_11_gram34_right := by decide +kernel

private def box27641_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram34_left.bind (run row27641Orientation.signs 29 0x70627681612086b970a9a08771a5b89570956094965471937062549180919781768140315490759871a5a195a095819386918591439150919031))).map Grid.toRows)
private def box27641_11_gram35_run0 : Option (Grid 12) := box27641_11_gram35_run0Rows.map Grid.ofRows
private theorem box27641_11_gram35_run0_eq : (box27641_11_gram34_left.bind (run row27641Orientation.signs 29 0x70627681612086b970a9a08771a5b89570956094965471937062549180919781768140315490759871a5a195a095819386918591439150919031)) = box27641_11_gram35_run0 := by decide +kernel

private theorem box27641_11_gram35_run : box27641_11_gram34_left.bind (run row27641Orientation.signs 29 0x70627681612086b970a9a08771a5b89570956094965471937062549180919781768140315490759871a5a195a095819386918591439150919031) = box27641_11_gram35_run0 :=
  box27641_11_gram35_run0_eq

def box27641_11_gram35 : Tree 12 := .close 29 0x70627681612086b970a9a08771a5b89570956094965471937062549180919781768140315490759871a5a195a095819386918591439150919031
private theorem box27641_11_gram35_checked : box27641_11_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram35_run (by decide +kernel)

private def box27641_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram34_right.bind (run row27641Orientation.signs 32 0x80a7a897a0877062a091978176817081a841a18771a5a195719386b18691612075a975987398a987b8956094859180919781a841403171a5b195a19584938193719396b143919031))).map Grid.toRows)
private def box27641_11_gram36_run0 : Option (Grid 12) := box27641_11_gram36_run0Rows.map Grid.ofRows
private theorem box27641_11_gram36_run0_eq : (box27641_11_gram34_right.bind (run row27641Orientation.signs 32 0x80a7a897a0877062a091978176817081a841a18771a5a195719386b18691612075a975987398a987b8956094859180919781a841403171a5b195a19584938193719396b143919031)) = box27641_11_gram36_run0 := by decide +kernel

private def box27641_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram36_run0.bind (run row27641Orientation.signs 4 0x80a7a897a0877062))).map Grid.toRows)
private def box27641_11_gram36_run32 : Option (Grid 12) := box27641_11_gram36_run32Rows.map Grid.ofRows
private theorem box27641_11_gram36_run32_eq : (box27641_11_gram36_run0.bind (run row27641Orientation.signs 4 0x80a7a897a0877062)) = box27641_11_gram36_run32 := by decide +kernel

private theorem box27641_11_gram36_run : box27641_11_gram34_right.bind (run row27641Orientation.signs 36 0x80a7a897a0877062a091978176817081a841a18771a5a195719386b18691612075a975987398a987b8956094859180919781a841403171a5b195a19584938193719396b143919031) = box27641_11_gram36_run32 :=
  run_from_eq row27641Orientation.signs 32 4 0x80a7a897a0877062a091978176817081a841a18771a5a195719386b18691612075a975987398a987b8956094859180919781a841403171a5b195a19584938193719396b143919031 box27641_11_gram36_run0_eq (box27641_11_gram36_run32_eq)

def box27641_11_gram36 : Tree 12 := .close 36 0x80a7a897a0877062a091978176817081a841a18771a5a195719386b18691612075a975987398a987b8956094859180919781a841403171a5b195a19584938193719396b143919031
private theorem box27641_11_gram36_checked : box27641_11_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram36_run (by decide +kernel)

def box27641_11_gram34 : Tree 12 := .split 11 0x7598739897a886b1a051a84186b9b895b195a1958593 1 9 (110690392624151) box27641_11_gram35 box27641_11_gram36
private theorem box27641_11_gram34_checked : box27641_11_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram34_run box27641_11_gram34_left_eq box27641_11_gram34_right_eq box27641_11_gram35_checked box27641_11_gram36_checked

private def box27641_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram33_right.bind (run row27641Orientation.signs 32 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a571a5a895a39596b46184718386a1869197818541534186b975987398a89796b571a5b895b49565a4a6915491a6518541549085b997a87598a895a19585935091))).map Grid.toRows)
private def box27641_11_gram37_run0 : Option (Grid 12) := box27641_11_gram37_run0Rows.map Grid.ofRows
private theorem box27641_11_gram37_run0_eq : (box27641_11_gram33_right.bind (run row27641Orientation.signs 32 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a571a5a895a39596b46184718386a1869197818541534186b975987398a89796b571a5b895b49565a4a6915491a6518541549085b997a87598a895a19585935091)) = box27641_11_gram37_run0 := by decide +kernel

private def box27641_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram37_run0.bind (run row27641Orientation.signs 26 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a5))).map Grid.toRows)
private def box27641_11_gram37_run32 : Option (Grid 12) := box27641_11_gram37_run32Rows.map Grid.ofRows
private theorem box27641_11_gram37_run32_eq : (box27641_11_gram37_run0.bind (run row27641Orientation.signs 26 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a5)) = box27641_11_gram37_run32 := by decide +kernel

private theorem box27641_11_gram37_run : box27641_11_gram33_right.bind (run row27641Orientation.signs 58 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a571a5a895a39596b46184718386a1869197818541534186b975987398a89796b571a5b895b49565a4a6915491a6518541549085b997a87598a895a19585935091) = box27641_11_gram37_run32 :=
  run_from_eq row27641Orientation.signs 32 26 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a571a5a895a39596b46184718386a1869197818541534186b975987398a89796b571a5b895b49565a4a6915491a6518541549085b997a87598a895a19585935091 box27641_11_gram37_run0_eq (box27641_11_gram37_run32_eq)

def box27641_11_gram37 : Tree 12 := .close 58 0xa17575a3759371939753534175a97398a38797a573a571a5a895a395a195a194a9649781a681546175a975987398a897a38773a571a5a895a39596b46184718386a1869197818541534186b975987398a89796b571a5b895b49565a4a6915491a6518541549085b997a87598a895a19585935091
private theorem box27641_11_gram37_checked : box27641_11_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram37_run (by decide +kernel)

def box27641_11_gram33 : Tree 12 := .split 14 0x7183739897a8a89797a85061a841a3416094819396b1549143919031 5 9 (-45290108461255) box27641_11_gram34 box27641_11_gram37
private theorem box27641_11_gram33_checked : box27641_11_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram33_run box27641_11_gram33_left_eq box27641_11_gram33_right_eq box27641_11_gram34_checked box27641_11_gram37_checked

def box27641_11_gram31 : Tree 12 := .split 0 0x0 1 9 (91906655816543) box27641_11_gram32 box27641_11_gram33
private theorem box27641_11_gram31_checked : box27641_11_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram31_run box27641_11_gram31_left_eq box27641_11_gram31_right_eq box27641_11_gram32_checked box27641_11_gram33_checked

def box27641_11_gram9 : Tree 12 := .split 3 0x8531a1948193 5 9 (-65084246517412) box27641_11_gram10 box27641_11_gram31
theorem box27641_11_gram9_checked : box27641_11_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram9_run box27641_11_gram9_left_eq box27641_11_gram9_right_eq box27641_11_gram10_checked box27641_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
