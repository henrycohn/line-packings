module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.Bounds

/-! # Gram checks for row 27641 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194))).map Grid.toRows)
private def box27641_12_gram9_run0 : Option (Grid 12) := box27641_12_gram9_run0Rows.map Grid.ofRows
private theorem box27641_12_gram9_run0_eq : (box27641_12_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194)) = box27641_12_gram9_run0 := by decide +kernel

private theorem box27641_12_gram9_run : box27641_12_gram8_left.bind (run row27641Orientation.signs 2 0x8531a194) = box27641_12_gram9_run0 :=
  box27641_12_gram9_run0_eq

private def box27641_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram9_run0 0 0 5 9 (-65679242456895) false).map Grid.toRows)
private def box27641_12_gram9_left : Option (Grid 12) := box27641_12_gram9_leftRows.map Grid.ofRows
private theorem box27641_12_gram9_left_eq : splitChild? row27641Orientation.signs box27641_12_gram9_run0 0 0 5 9 (-65679242456895) false = box27641_12_gram9_left := by decide +kernel

private def box27641_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram9_run0 0 0 5 9 (-65679242456895) true).map Grid.toRows)
private def box27641_12_gram9_right : Option (Grid 12) := box27641_12_gram9_rightRows.map Grid.ofRows
private theorem box27641_12_gram9_right_eq : splitChild? row27641Orientation.signs box27641_12_gram9_run0 0 0 5 9 (-65679242456895) true = box27641_12_gram9_right := by decide +kernel

private def box27641_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram9_left.bind (run row27641Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box27641_12_gram10_run0 : Option (Grid 12) := box27641_12_gram10_run0Rows.map Grid.ofRows
private theorem box27641_12_gram10_run0_eq : (box27641_12_gram9_left.bind (run row27641Orientation.signs 1 0x85a9)) = box27641_12_gram10_run0 := by decide +kernel

private theorem box27641_12_gram10_run : box27641_12_gram9_left.bind (run row27641Orientation.signs 1 0x85a9) = box27641_12_gram10_run0 :=
  box27641_12_gram10_run0_eq

private def box27641_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram10_run0 0 0 1 9 (92357034943677) false).map Grid.toRows)
private def box27641_12_gram10_left : Option (Grid 12) := box27641_12_gram10_leftRows.map Grid.ofRows
private theorem box27641_12_gram10_left_eq : splitChild? row27641Orientation.signs box27641_12_gram10_run0 0 0 1 9 (92357034943677) false = box27641_12_gram10_left := by decide +kernel

private def box27641_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram10_run0 0 0 1 9 (92357034943677) true).map Grid.toRows)
private def box27641_12_gram10_right : Option (Grid 12) := box27641_12_gram10_rightRows.map Grid.ofRows
private theorem box27641_12_gram10_right_eq : splitChild? row27641Orientation.signs box27641_12_gram10_run0 0 0 1 9 (92357034943677) true = box27641_12_gram10_right := by decide +kernel

private def box27641_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram10_left.bind (run row27641Orientation.signs 8 0x86b9b8a9a051a84165b9a19443919641))).map Grid.toRows)
private def box27641_12_gram11_run0 : Option (Grid 12) := box27641_12_gram11_run0Rows.map Grid.ofRows
private theorem box27641_12_gram11_run0_eq : (box27641_12_gram10_left.bind (run row27641Orientation.signs 8 0x86b9b8a9a051a84165b9a19443919641)) = box27641_12_gram11_run0 := by decide +kernel

private theorem box27641_12_gram11_run : box27641_12_gram10_left.bind (run row27641Orientation.signs 8 0x86b9b8a9a051a84165b9a19443919641) = box27641_12_gram11_run0 :=
  box27641_12_gram11_run0_eq

private def box27641_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram11_run0 0 0 5 9 (-85224782943114) false).map Grid.toRows)
private def box27641_12_gram11_left : Option (Grid 12) := box27641_12_gram11_leftRows.map Grid.ofRows
private theorem box27641_12_gram11_left_eq : splitChild? row27641Orientation.signs box27641_12_gram11_run0 0 0 5 9 (-85224782943114) false = box27641_12_gram11_left := by decide +kernel

private def box27641_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram11_run0 0 0 5 9 (-85224782943114) true).map Grid.toRows)
private def box27641_12_gram11_right : Option (Grid 12) := box27641_12_gram11_rightRows.map Grid.ofRows
private theorem box27641_12_gram11_right_eq : splitChild? row27641Orientation.signs box27641_12_gram11_run0 0 0 5 9 (-85224782943114) true = box27641_12_gram11_right := by decide +kernel

private def box27641_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram11_left.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_12_gram12_run0 : Option (Grid 12) := box27641_12_gram12_run0Rows.map Grid.ofRows
private theorem box27641_12_gram12_run0_eq : (box27641_12_gram11_left.bind (run row27641Orientation.signs 1 0x8593)) = box27641_12_gram12_run0 := by decide +kernel

private theorem box27641_12_gram12_run : box27641_12_gram11_left.bind (run row27641Orientation.signs 1 0x8593) = box27641_12_gram12_run0 :=
  box27641_12_gram12_run0_eq

private def box27641_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram12_run0 0 0 1 9 (74575880914910) false).map Grid.toRows)
private def box27641_12_gram12_left : Option (Grid 12) := box27641_12_gram12_leftRows.map Grid.ofRows
private theorem box27641_12_gram12_left_eq : splitChild? row27641Orientation.signs box27641_12_gram12_run0 0 0 1 9 (74575880914910) false = box27641_12_gram12_left := by decide +kernel

private def box27641_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram12_run0 0 0 1 9 (74575880914910) true).map Grid.toRows)
private def box27641_12_gram12_right : Option (Grid 12) := box27641_12_gram12_rightRows.map Grid.ofRows
private theorem box27641_12_gram12_right_eq : splitChild? row27641Orientation.signs box27641_12_gram12_run0 0 0 1 9 (74575880914910) true = box27641_12_gram12_right := by decide +kernel

private def box27641_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram12_left.bind (run row27641Orientation.signs 32 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394a194609496849184a964865465b38493a653a69186918591549153914391b2616051a3412160612054106394a194819460949184849343915091409196419041))).map Grid.toRows)
private def box27641_12_gram13_run0 : Option (Grid 12) := box27641_12_gram13_run0Rows.map Grid.ofRows
private theorem box27641_12_gram13_run0_eq : (box27641_12_gram12_left.bind (run row27641Orientation.signs 32 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394a194609496849184a964865465b38493a653a69186918591549153914391b2616051a3412160612054106394a194819460949184849343915091409196419041)) = box27641_12_gram13_run0 := by decide +kernel

private def box27641_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram13_run0.bind (run row27641Orientation.signs 26 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394))).map Grid.toRows)
private def box27641_12_gram13_run32 : Option (Grid 12) := box27641_12_gram13_run32Rows.map Grid.ofRows
private theorem box27641_12_gram13_run32_eq : (box27641_12_gram13_run0.bind (run row27641Orientation.signs 26 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394)) = box27641_12_gram13_run32 := by decide +kernel

private theorem box27641_12_gram13_run : box27641_12_gram12_left.bind (run row27641Orientation.signs 58 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394a194609496849184a964865465b38493a653a69186918591549153914391b2616051a3412160612054106394a194819460949184849343915091409196419041) = box27641_12_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 26 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394a194609496849184a964865465b38493a653a69186918591549153914391b2616051a3412160612054106394a194819460949184849343915091409196419041 box27641_12_gram13_run0_eq (box27641_12_gram13_run32_eq)

def box27641_12_gram13 : Tree 12 := .close 58 0x20a9a287a087a964a054a65392537062a69154915391a291a091809150919261826152613261a841a34121606120321092b66394a194609496849184a964865465b38493a653a69186918591549153914391b2616051a3412160612054106394a194819460949184849343915091409196419041
private theorem box27641_12_gram13_checked : box27641_12_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram13_run (by decide +kernel)

private def box27641_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram12_right.bind (run row27641Orientation.signs 11 0x50a997a860948491a09180914031a195639481939031))).map Grid.toRows)
private def box27641_12_gram14_run0 : Option (Grid 12) := box27641_12_gram14_run0Rows.map Grid.ofRows
private theorem box27641_12_gram14_run0_eq : (box27641_12_gram12_right.bind (run row27641Orientation.signs 11 0x50a997a860948491a09180914031a195639481939031)) = box27641_12_gram14_run0 := by decide +kernel

private theorem box27641_12_gram14_run : box27641_12_gram12_right.bind (run row27641Orientation.signs 11 0x50a997a860948491a09180914031a195639481939031) = box27641_12_gram14_run0 :=
  box27641_12_gram14_run0_eq

private def box27641_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram14_run0 0 0 5 9 (-94997553186223) false).map Grid.toRows)
private def box27641_12_gram14_left : Option (Grid 12) := box27641_12_gram14_leftRows.map Grid.ofRows
private theorem box27641_12_gram14_left_eq : splitChild? row27641Orientation.signs box27641_12_gram14_run0 0 0 5 9 (-94997553186223) false = box27641_12_gram14_left := by decide +kernel

private def box27641_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram14_run0 0 0 5 9 (-94997553186223) true).map Grid.toRows)
private def box27641_12_gram14_right : Option (Grid 12) := box27641_12_gram14_rightRows.map Grid.ofRows
private theorem box27641_12_gram14_right_eq : splitChild? row27641Orientation.signs box27641_12_gram14_run0 0 0 5 9 (-94997553186223) true = box27641_12_gram14_right := by decide +kernel

private def box27641_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram14_left.bind (run row27641Orientation.signs 6 0x97a871a5a84175a9a9b5a195))).map Grid.toRows)
private def box27641_12_gram15_run0 : Option (Grid 12) := box27641_12_gram15_run0Rows.map Grid.ofRows
private theorem box27641_12_gram15_run0_eq : (box27641_12_gram14_left.bind (run row27641Orientation.signs 6 0x97a871a5a84175a9a9b5a195)) = box27641_12_gram15_run0 := by decide +kernel

private theorem box27641_12_gram15_run : box27641_12_gram14_left.bind (run row27641Orientation.signs 6 0x97a871a5a84175a9a9b5a195) = box27641_12_gram15_run0 :=
  box27641_12_gram15_run0_eq

private def box27641_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram15_run0 0 0 1 9 (83466457929293) false).map Grid.toRows)
private def box27641_12_gram15_left : Option (Grid 12) := box27641_12_gram15_leftRows.map Grid.ofRows
private theorem box27641_12_gram15_left_eq : splitChild? row27641Orientation.signs box27641_12_gram15_run0 0 0 1 9 (83466457929293) false = box27641_12_gram15_left := by decide +kernel

private def box27641_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram15_run0 0 0 1 9 (83466457929293) true).map Grid.toRows)
private def box27641_12_gram15_right : Option (Grid 12) := box27641_12_gram15_rightRows.map Grid.ofRows
private theorem box27641_12_gram15_right_eq : splitChild? row27641Orientation.signs box27641_12_gram15_run0 0 0 1 9 (83466457929293) true = box27641_12_gram15_right := by decide +kernel

private def box27641_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram15_left.bind (run row27641Orientation.signs 32 0x706276817190612097a870a8a897a087609496548654706286918591549180917681a841612070a96094865454938193869185918491549153914391a09196419031))).map Grid.toRows)
private def box27641_12_gram16_run0 : Option (Grid 12) := box27641_12_gram16_run0Rows.map Grid.ofRows
private theorem box27641_12_gram16_run0_eq : (box27641_12_gram15_left.bind (run row27641Orientation.signs 32 0x706276817190612097a870a8a897a087609496548654706286918591549180917681a841612070a96094865454938193869185918491549153914391a09196419031)) = box27641_12_gram16_run0 := by decide +kernel

private def box27641_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram16_run0.bind (run row27641Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27641_12_gram16_run32 : Option (Grid 12) := box27641_12_gram16_run32Rows.map Grid.ofRows
private theorem box27641_12_gram16_run32_eq : (box27641_12_gram16_run0.bind (run row27641Orientation.signs 1 0x7062)) = box27641_12_gram16_run32 := by decide +kernel

private theorem box27641_12_gram16_run : box27641_12_gram15_left.bind (run row27641Orientation.signs 33 0x706276817190612097a870a8a897a087609496548654706286918591549180917681a841612070a96094865454938193869185918491549153914391a09196419031) = box27641_12_gram16_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x706276817190612097a870a8a897a087609496548654706286918591549180917681a841612070a96094865454938193869185918491549153914391a09196419031 box27641_12_gram16_run0_eq (box27641_12_gram16_run32_eq)

def box27641_12_gram16 : Tree 12 := .close 33 0x706276817190612097a870a8a897a087609496548654706286918591549180917681a841612070a96094865454938193869185918491549153914391a09196419031
private theorem box27641_12_gram16_checked : box27641_12_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram16_run (by decide +kernel)

private def box27641_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram15_right.bind (run row27641Orientation.signs 29 0x7062768186717620612071a997a870a8a897a987609496548654869185915491a0918091a8418590549070a9a195a09581938091509140919031))).map Grid.toRows)
private def box27641_12_gram17_run0 : Option (Grid 12) := box27641_12_gram17_run0Rows.map Grid.ofRows
private theorem box27641_12_gram17_run0_eq : (box27641_12_gram15_right.bind (run row27641Orientation.signs 29 0x7062768186717620612071a997a870a8a897a987609496548654869185915491a0918091a8418590549070a9a195a09581938091509140919031)) = box27641_12_gram17_run0 := by decide +kernel

private theorem box27641_12_gram17_run : box27641_12_gram15_right.bind (run row27641Orientation.signs 29 0x7062768186717620612071a997a870a8a897a987609496548654869185915491a0918091a8418590549070a9a195a09581938091509140919031) = box27641_12_gram17_run0 :=
  box27641_12_gram17_run0_eq

def box27641_12_gram17 : Tree 12 := .close 29 0x7062768186717620612071a997a870a8a897a987609496548654869185915491a0918091a8418590549070a9a195a09581938091509140919031
private theorem box27641_12_gram17_checked : box27641_12_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram17_run (by decide +kernel)

def box27641_12_gram15 : Tree 12 := .split 6 0x97a871a5a84175a9a9b5a195 1 9 (83466457929293) box27641_12_gram16 box27641_12_gram17
private theorem box27641_12_gram15_checked : box27641_12_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram15_run box27641_12_gram15_left_eq box27641_12_gram15_right_eq box27641_12_gram16_checked box27641_12_gram17_checked

private def box27641_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram14_right.bind (run row27641Orientation.signs 28 0xa087a09570627681a841a1907190a940a897a087706286917681612097a871a560949654865486915491a84154909650759865b385915091))).map Grid.toRows)
private def box27641_12_gram18_run0 : Option (Grid 12) := box27641_12_gram18_run0Rows.map Grid.ofRows
private theorem box27641_12_gram18_run0_eq : (box27641_12_gram14_right.bind (run row27641Orientation.signs 28 0xa087a09570627681a841a1907190a940a897a087706286917681612097a871a560949654865486915491a84154909650759865b385915091)) = box27641_12_gram18_run0 := by decide +kernel

private theorem box27641_12_gram18_run : box27641_12_gram14_right.bind (run row27641Orientation.signs 28 0xa087a09570627681a841a1907190a940a897a087706286917681612097a871a560949654865486915491a84154909650759865b385915091) = box27641_12_gram18_run0 :=
  box27641_12_gram18_run0_eq

def box27641_12_gram18 : Tree 12 := .close 28 0xa087a09570627681a841a1907190a940a897a087706286917681612097a871a560949654865486915491a84154909650759865b385915091
private theorem box27641_12_gram18_checked : box27641_12_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram18_run (by decide +kernel)

def box27641_12_gram14 : Tree 12 := .split 11 0x50a997a860948491a09180914031a195639481939031 5 9 (-94997553186223) box27641_12_gram15 box27641_12_gram18
private theorem box27641_12_gram14_checked : box27641_12_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram14_run box27641_12_gram14_left_eq box27641_12_gram14_right_eq box27641_12_gram15_checked box27641_12_gram18_checked

def box27641_12_gram12 : Tree 12 := .split 1 0x8593 1 9 (74575880914910) box27641_12_gram13 box27641_12_gram14
private theorem box27641_12_gram12_checked : box27641_12_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram12_run box27641_12_gram12_left_eq box27641_12_gram12_right_eq box27641_12_gram13_checked box27641_12_gram14_checked

private def box27641_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram11_right.bind (run row27641Orientation.signs 4 0x7398639497a8a195))).map Grid.toRows)
private def box27641_12_gram19_run0 : Option (Grid 12) := box27641_12_gram19_run0Rows.map Grid.ofRows
private theorem box27641_12_gram19_run0_eq : (box27641_12_gram11_right.bind (run row27641Orientation.signs 4 0x7398639497a8a195)) = box27641_12_gram19_run0 := by decide +kernel

private theorem box27641_12_gram19_run : box27641_12_gram11_right.bind (run row27641Orientation.signs 4 0x7398639497a8a195) = box27641_12_gram19_run0 :=
  box27641_12_gram19_run0_eq

private def box27641_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram19_run0 0 0 1 9 (74575880914910) false).map Grid.toRows)
private def box27641_12_gram19_left : Option (Grid 12) := box27641_12_gram19_leftRows.map Grid.ofRows
private theorem box27641_12_gram19_left_eq : splitChild? row27641Orientation.signs box27641_12_gram19_run0 0 0 1 9 (74575880914910) false = box27641_12_gram19_left := by decide +kernel

private def box27641_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram19_run0 0 0 1 9 (74575880914910) true).map Grid.toRows)
private def box27641_12_gram19_right : Option (Grid 12) := box27641_12_gram19_rightRows.map Grid.ofRows
private theorem box27641_12_gram19_right_eq : splitChild? row27641Orientation.signs box27641_12_gram19_run0 0 0 1 9 (74575880914910) true = box27641_12_gram19_right := by decide +kernel

private def box27641_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram19_left.bind (run row27641Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041))).map Grid.toRows)
private def box27641_12_gram20_run0 : Option (Grid 12) := box27641_12_gram20_run0Rows.map Grid.ofRows
private theorem box27641_12_gram20_run0_eq : (box27641_12_gram19_left.bind (run row27641Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041)) = box27641_12_gram20_run0 := by decide +kernel

private theorem box27641_12_gram20_run : box27641_12_gram19_left.bind (run row27641Orientation.signs 12 0x10b5b195b095b16565b3b093659163915391509196419041) = box27641_12_gram20_run0 :=
  box27641_12_gram20_run0_eq

def box27641_12_gram20 : Tree 12 := .close 12 0x10b5b195b095b16565b3b093659163915391509196419041
private theorem box27641_12_gram20_checked : box27641_12_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram20_run (by decide +kernel)

private def box27641_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram19_right.bind (run row27641Orientation.signs 32 0xa087a0957095a964706297817681a651612071a56094965486547183a69186918591849154918091a8414031549086b97598b895859381935391a09150919031))).map Grid.toRows)
private def box27641_12_gram21_run0 : Option (Grid 12) := box27641_12_gram21_run0Rows.map Grid.ofRows
private theorem box27641_12_gram21_run0_eq : (box27641_12_gram19_right.bind (run row27641Orientation.signs 32 0xa087a0957095a964706297817681a651612071a56094965486547183a69186918591849154918091a8414031549086b97598b895859381935391a09150919031)) = box27641_12_gram21_run0 := by decide +kernel

private theorem box27641_12_gram21_run : box27641_12_gram19_right.bind (run row27641Orientation.signs 32 0xa087a0957095a964706297817681a651612071a56094965486547183a69186918591849154918091a8414031549086b97598b895859381935391a09150919031) = box27641_12_gram21_run0 :=
  box27641_12_gram21_run0_eq

def box27641_12_gram21 : Tree 12 := .close 32 0xa087a0957095a964706297817681a651612071a56094965486547183a69186918591849154918091a8414031549086b97598b895859381935391a09150919031
private theorem box27641_12_gram21_checked : box27641_12_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram21_run (by decide +kernel)

def box27641_12_gram19 : Tree 12 := .split 4 0x7398639497a8a195 1 9 (74575880914910) box27641_12_gram20 box27641_12_gram21
private theorem box27641_12_gram19_checked : box27641_12_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram19_run box27641_12_gram19_left_eq box27641_12_gram19_right_eq box27641_12_gram20_checked box27641_12_gram21_checked

def box27641_12_gram11 : Tree 12 := .split 8 0x86b9b8a9a051a84165b9a19443919641 5 9 (-85224782943114) box27641_12_gram12 box27641_12_gram19
private theorem box27641_12_gram11_checked : box27641_12_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram11_run box27641_12_gram11_left_eq box27641_12_gram11_right_eq box27641_12_gram12_checked box27641_12_gram19_checked

private def box27641_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091))).map Grid.toRows)
private def box27641_12_gram22_run0 : Option (Grid 12) := box27641_12_gram22_run0Rows.map Grid.ofRows
private theorem box27641_12_gram22_run0_eq : (box27641_12_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091)) = box27641_12_gram22_run0 := by decide +kernel

private theorem box27641_12_gram22_run : box27641_12_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091) = box27641_12_gram22_run0 :=
  box27641_12_gram22_run0_eq

private def box27641_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram22_run0 0 0 5 9 (-85224782943114) false).map Grid.toRows)
private def box27641_12_gram22_left : Option (Grid 12) := box27641_12_gram22_leftRows.map Grid.ofRows
private theorem box27641_12_gram22_left_eq : splitChild? row27641Orientation.signs box27641_12_gram22_run0 0 0 5 9 (-85224782943114) false = box27641_12_gram22_left := by decide +kernel

private def box27641_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram22_run0 0 0 5 9 (-85224782943114) true).map Grid.toRows)
private def box27641_12_gram22_right : Option (Grid 12) := box27641_12_gram22_rightRows.map Grid.ofRows
private theorem box27641_12_gram22_right_eq : splitChild? row27641Orientation.signs box27641_12_gram22_run0 0 0 5 9 (-85224782943114) true = box27641_12_gram22_right := by decide +kernel

private def box27641_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195))).map Grid.toRows)
private def box27641_12_gram23_run0 : Option (Grid 12) := box27641_12_gram23_run0Rows.map Grid.ofRows
private theorem box27641_12_gram23_run0_eq : (box27641_12_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195)) = box27641_12_gram23_run0 := by decide +kernel

private theorem box27641_12_gram23_run : box27641_12_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195) = box27641_12_gram23_run0 :=
  box27641_12_gram23_run0_eq

private def box27641_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram23_run0 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27641_12_gram23_left : Option (Grid 12) := box27641_12_gram23_leftRows.map Grid.ofRows
private theorem box27641_12_gram23_left_eq : splitChild? row27641Orientation.signs box27641_12_gram23_run0 0 0 1 9 (110910915256546) false = box27641_12_gram23_left := by decide +kernel

private def box27641_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram23_run0 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27641_12_gram23_right : Option (Grid 12) := box27641_12_gram23_rightRows.map Grid.ofRows
private theorem box27641_12_gram23_right_eq : splitChild? row27641Orientation.signs box27641_12_gram23_run0 0 0 1 9 (110910915256546) true = box27641_12_gram23_right := by decide +kernel

private def box27641_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram23_left.bind (run row27641Orientation.signs 15 0x719397a87398a89797a8a897a98760948091a841403181934391a0919031))).map Grid.toRows)
private def box27641_12_gram24_run0 : Option (Grid 12) := box27641_12_gram24_run0Rows.map Grid.ofRows
private theorem box27641_12_gram24_run0_eq : (box27641_12_gram23_left.bind (run row27641Orientation.signs 15 0x719397a87398a89797a8a897a98760948091a841403181934391a0919031)) = box27641_12_gram24_run0 := by decide +kernel

private theorem box27641_12_gram24_run : box27641_12_gram23_left.bind (run row27641Orientation.signs 15 0x719397a87398a89797a8a897a98760948091a841403181934391a0919031) = box27641_12_gram24_run0 :=
  box27641_12_gram24_run0_eq

private def box27641_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram24_run0 0 0 5 9 (-94997553186223) false).map Grid.toRows)
private def box27641_12_gram24_left : Option (Grid 12) := box27641_12_gram24_leftRows.map Grid.ofRows
private theorem box27641_12_gram24_left_eq : splitChild? row27641Orientation.signs box27641_12_gram24_run0 0 0 5 9 (-94997553186223) false = box27641_12_gram24_left := by decide +kernel

private def box27641_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram24_run0 0 0 5 9 (-94997553186223) true).map Grid.toRows)
private def box27641_12_gram24_right : Option (Grid 12) := box27641_12_gram24_rightRows.map Grid.ofRows
private theorem box27641_12_gram24_right_eq : splitChild? row27641Orientation.signs box27641_12_gram24_run0 0 0 5 9 (-94997553186223) true = box27641_12_gram24_right := by decide +kernel

private def box27641_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram24_left.bind (run row27641Orientation.signs 30 0xa980a870a94070a880a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9a9b5ba95b895b195a195a09585935091))).map Grid.toRows)
private def box27641_12_gram25_run0 : Option (Grid 12) := box27641_12_gram25_run0Rows.map Grid.ofRows
private theorem box27641_12_gram25_run0_eq : (box27641_12_gram24_left.bind (run row27641Orientation.signs 30 0xa980a870a94070a880a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9a9b5ba95b895b195a195a09585935091)) = box27641_12_gram25_run0 := by decide +kernel

private theorem box27641_12_gram25_run : box27641_12_gram24_left.bind (run row27641Orientation.signs 30 0xa980a870a94070a880a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9a9b5ba95b895b195a195a09585935091) = box27641_12_gram25_run0 :=
  box27641_12_gram25_run0_eq

def box27641_12_gram25 : Tree 12 := .close 30 0xa980a870a94070a880a7a0877062768171a970a997a8a897719386b186919781a841a94071ba86b9b8a9b7a9a9b5ba95b895b195a195a09585935091
private theorem box27641_12_gram25_checked : box27641_12_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram25_run (by decide +kernel)

private def box27641_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram24_right.bind (run row27641Orientation.signs 32 0xa987a84197a0a190a94070a9a08770629781768171a970a971937691978171a97398719386b1978173ba71bab8a9b7a97398719386919781a34171ba86b9b7a9ba95b895b1958593))).map Grid.toRows)
private def box27641_12_gram26_run0 : Option (Grid 12) := box27641_12_gram26_run0Rows.map Grid.ofRows
private theorem box27641_12_gram26_run0_eq : (box27641_12_gram24_right.bind (run row27641Orientation.signs 32 0xa987a84197a0a190a94070a9a08770629781768171a970a971937691978171a97398719386b1978173ba71bab8a9b7a97398719386919781a34171ba86b9b7a9ba95b895b1958593)) = box27641_12_gram26_run0 := by decide +kernel

private def box27641_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram26_run0.bind (run row27641Orientation.signs 4 0xa987a84197a0a190))).map Grid.toRows)
private def box27641_12_gram26_run32 : Option (Grid 12) := box27641_12_gram26_run32Rows.map Grid.ofRows
private theorem box27641_12_gram26_run32_eq : (box27641_12_gram26_run0.bind (run row27641Orientation.signs 4 0xa987a84197a0a190)) = box27641_12_gram26_run32 := by decide +kernel

private theorem box27641_12_gram26_run : box27641_12_gram24_right.bind (run row27641Orientation.signs 36 0xa987a84197a0a190a94070a9a08770629781768171a970a971937691978171a97398719386b1978173ba71bab8a9b7a97398719386919781a34171ba86b9b7a9ba95b895b1958593) = box27641_12_gram26_run32 :=
  run_from_eq row27641Orientation.signs 32 4 0xa987a84197a0a190a94070a9a08770629781768171a970a971937691978171a97398719386b1978173ba71bab8a9b7a97398719386919781a34171ba86b9b7a9ba95b895b1958593 box27641_12_gram26_run0_eq (box27641_12_gram26_run32_eq)

def box27641_12_gram26 : Tree 12 := .close 36 0xa987a84197a0a190a94070a9a08770629781768171a970a971937691978171a97398719386b1978173ba71bab8a9b7a97398719386919781a34171ba86b9b7a9ba95b895b1958593
private theorem box27641_12_gram26_checked : box27641_12_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram26_run (by decide +kernel)

def box27641_12_gram24 : Tree 12 := .split 15 0x719397a87398a89797a8a897a98760948091a841403181934391a0919031 5 9 (-94997553186223) box27641_12_gram25 box27641_12_gram26
private theorem box27641_12_gram24_checked : box27641_12_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram24_run box27641_12_gram24_left_eq box27641_12_gram24_right_eq box27641_12_gram25_checked box27641_12_gram26_checked

private def box27641_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram23_right.bind (run row27641Orientation.signs 22 0x706276818641612086b9b8a971a970a997a8a897a987ba956094a8414031a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_12_gram27_run0 : Option (Grid 12) := box27641_12_gram27_run0Rows.map Grid.ofRows
private theorem box27641_12_gram27_run0_eq : (box27641_12_gram23_right.bind (run row27641Orientation.signs 22 0x706276818641612086b9b8a971a970a997a8a897a987ba956094a8414031a1958493819396b14391a0919031)) = box27641_12_gram27_run0 := by decide +kernel

private theorem box27641_12_gram27_run : box27641_12_gram23_right.bind (run row27641Orientation.signs 22 0x706276818641612086b9b8a971a970a997a8a897a987ba956094a8414031a1958493819396b14391a0919031) = box27641_12_gram27_run0 :=
  box27641_12_gram27_run0_eq

def box27641_12_gram27 : Tree 12 := .close 22 0x706276818641612086b9b8a971a970a997a8a897a987ba956094a8414031a1958493819396b14391a0919031
private theorem box27641_12_gram27_checked : box27641_12_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram27_run (by decide +kernel)

def box27641_12_gram23 : Tree 12 := .split 3 0x71a575a9a195 1 9 (110910915256546) box27641_12_gram24 box27641_12_gram27
private theorem box27641_12_gram23_checked : box27641_12_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram23_run box27641_12_gram23_left_eq box27641_12_gram23_right_eq box27641_12_gram24_checked box27641_12_gram27_checked

private def box27641_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram22_right.bind (run row27641Orientation.signs 5 0xa89797a8a897b8958593))).map Grid.toRows)
private def box27641_12_gram28_run0 : Option (Grid 12) := box27641_12_gram28_run0Rows.map Grid.ofRows
private theorem box27641_12_gram28_run0_eq : (box27641_12_gram22_right.bind (run row27641Orientation.signs 5 0xa89797a8a897b8958593)) = box27641_12_gram28_run0 := by decide +kernel

private theorem box27641_12_gram28_run : box27641_12_gram22_right.bind (run row27641Orientation.signs 5 0xa89797a8a897b8958593) = box27641_12_gram28_run0 :=
  box27641_12_gram28_run0_eq

private def box27641_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram28_run0 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27641_12_gram28_left : Option (Grid 12) := box27641_12_gram28_leftRows.map Grid.ofRows
private theorem box27641_12_gram28_left_eq : splitChild? row27641Orientation.signs box27641_12_gram28_run0 0 0 1 9 (110910915256546) false = box27641_12_gram28_left := by decide +kernel

private def box27641_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram28_run0 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27641_12_gram28_right : Option (Grid 12) := box27641_12_gram28_rightRows.map Grid.ofRows
private theorem box27641_12_gram28_right_eq : splitChild? row27641Orientation.signs box27641_12_gram28_run0 0 0 1 9 (110910915256546) true = box27641_12_gram28_right := by decide +kernel

private def box27641_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram28_left.bind (run row27641Orientation.signs 16 0x71937398869186b997a8b89585918091a84140318593819353914391a0919031))).map Grid.toRows)
private def box27641_12_gram29_run0 : Option (Grid 12) := box27641_12_gram29_run0Rows.map Grid.ofRows
private theorem box27641_12_gram29_run0_eq : (box27641_12_gram28_left.bind (run row27641Orientation.signs 16 0x71937398869186b997a8b89585918091a84140318593819353914391a0919031)) = box27641_12_gram29_run0 := by decide +kernel

private theorem box27641_12_gram29_run : box27641_12_gram28_left.bind (run row27641Orientation.signs 16 0x71937398869186b997a8b89585918091a84140318593819353914391a0919031) = box27641_12_gram29_run0 :=
  box27641_12_gram29_run0_eq

private def box27641_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram29_run0 0 0 5 9 (-75452012700005) false).map Grid.toRows)
private def box27641_12_gram29_left : Option (Grid 12) := box27641_12_gram29_leftRows.map Grid.ofRows
private theorem box27641_12_gram29_left_eq : splitChild? row27641Orientation.signs box27641_12_gram29_run0 0 0 5 9 (-75452012700005) false = box27641_12_gram29_left := by decide +kernel

private def box27641_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram29_run0 0 0 5 9 (-75452012700005) true).map Grid.toRows)
private def box27641_12_gram29_right : Option (Grid 12) := box27641_12_gram29_rightRows.map Grid.ofRows
private theorem box27641_12_gram29_right_eq : splitChild? row27641Orientation.signs box27641_12_gram29_run0 0 0 5 9 (-75452012700005) true = box27641_12_gram29_right := by decide +kernel

private def box27641_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram29_left.bind (run row27641Orientation.signs 32 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681762175a971a57193978175a9739871a57193869197812160612075a973986094965471939781549071a586b15091a84150317598b895b195a195859154915391))).map Grid.toRows)
private def box27641_12_gram30_run0 : Option (Grid 12) := box27641_12_gram30_run0Rows.map Grid.ofRows
private theorem box27641_12_gram30_run0_eq : (box27641_12_gram29_left.bind (run row27641Orientation.signs 32 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681762175a971a57193978175a9739871a57193869197812160612075a973986094965471939781549071a586b15091a84150317598b895b195a195859154915391)) = box27641_12_gram30_run0 := by decide +kernel

private def box27641_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram30_run0.bind (run row27641Orientation.signs 16 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681))).map Grid.toRows)
private def box27641_12_gram30_run32 : Option (Grid 12) := box27641_12_gram30_run32Rows.map Grid.ofRows
private theorem box27641_12_gram30_run32_eq : (box27641_12_gram30_run0.bind (run row27641Orientation.signs 16 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681)) = box27641_12_gram30_run32 := by decide +kernel

private theorem box27641_12_gram30_run : box27641_12_gram29_left.bind (run row27641Orientation.signs 48 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681762175a971a57193978175a9739871a57193869197812160612075a973986094965471939781549071a586b15091a84150317598b895b195a195859154915391) = box27641_12_gram30_run32 :=
  run_from_eq row27641Orientation.signs 32 16 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681762175a971a57193978175a9739871a57193869197812160612075a973986094965471939781549071a586b15091a84150317598b895b195a195859154915391 box27641_12_gram30_run0_eq (box27641_12_gram30_run32_eq)

def box27641_12_gram30 : Tree 12 := .close 48 0x80a7a897a087a09570627681a841a1907190a94070a9a08771a5706297817681762175a971a57193978175a9739871a57193869197812160612075a973986094965471939781549071a586b15091a84150317598b895b195a195859154915391
private theorem box27641_12_gram30_checked : box27641_12_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram30_run (by decide +kernel)

private def box27641_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram29_right.bind (run row27641Orientation.signs 15 0xa087a09570627681612086b971a560949654549175988593549353915091))).map Grid.toRows)
private def box27641_12_gram31_run0 : Option (Grid 12) := box27641_12_gram31_run0Rows.map Grid.ofRows
private theorem box27641_12_gram31_run0_eq : (box27641_12_gram29_right.bind (run row27641Orientation.signs 15 0xa087a09570627681612086b971a560949654549175988593549353915091)) = box27641_12_gram31_run0 := by decide +kernel

private theorem box27641_12_gram31_run : box27641_12_gram29_right.bind (run row27641Orientation.signs 15 0xa087a09570627681612086b971a560949654549175988593549353915091) = box27641_12_gram31_run0 :=
  box27641_12_gram31_run0_eq

def box27641_12_gram31 : Tree 12 := .close 15 0xa087a09570627681612086b971a560949654549175988593549353915091
private theorem box27641_12_gram31_checked : box27641_12_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram31_run (by decide +kernel)

def box27641_12_gram29 : Tree 12 := .split 16 0x71937398869186b997a8b89585918091a84140318593819353914391a0919031 5 9 (-75452012700005) box27641_12_gram30 box27641_12_gram31
private theorem box27641_12_gram29_checked : box27641_12_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram29_run box27641_12_gram29_left_eq box27641_12_gram29_right_eq box27641_12_gram30_checked box27641_12_gram31_checked

private def box27641_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram28_right.bind (run row27641Orientation.signs 30 0xa0877062768186718641612071a997a8a89771a56094719386919641612075a997a8a9876094a841403186b9a1958493819396b14391a09180919031))).map Grid.toRows)
private def box27641_12_gram32_run0 : Option (Grid 12) := box27641_12_gram32_run0Rows.map Grid.ofRows
private theorem box27641_12_gram32_run0_eq : (box27641_12_gram28_right.bind (run row27641Orientation.signs 30 0xa0877062768186718641612071a997a8a89771a56094719386919641612075a997a8a9876094a841403186b9a1958493819396b14391a09180919031)) = box27641_12_gram32_run0 := by decide +kernel

private theorem box27641_12_gram32_run : box27641_12_gram28_right.bind (run row27641Orientation.signs 30 0xa0877062768186718641612071a997a8a89771a56094719386919641612075a997a8a9876094a841403186b9a1958493819396b14391a09180919031) = box27641_12_gram32_run0 :=
  box27641_12_gram32_run0_eq

def box27641_12_gram32 : Tree 12 := .close 30 0xa0877062768186718641612071a997a8a89771a56094719386919641612075a997a8a9876094a841403186b9a1958493819396b14391a09180919031
private theorem box27641_12_gram32_checked : box27641_12_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram32_run (by decide +kernel)

def box27641_12_gram28 : Tree 12 := .split 5 0xa89797a8a897b8958593 1 9 (110910915256546) box27641_12_gram29 box27641_12_gram32
private theorem box27641_12_gram28_checked : box27641_12_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram28_run box27641_12_gram28_left_eq box27641_12_gram28_right_eq box27641_12_gram29_checked box27641_12_gram32_checked

def box27641_12_gram22 : Tree 12 := .split 9 0x7183739897a8a051a841a195819396b15091 5 9 (-85224782943114) box27641_12_gram23 box27641_12_gram28
private theorem box27641_12_gram22_checked : box27641_12_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram22_run box27641_12_gram22_left_eq box27641_12_gram22_right_eq box27641_12_gram23_checked box27641_12_gram28_checked

def box27641_12_gram10 : Tree 12 := .split 1 0x85a9 1 9 (92357034943677) box27641_12_gram11 box27641_12_gram22
private theorem box27641_12_gram10_checked : box27641_12_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram10_run box27641_12_gram10_left_eq box27641_12_gram10_right_eq box27641_12_gram11_checked box27641_12_gram22_checked

private theorem box27641_12_gram33_run : box27641_12_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_12_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_12_gram9_right

private def box27641_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram9_right 0 0 1 9 (92357034943677) false).map Grid.toRows)
private def box27641_12_gram33_left : Option (Grid 12) := box27641_12_gram33_leftRows.map Grid.ofRows
private theorem box27641_12_gram33_left_eq : splitChild? row27641Orientation.signs box27641_12_gram9_right 0 0 1 9 (92357034943677) false = box27641_12_gram33_left := by decide +kernel

private def box27641_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram9_right 0 0 1 9 (92357034943677) true).map Grid.toRows)
private def box27641_12_gram33_right : Option (Grid 12) := box27641_12_gram33_rightRows.map Grid.ofRows
private theorem box27641_12_gram33_right_eq : splitChild? row27641Orientation.signs box27641_12_gram9_right 0 0 1 9 (92357034943677) true = box27641_12_gram33_right := by decide +kernel

private def box27641_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram33_left.bind (run row27641Orientation.signs 21 0x95619651659095609650651091a561a4a1946094a96496a1a691a6516051a19565915091409196419041))).map Grid.toRows)
private def box27641_12_gram34_run0 : Option (Grid 12) := box27641_12_gram34_run0Rows.map Grid.ofRows
private theorem box27641_12_gram34_run0_eq : (box27641_12_gram33_left.bind (run row27641Orientation.signs 21 0x95619651659095609650651091a561a4a1946094a96496a1a691a6516051a19565915091409196419041)) = box27641_12_gram34_run0 := by decide +kernel

private theorem box27641_12_gram34_run : box27641_12_gram33_left.bind (run row27641Orientation.signs 21 0x95619651659095609650651091a561a4a1946094a96496a1a691a6516051a19565915091409196419041) = box27641_12_gram34_run0 :=
  box27641_12_gram34_run0_eq

def box27641_12_gram34 : Tree 12 := .close 21 0x95619651659095609650651091a561a4a1946094a96496a1a691a6516051a19565915091409196419041
private theorem box27641_12_gram34_checked : box27641_12_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram34_run (by decide +kernel)

private def box27641_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram33_right.bind (run row27641Orientation.signs 12 0xa0515061a341803140316094819396b15491439180919031))).map Grid.toRows)
private def box27641_12_gram35_run0 : Option (Grid 12) := box27641_12_gram35_run0Rows.map Grid.ofRows
private theorem box27641_12_gram35_run0_eq : (box27641_12_gram33_right.bind (run row27641Orientation.signs 12 0xa0515061a341803140316094819396b15491439180919031)) = box27641_12_gram35_run0 := by decide +kernel

private theorem box27641_12_gram35_run : box27641_12_gram33_right.bind (run row27641Orientation.signs 12 0xa0515061a341803140316094819396b15491439180919031) = box27641_12_gram35_run0 :=
  box27641_12_gram35_run0_eq

private def box27641_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram35_run0 0 0 5 9 (-46133701970677) false).map Grid.toRows)
private def box27641_12_gram35_left : Option (Grid 12) := box27641_12_gram35_leftRows.map Grid.ofRows
private theorem box27641_12_gram35_left_eq : splitChild? row27641Orientation.signs box27641_12_gram35_run0 0 0 5 9 (-46133701970677) false = box27641_12_gram35_left := by decide +kernel

private def box27641_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram35_run0 0 0 5 9 (-46133701970677) true).map Grid.toRows)
private def box27641_12_gram35_right : Option (Grid 12) := box27641_12_gram35_rightRows.map Grid.ofRows
private theorem box27641_12_gram35_right_eq : splitChild? row27641Orientation.signs box27641_12_gram35_run0 0 0 5 9 (-46133701970677) true = box27641_12_gram35_right := by decide +kernel

private def box27641_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram35_left.bind (run row27641Orientation.signs 8 0x71837598739897a8a051a841a1958593))).map Grid.toRows)
private def box27641_12_gram36_run0 : Option (Grid 12) := box27641_12_gram36_run0Rows.map Grid.ofRows
private theorem box27641_12_gram36_run0_eq : (box27641_12_gram35_left.bind (run row27641Orientation.signs 8 0x71837598739897a8a051a841a1958593)) = box27641_12_gram36_run0 := by decide +kernel

private theorem box27641_12_gram36_run : box27641_12_gram35_left.bind (run row27641Orientation.signs 8 0x71837598739897a8a051a841a1958593) = box27641_12_gram36_run0 :=
  box27641_12_gram36_run0_eq

private def box27641_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram36_run0 0 0 1 9 (110910915256546) false).map Grid.toRows)
private def box27641_12_gram36_left : Option (Grid 12) := box27641_12_gram36_leftRows.map Grid.ofRows
private theorem box27641_12_gram36_left_eq : splitChild? row27641Orientation.signs box27641_12_gram36_run0 0 0 1 9 (110910915256546) false = box27641_12_gram36_left := by decide +kernel

private def box27641_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_12_gram36_run0 0 0 1 9 (110910915256546) true).map Grid.toRows)
private def box27641_12_gram36_right : Option (Grid 12) := box27641_12_gram36_rightRows.map Grid.ofRows
private theorem box27641_12_gram36_right_eq : splitChild? row27641Orientation.signs box27641_12_gram36_run0 0 0 1 9 (110910915256546) true = box27641_12_gram36_right := by decide +kernel

private def box27641_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram36_left.bind (run row27641Orientation.signs 31 0xa087a095709570629781768186b971a5b895a19561946094a964965471937183a6915491a651a841403154907598a1958593819353914391809150919031))).map Grid.toRows)
private def box27641_12_gram37_run0 : Option (Grid 12) := box27641_12_gram37_run0Rows.map Grid.ofRows
private theorem box27641_12_gram37_run0_eq : (box27641_12_gram36_left.bind (run row27641Orientation.signs 31 0xa087a095709570629781768186b971a5b895a19561946094a964965471937183a6915491a651a841403154907598a1958593819353914391809150919031)) = box27641_12_gram37_run0 := by decide +kernel

private theorem box27641_12_gram37_run : box27641_12_gram36_left.bind (run row27641Orientation.signs 31 0xa087a095709570629781768186b971a5b895a19561946094a964965471937183a6915491a651a841403154907598a1958593819353914391809150919031) = box27641_12_gram37_run0 :=
  box27641_12_gram37_run0_eq

def box27641_12_gram37 : Tree 12 := .close 31 0xa087a095709570629781768186b971a5b895a19561946094a964965471937183a6915491a651a841403154907598a1958593819353914391809150919031
private theorem box27641_12_gram37_checked : box27641_12_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27641_12_gram37_run (by decide +kernel)

private def box27641_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram36_right.bind (run row27641Orientation.signs 32 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a0876094706286919781768196418641612071a56094719386919641612075a997a875987398a897a9876094859180919781a841403186b971a5b895a19584938193719396b14391a0919031))).map Grid.toRows)
private def box27641_12_gram38_run0 : Option (Grid 12) := box27641_12_gram38_run0Rows.map Grid.ofRows
private theorem box27641_12_gram38_run0_eq : (box27641_12_gram36_right.bind (run row27641Orientation.signs 32 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a0876094706286919781768196418641612071a56094719386919641612075a997a875987398a897a9876094859180919781a841403186b971a5b895a19584938193719396b14391a0919031)) = box27641_12_gram38_run0 := by decide +kernel

private def box27641_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram38_run0.bind (run row27641Orientation.signs 20 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a08760947062869197817681))).map Grid.toRows)
private def box27641_12_gram38_run32 : Option (Grid 12) := box27641_12_gram38_run32Rows.map Grid.ofRows
private theorem box27641_12_gram38_run32_eq : (box27641_12_gram38_run0.bind (run row27641Orientation.signs 20 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a08760947062869197817681)) = box27641_12_gram38_run32 := by decide +kernel

private theorem box27641_12_gram38_run : box27641_12_gram36_right.bind (run row27641Orientation.signs 52 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a0876094706286919781768196418641612071a56094719386919641612075a997a875987398a897a9876094859180919781a841403186b971a5b895a19584938193719396b14391a0919031) = box27641_12_gram38_run32 :=
  run_from_eq row27641Orientation.signs 32 20 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a0876094706286919781768196418641612071a56094719386919641612075a997a875987398a897a9876094859180919781a841403186b971a5b895a19584938193719396b14391a0919031 box27641_12_gram38_run0_eq (box27641_12_gram38_run32_eq)

def box27641_12_gram38 : Tree 12 := .close 52 0xa08780a370627681a8418641a341a19071909780a940612070a9a897a0876094706286919781768196418641612071a56094719386919641612075a997a875987398a897a9876094859180919781a841403186b971a5b895a19584938193719396b14391a0919031
private theorem box27641_12_gram38_checked : box27641_12_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram38_run (by decide +kernel)

def box27641_12_gram36 : Tree 12 := .split 8 0x71837598739897a8a051a841a1958593 1 9 (110910915256546) box27641_12_gram37 box27641_12_gram38
private theorem box27641_12_gram36_checked : box27641_12_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram36_run box27641_12_gram36_left_eq box27641_12_gram36_right_eq box27641_12_gram37_checked box27641_12_gram38_checked

private def box27641_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram35_right.bind (run row27641Orientation.signs 32 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895a39596b4639460946184718386b1869185415341965086b997a875987398a897b895b49565a4a891a691549160518541549085b997a8a895b195a19585935091))).map Grid.toRows)
private def box27641_12_gram39_run0 : Option (Grid 12) := box27641_12_gram39_run0Rows.map Grid.ofRows
private theorem box27641_12_gram39_run0_eq : (box27641_12_gram35_right.bind (run row27641Orientation.signs 32 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895a39596b4639460946184718386b1869185415341965086b997a875987398a897b895b49565a4a891a691549160518541549085b997a8a895b195a19585935091)) = box27641_12_gram39_run0 := by decide +kernel

private def box27641_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram39_run0.bind (run row27641Orientation.signs 32 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895))).map Grid.toRows)
private def box27641_12_gram39_run32 : Option (Grid 12) := box27641_12_gram39_run32Rows.map Grid.ofRows
private theorem box27641_12_gram39_run32_eq : (box27641_12_gram39_run0.bind (run row27641Orientation.signs 32 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895)) = box27641_12_gram39_run32 := by decide +kernel

private def box27641_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_12_gram39_run32.bind (run row27641Orientation.signs 24 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a9647062))).map Grid.toRows)
private def box27641_12_gram39_run64 : Option (Grid 12) := box27641_12_gram39_run64Rows.map Grid.ofRows
private theorem box27641_12_gram39_run64_eq : (box27641_12_gram39_run32.bind (run row27641Orientation.signs 24 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a9647062)) = box27641_12_gram39_run64 := by decide +kernel

private theorem box27641_12_gram39_run : box27641_12_gram35_right.bind (run row27641Orientation.signs 88 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895a39596b4639460946184718386b1869185415341965086b997a875987398a897b895b49565a4a891a691549160518541549085b997a8a895b195a19585935091) = box27641_12_gram39_run64 :=
  run_from_eq row27641Orientation.signs 32 56 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895a39596b4639460946184718386b1869185415341965086b997a875987398a897b895b49565a4a891a691549160518541549085b997a8a895b195a19585935091 box27641_12_gram39_run0_eq (run_from_eq row27641Orientation.signs 32 24 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895 box27641_12_gram39_run32_eq (box27641_12_gram39_run64_eq))

def box27641_12_gram39 : Tree 12 := .close 88 0x90757593975370627681534197a054a0a940713075a970a950a97398a097a08771a5a895a195a0957095a194a96470629781a6817681965075a97598a89765b37193869197815061a651854153416350739873a571a565a460946184718386b19781a681546150617598739871a5b895a39596b4639460946184718386b1869185415341965086b997a875987398a897b895b49565a4a891a691549160518541549085b997a8a895b195a19585935091
private theorem box27641_12_gram39_checked : box27641_12_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box27641_12_gram39_run (by decide +kernel)

def box27641_12_gram35 : Tree 12 := .split 12 0xa0515061a341803140316094819396b15491439180919031 5 9 (-46133701970677) box27641_12_gram36 box27641_12_gram39
private theorem box27641_12_gram35_checked : box27641_12_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram35_run box27641_12_gram35_left_eq box27641_12_gram35_right_eq box27641_12_gram36_checked box27641_12_gram39_checked

def box27641_12_gram33 : Tree 12 := .split 0 0x0 1 9 (92357034943677) box27641_12_gram34 box27641_12_gram35
private theorem box27641_12_gram33_checked : box27641_12_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram33_run box27641_12_gram33_left_eq box27641_12_gram33_right_eq box27641_12_gram34_checked box27641_12_gram35_checked

def box27641_12_gram9 : Tree 12 := .split 2 0x8531a194 5 9 (-65679242456895) box27641_12_gram10 box27641_12_gram33
theorem box27641_12_gram9_checked : box27641_12_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_12_gram9_run box27641_12_gram9_left_eq box27641_12_gram9_right_eq box27641_12_gram10_checked box27641_12_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
