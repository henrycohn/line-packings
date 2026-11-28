module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box10.Bounds

/-! # Gram checks for row 12864 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_10_gram6_run : box12864_10_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_10_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_10_gram0_right

private def box12864_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram0_right 0 0 5 6 (102714295925801) false).map Grid.toRows)
private def box12864_10_gram6_left : Option (Grid 12) := box12864_10_gram6_leftRows.map Grid.ofRows
private theorem box12864_10_gram6_left_eq : splitChild? row12864Orientation.signs box12864_10_gram0_right 0 0 5 6 (102714295925801) false = box12864_10_gram6_left := by decide +kernel

private def box12864_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram0_right 0 0 5 6 (102714295925801) true).map Grid.toRows)
private def box12864_10_gram6_right : Option (Grid 12) := box12864_10_gram6_rightRows.map Grid.ofRows
private theorem box12864_10_gram6_right_eq : splitChild? row12864Orientation.signs box12864_10_gram0_right 0 0 5 6 (102714295925801) true = box12864_10_gram6_right := by decide +kernel

private theorem box12864_10_gram7_run : box12864_10_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_10_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_10_gram6_left

private def box12864_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram6_left 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box12864_10_gram7_left : Option (Grid 12) := box12864_10_gram7_leftRows.map Grid.ofRows
private theorem box12864_10_gram7_left_eq : splitChild? row12864Orientation.signs box12864_10_gram6_left 0 0 4 6 (-70267208676881) false = box12864_10_gram7_left := by decide +kernel

private def box12864_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram6_left 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box12864_10_gram7_right : Option (Grid 12) := box12864_10_gram7_rightRows.map Grid.ofRows
private theorem box12864_10_gram7_right_eq : splitChild? row12864Orientation.signs box12864_10_gram6_left 0 0 4 6 (-70267208676881) true = box12864_10_gram7_right := by decide +kernel

private theorem box12864_10_gram8_run : box12864_10_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_10_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_10_gram7_left

private def box12864_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram7_left 0 0 5 6 (63560007395025) false).map Grid.toRows)
private def box12864_10_gram8_left : Option (Grid 12) := box12864_10_gram8_leftRows.map Grid.ofRows
private theorem box12864_10_gram8_left_eq : splitChild? row12864Orientation.signs box12864_10_gram7_left 0 0 5 6 (63560007395025) false = box12864_10_gram8_left := by decide +kernel

private def box12864_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram7_left 0 0 5 6 (63560007395025) true).map Grid.toRows)
private def box12864_10_gram8_right : Option (Grid 12) := box12864_10_gram8_rightRows.map Grid.ofRows
private theorem box12864_10_gram8_right_eq : splitChild? row12864Orientation.signs box12864_10_gram7_left 0 0 5 6 (63560007395025) true = box12864_10_gram8_right := by decide +kernel

private def box12864_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram8_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_10_gram9_run0 : Option (Grid 12) := box12864_10_gram9_run0Rows.map Grid.ofRows
private theorem box12864_10_gram9_run0_eq : (box12864_10_gram8_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_10_gram9_run0 := by decide +kernel

private theorem box12864_10_gram9_run : box12864_10_gram8_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_10_gram9_run0 :=
  box12864_10_gram9_run0_eq

def box12864_10_gram9 : Tree 12 := .close 1 0xb265
private theorem box12864_10_gram9_checked : box12864_10_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram9_run (by decide +kernel)

private def box12864_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram8_right.bind (run row12864Orientation.signs 17 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a654))).map Grid.toRows)
private def box12864_10_gram10_run0 : Option (Grid 12) := box12864_10_gram10_run0Rows.map Grid.ofRows
private theorem box12864_10_gram10_run0_eq : (box12864_10_gram8_right.bind (run row12864Orientation.signs 17 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a654)) = box12864_10_gram10_run0 := by decide +kernel

private theorem box12864_10_gram10_run : box12864_10_gram8_right.bind (run row12864Orientation.signs 17 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a654) = box12864_10_gram10_run0 :=
  box12864_10_gram10_run0_eq

private def box12864_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram10_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box12864_10_gram10_left : Option (Grid 12) := box12864_10_gram10_leftRows.map Grid.ofRows
private theorem box12864_10_gram10_left_eq : splitChild? row12864Orientation.signs box12864_10_gram10_run0 0 0 4 6 (-93197953583197) false = box12864_10_gram10_left := by decide +kernel

private def box12864_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram10_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box12864_10_gram10_right : Option (Grid 12) := box12864_10_gram10_rightRows.map Grid.ofRows
private theorem box12864_10_gram10_right_eq : splitChild? row12864Orientation.signs box12864_10_gram10_run0 0 0 4 6 (-93197953583197) true = box12864_10_gram10_right := by decide +kernel

private def box12864_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram10_left.bind (run row12864Orientation.signs 29 0xb43242b1b461b26143212130321021b6426561b4b162b35261522130321051b721b661b4b1645164b1a253622130321021a96194a964b3645364))).map Grid.toRows)
private def box12864_10_gram11_run0 : Option (Grid 12) := box12864_10_gram11_run0Rows.map Grid.ofRows
private theorem box12864_10_gram11_run0_eq : (box12864_10_gram10_left.bind (run row12864Orientation.signs 29 0xb43242b1b461b26143212130321021b6426561b4b162b35261522130321051b721b661b4b1645164b1a253622130321021a96194a964b3645364)) = box12864_10_gram11_run0 := by decide +kernel

private theorem box12864_10_gram11_run : box12864_10_gram10_left.bind (run row12864Orientation.signs 29 0xb43242b1b461b26143212130321021b6426561b4b162b35261522130321051b721b661b4b1645164b1a253622130321021a96194a964b3645364) = box12864_10_gram11_run0 :=
  box12864_10_gram11_run0_eq

def box12864_10_gram11 : Tree 12 := .close 29 0xb43242b1b461b26143212130321021b6426561b4b162b35261522130321051b721b661b4b1645164b1a253622130321021a96194a964b3645364
private theorem box12864_10_gram11_checked : box12864_10_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram11_run (by decide +kernel)

private def box12864_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram10_right.bind (run row12864Orientation.signs 3 0xb164a6716194))).map Grid.toRows)
private def box12864_10_gram12_run0 : Option (Grid 12) := box12864_10_gram12_run0Rows.map Grid.ofRows
private theorem box12864_10_gram12_run0_eq : (box12864_10_gram10_right.bind (run row12864Orientation.signs 3 0xb164a6716194)) = box12864_10_gram12_run0 := by decide +kernel

private theorem box12864_10_gram12_run : box12864_10_gram10_right.bind (run row12864Orientation.signs 3 0xb164a6716194) = box12864_10_gram12_run0 :=
  box12864_10_gram12_run0_eq

private def box12864_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram12_run0 0 0 5 6 (83137151660413) false).map Grid.toRows)
private def box12864_10_gram12_left : Option (Grid 12) := box12864_10_gram12_leftRows.map Grid.ofRows
private theorem box12864_10_gram12_left_eq : splitChild? row12864Orientation.signs box12864_10_gram12_run0 0 0 5 6 (83137151660413) false = box12864_10_gram12_left := by decide +kernel

private def box12864_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram12_run0 0 0 5 6 (83137151660413) true).map Grid.toRows)
private def box12864_10_gram12_right : Option (Grid 12) := box12864_10_gram12_rightRows.map Grid.ofRows
private theorem box12864_10_gram12_right_eq : splitChild? row12864Orientation.signs box12864_10_gram12_run0 0 0 5 6 (83137151660413) true = box12864_10_gram12_right := by decide +kernel

private def box12864_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram12_left.bind (run row12864Orientation.signs 32 0x921090b891a5b96595a465a4a9645162b062a671904160314031432140212130321063a761a792b621b651a6a1645164a671a3212130321061a721b6a164a6712130321061a721b6b9654265a164b95261a742b6b465b2659564a654))).map Grid.toRows)
private def box12864_10_gram13_run0 : Option (Grid 12) := box12864_10_gram13_run0Rows.map Grid.ofRows
private theorem box12864_10_gram13_run0_eq : (box12864_10_gram12_left.bind (run row12864Orientation.signs 32 0x921090b891a5b96595a465a4a9645162b062a671904160314031432140212130321063a761a792b621b651a6a1645164a671a3212130321061a721b6a164a6712130321061a721b6b9654265a164b95261a742b6b465b2659564a654)) = box12864_10_gram13_run0 := by decide +kernel

private def box12864_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram13_run0.bind (run row12864Orientation.signs 14 0x921090b891a5b96595a465a4a9645162b062a6719041603140314321))).map Grid.toRows)
private def box12864_10_gram13_run32 : Option (Grid 12) := box12864_10_gram13_run32Rows.map Grid.ofRows
private theorem box12864_10_gram13_run32_eq : (box12864_10_gram13_run0.bind (run row12864Orientation.signs 14 0x921090b891a5b96595a465a4a9645162b062a6719041603140314321)) = box12864_10_gram13_run32 := by decide +kernel

private theorem box12864_10_gram13_run : box12864_10_gram12_left.bind (run row12864Orientation.signs 46 0x921090b891a5b96595a465a4a9645162b062a671904160314031432140212130321063a761a792b621b651a6a1645164a671a3212130321061a721b6a164a6712130321061a721b6b9654265a164b95261a742b6b465b2659564a654) = box12864_10_gram13_run32 :=
  run_from_eq row12864Orientation.signs 32 14 0x921090b891a5b96595a465a4a9645162b062a671904160314031432140212130321063a761a792b621b651a6a1645164a671a3212130321061a721b6a164a6712130321061a721b6b9654265a164b95261a742b6b465b2659564a654 box12864_10_gram13_run0_eq (box12864_10_gram13_run32_eq)

def box12864_10_gram13 : Tree 12 := .close 46 0x921090b891a5b96595a465a4a9645162b062a671904160314031432140212130321063a761a792b621b651a6a1645164a671a3212130321061a721b6a164a6712130321061a721b6b9654265a164b95261a742b6b465b2659564a654
private theorem box12864_10_gram13_checked : box12864_10_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram13_run (by decide +kernel)

private def box12864_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram12_right.bind (run row12864Orientation.signs 3 0xb465b2654265))).map Grid.toRows)
private def box12864_10_gram14_run0 : Option (Grid 12) := box12864_10_gram14_run0Rows.map Grid.ofRows
private theorem box12864_10_gram14_run0_eq : (box12864_10_gram12_right.bind (run row12864Orientation.signs 3 0xb465b2654265)) = box12864_10_gram14_run0 := by decide +kernel

private theorem box12864_10_gram14_run : box12864_10_gram12_right.bind (run row12864Orientation.signs 3 0xb465b2654265) = box12864_10_gram14_run0 :=
  box12864_10_gram14_run0_eq

private def box12864_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram14_run0 0 0 4 6 (-81732581130039) false).map Grid.toRows)
private def box12864_10_gram14_left : Option (Grid 12) := box12864_10_gram14_leftRows.map Grid.ofRows
private theorem box12864_10_gram14_left_eq : splitChild? row12864Orientation.signs box12864_10_gram14_run0 0 0 4 6 (-81732581130039) false = box12864_10_gram14_left := by decide +kernel

private def box12864_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram14_run0 0 0 4 6 (-81732581130039) true).map Grid.toRows)
private def box12864_10_gram14_right : Option (Grid 12) := box12864_10_gram14_rightRows.map Grid.ofRows
private theorem box12864_10_gram14_right_eq : splitChild? row12864Orientation.signs box12864_10_gram14_run0 0 0 4 6 (-81732581130039) true = box12864_10_gram14_right := by decide +kernel

private def box12864_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram14_left.bind (run row12864Orientation.signs 14 0x10535362516261522130321021a9a29563b46194a96495645164a654))).map Grid.toRows)
private def box12864_10_gram15_run0 : Option (Grid 12) := box12864_10_gram15_run0Rows.map Grid.ofRows
private theorem box12864_10_gram15_run0_eq : (box12864_10_gram14_left.bind (run row12864Orientation.signs 14 0x10535362516261522130321021a9a29563b46194a96495645164a654)) = box12864_10_gram15_run0 := by decide +kernel

private theorem box12864_10_gram15_run : box12864_10_gram14_left.bind (run row12864Orientation.signs 14 0x10535362516261522130321021a9a29563b46194a96495645164a654) = box12864_10_gram15_run0 :=
  box12864_10_gram15_run0_eq

def box12864_10_gram15 : Tree 12 := .close 14 0x10535362516261522130321021a9a29563b46194a96495645164a654
private theorem box12864_10_gram15_checked : box12864_10_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram15_run (by decide +kernel)

private def box12864_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram14_right.bind (run row12864Orientation.signs 25 0x63526532321021b663b4b16461a253626152b342a67143212130321021a942b6a295b46592656194a964956453645164a654))).map Grid.toRows)
private def box12864_10_gram16_run0 : Option (Grid 12) := box12864_10_gram16_run0Rows.map Grid.ofRows
private theorem box12864_10_gram16_run0_eq : (box12864_10_gram14_right.bind (run row12864Orientation.signs 25 0x63526532321021b663b4b16461a253626152b342a67143212130321021a942b6a295b46592656194a964956453645164a654)) = box12864_10_gram16_run0 := by decide +kernel

private theorem box12864_10_gram16_run : box12864_10_gram14_right.bind (run row12864Orientation.signs 25 0x63526532321021b663b4b16461a253626152b342a67143212130321021a942b6a295b46592656194a964956453645164a654) = box12864_10_gram16_run0 :=
  box12864_10_gram16_run0_eq

def box12864_10_gram16 : Tree 12 := .close 25 0x63526532321021b663b4b16461a253626152b342a67143212130321021a942b6a295b46592656194a964956453645164a654
private theorem box12864_10_gram16_checked : box12864_10_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram16_run (by decide +kernel)

def box12864_10_gram14 : Tree 12 := .split 3 0xb465b2654265 4 6 (-81732581130039) box12864_10_gram15 box12864_10_gram16
private theorem box12864_10_gram14_checked : box12864_10_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram14_run box12864_10_gram14_left_eq box12864_10_gram14_right_eq box12864_10_gram15_checked box12864_10_gram16_checked

def box12864_10_gram12 : Tree 12 := .split 3 0xb164a6716194 5 6 (83137151660413) box12864_10_gram13 box12864_10_gram14
private theorem box12864_10_gram12_checked : box12864_10_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram12_run box12864_10_gram12_left_eq box12864_10_gram12_right_eq box12864_10_gram13_checked box12864_10_gram14_checked

def box12864_10_gram10 : Tree 12 := .split 17 0x91a2a964a671619491a2a964a671619491a2a964a67161b46194b1a291a2b265a654 4 6 (-93197953583197) box12864_10_gram11 box12864_10_gram12
private theorem box12864_10_gram10_checked : box12864_10_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram10_run box12864_10_gram10_left_eq box12864_10_gram10_right_eq box12864_10_gram11_checked box12864_10_gram12_checked

def box12864_10_gram8 : Tree 12 := .split 0 0x0 5 6 (63560007395025) box12864_10_gram9 box12864_10_gram10
private theorem box12864_10_gram8_checked : box12864_10_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram8_run box12864_10_gram8_left_eq box12864_10_gram8_right_eq box12864_10_gram9_checked box12864_10_gram10_checked

private theorem box12864_10_gram17_run : box12864_10_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_10_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_10_gram7_right

private def box12864_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram7_right 0 0 5 6 (63560007395025) false).map Grid.toRows)
private def box12864_10_gram17_left : Option (Grid 12) := box12864_10_gram17_leftRows.map Grid.ofRows
private theorem box12864_10_gram17_left_eq : splitChild? row12864Orientation.signs box12864_10_gram7_right 0 0 5 6 (63560007395025) false = box12864_10_gram17_left := by decide +kernel

private def box12864_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram7_right 0 0 5 6 (63560007395025) true).map Grid.toRows)
private def box12864_10_gram17_right : Option (Grid 12) := box12864_10_gram17_rightRows.map Grid.ofRows
private theorem box12864_10_gram17_right_eq : splitChild? row12864Orientation.signs box12864_10_gram7_right 0 0 5 6 (63560007395025) true = box12864_10_gram17_right := by decide +kernel

private def box12864_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram17_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_10_gram18_run0 : Option (Grid 12) := box12864_10_gram18_run0Rows.map Grid.ofRows
private theorem box12864_10_gram18_run0_eq : (box12864_10_gram17_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_10_gram18_run0 := by decide +kernel

private theorem box12864_10_gram18_run : box12864_10_gram17_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_10_gram18_run0 :=
  box12864_10_gram18_run0_eq

def box12864_10_gram18 : Tree 12 := .close 1 0xb265
private theorem box12864_10_gram18_checked : box12864_10_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram18_run (by decide +kernel)

private def box12864_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_10_gram19_run0 : Option (Grid 12) := box12864_10_gram19_run0Rows.map Grid.ofRows
private theorem box12864_10_gram19_run0_eq : (box12864_10_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_10_gram19_run0 := by decide +kernel

private theorem box12864_10_gram19_run : box12864_10_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_10_gram19_run0 :=
  box12864_10_gram19_run0_eq

private def box12864_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram19_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box12864_10_gram19_left : Option (Grid 12) := box12864_10_gram19_leftRows.map Grid.ofRows
private theorem box12864_10_gram19_left_eq : splitChild? row12864Orientation.signs box12864_10_gram19_run0 0 0 4 6 (-47336463770566) false = box12864_10_gram19_left := by decide +kernel

private def box12864_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram19_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box12864_10_gram19_right : Option (Grid 12) := box12864_10_gram19_rightRows.map Grid.ofRows
private theorem box12864_10_gram19_right_eq : splitChild? row12864Orientation.signs box12864_10_gram19_run0 0 0 4 6 (-47336463770566) true = box12864_10_gram19_right := by decide +kernel

private def box12864_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram19_left.bind (run row12864Orientation.signs 16 0x61a7a671619491a2a964a671619491a2a964a671619491a242b661b4a964a654))).map Grid.toRows)
private def box12864_10_gram20_run0 : Option (Grid 12) := box12864_10_gram20_run0Rows.map Grid.ofRows
private theorem box12864_10_gram20_run0_eq : (box12864_10_gram19_left.bind (run row12864Orientation.signs 16 0x61a7a671619491a2a964a671619491a2a964a671619491a242b661b4a964a654)) = box12864_10_gram20_run0 := by decide +kernel

private theorem box12864_10_gram20_run : box12864_10_gram19_left.bind (run row12864Orientation.signs 16 0x61a7a671619491a2a964a671619491a2a964a671619491a242b661b4a964a654) = box12864_10_gram20_run0 :=
  box12864_10_gram20_run0_eq

private def box12864_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram20_run0 0 0 5 6 (83137151660413) false).map Grid.toRows)
private def box12864_10_gram20_left : Option (Grid 12) := box12864_10_gram20_leftRows.map Grid.ofRows
private theorem box12864_10_gram20_left_eq : splitChild? row12864Orientation.signs box12864_10_gram20_run0 0 0 5 6 (83137151660413) false = box12864_10_gram20_left := by decide +kernel

private def box12864_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram20_run0 0 0 5 6 (83137151660413) true).map Grid.toRows)
private def box12864_10_gram20_right : Option (Grid 12) := box12864_10_gram20_rightRows.map Grid.ofRows
private theorem box12864_10_gram20_right_eq : splitChild? row12864Orientation.signs box12864_10_gram20_run0 0 0 5 6 (83137151660413) true = box12864_10_gram20_right := by decide +kernel

private def box12864_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram20_left.bind (run row12864Orientation.signs 32 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a6714031402121304320321063a761a791652165a1645164b952a6714031a32121304320321061a7216595a4a1946194a9644031213043203210916521655164a25461a7b26542659564a654))).map Grid.toRows)
private def box12864_10_gram21_run0 : Option (Grid 12) := box12864_10_gram21_run0Rows.map Grid.ofRows
private theorem box12864_10_gram21_run0_eq : (box12864_10_gram20_left.bind (run row12864Orientation.signs 32 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a6714031402121304320321063a761a791652165a1645164b952a6714031a32121304320321061a7216595a4a1946194a9644031213043203210916521655164a25461a7b26542659564a654)) = box12864_10_gram21_run0 := by decide +kernel

private def box12864_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram21_run0.bind (run row12864Orientation.signs 24 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a67140314021213043203210))).map Grid.toRows)
private def box12864_10_gram21_run32 : Option (Grid 12) := box12864_10_gram21_run32Rows.map Grid.ofRows
private theorem box12864_10_gram21_run32_eq : (box12864_10_gram21_run0.bind (run row12864Orientation.signs 24 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a67140314021213043203210)) = box12864_10_gram21_run32 := by decide +kernel

private theorem box12864_10_gram21_run : box12864_10_gram20_left.bind (run row12864Orientation.signs 56 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a6714031402121304320321063a761a791652165a1645164b952a6714031a32121304320321061a7216595a4a1946194a9644031213043203210916521655164a25461a7b26542659564a654) = box12864_10_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 24 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a6714031402121304320321063a761a791652165a1645164b952a6714031a32121304320321061a7216595a4a1946194a9644031213043203210916521655164a25461a7b26542659564a654 box12864_10_gram21_run0_eq (box12864_10_gram21_run32_eq)

def box12864_10_gram21 : Tree 12 := .close 56 0x921090b8b96595a4a9649164b062a6719051903161a795a4a964a1649164516460435042a6714031402121304320321063a761a791652165a1645164b952a6714031a32121304320321061a7216595a4a1946194a9644031213043203210916521655164a25461a7b26542659564a654
private theorem box12864_10_gram21_checked : box12864_10_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram21_run (by decide +kernel)

private def box12864_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram20_right.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a16451645362615232414031213043206395516453625142a67132414031213043206395619491a2536232414031213043203241403121303241432085b68695b465b2654265a96495645364a654))).map Grid.toRows)
private def box12864_10_gram22_run0 : Option (Grid 12) := box12864_10_gram22_run0Rows.map Grid.ofRows
private theorem box12864_10_gram22_run0_eq : (box12864_10_gram20_right.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a16451645362615232414031213043206395516453625142a67132414031213043206395619491a2536232414031213043203241403121303241432085b68695b465b2654265a96495645364a654)) = box12864_10_gram22_run0 := by decide +kernel

private def box12864_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram22_run0.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a164516453626152324140312130))).map Grid.toRows)
private def box12864_10_gram22_run32 : Option (Grid 12) := box12864_10_gram22_run32Rows.map Grid.ofRows
private theorem box12864_10_gram22_run32_eq : (box12864_10_gram22_run0.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a164516453626152324140312130)) = box12864_10_gram22_run32 := by decide +kernel

private def box12864_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram22_run32.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165))).map Grid.toRows)
private def box12864_10_gram22_run64 : Option (Grid 12) := box12864_10_gram22_run64Rows.map Grid.ofRows
private theorem box12864_10_gram22_run64_eq : (box12864_10_gram22_run32.bind (run row12864Orientation.signs 32 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165)) = box12864_10_gram22_run64 := by decide +kernel

private def box12864_10_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram22_run64.bind (run row12864Orientation.signs 17 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051))).map Grid.toRows)
private def box12864_10_gram22_run96 : Option (Grid 12) := box12864_10_gram22_run96Rows.map Grid.ofRows
private theorem box12864_10_gram22_run96_eq : (box12864_10_gram22_run64.bind (run row12864Orientation.signs 17 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051)) = box12864_10_gram22_run96 := by decide +kernel

private theorem box12864_10_gram22_run : box12864_10_gram20_right.bind (run row12864Orientation.signs 113 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a16451645362615232414031213043206395516453625142a67132414031213043206395619491a2536232414031213043203241403121303241432085b68695b465b2654265a96495645364a654) = box12864_10_gram22_run96 :=
  run_from_eq row12864Orientation.signs 32 81 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a16451645362615232414031213043206395516453625142a67132414031213043206395619491a2536232414031213043203241403121303241432085b68695b465b2654265a96495645364a654 box12864_10_gram22_run0_eq (run_from_eq row12864Orientation.signs 32 49 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a164516453626152324140312130 box12864_10_gram22_run32_eq (run_from_eq row12864Orientation.signs 32 17 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165 box12864_10_gram22_run64_eq (box12864_10_gram22_run96_eq)))

private def box12864_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram22_run96 0 0 4 6 (-58801836223724) false).map Grid.toRows)
private def box12864_10_gram22_left : Option (Grid 12) := box12864_10_gram22_leftRows.map Grid.ofRows
private theorem box12864_10_gram22_left_eq : splitChild? row12864Orientation.signs box12864_10_gram22_run96 0 0 4 6 (-58801836223724) false = box12864_10_gram22_left := by decide +kernel

private def box12864_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram22_run96 0 0 4 6 (-58801836223724) true).map Grid.toRows)
private def box12864_10_gram22_right : Option (Grid 12) := box12864_10_gram22_rightRows.map Grid.ofRows
private theorem box12864_10_gram22_right_eq : splitChild? row12864Orientation.signs box12864_10_gram22_run96 0 0 4 6 (-58801836223724) true = box12864_10_gram22_right := by decide +kernel

private def box12864_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram22_left.bind (run row12864Orientation.signs 10 0x921090b8b965b9a4a96495649164b06290519041))).map Grid.toRows)
private def box12864_10_gram23_run0 : Option (Grid 12) := box12864_10_gram23_run0Rows.map Grid.ofRows
private theorem box12864_10_gram23_run0_eq : (box12864_10_gram22_left.bind (run row12864Orientation.signs 10 0x921090b8b965b9a4a96495649164b06290519041)) = box12864_10_gram23_run0 := by decide +kernel

private theorem box12864_10_gram23_run : box12864_10_gram22_left.bind (run row12864Orientation.signs 10 0x921090b8b965b9a4a96495649164b06290519041) = box12864_10_gram23_run0 :=
  box12864_10_gram23_run0_eq

def box12864_10_gram23 : Tree 12 := .close 10 0x921090b8b965b9a4a96495649164b06290519041
private theorem box12864_10_gram23_checked : box12864_10_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram23_run (by decide +kernel)

private def box12864_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram22_right.bind (run row12864Orientation.signs 32 0x952090b850b8b098508785b692b686b58695b9659065b9a495a4b964a964a65485735073875360435362b0625062605275a1a67185719051705190419031403143203210))).map Grid.toRows)
private def box12864_10_gram24_run0 : Option (Grid 12) := box12864_10_gram24_run0Rows.map Grid.ofRows
private theorem box12864_10_gram24_run0_eq : (box12864_10_gram22_right.bind (run row12864Orientation.signs 32 0x952090b850b8b098508785b692b686b58695b9659065b9a495a4b964a964a65485735073875360435362b0625062605275a1a67185719051705190419031403143203210)) = box12864_10_gram24_run0 := by decide +kernel

private def box12864_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram24_run0.bind (run row12864Orientation.signs 2 0x952090b8))).map Grid.toRows)
private def box12864_10_gram24_run32 : Option (Grid 12) := box12864_10_gram24_run32Rows.map Grid.ofRows
private theorem box12864_10_gram24_run32_eq : (box12864_10_gram24_run0.bind (run row12864Orientation.signs 2 0x952090b8)) = box12864_10_gram24_run32 := by decide +kernel

private theorem box12864_10_gram24_run : box12864_10_gram22_right.bind (run row12864Orientation.signs 34 0x952090b850b8b098508785b692b686b58695b9659065b9a495a4b964a964a65485735073875360435362b0625062605275a1a67185719051705190419031403143203210) = box12864_10_gram24_run32 :=
  run_from_eq row12864Orientation.signs 32 2 0x952090b850b8b098508785b692b686b58695b9659065b9a495a4b964a964a65485735073875360435362b0625062605275a1a67185719051705190419031403143203210 box12864_10_gram24_run0_eq (box12864_10_gram24_run32_eq)

def box12864_10_gram24 : Tree 12 := .close 34 0x952090b850b8b098508785b692b686b58695b9659065b9a495a4b964a964a65485735073875360435362b0625062605275a1a67185719051705190419031403143203210
private theorem box12864_10_gram24_checked : box12864_10_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram24_run (by decide +kernel)

def box12864_10_gram22 : Tree 12 := .split 113 0x85b6869563752165a1648573817350738753604391a253625162615275a1a6717051403121304320321063952165a964a164516453625062615275a1a671403121304320321063952165a1645164604353626152a671403121304320321063952165a164516453626152a671403121304320321063952165a164516453626152213032106395216551646152a671403121304320a16451645362615232414031213043206395516453625142a67132414031213043206395619491a2536232414031213043203241403121303241432085b68695b465b2654265a96495645364a654 4 6 (-58801836223724) box12864_10_gram23 box12864_10_gram24
private theorem box12864_10_gram22_checked : box12864_10_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram22_run box12864_10_gram22_left_eq box12864_10_gram22_right_eq box12864_10_gram23_checked box12864_10_gram24_checked

def box12864_10_gram20 : Tree 12 := .split 16 0x61a7a671619491a2a964a671619491a2a964a671619491a242b661b4a964a654 5 6 (83137151660413) box12864_10_gram21 box12864_10_gram22
private theorem box12864_10_gram20_checked : box12864_10_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram20_run box12864_10_gram20_left_eq box12864_10_gram20_right_eq box12864_10_gram21_checked box12864_10_gram22_checked

private def box12864_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram19_right.bind (run row12864Orientation.signs 32 0x63a75120506232414031a321213043206043324140312130432063a732414031a32121304320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654))).map Grid.toRows)
private def box12864_10_gram25_run0 : Option (Grid 12) := box12864_10_gram25_run0Rows.map Grid.ofRows
private theorem box12864_10_gram25_run0_eq : (box12864_10_gram19_right.bind (run row12864Orientation.signs 32 0x63a75120506232414031a321213043206043324140312130432063a732414031a32121304320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654)) = box12864_10_gram25_run0 := by decide +kernel

private def box12864_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram25_run0.bind (run row12864Orientation.signs 10 0x63a75120506232414031a3212130432060433241))).map Grid.toRows)
private def box12864_10_gram25_run32 : Option (Grid 12) := box12864_10_gram25_run32Rows.map Grid.ofRows
private theorem box12864_10_gram25_run32_eq : (box12864_10_gram25_run0.bind (run row12864Orientation.signs 10 0x63a75120506232414031a3212130432060433241)) = box12864_10_gram25_run32 := by decide +kernel

private theorem box12864_10_gram25_run : box12864_10_gram19_right.bind (run row12864Orientation.signs 42 0x63a75120506232414031a321213043206043324140312130432063a732414031a32121304320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654) = box12864_10_gram25_run32 :=
  run_from_eq row12864Orientation.signs 32 10 0x63a75120506232414031a321213043206043324140312130432063a732414031a32121304320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654 box12864_10_gram25_run0_eq (box12864_10_gram25_run32_eq)

private def box12864_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram25_run32 0 0 5 6 (83137151660413) false).map Grid.toRows)
private def box12864_10_gram25_left : Option (Grid 12) := box12864_10_gram25_leftRows.map Grid.ofRows
private theorem box12864_10_gram25_left_eq : splitChild? row12864Orientation.signs box12864_10_gram25_run32 0 0 5 6 (83137151660413) false = box12864_10_gram25_left := by decide +kernel

private def box12864_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram25_run32 0 0 5 6 (83137151660413) true).map Grid.toRows)
private def box12864_10_gram25_right : Option (Grid 12) := box12864_10_gram25_rightRows.map Grid.ofRows
private theorem box12864_10_gram25_right_eq : splitChild? row12864Orientation.signs box12864_10_gram25_run32 0 0 5 6 (83137151660413) true = box12864_10_gram25_right := by decide +kernel

private def box12864_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram25_left.bind (run row12864Orientation.signs 30 0x621060a7a054a073704360435062403140212130432063a774657054604375a1324160414031a321402121402130432063a761a774a642655164a654))).map Grid.toRows)
private def box12864_10_gram26_run0 : Option (Grid 12) := box12864_10_gram26_run0Rows.map Grid.ofRows
private theorem box12864_10_gram26_run0_eq : (box12864_10_gram25_left.bind (run row12864Orientation.signs 30 0x621060a7a054a073704360435062403140212130432063a774657054604375a1324160414031a321402121402130432063a761a774a642655164a654)) = box12864_10_gram26_run0 := by decide +kernel

private theorem box12864_10_gram26_run : box12864_10_gram25_left.bind (run row12864Orientation.signs 30 0x621060a7a054a073704360435062403140212130432063a774657054604375a1324160414031a321402121402130432063a761a774a642655164a654) = box12864_10_gram26_run0 :=
  box12864_10_gram26_run0_eq

def box12864_10_gram26 : Tree 12 := .close 30 0x621060a7a054a073704360435062403140212130432063a774657054604375a1324160414031a321402121402130432063a761a774a642655164a654
private theorem box12864_10_gram26_checked : box12864_10_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram26_run (by decide +kernel)

private def box12864_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram25_right.bind (run row12864Orientation.signs 32 0x50b85087708580757583857387535362506275a1324185b063402130432085b686955164b0436043b0625062615261323241403140212140213043206395b465b2654265536451646043536232414031402121304320))).map Grid.toRows)
private def box12864_10_gram27_run0 : Option (Grid 12) := box12864_10_gram27_run0Rows.map Grid.ofRows
private theorem box12864_10_gram27_run0_eq : (box12864_10_gram25_right.bind (run row12864Orientation.signs 32 0x50b85087708580757583857387535362506275a1324185b063402130432085b686955164b0436043b0625062615261323241403140212140213043206395b465b2654265536451646043536232414031402121304320)) = box12864_10_gram27_run0 := by decide +kernel

private def box12864_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram27_run0.bind (run row12864Orientation.signs 11 0x50b85087708580757583857387535362506275a13241))).map Grid.toRows)
private def box12864_10_gram27_run32 : Option (Grid 12) := box12864_10_gram27_run32Rows.map Grid.ofRows
private theorem box12864_10_gram27_run32_eq : (box12864_10_gram27_run0.bind (run row12864Orientation.signs 11 0x50b85087708580757583857387535362506275a13241)) = box12864_10_gram27_run32 := by decide +kernel

private theorem box12864_10_gram27_run : box12864_10_gram25_right.bind (run row12864Orientation.signs 43 0x50b85087708580757583857387535362506275a1324185b063402130432085b686955164b0436043b0625062615261323241403140212140213043206395b465b2654265536451646043536232414031402121304320) = box12864_10_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 11 0x50b85087708580757583857387535362506275a1324185b063402130432085b686955164b0436043b0625062615261323241403140212140213043206395b465b2654265536451646043536232414031402121304320 box12864_10_gram27_run0_eq (box12864_10_gram27_run32_eq)

def box12864_10_gram27 : Tree 12 := .close 43 0x50b85087708580757583857387535362506275a1324185b063402130432085b686955164b0436043b0625062615261323241403140212140213043206395b465b2654265536451646043536232414031402121304320
private theorem box12864_10_gram27_checked : box12864_10_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram27_run (by decide +kernel)

def box12864_10_gram25 : Tree 12 := .split 42 0x63a75120506232414031a321213043206043324140312130432063a732414031a32121304320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654 5 6 (83137151660413) box12864_10_gram26 box12864_10_gram27
private theorem box12864_10_gram25_checked : box12864_10_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram25_run box12864_10_gram25_left_eq box12864_10_gram25_right_eq box12864_10_gram26_checked box12864_10_gram27_checked

def box12864_10_gram19 : Tree 12 := .split 2 0xb1a2b265 4 6 (-47336463770566) box12864_10_gram20 box12864_10_gram25
private theorem box12864_10_gram19_checked : box12864_10_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram19_run box12864_10_gram19_left_eq box12864_10_gram19_right_eq box12864_10_gram20_checked box12864_10_gram25_checked

def box12864_10_gram17 : Tree 12 := .split 0 0x0 5 6 (63560007395025) box12864_10_gram18 box12864_10_gram19
private theorem box12864_10_gram17_checked : box12864_10_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram17_run box12864_10_gram17_left_eq box12864_10_gram17_right_eq box12864_10_gram18_checked box12864_10_gram19_checked

def box12864_10_gram7 : Tree 12 := .split 0 0x0 4 6 (-70267208676881) box12864_10_gram8 box12864_10_gram17
private theorem box12864_10_gram7_checked : box12864_10_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram7_run box12864_10_gram7_left_eq box12864_10_gram7_right_eq box12864_10_gram8_checked box12864_10_gram17_checked

private def box12864_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram6_right.bind (run row12864Orientation.signs 3 0xb98786959765))).map Grid.toRows)
private def box12864_10_gram28_run0 : Option (Grid 12) := box12864_10_gram28_run0Rows.map Grid.ofRows
private theorem box12864_10_gram28_run0_eq : (box12864_10_gram6_right.bind (run row12864Orientation.signs 3 0xb98786959765)) = box12864_10_gram28_run0 := by decide +kernel

private theorem box12864_10_gram28_run : box12864_10_gram6_right.bind (run row12864Orientation.signs 3 0xb98786959765) = box12864_10_gram28_run0 :=
  box12864_10_gram28_run0_eq

private def box12864_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram28_run0 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box12864_10_gram28_left : Option (Grid 12) := box12864_10_gram28_leftRows.map Grid.ofRows
private theorem box12864_10_gram28_left_eq : splitChild? row12864Orientation.signs box12864_10_gram28_run0 0 0 4 6 (-70267208676881) false = box12864_10_gram28_left := by decide +kernel

private def box12864_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram28_run0 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box12864_10_gram28_right : Option (Grid 12) := box12864_10_gram28_rightRows.map Grid.ofRows
private theorem box12864_10_gram28_right_eq : splitChild? row12864Orientation.signs box12864_10_gram28_run0 0 0 4 6 (-70267208676881) true = box12864_10_gram28_right := by decide +kernel

private def box12864_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram28_left.bind (run row12864Orientation.signs 32 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a6546354645353622130321021a974a575a465a4a974a674a9645364a65474a5647563b475a465a4a67474a5b475647575a474a575a474a575a474a575a474a575a443b774a5746565a47564))).map Grid.toRows)
private def box12864_10_gram29_run0 : Option (Grid 12) := box12864_10_gram29_run0Rows.map Grid.ofRows
private theorem box12864_10_gram29_run0_eq : (box12864_10_gram28_left.bind (run row12864Orientation.signs 32 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a6546354645353622130321021a974a575a465a4a974a674a9645364a65474a5647563b475a465a4a67474a5b475647575a474a575a474a575a474a575a474a575a443b774a5746565a47564)) = box12864_10_gram29_run0 := by decide +kernel

private def box12864_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram29_run0.bind (run row12864Orientation.signs 32 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a65463546453536221303210))).map Grid.toRows)
private def box12864_10_gram29_run32 : Option (Grid 12) := box12864_10_gram29_run32Rows.map Grid.ofRows
private theorem box12864_10_gram29_run32_eq : (box12864_10_gram29_run0.bind (run row12864Orientation.signs 32 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a65463546453536221303210)) = box12864_10_gram29_run32 := by decide +kernel

private def box12864_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram29_run32.bind (run row12864Orientation.signs 3 0x321021a992b6))).map Grid.toRows)
private def box12864_10_gram29_run64 : Option (Grid 12) := box12864_10_gram29_run64Rows.map Grid.ofRows
private theorem box12864_10_gram29_run64_eq : (box12864_10_gram29_run32.bind (run row12864Orientation.signs 3 0x321021a992b6)) = box12864_10_gram29_run64 := by decide +kernel

private theorem box12864_10_gram29_run : box12864_10_gram28_left.bind (run row12864Orientation.signs 67 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a6546354645353622130321021a974a575a465a4a974a674a9645364a65474a5647563b475a465a4a67474a5b475647575a474a575a474a575a474a575a474a575a443b774a5746565a47564) = box12864_10_gram29_run64 :=
  run_from_eq row12864Orientation.signs 32 35 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a6546354645353622130321021a974a575a465a4a974a674a9645364a65474a5647563b475a465a4a67474a5b475647575a474a575a474a575a474a575a474a575a443b774a5746565a47564 box12864_10_gram29_run0_eq (run_from_eq row12864Orientation.signs 32 3 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a65463546453536221303210 box12864_10_gram29_run32_eq (box12864_10_gram29_run64_eq))

def box12864_10_gram29 : Tree 12 := .close 67 0x321021a992b6b265326565a4b964a9645364a6546354645391a253622130321021a992b6b975b475b26575a465a4a974a6749574a96497645364a6546354645353622130321021a974a575a465a4a974a674a9645364a65474a5647563b475a465a4a67474a5b475647575a474a575a474a575a474a575a474a575a443b774a5746565a47564
private theorem box12864_10_gram29_checked : box12864_10_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram29_run (by decide +kernel)

private theorem box12864_10_gram30_run : box12864_10_gram28_right.bind (run row12864Orientation.signs 0 0x0) = box12864_10_gram28_right :=
  run_from_zero row12864Orientation.signs 0 box12864_10_gram28_right

private def box12864_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram28_right 0 0 5 6 (134603853777524) false).map Grid.toRows)
private def box12864_10_gram30_left : Option (Grid 12) := box12864_10_gram30_leftRows.map Grid.ofRows
private theorem box12864_10_gram30_left_eq : splitChild? row12864Orientation.signs box12864_10_gram28_right 0 0 5 6 (134603853777524) false = box12864_10_gram30_left := by decide +kernel

private def box12864_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram28_right 0 0 5 6 (134603853777524) true).map Grid.toRows)
private def box12864_10_gram30_right : Option (Grid 12) := box12864_10_gram30_rightRows.map Grid.ofRows
private theorem box12864_10_gram30_right_eq : splitChild? row12864Orientation.signs box12864_10_gram28_right 0 0 5 6 (134603853777524) true = box12864_10_gram30_right := by decide +kernel

private def box12864_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265))).map Grid.toRows)
private def box12864_10_gram31_run0 : Option (Grid 12) := box12864_10_gram31_run0Rows.map Grid.ofRows
private theorem box12864_10_gram31_run0_eq : (box12864_10_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265)) = box12864_10_gram31_run0 := by decide +kernel

private theorem box12864_10_gram31_run : box12864_10_gram30_left.bind (run row12864Orientation.signs 2 0x85b6b265) = box12864_10_gram31_run0 :=
  box12864_10_gram31_run0_eq

private def box12864_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram31_run0 0 0 4 6 (-47336463770566) false).map Grid.toRows)
private def box12864_10_gram31_left : Option (Grid 12) := box12864_10_gram31_leftRows.map Grid.ofRows
private theorem box12864_10_gram31_left_eq : splitChild? row12864Orientation.signs box12864_10_gram31_run0 0 0 4 6 (-47336463770566) false = box12864_10_gram31_left := by decide +kernel

private def box12864_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram31_run0 0 0 4 6 (-47336463770566) true).map Grid.toRows)
private def box12864_10_gram31_right : Option (Grid 12) := box12864_10_gram31_rightRows.map Grid.ofRows
private theorem box12864_10_gram31_right_eq : splitChild? row12864Orientation.signs box12864_10_gram31_run0 0 0 4 6 (-47336463770566) true = box12864_10_gram31_right := by decide +kernel

private def box12864_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2a8b743b77465a964b3645364a654))).map Grid.toRows)
private def box12864_10_gram32_run0 : Option (Grid 12) := box12864_10_gram32_run0Rows.map Grid.ofRows
private theorem box12864_10_gram32_run0_eq : (box12864_10_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2a8b743b77465a964b3645364a654)) = box12864_10_gram32_run0 := by decide +kernel

private theorem box12864_10_gram32_run : box12864_10_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2a8b743b77465a964b3645364a654) = box12864_10_gram32_run0 :=
  box12864_10_gram32_run0_eq

private def box12864_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram32_run0 0 0 5 6 (118659074851662) false).map Grid.toRows)
private def box12864_10_gram32_left : Option (Grid 12) := box12864_10_gram32_leftRows.map Grid.ofRows
private theorem box12864_10_gram32_left_eq : splitChild? row12864Orientation.signs box12864_10_gram32_run0 0 0 5 6 (118659074851662) false = box12864_10_gram32_left := by decide +kernel

private def box12864_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_10_gram32_run0 0 0 5 6 (118659074851662) true).map Grid.toRows)
private def box12864_10_gram32_right : Option (Grid 12) := box12864_10_gram32_rightRows.map Grid.ofRows
private theorem box12864_10_gram32_right_eq : splitChild? row12864Orientation.signs box12864_10_gram32_run0 0 0 5 6 (118659074851662) true = box12864_10_gram32_right := by decide +kernel

private def box12864_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram32_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164b1a253626152324140312130432051b785b692b686b56395ba75b1a25362324140312130432075ba426563b4ba64b1643241403185b642b686b5b465b2655164))).map Grid.toRows)
private def box12864_10_gram33_run0 : Option (Grid 12) := box12864_10_gram33_run0Rows.map Grid.ofRows
private theorem box12864_10_gram33_run0_eq : (box12864_10_gram32_left.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164b1a253626152324140312130432051b785b692b686b56395ba75b1a25362324140312130432075ba426563b4ba64b1643241403185b642b686b5b465b2655164)) = box12864_10_gram33_run0 := by decide +kernel

private def box12864_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram33_run0.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164))).map Grid.toRows)
private def box12864_10_gram33_run32 : Option (Grid 12) := box12864_10_gram33_run32Rows.map Grid.ofRows
private theorem box12864_10_gram33_run32_eq : (box12864_10_gram33_run0.bind (run row12864Orientation.signs 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164)) = box12864_10_gram33_run32 := by decide +kernel

private theorem box12864_10_gram33_run : box12864_10_gram32_left.bind (run row12864Orientation.signs 64 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164b1a253626152324140312130432051b785b692b686b56395ba75b1a25362324140312130432075ba426563b4ba64b1643241403185b642b686b5b465b2655164) = box12864_10_gram33_run32 :=
  run_from_eq row12864Orientation.signs 32 32 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164b1a253626152324140312130432051b785b692b686b56395ba75b1a25362324140312130432075ba426563b4ba64b1643241403185b642b686b5b465b2655164 box12864_10_gram33_run0_eq (box12864_10_gram33_run32_eq)

def box12864_10_gram33 : Tree 12 := .close 64 0x312021b632b5b18381a2a89253626152b342324121304320321051b792b682b621b686b56395a164b1a25362b9526152324140312130432051b721a66395a164b1a253626152324140312130432051b785b692b686b56395ba75b1a25362324140312130432075ba426563b4ba64b1643241403185b642b686b5b465b2655164
private theorem box12864_10_gram33_checked : box12864_10_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12864_10_gram33_run (by decide +kernel)

private def box12864_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram32_right.bind (run row12864Orientation.signs 19 0xb43243212130321042bab387218782b642b6879686b572b5b4a586959765b265ba647564a654))).map Grid.toRows)
private def box12864_10_gram34_run0 : Option (Grid 12) := box12864_10_gram34_run0Rows.map Grid.ofRows
private theorem box12864_10_gram34_run0_eq : (box12864_10_gram32_right.bind (run row12864Orientation.signs 19 0xb43243212130321042bab387218782b642b6879686b572b5b4a586959765b265ba647564a654)) = box12864_10_gram34_run0 := by decide +kernel

private theorem box12864_10_gram34_run : box12864_10_gram32_right.bind (run row12864Orientation.signs 19 0xb43243212130321042bab387218782b642b6879686b572b5b4a586959765b265ba647564a654) = box12864_10_gram34_run0 :=
  box12864_10_gram34_run0_eq

def box12864_10_gram34 : Tree 12 := .close 19 0xb43243212130321042bab387218782b642b6879686b572b5b4a586959765b265ba647564a654
private theorem box12864_10_gram34_checked : box12864_10_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram34_run (by decide +kernel)

def box12864_10_gram32 : Tree 12 := .split 9 0x619491a2a8b743b77465a964b3645364a654 5 6 (118659074851662) box12864_10_gram33 box12864_10_gram34
private theorem box12864_10_gram32_checked : box12864_10_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram32_run box12864_10_gram32_left_eq box12864_10_gram32_right_eq box12864_10_gram33_checked box12864_10_gram34_checked

private def box12864_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram31_right.bind (run row12864Orientation.signs 32 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a1324140312150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_10_gram35_run0 : Option (Grid 12) := box12864_10_gram35_run0Rows.map Grid.ofRows
private theorem box12864_10_gram35_run0_eq : (box12864_10_gram31_right.bind (run row12864Orientation.signs 32 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a1324140312150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_10_gram35_run0 := by decide +kernel

private def box12864_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram35_run0.bind (run row12864Orientation.signs 32 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a13241403121502130432051206395))).map Grid.toRows)
private def box12864_10_gram35_run32 : Option (Grid 12) := box12864_10_gram35_run32Rows.map Grid.ofRows
private theorem box12864_10_gram35_run32_eq : (box12864_10_gram35_run0.bind (run row12864Orientation.signs 32 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a13241403121502130432051206395)) = box12864_10_gram35_run32 := by decide +kernel

private def box12864_10_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram35_run32.bind (run row12864Orientation.signs 3 0x608260528231))).map Grid.toRows)
private def box12864_10_gram35_run64 : Option (Grid 12) := box12864_10_gram35_run64Rows.map Grid.ofRows
private theorem box12864_10_gram35_run64_eq : (box12864_10_gram35_run32.bind (run row12864Orientation.signs 3 0x608260528231)) = box12864_10_gram35_run64 := by decide +kernel

private theorem box12864_10_gram35_run : box12864_10_gram31_right.bind (run row12864Orientation.signs 67 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a1324140312150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_10_gram35_run64 :=
  run_from_eq row12864Orientation.signs 32 35 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a1324140312150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_10_gram35_run0_eq (run_from_eq row12864Orientation.signs 32 3 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a13241403121502130432051206395 box12864_10_gram35_run32_eq (box12864_10_gram35_run64_eq))

def box12864_10_gram35 : Tree 12 := .close 67 0x60826052823121502130321082b686b5869585738173507387535362506275a17580215021305120321063957085875360435362506275a1324140312150213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_10_gram35_checked : box12864_10_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram35_run (by decide +kernel)

def box12864_10_gram31 : Tree 12 := .split 2 0x85b6b265 4 6 (-47336463770566) box12864_10_gram32 box12864_10_gram35
private theorem box12864_10_gram31_checked : box12864_10_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box12864_10_gram31_run box12864_10_gram31_left_eq box12864_10_gram31_right_eq box12864_10_gram32_checked box12864_10_gram35_checked

private def box12864_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_10_gram30_right.bind (run row12864Orientation.signs 3 0x968786959765))).map Grid.toRows)
private def box12864_10_gram36_run0 : Option (Grid 12) := box12864_10_gram36_run0Rows.map Grid.ofRows
private theorem box12864_10_gram36_run0_eq : (box12864_10_gram30_right.bind (run row12864Orientation.signs 3 0x968786959765)) = box12864_10_gram36_run0 := by decide +kernel

private theorem box12864_10_gram36_run : box12864_10_gram30_right.bind (run row12864Orientation.signs 3 0x968786959765) = box12864_10_gram36_run0 :=
  box12864_10_gram36_run0_eq

def box12864_10_gram36 : Tree 12 := .close 3 0x968786959765
private theorem box12864_10_gram36_checked : box12864_10_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box12864_10_gram36_run (by decide +kernel)

def box12864_10_gram30 : Tree 12 := .split 0 0x0 5 6 (134603853777524) box12864_10_gram31 box12864_10_gram36
private theorem box12864_10_gram30_checked : box12864_10_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram30_run box12864_10_gram30_left_eq box12864_10_gram30_right_eq box12864_10_gram31_checked box12864_10_gram36_checked

def box12864_10_gram28 : Tree 12 := .split 3 0xb98786959765 4 6 (-70267208676881) box12864_10_gram29 box12864_10_gram30
private theorem box12864_10_gram28_checked : box12864_10_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram28_run box12864_10_gram28_left_eq box12864_10_gram28_right_eq box12864_10_gram29_checked box12864_10_gram30_checked

def box12864_10_gram6 : Tree 12 := .split 0 0x0 5 6 (102714295925801) box12864_10_gram7 box12864_10_gram28
theorem box12864_10_gram6_checked : box12864_10_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_10_gram6_run box12864_10_gram6_left_eq box12864_10_gram6_right_eq box12864_10_gram7_checked box12864_10_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
