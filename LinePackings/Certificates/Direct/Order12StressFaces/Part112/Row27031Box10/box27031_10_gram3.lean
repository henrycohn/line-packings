module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_10_gram3_run : box27031_10_gram2_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram2_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram2_left

private def box27031_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram2_left 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box27031_10_gram3_left : Option (Grid 12) := box27031_10_gram3_leftRows.map Grid.ofRows
private theorem box27031_10_gram3_left_eq : splitChild? row27031Orientation.signs box27031_10_gram2_left 0 0 4 7 (-116128698489512) false = box27031_10_gram3_left := by decide +kernel

private def box27031_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram2_left 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box27031_10_gram3_right : Option (Grid 12) := box27031_10_gram3_rightRows.map Grid.ofRows
private theorem box27031_10_gram3_right_eq : splitChild? row27031Orientation.signs box27031_10_gram2_left 0 0 4 7 (-116128698489512) true = box27031_10_gram3_right := by decide +kernel

private theorem box27031_10_gram4_run : box27031_10_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram3_left

private def box27031_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram3_left 0 0 0 10 (-160961508263775) false).map Grid.toRows)
private def box27031_10_gram4_left : Option (Grid 12) := box27031_10_gram4_leftRows.map Grid.ofRows
private theorem box27031_10_gram4_left_eq : splitChild? row27031Orientation.signs box27031_10_gram3_left 0 0 0 10 (-160961508263775) false = box27031_10_gram4_left := by decide +kernel

private def box27031_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram3_left 0 0 0 10 (-160961508263775) true).map Grid.toRows)
private def box27031_10_gram4_right : Option (Grid 12) := box27031_10_gram4_rightRows.map Grid.ofRows
private theorem box27031_10_gram4_right_eq : splitChild? row27031Orientation.signs box27031_10_gram3_left 0 0 0 10 (-160961508263775) true = box27031_10_gram4_right := by decide +kernel

private def box27031_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram4_left.bind (run row27031Orientation.signs 16 0x425121508430a230541084a152a180a150a1a341a431a230a130a320a410a310))).map Grid.toRows)
private def box27031_10_gram5_run0 : Option (Grid 12) := box27031_10_gram5_run0Rows.map Grid.ofRows
private theorem box27031_10_gram5_run0_eq : (box27031_10_gram4_left.bind (run row27031Orientation.signs 16 0x425121508430a230541084a152a180a150a1a341a431a230a130a320a410a310)) = box27031_10_gram5_run0 := by decide +kernel

private theorem box27031_10_gram5_run : box27031_10_gram4_left.bind (run row27031Orientation.signs 16 0x425121508430a230541084a152a180a150a1a341a431a230a130a320a410a310) = box27031_10_gram5_run0 :=
  box27031_10_gram5_run0_eq

private def box27031_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram5_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram5_left : Option (Grid 12) := box27031_10_gram5_leftRows.map Grid.ofRows
private theorem box27031_10_gram5_left_eq : splitChild? row27031Orientation.signs box27031_10_gram5_run0 0 0 0 7 (70267208676881) false = box27031_10_gram5_left := by decide +kernel

private def box27031_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram5_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram5_right : Option (Grid 12) := box27031_10_gram5_rightRows.map Grid.ofRows
private theorem box27031_10_gram5_right_eq : splitChild? row27031Orientation.signs box27031_10_gram5_run0 0 0 0 7 (70267208676881) true = box27031_10_gram5_right := by decide +kernel

private def box27031_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram5_left.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a2703250a1302130a32021a5a253a07253213250a1302130a32021a5a253a35250a153213250a130a32021a5a2535321a1302130a320a253a352325052a775a0a270))).map Grid.toRows)
private def box27031_10_gram6_run0 : Option (Grid 12) := box27031_10_gram6_run0Rows.map Grid.ofRows
private theorem box27031_10_gram6_run0_eq : (box27031_10_gram5_left.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a2703250a1302130a32021a5a253a07253213250a1302130a32021a5a253a35250a153213250a130a32021a5a2535321a1302130a320a253a352325052a775a0a270)) = box27031_10_gram6_run0 := by decide +kernel

private def box27031_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram6_run0.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a270))).map Grid.toRows)
private def box27031_10_gram6_run32 : Option (Grid 12) := box27031_10_gram6_run32Rows.map Grid.ofRows
private theorem box27031_10_gram6_run32_eq : (box27031_10_gram6_run0.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a270)) = box27031_10_gram6_run32 := by decide +kernel

private def box27031_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram6_run32.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a1302130))).map Grid.toRows)
private def box27031_10_gram6_run64 : Option (Grid 12) := box27031_10_gram6_run64Rows.map Grid.ofRows
private theorem box27031_10_gram6_run64_eq : (box27031_10_gram6_run32.bind (run row27031Orientation.signs 32 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a1302130)) = box27031_10_gram6_run64 := by decide +kernel

private def box27031_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram6_run64.bind (run row27031Orientation.signs 18 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253))).map Grid.toRows)
private def box27031_10_gram6_run96 : Option (Grid 12) := box27031_10_gram6_run96Rows.map Grid.ofRows
private theorem box27031_10_gram6_run96_eq : (box27031_10_gram6_run64.bind (run row27031Orientation.signs 18 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253)) = box27031_10_gram6_run96 := by decide +kernel

private theorem box27031_10_gram6_run : box27031_10_gram5_left.bind (run row27031Orientation.signs 114 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a2703250a1302130a32021a5a253a07253213250a1302130a32021a5a253a35250a153213250a130a32021a5a2535321a1302130a320a253a352325052a775a0a270) = box27031_10_gram6_run96 :=
  run_from_eq row27031Orientation.signs 32 82 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a2703250a1302130a32021a5a253a07253213250a1302130a32021a5a253a35250a153213250a130a32021a5a2535321a1302130a320a253a352325052a775a0a270 box27031_10_gram6_run0_eq (run_from_eq row27031Orientation.signs 32 50 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a270 box27031_10_gram6_run32_eq (run_from_eq row27031Orientation.signs 32 18 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a1302130 box27031_10_gram6_run64_eq (box27031_10_gram6_run96_eq)))

def box27031_10_gram6 : Tree 12 := .close 114 0xa472a452a431543142315321a27074507540214021305420a320a120321052a742a7a253a072a352a4315431532175a0a270745032502140a13021307520a320541052a742a7a2532143a072a35250a1a43154314231532175a0a27074503250a13021307520a320541052a742a721a5a253a072a35250a1a4315431532175a0a27074503250a13021307520a320541052a721a5a253a072a35250a15431532175a0a2703250a1302130a32021a5a253a07253213250a1302130a32021a5a253a35250a153213250a130a32021a5a2535321a1302130a320a253a352325052a775a0a270
private theorem box27031_10_gram6_checked : box27031_10_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram6_run (by decide +kernel)

private def box27031_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram5_right.bind (run row27031Orientation.signs 25 0x3250213052103250213052103250213052103250213052103250213052103250213052103250213052103250213052103250))).map Grid.toRows)
private def box27031_10_gram7_run0 : Option (Grid 12) := box27031_10_gram7_run0Rows.map Grid.ofRows
private theorem box27031_10_gram7_run0_eq : (box27031_10_gram5_right.bind (run row27031Orientation.signs 25 0x3250213052103250213052103250213052103250213052103250213052103250213052103250213052103250213052103250)) = box27031_10_gram7_run0 := by decide +kernel

private theorem box27031_10_gram7_run : box27031_10_gram5_right.bind (run row27031Orientation.signs 25 0x3250213052103250213052103250213052103250213052103250213052103250213052103250213052103250213052103250) = box27031_10_gram7_run0 :=
  box27031_10_gram7_run0_eq

private def box27031_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram7_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram7_left : Option (Grid 12) := box27031_10_gram7_leftRows.map Grid.ofRows
private theorem box27031_10_gram7_left_eq : splitChild? row27031Orientation.signs box27031_10_gram7_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram7_left := by decide +kernel

private def box27031_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram7_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram7_right : Option (Grid 12) := box27031_10_gram7_rightRows.map Grid.ofRows
private theorem box27031_10_gram7_right_eq : splitChild? row27031Orientation.signs box27031_10_gram7_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram7_right := by decide +kernel

private def box27031_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram7_left.bind (run row27031Orientation.signs 32 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a7423132402130a21042a72143423132402130a21042a7423132402130a21042a7423132402130a21042313240213042313240213042313240213042a74231325021305210))).map Grid.toRows)
private def box27031_10_gram8_run0 : Option (Grid 12) := box27031_10_gram8_run0Rows.map Grid.ofRows
private theorem box27031_10_gram8_run0_eq : (box27031_10_gram7_left.bind (run row27031Orientation.signs 32 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a7423132402130a21042a72143423132402130a21042a7423132402130a21042a7423132402130a21042313240213042313240213042313240213042a74231325021305210)) = box27031_10_gram8_run0 := by decide +kernel

private def box27031_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram8_run0.bind (run row27031Orientation.signs 22 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a742313240))).map Grid.toRows)
private def box27031_10_gram8_run32 : Option (Grid 12) := box27031_10_gram8_run32Rows.map Grid.ofRows
private theorem box27031_10_gram8_run32_eq : (box27031_10_gram8_run0.bind (run row27031Orientation.signs 22 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a742313240)) = box27031_10_gram8_run32 := by decide +kernel

private theorem box27031_10_gram8_run : box27031_10_gram7_left.bind (run row27031Orientation.signs 54 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a7423132402130a21042a72143423132402130a21042a7423132402130a21042a7423132402130a21042313240213042313240213042313240213042a74231325021305210) = box27031_10_gram8_run32 :=
  run_from_eq row27031Orientation.signs 32 22 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a7423132402130a21042a72143423132402130a21042a7423132402130a21042a7423132402130a21042313240213042313240213042313240213042a74231325021305210 box27031_10_gram8_run0_eq (box27031_10_gram8_run32_eq)

private def box27031_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram8_run32 0 0 0 10 (-184406593189275) false).map Grid.toRows)
private def box27031_10_gram8_left : Option (Grid 12) := box27031_10_gram8_leftRows.map Grid.ofRows
private theorem box27031_10_gram8_left_eq : splitChild? row27031Orientation.signs box27031_10_gram8_run32 0 0 0 10 (-184406593189275) false = box27031_10_gram8_left := by decide +kernel

private def box27031_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram8_run32 0 0 0 10 (-184406593189275) true).map Grid.toRows)
private def box27031_10_gram8_right : Option (Grid 12) := box27031_10_gram8_rightRows.map Grid.ofRows
private theorem box27031_10_gram8_right_eq : splitChild? row27031Orientation.signs box27031_10_gram8_run32 0 0 0 10 (-184406593189275) true = box27031_10_gram8_right := by decide +kernel

private def box27031_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram8_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_10_gram9_run0 : Option (Grid 12) := box27031_10_gram9_run0Rows.map Grid.ofRows
private theorem box27031_10_gram9_run0_eq : (box27031_10_gram8_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_10_gram9_run0 := by decide +kernel

private theorem box27031_10_gram9_run : box27031_10_gram8_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_10_gram9_run0 :=
  box27031_10_gram9_run0_eq

def box27031_10_gram9 : Tree 12 := .close 1 0xa210
private theorem box27031_10_gram9_checked : box27031_10_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram9_run (by decide +kernel)

private def box27031_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram8_right.bind (run row27031Orientation.signs 3 0x214021303210))).map Grid.toRows)
private def box27031_10_gram10_run0 : Option (Grid 12) := box27031_10_gram10_run0Rows.map Grid.ofRows
private theorem box27031_10_gram10_run0_eq : (box27031_10_gram8_right.bind (run row27031Orientation.signs 3 0x214021303210)) = box27031_10_gram10_run0 := by decide +kernel

private theorem box27031_10_gram10_run : box27031_10_gram8_right.bind (run row27031Orientation.signs 3 0x214021303210) = box27031_10_gram10_run0 :=
  box27031_10_gram10_run0_eq

def box27031_10_gram10 : Tree 12 := .close 3 0x214021303210
private theorem box27031_10_gram10_checked : box27031_10_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram10_run (by decide +kernel)

def box27031_10_gram8 : Tree 12 := .split 54 0x42a7a253a4312130a120a2103210214021304210214332402130421042a7214332402130a21042a7423132402130a21042a72143423132402130a21042a7423132402130a21042a7423132402130a21042313240213042313240213042313240213042a74231325021305210 0 10 (-184406593189275) box27031_10_gram9 box27031_10_gram10
private theorem box27031_10_gram8_checked : box27031_10_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram8_run box27031_10_gram8_left_eq box27031_10_gram8_right_eq box27031_10_gram9_checked box27031_10_gram10_checked

private def box27031_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram7_right.bind (run row27031Orientation.signs 6 0x4270742070a842a742318740))).map Grid.toRows)
private def box27031_10_gram11_run0 : Option (Grid 12) := box27031_10_gram11_run0Rows.map Grid.ofRows
private theorem box27031_10_gram11_run0_eq : (box27031_10_gram7_right.bind (run row27031Orientation.signs 6 0x4270742070a842a742318740)) = box27031_10_gram11_run0 := by decide +kernel

private theorem box27031_10_gram11_run : box27031_10_gram7_right.bind (run row27031Orientation.signs 6 0x4270742070a842a742318740) = box27031_10_gram11_run0 :=
  box27031_10_gram11_run0_eq

def box27031_10_gram11 : Tree 12 := .close 6 0x4270742070a842a742318740
private theorem box27031_10_gram11_checked : box27031_10_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram11_run (by decide +kernel)

def box27031_10_gram7 : Tree 12 := .split 25 0x3250213052103250213052103250213052103250213052103250213052103250213052103250213052103250213052103250 4 7 (-161990188302143) box27031_10_gram8 box27031_10_gram11
private theorem box27031_10_gram7_checked : box27031_10_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram7_run box27031_10_gram7_left_eq box27031_10_gram7_right_eq box27031_10_gram8_checked box27031_10_gram11_checked

def box27031_10_gram5 : Tree 12 := .split 16 0x425121508430a230541084a152a180a150a1a341a431a230a130a320a410a310 0 7 (70267208676881) box27031_10_gram6 box27031_10_gram7
private theorem box27031_10_gram5_checked : box27031_10_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram5_run box27031_10_gram5_left_eq box27031_10_gram5_right_eq box27031_10_gram6_checked box27031_10_gram7_checked

private theorem box27031_10_gram12_run : box27031_10_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram4_right

private def box27031_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram4_right 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram12_left : Option (Grid 12) := box27031_10_gram12_leftRows.map Grid.ofRows
private theorem box27031_10_gram12_left_eq : splitChild? row27031Orientation.signs box27031_10_gram4_right 0 0 0 7 (70267208676881) false = box27031_10_gram12_left := by decide +kernel

private def box27031_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram4_right 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram12_right : Option (Grid 12) := box27031_10_gram12_rightRows.map Grid.ofRows
private theorem box27031_10_gram12_right_eq : splitChild? row27031Orientation.signs box27031_10_gram4_right 0 0 0 7 (70267208676881) true = box27031_10_gram12_right := by decide +kernel

private theorem box27031_10_gram13_run : box27031_10_gram12_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram12_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram12_left

private def box27031_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram12_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram13_left : Option (Grid 12) := box27031_10_gram13_leftRows.map Grid.ofRows
private theorem box27031_10_gram13_left_eq : splitChild? row27031Orientation.signs box27031_10_gram12_left 0 0 4 7 (-161990188302143) false = box27031_10_gram13_left := by decide +kernel

private def box27031_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram12_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram13_right : Option (Grid 12) := box27031_10_gram13_rightRows.map Grid.ofRows
private theorem box27031_10_gram13_right_eq : splitChild? row27031Orientation.signs box27031_10_gram12_left 0 0 4 7 (-161990188302143) true = box27031_10_gram13_right := by decide +kernel

private def box27031_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram13_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram14_run0 : Option (Grid 12) := box27031_10_gram14_run0Rows.map Grid.ofRows
private theorem box27031_10_gram14_run0_eq : (box27031_10_gram13_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram14_run0 := by decide +kernel

private theorem box27031_10_gram14_run : box27031_10_gram13_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram14_run0 :=
  box27031_10_gram14_run0_eq

private def box27031_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram14_run0 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram14_left : Option (Grid 12) := box27031_10_gram14_leftRows.map Grid.ofRows
private theorem box27031_10_gram14_left_eq : splitChild? row27031Orientation.signs box27031_10_gram14_run0 0 0 0 10 (-137516423338275) false = box27031_10_gram14_left := by decide +kernel

private def box27031_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram14_run0 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram14_right : Option (Grid 12) := box27031_10_gram14_rightRows.map Grid.ofRows
private theorem box27031_10_gram14_right_eq : splitChild? row27031Orientation.signs box27031_10_gram14_run0 0 0 0 10 (-137516423338275) true = box27031_10_gram14_right := by decide +kernel

private def box27031_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram14_left.bind (run row27031Orientation.signs 2 0x50a1a130))).map Grid.toRows)
private def box27031_10_gram15_run0 : Option (Grid 12) := box27031_10_gram15_run0Rows.map Grid.ofRows
private theorem box27031_10_gram15_run0_eq : (box27031_10_gram14_left.bind (run row27031Orientation.signs 2 0x50a1a130)) = box27031_10_gram15_run0 := by decide +kernel

private theorem box27031_10_gram15_run : box27031_10_gram14_left.bind (run row27031Orientation.signs 2 0x50a1a130) = box27031_10_gram15_run0 :=
  box27031_10_gram15_run0_eq

private def box27031_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram15_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram15_left : Option (Grid 12) := box27031_10_gram15_leftRows.map Grid.ofRows
private theorem box27031_10_gram15_left_eq : splitChild? row27031Orientation.signs box27031_10_gram15_run0 0 0 0 7 (47336463770565) false = box27031_10_gram15_left := by decide +kernel

private def box27031_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram15_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram15_right : Option (Grid 12) := box27031_10_gram15_rightRows.map Grid.ofRows
private theorem box27031_10_gram15_right_eq : splitChild? row27031Orientation.signs box27031_10_gram15_run0 0 0 0 7 (47336463770565) true = box27031_10_gram15_right := by decide +kernel

private def box27031_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram15_left.bind (run row27031Orientation.signs 7 0x20a550727540541050a775a0a270))).map Grid.toRows)
private def box27031_10_gram16_run0 : Option (Grid 12) := box27031_10_gram16_run0Rows.map Grid.ofRows
private theorem box27031_10_gram16_run0_eq : (box27031_10_gram15_left.bind (run row27031Orientation.signs 7 0x20a550727540541050a775a0a270)) = box27031_10_gram16_run0 := by decide +kernel

private theorem box27031_10_gram16_run : box27031_10_gram15_left.bind (run row27031Orientation.signs 7 0x20a550727540541050a775a0a270) = box27031_10_gram16_run0 :=
  box27031_10_gram16_run0_eq

def box27031_10_gram16 : Tree 12 := .close 7 0x20a550727540541050a775a0a270
private theorem box27031_10_gram16_checked : box27031_10_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram16_run (by decide +kernel)

private def box27031_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram15_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram17_run0 : Option (Grid 12) := box27031_10_gram17_run0Rows.map Grid.ofRows
private theorem box27031_10_gram17_run0_eq : (box27031_10_gram15_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram17_run0 := by decide +kernel

private theorem box27031_10_gram17_run : box27031_10_gram15_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram17_run0 :=
  box27031_10_gram17_run0_eq

private def box27031_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram17_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram17_left : Option (Grid 12) := box27031_10_gram17_leftRows.map Grid.ofRows
private theorem box27031_10_gram17_left_eq : splitChild? row27031Orientation.signs box27031_10_gram17_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram17_left := by decide +kernel

private def box27031_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram17_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram17_right : Option (Grid 12) := box27031_10_gram17_rightRows.map Grid.ofRows
private theorem box27031_10_gram17_right_eq : splitChild? row27031Orientation.signs box27031_10_gram17_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram17_right := by decide +kernel

private def box27031_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram17_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194))).map Grid.toRows)
private def box27031_10_gram18_run0 : Option (Grid 12) := box27031_10_gram18_run0Rows.map Grid.ofRows
private theorem box27031_10_gram18_run0_eq : (box27031_10_gram17_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194)) = box27031_10_gram18_run0 := by decide +kernel

private theorem box27031_10_gram18_run : box27031_10_gram17_left.bind (run row27031Orientation.signs 7 0xa752754154a0a4707140a4977194) = box27031_10_gram18_run0 :=
  box27031_10_gram18_run0_eq

def box27031_10_gram18 : Tree 12 := .close 7 0xa752754154a0a4707140a4977194
private theorem box27031_10_gram18_checked : box27031_10_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram18_run (by decide +kernel)

private def box27031_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram17_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_10_gram19_run0 : Option (Grid 12) := box27031_10_gram19_run0Rows.map Grid.ofRows
private theorem box27031_10_gram19_run0_eq : (box27031_10_gram17_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_10_gram19_run0 := by decide +kernel

private theorem box27031_10_gram19_run : box27031_10_gram17_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_10_gram19_run0 :=
  box27031_10_gram19_run0_eq

def box27031_10_gram19 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_10_gram19_checked : box27031_10_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram19_run (by decide +kernel)

def box27031_10_gram17 : Tree 12 := .split 1 0xa270 4 7 (-184920933208459) box27031_10_gram18 box27031_10_gram19
private theorem box27031_10_gram17_checked : box27031_10_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram17_run box27031_10_gram17_left_eq box27031_10_gram17_right_eq box27031_10_gram18_checked box27031_10_gram19_checked

def box27031_10_gram15 : Tree 12 := .split 2 0x50a1a130 0 7 (47336463770565) box27031_10_gram16 box27031_10_gram17
private theorem box27031_10_gram15_checked : box27031_10_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram15_run box27031_10_gram15_left_eq box27031_10_gram15_right_eq box27031_10_gram16_checked box27031_10_gram17_checked

private def box27031_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram14_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_10_gram20_run0 : Option (Grid 12) := box27031_10_gram20_run0Rows.map Grid.ofRows
private theorem box27031_10_gram20_run0_eq : (box27031_10_gram14_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_10_gram20_run0 := by decide +kernel

private theorem box27031_10_gram20_run : box27031_10_gram14_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_10_gram20_run0 :=
  box27031_10_gram20_run0_eq

private def box27031_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram20_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram20_left : Option (Grid 12) := box27031_10_gram20_leftRows.map Grid.ofRows
private theorem box27031_10_gram20_left_eq : splitChild? row27031Orientation.signs box27031_10_gram20_run0 0 0 0 7 (47336463770565) false = box27031_10_gram20_left := by decide +kernel

private def box27031_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram20_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram20_right : Option (Grid 12) := box27031_10_gram20_rightRows.map Grid.ofRows
private theorem box27031_10_gram20_right_eq : splitChild? row27031Orientation.signs box27031_10_gram20_run0 0 0 0 7 (47336463770565) true = box27031_10_gram20_right := by decide +kernel

private def box27031_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram20_left.bind (run row27031Orientation.signs 3 0x907292a7a270))).map Grid.toRows)
private def box27031_10_gram21_run0 : Option (Grid 12) := box27031_10_gram21_run0Rows.map Grid.ofRows
private theorem box27031_10_gram21_run0_eq : (box27031_10_gram20_left.bind (run row27031Orientation.signs 3 0x907292a7a270)) = box27031_10_gram21_run0 := by decide +kernel

private theorem box27031_10_gram21_run : box27031_10_gram20_left.bind (run row27031Orientation.signs 3 0x907292a7a270) = box27031_10_gram21_run0 :=
  box27031_10_gram21_run0_eq

private def box27031_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram21_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram21_left : Option (Grid 12) := box27031_10_gram21_leftRows.map Grid.ofRows
private theorem box27031_10_gram21_left_eq : splitChild? row27031Orientation.signs box27031_10_gram21_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram21_left := by decide +kernel

private def box27031_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram21_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram21_right : Option (Grid 12) := box27031_10_gram21_rightRows.map Grid.ofRows
private theorem box27031_10_gram21_right_eq : splitChild? row27031Orientation.signs box27031_10_gram21_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram21_right := by decide +kernel

private def box27031_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram21_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140))).map Grid.toRows)
private def box27031_10_gram22_run0 : Option (Grid 12) := box27031_10_gram22_run0Rows.map Grid.ofRows
private theorem box27031_10_gram22_run0_eq : (box27031_10_gram21_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140)) = box27031_10_gram22_run0 := by decide +kernel

private theorem box27031_10_gram22_run : box27031_10_gram21_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140) = box27031_10_gram22_run0 :=
  box27031_10_gram22_run0_eq

def box27031_10_gram22 : Tree 12 := .close 8 0x90319170934071407194917490747140
private theorem box27031_10_gram22_checked : box27031_10_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram22_run (by decide +kernel)

private def box27031_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram21_right.bind (run row27031Orientation.signs 2 0xa174a470))).map Grid.toRows)
private def box27031_10_gram23_run0 : Option (Grid 12) := box27031_10_gram23_run0Rows.map Grid.ofRows
private theorem box27031_10_gram23_run0_eq : (box27031_10_gram21_right.bind (run row27031Orientation.signs 2 0xa174a470)) = box27031_10_gram23_run0 := by decide +kernel

private theorem box27031_10_gram23_run : box27031_10_gram21_right.bind (run row27031Orientation.signs 2 0xa174a470) = box27031_10_gram23_run0 :=
  box27031_10_gram23_run0_eq

def box27031_10_gram23 : Tree 12 := .close 2 0xa174a470
private theorem box27031_10_gram23_checked : box27031_10_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram23_run (by decide +kernel)

def box27031_10_gram21 : Tree 12 := .split 3 0x907292a7a270 4 7 (-184920933208459) box27031_10_gram22 box27031_10_gram23
private theorem box27031_10_gram21_checked : box27031_10_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram21_run box27031_10_gram21_left_eq box27031_10_gram21_right_eq box27031_10_gram22_checked box27031_10_gram23_checked

private theorem box27031_10_gram24_run : box27031_10_gram20_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram20_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram20_right

private def box27031_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram20_right 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram24_left : Option (Grid 12) := box27031_10_gram24_leftRows.map Grid.ofRows
private theorem box27031_10_gram24_left_eq : splitChild? row27031Orientation.signs box27031_10_gram20_right 0 0 4 7 (-184920933208459) false = box27031_10_gram24_left := by decide +kernel

private def box27031_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram20_right 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram24_right : Option (Grid 12) := box27031_10_gram24_rightRows.map Grid.ofRows
private theorem box27031_10_gram24_right_eq : splitChild? row27031Orientation.signs box27031_10_gram20_right 0 0 4 7 (-184920933208459) true = box27031_10_gram24_right := by decide +kernel

private def box27031_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram24_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_10_gram25_run0 : Option (Grid 12) := box27031_10_gram25_run0Rows.map Grid.ofRows
private theorem box27031_10_gram25_run0_eq : (box27031_10_gram24_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_10_gram25_run0 := by decide +kernel

private theorem box27031_10_gram25_run : box27031_10_gram24_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_10_gram25_run0 :=
  box27031_10_gram25_run0_eq

def box27031_10_gram25 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_10_gram25_checked : box27031_10_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram25_run (by decide +kernel)

private def box27031_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram24_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_10_gram26_run0 : Option (Grid 12) := box27031_10_gram26_run0Rows.map Grid.ofRows
private theorem box27031_10_gram26_run0_eq : (box27031_10_gram24_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_10_gram26_run0 := by decide +kernel

private theorem box27031_10_gram26_run : box27031_10_gram24_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_10_gram26_run0 :=
  box27031_10_gram26_run0_eq

def box27031_10_gram26 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_10_gram26_checked : box27031_10_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram26_run (by decide +kernel)

def box27031_10_gram24 : Tree 12 := .split 0 0x0 4 7 (-184920933208459) box27031_10_gram25 box27031_10_gram26
private theorem box27031_10_gram24_checked : box27031_10_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram24_run box27031_10_gram24_left_eq box27031_10_gram24_right_eq box27031_10_gram25_checked box27031_10_gram26_checked

def box27031_10_gram20 : Tree 12 := .split 1 0xa130 0 7 (47336463770565) box27031_10_gram21 box27031_10_gram24
private theorem box27031_10_gram20_checked : box27031_10_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram20_run box27031_10_gram20_left_eq box27031_10_gram20_right_eq box27031_10_gram21_checked box27031_10_gram24_checked

def box27031_10_gram14 : Tree 12 := .split 2 0xa4977194 0 10 (-137516423338275) box27031_10_gram15 box27031_10_gram20
private theorem box27031_10_gram14_checked : box27031_10_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram14_run box27031_10_gram14_left_eq box27031_10_gram14_right_eq box27031_10_gram15_checked box27031_10_gram20_checked

private theorem box27031_10_gram27_run : box27031_10_gram13_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram13_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram13_right

private def box27031_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram13_right 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram27_left : Option (Grid 12) := box27031_10_gram27_leftRows.map Grid.ofRows
private theorem box27031_10_gram27_left_eq : splitChild? row27031Orientation.signs box27031_10_gram13_right 0 0 0 10 (-137516423338275) false = box27031_10_gram27_left := by decide +kernel

private def box27031_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram13_right 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram27_right : Option (Grid 12) := box27031_10_gram27_rightRows.map Grid.ofRows
private theorem box27031_10_gram27_right_eq : splitChild? row27031Orientation.signs box27031_10_gram13_right 0 0 0 10 (-137516423338275) true = box27031_10_gram27_right := by decide +kernel

private def box27031_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram27_left.bind (run row27031Orientation.signs 28 0x421042a774a575a42143a4724231325075402130321054a752a72143504132a07540a340213042a750a754a132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_10_gram28_run0 : Option (Grid 12) := box27031_10_gram28_run0Rows.map Grid.ofRows
private theorem box27031_10_gram28_run0_eq : (box27031_10_gram27_left.bind (run row27031Orientation.signs 28 0x421042a774a575a42143a4724231325075402130321054a752a72143504132a07540a340213042a750a754a132a0a470a270a130a410a310)) = box27031_10_gram28_run0 := by decide +kernel

private theorem box27031_10_gram28_run : box27031_10_gram27_left.bind (run row27031Orientation.signs 28 0x421042a774a575a42143a4724231325075402130321054a752a72143504132a07540a340213042a750a754a132a0a470a270a130a410a310) = box27031_10_gram28_run0 :=
  box27031_10_gram28_run0_eq

def box27031_10_gram28 : Tree 12 := .close 28 0x421042a774a575a42143a4724231325075402130321054a752a72143504132a07540a340213042a750a754a132a0a470a270a130a410a310
private theorem box27031_10_gram28_checked : box27031_10_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram28_run (by decide +kernel)

private def box27031_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram27_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_10_gram29_run0 : Option (Grid 12) := box27031_10_gram29_run0Rows.map Grid.ofRows
private theorem box27031_10_gram29_run0_eq : (box27031_10_gram27_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_10_gram29_run0 := by decide +kernel

private theorem box27031_10_gram29_run : box27031_10_gram27_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_10_gram29_run0 :=
  box27031_10_gram29_run0_eq

private def box27031_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram29_run0 0 0 0 7 (47336463770565) false).map Grid.toRows)
private def box27031_10_gram29_left : Option (Grid 12) := box27031_10_gram29_leftRows.map Grid.ofRows
private theorem box27031_10_gram29_left_eq : splitChild? row27031Orientation.signs box27031_10_gram29_run0 0 0 0 7 (47336463770565) false = box27031_10_gram29_left := by decide +kernel

private def box27031_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram29_run0 0 0 0 7 (47336463770565) true).map Grid.toRows)
private def box27031_10_gram29_right : Option (Grid 12) := box27031_10_gram29_rightRows.map Grid.ofRows
private theorem box27031_10_gram29_right_eq : splitChild? row27031Orientation.signs box27031_10_gram29_run0 0 0 0 7 (47336463770565) true = box27031_10_gram29_right := by decide +kernel

private def box27031_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram29_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707120))).map Grid.toRows)
private def box27031_10_gram30_run0 : Option (Grid 12) := box27031_10_gram30_run0Rows.map Grid.ofRows
private theorem box27031_10_gram30_run0_eq : (box27031_10_gram29_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707120)) = box27031_10_gram30_run0 := by decide +kernel

private theorem box27031_10_gram30_run : box27031_10_gram29_left.bind (run row27031Orientation.signs 7 0x7130731073a471a473a0a4707120) = box27031_10_gram30_run0 :=
  box27031_10_gram30_run0_eq

def box27031_10_gram30 : Tree 12 := .close 7 0x7130731073a471a473a0a4707120
private theorem box27031_10_gram30_checked : box27031_10_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram30_run (by decide +kernel)

private def box27031_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram29_right.bind (run row27031Orientation.signs 8 0x71407130731073a471a473a0a4707140))).map Grid.toRows)
private def box27031_10_gram31_run0 : Option (Grid 12) := box27031_10_gram31_run0Rows.map Grid.ofRows
private theorem box27031_10_gram31_run0_eq : (box27031_10_gram29_right.bind (run row27031Orientation.signs 8 0x71407130731073a471a473a0a4707140)) = box27031_10_gram31_run0 := by decide +kernel

private theorem box27031_10_gram31_run : box27031_10_gram29_right.bind (run row27031Orientation.signs 8 0x71407130731073a471a473a0a4707140) = box27031_10_gram31_run0 :=
  box27031_10_gram31_run0_eq

def box27031_10_gram31 : Tree 12 := .close 8 0x71407130731073a471a473a0a4707140
private theorem box27031_10_gram31_checked : box27031_10_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram31_run (by decide +kernel)

def box27031_10_gram29 : Tree 12 := .split 3 0xa430a130a410 0 7 (47336463770565) box27031_10_gram30 box27031_10_gram31
private theorem box27031_10_gram29_checked : box27031_10_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram29_run box27031_10_gram29_left_eq box27031_10_gram29_right_eq box27031_10_gram30_checked box27031_10_gram31_checked

def box27031_10_gram27 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram28 box27031_10_gram29
private theorem box27031_10_gram27_checked : box27031_10_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram27_run box27031_10_gram27_left_eq box27031_10_gram27_right_eq box27031_10_gram28_checked box27031_10_gram29_checked

def box27031_10_gram13 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box27031_10_gram14 box27031_10_gram27
private theorem box27031_10_gram13_checked : box27031_10_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram13_run box27031_10_gram13_left_eq box27031_10_gram13_right_eq box27031_10_gram14_checked box27031_10_gram27_checked

private def box27031_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram12_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_10_gram32_run0 : Option (Grid 12) := box27031_10_gram32_run0Rows.map Grid.ofRows
private theorem box27031_10_gram32_run0_eq : (box27031_10_gram12_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram32_run0 := by decide +kernel

private theorem box27031_10_gram32_run : box27031_10_gram12_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram32_run0 :=
  box27031_10_gram32_run0_eq

private def box27031_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram32_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram32_left : Option (Grid 12) := box27031_10_gram32_leftRows.map Grid.ofRows
private theorem box27031_10_gram32_left_eq : splitChild? row27031Orientation.signs box27031_10_gram32_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram32_left := by decide +kernel

private def box27031_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram32_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram32_right : Option (Grid 12) := box27031_10_gram32_rightRows.map Grid.ofRows
private theorem box27031_10_gram32_right_eq : splitChild? row27031Orientation.signs box27031_10_gram32_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram32_right := by decide +kernel

private def box27031_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram32_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_10_gram33_run0 : Option (Grid 12) := box27031_10_gram33_run0Rows.map Grid.ofRows
private theorem box27031_10_gram33_run0_eq : (box27031_10_gram32_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_10_gram33_run0 := by decide +kernel

private theorem box27031_10_gram33_run : box27031_10_gram32_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_10_gram33_run0 :=
  box27031_10_gram33_run0_eq

private def box27031_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram33_run0 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram33_left : Option (Grid 12) := box27031_10_gram33_leftRows.map Grid.ofRows
private theorem box27031_10_gram33_left_eq : splitChild? row27031Orientation.signs box27031_10_gram33_run0 0 0 0 10 (-137516423338275) false = box27031_10_gram33_left := by decide +kernel

private def box27031_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram33_run0 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram33_right : Option (Grid 12) := box27031_10_gram33_rightRows.map Grid.ofRows
private theorem box27031_10_gram33_right_eq : splitChild? row27031Orientation.signs box27031_10_gram33_run0 0 0 0 10 (-137516423338275) true = box27031_10_gram33_right := by decide +kernel

private def box27031_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram33_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_10_gram34_run0 : Option (Grid 12) := box27031_10_gram34_run0Rows.map Grid.ofRows
private theorem box27031_10_gram34_run0_eq : (box27031_10_gram33_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_10_gram34_run0 := by decide +kernel

private theorem box27031_10_gram34_run : box27031_10_gram33_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_10_gram34_run0 :=
  box27031_10_gram34_run0_eq

private def box27031_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram34_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram34_left : Option (Grid 12) := box27031_10_gram34_leftRows.map Grid.ofRows
private theorem box27031_10_gram34_left_eq : splitChild? row27031Orientation.signs box27031_10_gram34_run0 0 0 0 7 (93197953583196) false = box27031_10_gram34_left := by decide +kernel

private def box27031_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram34_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram34_right : Option (Grid 12) := box27031_10_gram34_rightRows.map Grid.ofRows
private theorem box27031_10_gram34_right_eq : splitChild? row27031Orientation.signs box27031_10_gram34_run0 0 0 0 7 (93197953583196) true = box27031_10_gram34_right := by decide +kernel

private def box27031_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram34_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_10_gram35_run0 : Option (Grid 12) := box27031_10_gram35_run0Rows.map Grid.ofRows
private theorem box27031_10_gram35_run0_eq : (box27031_10_gram34_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_10_gram35_run0 := by decide +kernel

private theorem box27031_10_gram35_run : box27031_10_gram34_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_10_gram35_run0 :=
  box27031_10_gram35_run0_eq

private def box27031_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram35_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram35_left : Option (Grid 12) := box27031_10_gram35_leftRows.map Grid.ofRows
private theorem box27031_10_gram35_left_eq : splitChild? row27031Orientation.signs box27031_10_gram35_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram35_left := by decide +kernel

private def box27031_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram35_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram35_right : Option (Grid 12) := box27031_10_gram35_rightRows.map Grid.ofRows
private theorem box27031_10_gram35_right_eq : splitChild? row27031Orientation.signs box27031_10_gram35_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram35_right := by decide +kernel

private def box27031_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram35_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_10_gram36_run0 : Option (Grid 12) := box27031_10_gram36_run0Rows.map Grid.ofRows
private theorem box27031_10_gram36_run0_eq : (box27031_10_gram35_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_10_gram36_run0 := by decide +kernel

private theorem box27031_10_gram36_run : box27031_10_gram35_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_10_gram36_run0 :=
  box27031_10_gram36_run0_eq

def box27031_10_gram36 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_10_gram36_checked : box27031_10_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram36_run (by decide +kernel)

private def box27031_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram35_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_10_gram37_run0 : Option (Grid 12) := box27031_10_gram37_run0Rows.map Grid.ofRows
private theorem box27031_10_gram37_run0_eq : (box27031_10_gram35_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_10_gram37_run0 := by decide +kernel

private theorem box27031_10_gram37_run : box27031_10_gram35_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_10_gram37_run0 :=
  box27031_10_gram37_run0_eq

def box27031_10_gram37 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_10_gram37_checked : box27031_10_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram37_run (by decide +kernel)

def box27031_10_gram35 : Tree 12 := .split 1 0xa130 4 7 (-184920933208459) box27031_10_gram36 box27031_10_gram37
private theorem box27031_10_gram35_checked : box27031_10_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram35_run box27031_10_gram35_left_eq box27031_10_gram35_right_eq box27031_10_gram36_checked box27031_10_gram37_checked

private def box27031_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram34_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_10_gram38_run0 : Option (Grid 12) := box27031_10_gram38_run0Rows.map Grid.ofRows
private theorem box27031_10_gram38_run0_eq : (box27031_10_gram34_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_10_gram38_run0 := by decide +kernel

private theorem box27031_10_gram38_run : box27031_10_gram34_right.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_10_gram38_run0 :=
  box27031_10_gram38_run0_eq

private def box27031_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram38_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram38_left : Option (Grid 12) := box27031_10_gram38_leftRows.map Grid.ofRows
private theorem box27031_10_gram38_left_eq : splitChild? row27031Orientation.signs box27031_10_gram38_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram38_left := by decide +kernel

private def box27031_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram38_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram38_right : Option (Grid 12) := box27031_10_gram38_rightRows.map Grid.ofRows
private theorem box27031_10_gram38_right_eq : splitChild? row27031Orientation.signs box27031_10_gram38_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram38_right := by decide +kernel

private def box27031_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram38_left.bind (run row27031Orientation.signs 16 0x93109074907292a19341903193109174907292a1a97190719341719491747140))).map Grid.toRows)
private def box27031_10_gram39_run0 : Option (Grid 12) := box27031_10_gram39_run0Rows.map Grid.ofRows
private theorem box27031_10_gram39_run0_eq : (box27031_10_gram38_left.bind (run row27031Orientation.signs 16 0x93109074907292a19341903193109174907292a1a97190719341719491747140)) = box27031_10_gram39_run0 := by decide +kernel

private theorem box27031_10_gram39_run : box27031_10_gram38_left.bind (run row27031Orientation.signs 16 0x93109074907292a19341903193109174907292a1a97190719341719491747140) = box27031_10_gram39_run0 :=
  box27031_10_gram39_run0_eq

def box27031_10_gram39 : Tree 12 := .close 16 0x93109074907292a19341903193109174907292a1a97190719341719491747140
private theorem box27031_10_gram39_checked : box27031_10_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram39_run (by decide +kernel)

private def box27031_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram38_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719071934173a07340917473417140))).map Grid.toRows)
private def box27031_10_gram40_run0 : Option (Grid 12) := box27031_10_gram40_run0Rows.map Grid.ofRows
private theorem box27031_10_gram40_run0_eq : (box27031_10_gram38_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719071934173a07340917473417140)) = box27031_10_gram40_run0 := by decide +kernel

private theorem box27031_10_gram40_run : box27031_10_gram38_right.bind (run row27031Orientation.signs 12 0x90439372907292a1a9719071934173a07340917473417140) = box27031_10_gram40_run0 :=
  box27031_10_gram40_run0_eq

def box27031_10_gram40 : Tree 12 := .close 12 0x90439372907292a1a9719071934173a07340917473417140
private theorem box27031_10_gram40_checked : box27031_10_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram40_run (by decide +kernel)

def box27031_10_gram38 : Tree 12 := .split 5 0x213032a0a130a320a270 4 7 (-184920933208459) box27031_10_gram39 box27031_10_gram40
private theorem box27031_10_gram38_checked : box27031_10_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram38_run box27031_10_gram38_left_eq box27031_10_gram38_right_eq box27031_10_gram39_checked box27031_10_gram40_checked

def box27031_10_gram34 : Tree 12 := .split 1 0xa310 0 7 (93197953583196) box27031_10_gram35 box27031_10_gram38
private theorem box27031_10_gram34_checked : box27031_10_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram34_run box27031_10_gram34_left_eq box27031_10_gram34_right_eq box27031_10_gram35_checked box27031_10_gram38_checked

private def box27031_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram33_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_10_gram41_run0 : Option (Grid 12) := box27031_10_gram41_run0Rows.map Grid.ofRows
private theorem box27031_10_gram41_run0_eq : (box27031_10_gram33_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_10_gram41_run0 := by decide +kernel

private theorem box27031_10_gram41_run : box27031_10_gram33_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_10_gram41_run0 :=
  box27031_10_gram41_run0_eq

private def box27031_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram41_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram41_left : Option (Grid 12) := box27031_10_gram41_leftRows.map Grid.ofRows
private theorem box27031_10_gram41_left_eq : splitChild? row27031Orientation.signs box27031_10_gram41_run0 0 0 0 7 (93197953583196) false = box27031_10_gram41_left := by decide +kernel

private def box27031_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram41_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram41_right : Option (Grid 12) := box27031_10_gram41_rightRows.map Grid.ofRows
private theorem box27031_10_gram41_right_eq : splitChild? row27031Orientation.signs box27031_10_gram41_run0 0 0 0 7 (93197953583196) true = box27031_10_gram41_right := by decide +kernel

private theorem box27031_10_gram42_run : box27031_10_gram41_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram41_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram41_left

private def box27031_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram41_left 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram42_left : Option (Grid 12) := box27031_10_gram42_leftRows.map Grid.ofRows
private theorem box27031_10_gram42_left_eq : splitChild? row27031Orientation.signs box27031_10_gram41_left 0 0 4 7 (-184920933208459) false = box27031_10_gram42_left := by decide +kernel

private def box27031_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram41_left 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram42_right : Option (Grid 12) := box27031_10_gram42_rightRows.map Grid.ofRows
private theorem box27031_10_gram42_right_eq : splitChild? row27031Orientation.signs box27031_10_gram41_left 0 0 4 7 (-184920933208459) true = box27031_10_gram42_right := by decide +kernel

private def box27031_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram42_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174))).map Grid.toRows)
private def box27031_10_gram43_run0 : Option (Grid 12) := box27031_10_gram43_run0Rows.map Grid.ofRows
private theorem box27031_10_gram43_run0_eq : (box27031_10_gram42_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174)) = box27031_10_gram43_run0 := by decide +kernel

private theorem box27031_10_gram43_run : box27031_10_gram42_left.bind (run row27031Orientation.signs 9 0x70949074904190a79174a971714071949174) = box27031_10_gram43_run0 :=
  box27031_10_gram43_run0_eq

def box27031_10_gram43 : Tree 12 := .close 9 0x70949074904190a79174a971714071949174
private theorem box27031_10_gram43_checked : box27031_10_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram43_run (by decide +kernel)

private def box27031_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram42_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_10_gram44_run0 : Option (Grid 12) := box27031_10_gram44_run0Rows.map Grid.ofRows
private theorem box27031_10_gram44_run0_eq : (box27031_10_gram42_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_10_gram44_run0 := by decide +kernel

private theorem box27031_10_gram44_run : box27031_10_gram42_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_10_gram44_run0 :=
  box27031_10_gram44_run0_eq

def box27031_10_gram44 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_10_gram44_checked : box27031_10_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram44_run (by decide +kernel)

def box27031_10_gram42 : Tree 12 := .split 0 0x0 4 7 (-184920933208459) box27031_10_gram43 box27031_10_gram44
private theorem box27031_10_gram42_checked : box27031_10_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram42_run box27031_10_gram42_left_eq box27031_10_gram42_right_eq box27031_10_gram43_checked box27031_10_gram44_checked

private def box27031_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram41_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320))).map Grid.toRows)
private def box27031_10_gram45_run0 : Option (Grid 12) := box27031_10_gram45_run0Rows.map Grid.ofRows
private theorem box27031_10_gram45_run0_eq : (box27031_10_gram41_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320)) = box27031_10_gram45_run0 := by decide +kernel

private theorem box27031_10_gram45_run : box27031_10_gram41_right.bind (run row27031Orientation.signs 6 0xa1302130a32032a0a2707320) = box27031_10_gram45_run0 :=
  box27031_10_gram45_run0_eq

private def box27031_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram45_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram45_left : Option (Grid 12) := box27031_10_gram45_leftRows.map Grid.ofRows
private theorem box27031_10_gram45_left_eq : splitChild? row27031Orientation.signs box27031_10_gram45_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram45_left := by decide +kernel

private def box27031_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram45_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram45_right : Option (Grid 12) := box27031_10_gram45_rightRows.map Grid.ofRows
private theorem box27031_10_gram45_right_eq : splitChild? row27031Orientation.signs box27031_10_gram45_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram45_right := by decide +kernel

private def box27031_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram45_left.bind (run row27031Orientation.signs 21 0x904393729072934192319031739491439372907292a1a97193412130917473a032a0a340a49771947140))).map Grid.toRows)
private def box27031_10_gram46_run0 : Option (Grid 12) := box27031_10_gram46_run0Rows.map Grid.ofRows
private theorem box27031_10_gram46_run0_eq : (box27031_10_gram45_left.bind (run row27031Orientation.signs 21 0x904393729072934192319031739491439372907292a1a97193412130917473a032a0a340a49771947140)) = box27031_10_gram46_run0 := by decide +kernel

private theorem box27031_10_gram46_run : box27031_10_gram45_left.bind (run row27031Orientation.signs 21 0x904393729072934192319031739491439372907292a1a97193412130917473a032a0a340a49771947140) = box27031_10_gram46_run0 :=
  box27031_10_gram46_run0_eq

def box27031_10_gram46 : Tree 12 := .close 21 0x904393729072934192319031739491439372907292a1a97193412130917473a032a0a340a49771947140
private theorem box27031_10_gram46_checked : box27031_10_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram46_run (by decide +kernel)

private def box27031_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram45_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719071934173a032a0a3407340a1309174a074a47173417140))).map Grid.toRows)
private def box27031_10_gram47_run0 : Option (Grid 12) := box27031_10_gram47_run0Rows.map Grid.ofRows
private theorem box27031_10_gram47_run0_eq : (box27031_10_gram45_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719071934173a032a0a3407340a1309174a074a47173417140)) = box27031_10_gram47_run0 := by decide +kernel

private theorem box27031_10_gram47_run : box27031_10_gram45_right.bind (run row27031Orientation.signs 17 0x90439372907292a1a9719071934173a032a0a3407340a1309174a074a47173417140) = box27031_10_gram47_run0 :=
  box27031_10_gram47_run0_eq

def box27031_10_gram47 : Tree 12 := .close 17 0x90439372907292a1a9719071934173a032a0a3407340a1309174a074a47173417140
private theorem box27031_10_gram47_checked : box27031_10_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram47_run (by decide +kernel)

def box27031_10_gram45 : Tree 12 := .split 6 0xa1302130a32032a0a2707320 4 7 (-184920933208459) box27031_10_gram46 box27031_10_gram47
private theorem box27031_10_gram45_checked : box27031_10_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram45_run box27031_10_gram45_left_eq box27031_10_gram45_right_eq box27031_10_gram46_checked box27031_10_gram47_checked

def box27031_10_gram41 : Tree 12 := .split 1 0xa130 0 7 (93197953583196) box27031_10_gram42 box27031_10_gram45
private theorem box27031_10_gram41_checked : box27031_10_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram41_run box27031_10_gram41_left_eq box27031_10_gram41_right_eq box27031_10_gram42_checked box27031_10_gram45_checked

def box27031_10_gram33 : Tree 12 := .split 2 0xa4977194 0 10 (-137516423338275) box27031_10_gram34 box27031_10_gram41
private theorem box27031_10_gram33_checked : box27031_10_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram33_run box27031_10_gram33_left_eq box27031_10_gram33_right_eq box27031_10_gram34_checked box27031_10_gram41_checked

private theorem box27031_10_gram48_run : box27031_10_gram32_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram32_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram32_right

private def box27031_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram32_right 0 0 0 10 (-137516423338275) false).map Grid.toRows)
private def box27031_10_gram48_left : Option (Grid 12) := box27031_10_gram48_leftRows.map Grid.ofRows
private theorem box27031_10_gram48_left_eq : splitChild? row27031Orientation.signs box27031_10_gram32_right 0 0 0 10 (-137516423338275) false = box27031_10_gram48_left := by decide +kernel

private def box27031_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram32_right 0 0 0 10 (-137516423338275) true).map Grid.toRows)
private def box27031_10_gram48_right : Option (Grid 12) := box27031_10_gram48_rightRows.map Grid.ofRows
private theorem box27031_10_gram48_right_eq : splitChild? row27031Orientation.signs box27031_10_gram32_right 0 0 0 10 (-137516423338275) true = box27031_10_gram48_right := by decide +kernel

private def box27031_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram48_left.bind (run row27031Orientation.signs 18 0x7420421042a72143704242313240a2304231a3404230213042a732a0a470a270a410a310))).map Grid.toRows)
private def box27031_10_gram49_run0 : Option (Grid 12) := box27031_10_gram49_run0Rows.map Grid.ofRows
private theorem box27031_10_gram49_run0_eq : (box27031_10_gram48_left.bind (run row27031Orientation.signs 18 0x7420421042a72143704242313240a2304231a3404230213042a732a0a470a270a410a310)) = box27031_10_gram49_run0 := by decide +kernel

private theorem box27031_10_gram49_run : box27031_10_gram48_left.bind (run row27031Orientation.signs 18 0x7420421042a72143704242313240a2304231a3404230213042a732a0a470a270a410a310) = box27031_10_gram49_run0 :=
  box27031_10_gram49_run0_eq

def box27031_10_gram49 : Tree 12 := .close 18 0x7420421042a72143704242313240a2304231a3404230213042a732a0a470a270a410a310
private theorem box27031_10_gram49_checked : box27031_10_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram49_run (by decide +kernel)

private def box27031_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram48_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_10_gram50_run0 : Option (Grid 12) := box27031_10_gram50_run0Rows.map Grid.ofRows
private theorem box27031_10_gram50_run0_eq : (box27031_10_gram48_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310)) = box27031_10_gram50_run0 := by decide +kernel

private theorem box27031_10_gram50_run : box27031_10_gram48_right.bind (run row27031Orientation.signs 7 0x423032a0a270a430a130a410a310) = box27031_10_gram50_run0 :=
  box27031_10_gram50_run0_eq

private def box27031_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram50_run0 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27031_10_gram50_left : Option (Grid 12) := box27031_10_gram50_leftRows.map Grid.ofRows
private theorem box27031_10_gram50_left_eq : splitChild? row27031Orientation.signs box27031_10_gram50_run0 0 0 0 7 (93197953583196) false = box27031_10_gram50_left := by decide +kernel

private def box27031_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram50_run0 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27031_10_gram50_right : Option (Grid 12) := box27031_10_gram50_rightRows.map Grid.ofRows
private theorem box27031_10_gram50_right_eq : splitChild? row27031Orientation.signs box27031_10_gram50_run0 0 0 0 7 (93197953583196) true = box27031_10_gram50_right := by decide +kernel

private def box27031_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram50_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270))).map Grid.toRows)
private def box27031_10_gram51_run0 : Option (Grid 12) := box27031_10_gram51_run0Rows.map Grid.ofRows
private theorem box27031_10_gram51_run0_eq : (box27031_10_gram50_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270)) = box27031_10_gram51_run0 := by decide +kernel

private theorem box27031_10_gram51_run : box27031_10_gram50_left.bind (run row27031Orientation.signs 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270) = box27031_10_gram51_run0 :=
  box27031_10_gram51_run0_eq

def box27031_10_gram51 : Tree 12 := .close 17 0x421042a721a771a4a194a974423132a0a470a34071302130a42042a773a032a0a270
private theorem box27031_10_gram51_checked : box27031_10_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram51_run (by decide +kernel)

private def box27031_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram50_right.bind (run row27031Orientation.signs 3 0xa430a320a270))).map Grid.toRows)
private def box27031_10_gram52_run0 : Option (Grid 12) := box27031_10_gram52_run0Rows.map Grid.ofRows
private theorem box27031_10_gram52_run0_eq : (box27031_10_gram50_right.bind (run row27031Orientation.signs 3 0xa430a320a270)) = box27031_10_gram52_run0 := by decide +kernel

private theorem box27031_10_gram52_run : box27031_10_gram50_right.bind (run row27031Orientation.signs 3 0xa430a320a270) = box27031_10_gram52_run0 :=
  box27031_10_gram52_run0_eq

private def box27031_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram52_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram52_left : Option (Grid 12) := box27031_10_gram52_leftRows.map Grid.ofRows
private theorem box27031_10_gram52_left_eq : splitChild? row27031Orientation.signs box27031_10_gram52_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram52_left := by decide +kernel

private def box27031_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram52_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram52_right : Option (Grid 12) := box27031_10_gram52_rightRows.map Grid.ofRows
private theorem box27031_10_gram52_right_eq : splitChild? row27031Orientation.signs box27031_10_gram52_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram52_right := by decide +kernel

private def box27031_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram52_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_10_gram53_run0 : Option (Grid 12) := box27031_10_gram53_run0Rows.map Grid.ofRows
private theorem box27031_10_gram53_run0_eq : (box27031_10_gram52_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_10_gram53_run0 := by decide +kernel

private theorem box27031_10_gram53_run : box27031_10_gram52_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_10_gram53_run0 :=
  box27031_10_gram53_run0_eq

def box27031_10_gram53 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_10_gram53_checked : box27031_10_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram53_run (by decide +kernel)

private def box27031_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram52_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram54_run0 : Option (Grid 12) := box27031_10_gram54_run0Rows.map Grid.ofRows
private theorem box27031_10_gram54_run0_eq : (box27031_10_gram52_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram54_run0 := by decide +kernel

private theorem box27031_10_gram54_run : box27031_10_gram52_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram54_run0 :=
  box27031_10_gram54_run0_eq

def box27031_10_gram54 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram54_checked : box27031_10_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram54_run (by decide +kernel)

def box27031_10_gram52 : Tree 12 := .split 3 0xa430a320a270 4 7 (-139059443395828) box27031_10_gram53 box27031_10_gram54
private theorem box27031_10_gram52_checked : box27031_10_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram52_run box27031_10_gram52_left_eq box27031_10_gram52_right_eq box27031_10_gram53_checked box27031_10_gram54_checked

def box27031_10_gram50 : Tree 12 := .split 7 0x423032a0a270a430a130a410a310 0 7 (93197953583196) box27031_10_gram51 box27031_10_gram52
private theorem box27031_10_gram50_checked : box27031_10_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram50_run box27031_10_gram50_left_eq box27031_10_gram50_right_eq box27031_10_gram51_checked box27031_10_gram52_checked

def box27031_10_gram48 : Tree 12 := .split 0 0x0 0 10 (-137516423338275) box27031_10_gram49 box27031_10_gram50
private theorem box27031_10_gram48_checked : box27031_10_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram48_run box27031_10_gram48_left_eq box27031_10_gram48_right_eq box27031_10_gram49_checked box27031_10_gram50_checked

def box27031_10_gram32 : Tree 12 := .split 1 0x7320 4 7 (-161990188302143) box27031_10_gram33 box27031_10_gram48
private theorem box27031_10_gram32_checked : box27031_10_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram32_run box27031_10_gram32_left_eq box27031_10_gram32_right_eq box27031_10_gram33_checked box27031_10_gram48_checked

def box27031_10_gram12 : Tree 12 := .split 0 0x0 0 7 (70267208676881) box27031_10_gram13 box27031_10_gram32
private theorem box27031_10_gram12_checked : box27031_10_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram12_run box27031_10_gram12_left_eq box27031_10_gram12_right_eq box27031_10_gram13_checked box27031_10_gram32_checked

def box27031_10_gram4 : Tree 12 := .split 0 0x0 0 10 (-160961508263775) box27031_10_gram5 box27031_10_gram12
private theorem box27031_10_gram4_checked : box27031_10_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram4_run box27031_10_gram4_left_eq box27031_10_gram4_right_eq box27031_10_gram5_checked box27031_10_gram12_checked

private theorem box27031_10_gram55_run : box27031_10_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram3_right

private def box27031_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram3_right 0 0 0 10 (-160961508263775) false).map Grid.toRows)
private def box27031_10_gram55_left : Option (Grid 12) := box27031_10_gram55_leftRows.map Grid.ofRows
private theorem box27031_10_gram55_left_eq : splitChild? row27031Orientation.signs box27031_10_gram3_right 0 0 0 10 (-160961508263775) false = box27031_10_gram55_left := by decide +kernel

private def box27031_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram3_right 0 0 0 10 (-160961508263775) true).map Grid.toRows)
private def box27031_10_gram55_right : Option (Grid 12) := box27031_10_gram55_rightRows.map Grid.ofRows
private theorem box27031_10_gram55_right_eq : splitChild? row27031Orientation.signs box27031_10_gram3_right 0 0 0 10 (-160961508263775) true = box27031_10_gram55_right := by decide +kernel

private def box27031_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram55_left.bind (run row27031Orientation.signs 18 0x7320731070a871a474a1a47173a08740843071a484a180a1a341a43171a0a130a320a410))).map Grid.toRows)
private def box27031_10_gram56_run0 : Option (Grid 12) := box27031_10_gram56_run0Rows.map Grid.ofRows
private theorem box27031_10_gram56_run0_eq : (box27031_10_gram55_left.bind (run row27031Orientation.signs 18 0x7320731070a871a474a1a47173a08740843071a484a180a1a341a43171a0a130a320a410)) = box27031_10_gram56_run0 := by decide +kernel

private theorem box27031_10_gram56_run : box27031_10_gram55_left.bind (run row27031Orientation.signs 18 0x7320731070a871a474a1a47173a08740843071a484a180a1a341a43171a0a130a320a410) = box27031_10_gram56_run0 :=
  box27031_10_gram56_run0_eq

def box27031_10_gram56 : Tree 12 := .close 18 0x7320731070a871a474a1a47173a08740843071a484a180a1a341a43171a0a130a320a410
private theorem box27031_10_gram56_checked : box27031_10_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram56_run (by decide +kernel)

private def box27031_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram55_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram57_run0 : Option (Grid 12) := box27031_10_gram57_run0Rows.map Grid.ofRows
private theorem box27031_10_gram57_run0_eq : (box27031_10_gram55_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram57_run0 := by decide +kernel

private theorem box27031_10_gram57_run : box27031_10_gram55_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram57_run0 :=
  box27031_10_gram57_run0_eq

private def box27031_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram57_run0 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27031_10_gram57_left : Option (Grid 12) := box27031_10_gram57_leftRows.map Grid.ofRows
private theorem box27031_10_gram57_left_eq : splitChild? row27031Orientation.signs box27031_10_gram57_run0 0 0 0 7 (70267208676881) false = box27031_10_gram57_left := by decide +kernel

private def box27031_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram57_run0 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27031_10_gram57_right : Option (Grid 12) := box27031_10_gram57_rightRows.map Grid.ofRows
private theorem box27031_10_gram57_right_eq : splitChild? row27031Orientation.signs box27031_10_gram57_run0 0 0 0 7 (70267208676881) true = box27031_10_gram57_right := by decide +kernel

private def box27031_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram57_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120))).map Grid.toRows)
private def box27031_10_gram58_run0 : Option (Grid 12) := box27031_10_gram58_run0Rows.map Grid.ofRows
private theorem box27031_10_gram58_run0_eq : (box27031_10_gram57_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120)) = box27031_10_gram58_run0 := by decide +kernel

private theorem box27031_10_gram58_run : box27031_10_gram57_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120) = box27031_10_gram58_run0 :=
  box27031_10_gram58_run0_eq

def box27031_10_gram58 : Tree 12 := .close 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120
private theorem box27031_10_gram58_checked : box27031_10_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram58_run (by decide +kernel)

private def box27031_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram57_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320))).map Grid.toRows)
private def box27031_10_gram59_run0 : Option (Grid 12) := box27031_10_gram59_run0Rows.map Grid.ofRows
private theorem box27031_10_gram59_run0_eq : (box27031_10_gram57_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320)) = box27031_10_gram59_run0 := by decide +kernel

private theorem box27031_10_gram59_run : box27031_10_gram57_right.bind (run row27031Orientation.signs 8 0x7120213073a032a0a340a470a2707320) = box27031_10_gram59_run0 :=
  box27031_10_gram59_run0_eq

private def box27031_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram59_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram59_left : Option (Grid 12) := box27031_10_gram59_leftRows.map Grid.ofRows
private theorem box27031_10_gram59_left_eq : splitChild? row27031Orientation.signs box27031_10_gram59_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram59_left := by decide +kernel

private def box27031_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram59_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram59_right : Option (Grid 12) := box27031_10_gram59_rightRows.map Grid.ofRows
private theorem box27031_10_gram59_right_eq : splitChild? row27031Orientation.signs box27031_10_gram59_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram59_right := by decide +kernel

private def box27031_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram59_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140))).map Grid.toRows)
private def box27031_10_gram60_run0 : Option (Grid 12) := box27031_10_gram60_run0Rows.map Grid.ofRows
private theorem box27031_10_gram60_run0_eq : (box27031_10_gram59_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140)) = box27031_10_gram60_run0 := by decide +kernel

private theorem box27031_10_gram60_run : box27031_10_gram59_left.bind (run row27031Orientation.signs 9 0x712021a7a1737143734073a0a340a4707140) = box27031_10_gram60_run0 :=
  box27031_10_gram60_run0_eq

def box27031_10_gram60 : Tree 12 := .close 9 0x712021a7a1737143734073a0a340a4707140
private theorem box27031_10_gram60_checked : box27031_10_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram60_run (by decide +kernel)

private def box27031_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram59_right.bind (run row27031Orientation.signs 2 0x74317140))).map Grid.toRows)
private def box27031_10_gram61_run0 : Option (Grid 12) := box27031_10_gram61_run0Rows.map Grid.ofRows
private theorem box27031_10_gram61_run0_eq : (box27031_10_gram59_right.bind (run row27031Orientation.signs 2 0x74317140)) = box27031_10_gram61_run0 := by decide +kernel

private theorem box27031_10_gram61_run : box27031_10_gram59_right.bind (run row27031Orientation.signs 2 0x74317140) = box27031_10_gram61_run0 :=
  box27031_10_gram61_run0_eq

def box27031_10_gram61 : Tree 12 := .close 2 0x74317140
private theorem box27031_10_gram61_checked : box27031_10_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram61_run (by decide +kernel)

def box27031_10_gram59 : Tree 12 := .split 8 0x7120213073a032a0a340a470a2707320 4 7 (-70267208676881) box27031_10_gram60 box27031_10_gram61
private theorem box27031_10_gram59_checked : box27031_10_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram59_run box27031_10_gram59_left_eq box27031_10_gram59_right_eq box27031_10_gram60_checked box27031_10_gram61_checked

def box27031_10_gram57 : Tree 12 := .split 2 0xa130a410 0 7 (70267208676881) box27031_10_gram58 box27031_10_gram59
private theorem box27031_10_gram57_checked : box27031_10_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram57_run box27031_10_gram57_left_eq box27031_10_gram57_right_eq box27031_10_gram58_checked box27031_10_gram59_checked

def box27031_10_gram55 : Tree 12 := .split 0 0x0 0 10 (-160961508263775) box27031_10_gram56 box27031_10_gram57
private theorem box27031_10_gram55_checked : box27031_10_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram55_run box27031_10_gram55_left_eq box27031_10_gram55_right_eq box27031_10_gram56_checked box27031_10_gram57_checked

def box27031_10_gram3 : Tree 12 := .split 0 0x0 4 7 (-116128698489512) box27031_10_gram4 box27031_10_gram55
theorem box27031_10_gram3_checked : box27031_10_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram3_run box27031_10_gram3_left_eq box27031_10_gram3_right_eq box27031_10_gram4_checked box27031_10_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
