module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box11.Bounds

/-! # Gram checks for row 12864 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_11_gram4_run : box12864_11_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_11_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_11_gram0_right

private def box12864_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram0_right 0 0 5 6 (102540643550480) false).map Grid.toRows)
private def box12864_11_gram4_left : Option (Grid 12) := box12864_11_gram4_leftRows.map Grid.ofRows
private theorem box12864_11_gram4_left_eq : splitChild? row12864Orientation.signs box12864_11_gram0_right 0 0 5 6 (102540643550480) false = box12864_11_gram4_left := by decide +kernel

private def box12864_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram0_right 0 0 5 6 (102540643550480) true).map Grid.toRows)
private def box12864_11_gram4_right : Option (Grid 12) := box12864_11_gram4_rightRows.map Grid.ofRows
private theorem box12864_11_gram4_right_eq : splitChild? row12864Orientation.signs box12864_11_gram0_right 0 0 5 6 (102540643550480) true = box12864_11_gram4_right := by decide +kernel

private theorem box12864_11_gram5_run : box12864_11_gram4_left.bind (run row12864Orientation.signs 0 0x0) = box12864_11_gram4_left :=
  run_from_zero row12864Orientation.signs 0 box12864_11_gram4_left

private def box12864_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram4_left 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box12864_11_gram5_left : Option (Grid 12) := box12864_11_gram5_leftRows.map Grid.ofRows
private theorem box12864_11_gram5_left_eq : splitChild? row12864Orientation.signs box12864_11_gram4_left 0 0 4 6 (-71177256309251) false = box12864_11_gram5_left := by decide +kernel

private def box12864_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram4_left 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box12864_11_gram5_right : Option (Grid 12) := box12864_11_gram5_rightRows.map Grid.ofRows
private theorem box12864_11_gram5_right_eq : splitChild? row12864Orientation.signs box12864_11_gram4_left 0 0 4 6 (-71177256309251) true = box12864_11_gram5_right := by decide +kernel

private def box12864_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram5_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_11_gram6_run0 : Option (Grid 12) := box12864_11_gram6_run0Rows.map Grid.ofRows
private theorem box12864_11_gram6_run0_eq : (box12864_11_gram5_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_11_gram6_run0 := by decide +kernel

private theorem box12864_11_gram6_run : box12864_11_gram5_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_11_gram6_run0 :=
  box12864_11_gram6_run0_eq

private def box12864_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram6_run0 0 0 5 6 (64018306977789) false).map Grid.toRows)
private def box12864_11_gram6_left : Option (Grid 12) := box12864_11_gram6_leftRows.map Grid.ofRows
private theorem box12864_11_gram6_left_eq : splitChild? row12864Orientation.signs box12864_11_gram6_run0 0 0 5 6 (64018306977789) false = box12864_11_gram6_left := by decide +kernel

private def box12864_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram6_run0 0 0 5 6 (64018306977789) true).map Grid.toRows)
private def box12864_11_gram6_right : Option (Grid 12) := box12864_11_gram6_rightRows.map Grid.ofRows
private theorem box12864_11_gram6_right_eq : splitChild? row12864Orientation.signs box12864_11_gram6_run0 0 0 5 6 (64018306977789) true = box12864_11_gram6_right := by decide +kernel

private def box12864_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram6_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_11_gram7_run0 : Option (Grid 12) := box12864_11_gram7_run0Rows.map Grid.ofRows
private theorem box12864_11_gram7_run0_eq : (box12864_11_gram6_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_11_gram7_run0 := by decide +kernel

private theorem box12864_11_gram7_run : box12864_11_gram6_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_11_gram7_run0 :=
  box12864_11_gram7_run0_eq

def box12864_11_gram7 : Tree 12 := .close 1 0xb265
private theorem box12864_11_gram7_checked : box12864_11_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram7_run (by decide +kernel)

private def box12864_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram6_right.bind (run row12864Orientation.signs 14 0x91a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654))).map Grid.toRows)
private def box12864_11_gram8_run0 : Option (Grid 12) := box12864_11_gram8_run0Rows.map Grid.ofRows
private theorem box12864_11_gram8_run0_eq : (box12864_11_gram6_right.bind (run row12864Orientation.signs 14 0x91a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654)) = box12864_11_gram8_run0 := by decide +kernel

private theorem box12864_11_gram8_run : box12864_11_gram6_right.bind (run row12864Orientation.signs 14 0x91a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654) = box12864_11_gram8_run0 :=
  box12864_11_gram8_run0_eq

private def box12864_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram8_run0 0 0 4 6 (-94017899261327) false).map Grid.toRows)
private def box12864_11_gram8_left : Option (Grid 12) := box12864_11_gram8_leftRows.map Grid.ofRows
private theorem box12864_11_gram8_left_eq : splitChild? row12864Orientation.signs box12864_11_gram8_run0 0 0 4 6 (-94017899261327) false = box12864_11_gram8_left := by decide +kernel

private def box12864_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram8_run0 0 0 4 6 (-94017899261327) true).map Grid.toRows)
private def box12864_11_gram8_right : Option (Grid 12) := box12864_11_gram8_rightRows.map Grid.ofRows
private theorem box12864_11_gram8_right_eq : splitChild? row12864Orientation.signs box12864_11_gram8_run0 0 0 4 6 (-94017899261327) true = box12864_11_gram8_right := by decide +kernel

private def box12864_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654))).map Grid.toRows)
private def box12864_11_gram9_run0 : Option (Grid 12) := box12864_11_gram9_run0Rows.map Grid.ofRows
private theorem box12864_11_gram9_run0_eq : (box12864_11_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654)) = box12864_11_gram9_run0 := by decide +kernel

private theorem box12864_11_gram9_run : box12864_11_gram8_left.bind (run row12864Orientation.signs 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654) = box12864_11_gram9_run0 :=
  box12864_11_gram9_run0_eq

def box12864_11_gram9 : Tree 12 := .close 23 0x6352321021b661b4b16463545362b1622130321021b661b46194b164b1a291a22130321021a96194a9645364a654
private theorem box12864_11_gram9_checked : box12864_11_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram9_run (by decide +kernel)

private def box12864_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram8_right.bind (run row12864Orientation.signs 6 0xb164619491a2a6716194a964))).map Grid.toRows)
private def box12864_11_gram10_run0 : Option (Grid 12) := box12864_11_gram10_run0Rows.map Grid.ofRows
private theorem box12864_11_gram10_run0_eq : (box12864_11_gram8_right.bind (run row12864Orientation.signs 6 0xb164619491a2a6716194a964)) = box12864_11_gram10_run0 := by decide +kernel

private theorem box12864_11_gram10_run : box12864_11_gram8_right.bind (run row12864Orientation.signs 6 0xb164619491a2a6716194a964) = box12864_11_gram10_run0 :=
  box12864_11_gram10_run0_eq

private def box12864_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram10_run0 0 0 5 6 (83279475264134) false).map Grid.toRows)
private def box12864_11_gram10_left : Option (Grid 12) := box12864_11_gram10_leftRows.map Grid.ofRows
private theorem box12864_11_gram10_left_eq : splitChild? row12864Orientation.signs box12864_11_gram10_run0 0 0 5 6 (83279475264134) false = box12864_11_gram10_left := by decide +kernel

private def box12864_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram10_run0 0 0 5 6 (83279475264134) true).map Grid.toRows)
private def box12864_11_gram10_right : Option (Grid 12) := box12864_11_gram10_rightRows.map Grid.ofRows
private theorem box12864_11_gram10_right_eq : splitChild? row12864Orientation.signs box12864_11_gram10_run0 0 0 5 6 (83279475264134) true = box12864_11_gram10_right := by decide +kernel

private def box12864_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram10_left.bind (run row12864Orientation.signs 32 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a761a721b6a164a671a3212130321061a721b6a164a67161a7a164a6712130321061a7a164a67161a721b6a164a671a164b95261a742b6b465b26542659564a654))).map Grid.toRows)
private def box12864_11_gram11_run0 : Option (Grid 12) := box12864_11_gram11_run0Rows.map Grid.ofRows
private theorem box12864_11_gram11_run0_eq : (box12864_11_gram10_left.bind (run row12864Orientation.signs 32 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a761a721b6a164a671a3212130321061a721b6a164a67161a7a164a6712130321061a7a164a67161a721b6a164a671a164b95261a742b6b465b26542659564a654)) = box12864_11_gram11_run0 := by decide +kernel

private def box12864_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram11_run0.bind (run row12864Orientation.signs 32 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a7))).map Grid.toRows)
private def box12864_11_gram11_run32 : Option (Grid 12) := box12864_11_gram11_run32Rows.map Grid.ofRows
private theorem box12864_11_gram11_run32_eq : (box12864_11_gram11_run0.bind (run row12864Orientation.signs 32 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a7)) = box12864_11_gram11_run32 := by decide +kernel

private def box12864_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram11_run32.bind (run row12864Orientation.signs 15 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b6))).map Grid.toRows)
private def box12864_11_gram11_run64 : Option (Grid 12) := box12864_11_gram11_run64Rows.map Grid.ofRows
private theorem box12864_11_gram11_run64_eq : (box12864_11_gram11_run32.bind (run row12864Orientation.signs 15 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b6)) = box12864_11_gram11_run64 := by decide +kernel

private theorem box12864_11_gram11_run : box12864_11_gram10_left.bind (run row12864Orientation.signs 79 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a761a721b6a164a671a3212130321061a721b6a164a67161a7a164a6712130321061a7a164a67161a721b6a164a671a164b95261a742b6b465b26542659564a654) = box12864_11_gram11_run64 :=
  run_from_eq row12864Orientation.signs 32 47 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a761a721b6a164a671a3212130321061a721b6a164a67161a7a164a6712130321061a7a164a67161a721b6a164a671a164b95261a742b6b465b26542659564a654 box12864_11_gram11_run0_eq (run_from_eq row12864Orientation.signs 32 15 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a7 box12864_11_gram11_run32_eq (box12864_11_gram11_run64_eq))

private def box12864_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram11_run64 0 0 4 6 (-82597577785289) false).map Grid.toRows)
private def box12864_11_gram11_left : Option (Grid 12) := box12864_11_gram11_leftRows.map Grid.ofRows
private theorem box12864_11_gram11_left_eq : splitChild? row12864Orientation.signs box12864_11_gram11_run64 0 0 4 6 (-82597577785289) false = box12864_11_gram11_left := by decide +kernel

private def box12864_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram11_run64 0 0 4 6 (-82597577785289) true).map Grid.toRows)
private def box12864_11_gram11_right : Option (Grid 12) := box12864_11_gram11_rightRows.map Grid.ofRows
private theorem box12864_11_gram11_right_eq : splitChild? row12864Orientation.signs box12864_11_gram11_run64 0 0 4 6 (-82597577785289) true = box12864_11_gram11_right := by decide +kernel

private def box12864_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram11_left.bind (run row12864Orientation.signs 14 0xa95292a1a261a9212130321021a992b6a2956194b964a9649564a164))).map Grid.toRows)
private def box12864_11_gram12_run0 : Option (Grid 12) := box12864_11_gram12_run0Rows.map Grid.ofRows
private theorem box12864_11_gram12_run0_eq : (box12864_11_gram11_left.bind (run row12864Orientation.signs 14 0xa95292a1a261a9212130321021a992b6a2956194b964a9649564a164)) = box12864_11_gram12_run0 := by decide +kernel

private theorem box12864_11_gram12_run : box12864_11_gram11_left.bind (run row12864Orientation.signs 14 0xa95292a1a261a9212130321021a992b6a2956194b964a9649564a164) = box12864_11_gram12_run0 :=
  box12864_11_gram12_run0_eq

def box12864_11_gram12 : Tree 12 := .close 14 0xa95292a1a261a9212130321021a992b6a2956194b964a9649564a164
private theorem box12864_11_gram12_checked : box12864_11_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram12_run (by decide +kernel)

private def box12864_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram11_right.bind (run row12864Orientation.signs 15 0x90b890b797a690a6b796b9659765a0b495a465a4a964a654b06290a1a671))).map Grid.toRows)
private def box12864_11_gram13_run0 : Option (Grid 12) := box12864_11_gram13_run0Rows.map Grid.ofRows
private theorem box12864_11_gram13_run0_eq : (box12864_11_gram11_right.bind (run row12864Orientation.signs 15 0x90b890b797a690a6b796b9659765a0b495a465a4a964a654b06290a1a671)) = box12864_11_gram13_run0 := by decide +kernel

private theorem box12864_11_gram13_run : box12864_11_gram11_right.bind (run row12864Orientation.signs 15 0x90b890b797a690a6b796b9659765a0b495a465a4a964a654b06290a1a671) = box12864_11_gram13_run0 :=
  box12864_11_gram13_run0_eq

def box12864_11_gram13 : Tree 12 := .close 15 0x90b890b797a690a6b796b9659765a0b495a465a4a964a654b06290a1a671
private theorem box12864_11_gram13_checked : box12864_11_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram13_run (by decide +kernel)

def box12864_11_gram11 : Tree 12 := .split 79 0xa0b4a964a1649164a0736043a6714031a32143212130321063a761a721b670b4a16490514031a32143212130321061a721b674a6ba75a1649164b062506275a1a6712130321061a721b6a16451646043a6719041403143212130321063a761a721b6a164a671a3212130321061a721b6a164a67161a7a164a6712130321061a7a164a67161a721b6a164a671a164b95261a742b6b465b26542659564a654 4 6 (-82597577785289) box12864_11_gram12 box12864_11_gram13
private theorem box12864_11_gram11_checked : box12864_11_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram11_run box12864_11_gram11_left_eq box12864_11_gram11_right_eq box12864_11_gram12_checked box12864_11_gram13_checked

private def box12864_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265))).map Grid.toRows)
private def box12864_11_gram14_run0 : Option (Grid 12) := box12864_11_gram14_run0Rows.map Grid.ofRows
private theorem box12864_11_gram14_run0_eq : (box12864_11_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265)) = box12864_11_gram14_run0 := by decide +kernel

private theorem box12864_11_gram14_run : box12864_11_gram10_right.bind (run row12864Orientation.signs 3 0xb9879765b265) = box12864_11_gram14_run0 :=
  box12864_11_gram14_run0_eq

private def box12864_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram14_run0 0 0 4 6 (-82597577785289) false).map Grid.toRows)
private def box12864_11_gram14_left : Option (Grid 12) := box12864_11_gram14_leftRows.map Grid.ofRows
private theorem box12864_11_gram14_left_eq : splitChild? row12864Orientation.signs box12864_11_gram14_run0 0 0 4 6 (-82597577785289) false = box12864_11_gram14_left := by decide +kernel

private def box12864_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram14_run0 0 0 4 6 (-82597577785289) true).map Grid.toRows)
private def box12864_11_gram14_right : Option (Grid 12) := box12864_11_gram14_rightRows.map Grid.ofRows
private theorem box12864_11_gram14_right_eq : splitChild? row12864Orientation.signs box12864_11_gram14_run0 0 0 4 6 (-82597577785289) true = box12864_11_gram14_right := by decide +kernel

private def box12864_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram14_left.bind (run row12864Orientation.signs 14 0xb16461535362b162516261522130321021a963b46194a9645164a654))).map Grid.toRows)
private def box12864_11_gram15_run0 : Option (Grid 12) := box12864_11_gram15_run0Rows.map Grid.ofRows
private theorem box12864_11_gram15_run0_eq : (box12864_11_gram14_left.bind (run row12864Orientation.signs 14 0xb16461535362b162516261522130321021a963b46194a9645164a654)) = box12864_11_gram15_run0 := by decide +kernel

private theorem box12864_11_gram15_run : box12864_11_gram14_left.bind (run row12864Orientation.signs 14 0xb16461535362b162516261522130321021a963b46194a9645164a654) = box12864_11_gram15_run0 :=
  box12864_11_gram15_run0_eq

def box12864_11_gram15 : Tree 12 := .close 14 0xb16461535362b162516261522130321021a963b46194a9645164a654
private theorem box12864_11_gram15_checked : box12864_11_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram15_run (by decide +kernel)

private def box12864_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram14_right.bind (run row12864Orientation.signs 22 0x61525142213042653265516463545362321021a992b642b6a295b965b46592656194b964a96495645364a654))).map Grid.toRows)
private def box12864_11_gram16_run0 : Option (Grid 12) := box12864_11_gram16_run0Rows.map Grid.ofRows
private theorem box12864_11_gram16_run0_eq : (box12864_11_gram14_right.bind (run row12864Orientation.signs 22 0x61525142213042653265516463545362321021a992b642b6a295b965b46592656194b964a96495645364a654)) = box12864_11_gram16_run0 := by decide +kernel

private theorem box12864_11_gram16_run : box12864_11_gram14_right.bind (run row12864Orientation.signs 22 0x61525142213042653265516463545362321021a992b642b6a295b965b46592656194b964a96495645364a654) = box12864_11_gram16_run0 :=
  box12864_11_gram16_run0_eq

def box12864_11_gram16 : Tree 12 := .close 22 0x61525142213042653265516463545362321021a992b642b6a295b965b46592656194b964a96495645364a654
private theorem box12864_11_gram16_checked : box12864_11_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram16_run (by decide +kernel)

def box12864_11_gram14 : Tree 12 := .split 3 0xb9879765b265 4 6 (-82597577785289) box12864_11_gram15 box12864_11_gram16
private theorem box12864_11_gram14_checked : box12864_11_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram14_run box12864_11_gram14_left_eq box12864_11_gram14_right_eq box12864_11_gram15_checked box12864_11_gram16_checked

def box12864_11_gram10 : Tree 12 := .split 6 0xb164619491a2a6716194a964 5 6 (83279475264134) box12864_11_gram11 box12864_11_gram14
private theorem box12864_11_gram10_checked : box12864_11_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram10_run box12864_11_gram10_left_eq box12864_11_gram10_right_eq box12864_11_gram11_checked box12864_11_gram14_checked

def box12864_11_gram8 : Tree 12 := .split 14 0x91a2a964a671619491a2a964a67161b46194b1a291a2b265a964a654 4 6 (-94017899261327) box12864_11_gram9 box12864_11_gram10
private theorem box12864_11_gram8_checked : box12864_11_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram8_run box12864_11_gram8_left_eq box12864_11_gram8_right_eq box12864_11_gram9_checked box12864_11_gram10_checked

def box12864_11_gram6 : Tree 12 := .split 1 0x63b4 5 6 (64018306977789) box12864_11_gram7 box12864_11_gram8
private theorem box12864_11_gram6_checked : box12864_11_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram6_run box12864_11_gram6_left_eq box12864_11_gram6_right_eq box12864_11_gram7_checked box12864_11_gram8_checked

private theorem box12864_11_gram17_run : box12864_11_gram5_right.bind (run row12864Orientation.signs 0 0x0) = box12864_11_gram5_right :=
  run_from_zero row12864Orientation.signs 0 box12864_11_gram5_right

private def box12864_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram5_right 0 0 5 6 (64018306977789) false).map Grid.toRows)
private def box12864_11_gram17_left : Option (Grid 12) := box12864_11_gram17_leftRows.map Grid.ofRows
private theorem box12864_11_gram17_left_eq : splitChild? row12864Orientation.signs box12864_11_gram5_right 0 0 5 6 (64018306977789) false = box12864_11_gram17_left := by decide +kernel

private def box12864_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram5_right 0 0 5 6 (64018306977789) true).map Grid.toRows)
private def box12864_11_gram17_right : Option (Grid 12) := box12864_11_gram17_rightRows.map Grid.ofRows
private theorem box12864_11_gram17_right_eq : splitChild? row12864Orientation.signs box12864_11_gram5_right 0 0 5 6 (64018306977789) true = box12864_11_gram17_right := by decide +kernel

private def box12864_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram17_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_11_gram18_run0 : Option (Grid 12) := box12864_11_gram18_run0Rows.map Grid.ofRows
private theorem box12864_11_gram18_run0_eq : (box12864_11_gram17_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_11_gram18_run0 := by decide +kernel

private theorem box12864_11_gram18_run : box12864_11_gram17_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_11_gram18_run0 :=
  box12864_11_gram18_run0_eq

def box12864_11_gram18 : Tree 12 := .close 1 0xb265
private theorem box12864_11_gram18_checked : box12864_11_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram18_run (by decide +kernel)

private def box12864_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265))).map Grid.toRows)
private def box12864_11_gram19_run0 : Option (Grid 12) := box12864_11_gram19_run0Rows.map Grid.ofRows
private theorem box12864_11_gram19_run0_eq : (box12864_11_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265)) = box12864_11_gram19_run0 := by decide +kernel

private theorem box12864_11_gram19_run : box12864_11_gram17_right.bind (run row12864Orientation.signs 2 0xb1a2b265) = box12864_11_gram19_run0 :=
  box12864_11_gram19_run0_eq

private def box12864_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram19_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box12864_11_gram19_left : Option (Grid 12) := box12864_11_gram19_leftRows.map Grid.ofRows
private theorem box12864_11_gram19_left_eq : splitChild? row12864Orientation.signs box12864_11_gram19_run0 0 0 4 6 (-48336613357175) false = box12864_11_gram19_left := by decide +kernel

private def box12864_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram19_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box12864_11_gram19_right : Option (Grid 12) := box12864_11_gram19_rightRows.map Grid.ofRows
private theorem box12864_11_gram19_right_eq : splitChild? row12864Orientation.signs box12864_11_gram19_run0 0 0 4 6 (-48336613357175) true = box12864_11_gram19_right := by decide +kernel

private def box12864_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram19_left.bind (run row12864Orientation.signs 14 0x619491a2a964a671619491a2a964a671619491a2a96442b661b4a654))).map Grid.toRows)
private def box12864_11_gram20_run0 : Option (Grid 12) := box12864_11_gram20_run0Rows.map Grid.ofRows
private theorem box12864_11_gram20_run0_eq : (box12864_11_gram19_left.bind (run row12864Orientation.signs 14 0x619491a2a964a671619491a2a964a671619491a2a96442b661b4a654)) = box12864_11_gram20_run0 := by decide +kernel

private theorem box12864_11_gram20_run : box12864_11_gram19_left.bind (run row12864Orientation.signs 14 0x619491a2a964a671619491a2a964a671619491a2a96442b661b4a654) = box12864_11_gram20_run0 :=
  box12864_11_gram20_run0_eq

private def box12864_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram20_run0 0 0 5 6 (83279475264134) false).map Grid.toRows)
private def box12864_11_gram20_left : Option (Grid 12) := box12864_11_gram20_leftRows.map Grid.ofRows
private theorem box12864_11_gram20_left_eq : splitChild? row12864Orientation.signs box12864_11_gram20_run0 0 0 5 6 (83279475264134) false = box12864_11_gram20_left := by decide +kernel

private def box12864_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram20_run0 0 0 5 6 (83279475264134) true).map Grid.toRows)
private def box12864_11_gram20_right : Option (Grid 12) := box12864_11_gram20_rightRows.map Grid.ofRows
private theorem box12864_11_gram20_right_eq : splitChild? row12864Orientation.signs box12864_11_gram20_run0 0 0 5 6 (83279475264134) true = box12864_11_gram20_right := by decide +kernel

private def box12864_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram20_left.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964a1645164a671324140312130432061a7a1946194a964a6713241403121304320916561945164a25491a232414031432061a7b465b265426595a4a964a654a671))).map Grid.toRows)
private def box12864_11_gram21_run0 : Option (Grid 12) := box12864_11_gram21_run0Rows.map Grid.ofRows
private theorem box12864_11_gram21_run0_eq : (box12864_11_gram20_left.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964a1645164a671324140312130432061a7a1946194a964a6713241403121304320916561945164a25491a232414031432061a7b465b265426595a4a964a654a671)) = box12864_11_gram21_run0 := by decide +kernel

private def box12864_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram21_run0.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964))).map Grid.toRows)
private def box12864_11_gram21_run32 : Option (Grid 12) := box12864_11_gram21_run32Rows.map Grid.ofRows
private theorem box12864_11_gram21_run32_eq : (box12864_11_gram21_run0.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964)) = box12864_11_gram21_run32 := by decide +kernel

private def box12864_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram21_run32.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a6713241403121304320))).map Grid.toRows)
private def box12864_11_gram21_run64 : Option (Grid 12) := box12864_11_gram21_run64Rows.map Grid.ofRows
private theorem box12864_11_gram21_run64_eq : (box12864_11_gram21_run32.bind (run row12864Orientation.signs 32 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a6713241403121304320)) = box12864_11_gram21_run64 := by decide +kernel

private def box12864_11_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram21_run64.bind (run row12864Orientation.signs 1 0xb783))).map Grid.toRows)
private def box12864_11_gram21_run96 : Option (Grid 12) := box12864_11_gram21_run96Rows.map Grid.ofRows
private theorem box12864_11_gram21_run96_eq : (box12864_11_gram21_run64.bind (run row12864Orientation.signs 1 0xb783)) = box12864_11_gram21_run96 := by decide +kernel

private theorem box12864_11_gram21_run : box12864_11_gram20_left.bind (run row12864Orientation.signs 97 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964a1645164a671324140312130432061a7a1946194a964a6713241403121304320916561945164a25491a232414031432061a7b465b265426595a4a964a654a671) = box12864_11_gram21_run96 :=
  run_from_eq row12864Orientation.signs 32 65 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964a1645164a671324140312130432061a7a1946194a964a6713241403121304320916561945164a25491a232414031432061a7b465b265426595a4a964a654a671 box12864_11_gram21_run0_eq (run_from_eq row12864Orientation.signs 32 33 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964 box12864_11_gram21_run32_eq (run_from_eq row12864Orientation.signs 32 1 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a6713241403121304320 box12864_11_gram21_run64_eq (box12864_11_gram21_run96_eq)))

def box12864_11_gram21 : Tree 12 := .close 97 0xb78387b0b790b980b340432090b8b098b965976570b495a4a964b06275a1a67190519031403140212130432074a6a1649164516460435062a671324140312130432063a761a79165a194a9646043a67132414031a3212130432063a761a79165216595a4a194a9645164b952a67132414031a3212130432061a79165216595a4a964a1645164a671324140312130432061a7a1946194a964a6713241403121304320916561945164a25491a232414031432061a7b465b265426595a4a964a654a671
private theorem box12864_11_gram21_checked : box12864_11_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram21_run (by decide +kernel)

private def box12864_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram20_right.bind (run row12864Orientation.signs 32 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031402121304320516461525142324121402130619491a25362324140312130432032414031213043203241403121304320324140314320b2654265a9649564a654))).map Grid.toRows)
private def box12864_11_gram22_run0 : Option (Grid 12) := box12864_11_gram22_run0Rows.map Grid.ofRows
private theorem box12864_11_gram22_run0_eq : (box12864_11_gram20_right.bind (run row12864Orientation.signs 32 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031402121304320516461525142324121402130619491a25362324140312130432032414031213043203241403121304320324140314320b2654265a9649564a654)) = box12864_11_gram22_run0 := by decide +kernel

private def box12864_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram22_run0.bind (run row12864Orientation.signs 24 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031))).map Grid.toRows)
private def box12864_11_gram22_run32 : Option (Grid 12) := box12864_11_gram22_run32Rows.map Grid.ofRows
private theorem box12864_11_gram22_run32_eq : (box12864_11_gram22_run0.bind (run row12864Orientation.signs 24 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031)) = box12864_11_gram22_run32 := by decide +kernel

private theorem box12864_11_gram22_run : box12864_11_gram20_right.bind (run row12864Orientation.signs 56 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031402121304320516461525142324121402130619491a25362324140312130432032414031213043203241403121304320324140314320b2654265a9649564a654) = box12864_11_gram22_run32 :=
  run_from_eq row12864Orientation.signs 32 24 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031402121304320516461525142324121402130619491a25362324140312130432032414031213043203241403121304320324140314320b2654265a9649564a654 box12864_11_gram22_run0_eq (box12864_11_gram22_run32_eq)

private def box12864_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram22_run32 0 0 4 6 (-59756934833213) false).map Grid.toRows)
private def box12864_11_gram22_left : Option (Grid 12) := box12864_11_gram22_leftRows.map Grid.ofRows
private theorem box12864_11_gram22_left_eq : splitChild? row12864Orientation.signs box12864_11_gram22_run32 0 0 4 6 (-59756934833213) false = box12864_11_gram22_left := by decide +kernel

private def box12864_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram22_run32 0 0 4 6 (-59756934833213) true).map Grid.toRows)
private def box12864_11_gram22_right : Option (Grid 12) := box12864_11_gram22_rightRows.map Grid.ofRows
private theorem box12864_11_gram22_right_eq : splitChild? row12864Orientation.signs box12864_11_gram22_run32 0 0 4 6 (-59756934833213) true = box12864_11_gram22_right := by decide +kernel

private def box12864_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram22_left.bind (run row12864Orientation.signs 13 0xb783b36263523210639521656194956453645164536261522130))).map Grid.toRows)
private def box12864_11_gram23_run0 : Option (Grid 12) := box12864_11_gram23_run0Rows.map Grid.ofRows
private theorem box12864_11_gram23_run0_eq : (box12864_11_gram22_left.bind (run row12864Orientation.signs 13 0xb783b36263523210639521656194956453645164536261522130)) = box12864_11_gram23_run0 := by decide +kernel

private theorem box12864_11_gram23_run : box12864_11_gram22_left.bind (run row12864Orientation.signs 13 0xb783b36263523210639521656194956453645164536261522130) = box12864_11_gram23_run0 :=
  box12864_11_gram23_run0_eq

def box12864_11_gram23 : Tree 12 := .close 13 0xb783b36263523210639521656194956453645164536261522130
private theorem box12864_11_gram23_checked : box12864_11_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram23_run (by decide +kernel)

private def box12864_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram22_right.bind (run row12864Orientation.signs 20 0x921090b8b9649164b0629152615292b6b965b4652165b9a495a46194b964a9645164a65460439051))).map Grid.toRows)
private def box12864_11_gram24_run0 : Option (Grid 12) := box12864_11_gram24_run0Rows.map Grid.ofRows
private theorem box12864_11_gram24_run0_eq : (box12864_11_gram22_right.bind (run row12864Orientation.signs 20 0x921090b8b9649164b0629152615292b6b965b4652165b9a495a46194b964a9645164a65460439051)) = box12864_11_gram24_run0 := by decide +kernel

private theorem box12864_11_gram24_run : box12864_11_gram22_right.bind (run row12864Orientation.signs 20 0x921090b8b9649164b0629152615292b6b965b4652165b9a495a46194b964a9645164a65460439051) = box12864_11_gram24_run0 :=
  box12864_11_gram24_run0_eq

def box12864_11_gram24 : Tree 12 := .close 20 0x921090b8b9649164b0629152615292b6b965b4652165b9a495a46194b964a9645164a65460439051
private theorem box12864_11_gram24_checked : box12864_11_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram24_run (by decide +kernel)

def box12864_11_gram22 : Tree 12 := .split 56 0x6395ba752165516453625062615275a13241213063955164604353626152324121304320639551646152324190414031402121304320516461525142324121402130619491a25362324140312130432032414031213043203241403121304320324140314320b2654265a9649564a654 4 6 (-59756934833213) box12864_11_gram23 box12864_11_gram24
private theorem box12864_11_gram22_checked : box12864_11_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram22_run box12864_11_gram22_left_eq box12864_11_gram22_right_eq box12864_11_gram23_checked box12864_11_gram24_checked

def box12864_11_gram20 : Tree 12 := .split 14 0x619491a2a964a671619491a2a964a671619491a2a96442b661b4a654 5 6 (83279475264134) box12864_11_gram21 box12864_11_gram22
private theorem box12864_11_gram20_checked : box12864_11_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram20_run box12864_11_gram20_left_eq box12864_11_gram20_right_eq box12864_11_gram21_checked box12864_11_gram22_checked

private def box12864_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram19_right.bind (run row12864Orientation.signs 32 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021213043203241403121304320324140314320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654))).map Grid.toRows)
private def box12864_11_gram25_run0 : Option (Grid 12) := box12864_11_gram25_run0Rows.map Grid.ofRows
private theorem box12864_11_gram25_run0_eq : (box12864_11_gram19_right.bind (run row12864Orientation.signs 32 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021213043203241403121304320324140314320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654)) = box12864_11_gram25_run0 := by decide +kernel

private def box12864_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram25_run0.bind (run row12864Orientation.signs 28 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021))).map Grid.toRows)
private def box12864_11_gram25_run32 : Option (Grid 12) := box12864_11_gram25_run32Rows.map Grid.ofRows
private theorem box12864_11_gram25_run32_eq : (box12864_11_gram25_run0.bind (run row12864Orientation.signs 28 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021)) = box12864_11_gram25_run32 := by decide +kernel

private theorem box12864_11_gram25_run : box12864_11_gram19_right.bind (run row12864Orientation.signs 60 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021213043203241403121304320324140314320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654) = box12864_11_gram25_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021213043203241403121304320324140314320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654 box12864_11_gram25_run0_eq (box12864_11_gram25_run32_eq)

private def box12864_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram25_run32 0 0 5 6 (83279475264134) false).map Grid.toRows)
private def box12864_11_gram25_left : Option (Grid 12) := box12864_11_gram25_leftRows.map Grid.ofRows
private theorem box12864_11_gram25_left_eq : splitChild? row12864Orientation.signs box12864_11_gram25_run32 0 0 5 6 (83279475264134) false = box12864_11_gram25_left := by decide +kernel

private def box12864_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram25_run32 0 0 5 6 (83279475264134) true).map Grid.toRows)
private def box12864_11_gram25_right : Option (Grid 12) := box12864_11_gram25_rightRows.map Grid.ofRows
private theorem box12864_11_gram25_right_eq : splitChild? row12864Orientation.signs box12864_11_gram25_run32 0 0 5 6 (83279475264134) true = box12864_11_gram25_right := by decide +kernel

private def box12864_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram25_left.bind (run row12864Orientation.signs 32 0x60a7a674a054a0737043506260414031a321402121407430213043207465a394604375a132414031402121402130432063a770b4b06232414031a32140212140432061a774a64265a96493645164a654))).map Grid.toRows)
private def box12864_11_gram26_run0 : Option (Grid 12) := box12864_11_gram26_run0Rows.map Grid.ofRows
private theorem box12864_11_gram26_run0_eq : (box12864_11_gram25_left.bind (run row12864Orientation.signs 32 0x60a7a674a054a0737043506260414031a321402121407430213043207465a394604375a132414031402121402130432063a770b4b06232414031a32140212140432061a774a64265a96493645164a654)) = box12864_11_gram26_run0 := by decide +kernel

private def box12864_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram26_run0.bind (run row12864Orientation.signs 8 0x60a7a674a054a0737043506260414031))).map Grid.toRows)
private def box12864_11_gram26_run32 : Option (Grid 12) := box12864_11_gram26_run32Rows.map Grid.ofRows
private theorem box12864_11_gram26_run32_eq : (box12864_11_gram26_run0.bind (run row12864Orientation.signs 8 0x60a7a674a054a0737043506260414031)) = box12864_11_gram26_run32 := by decide +kernel

private theorem box12864_11_gram26_run : box12864_11_gram25_left.bind (run row12864Orientation.signs 40 0x60a7a674a054a0737043506260414031a321402121407430213043207465a394604375a132414031402121402130432063a770b4b06232414031a32140212140432061a774a64265a96493645164a654) = box12864_11_gram26_run32 :=
  run_from_eq row12864Orientation.signs 32 8 0x60a7a674a054a0737043506260414031a321402121407430213043207465a394604375a132414031402121402130432063a770b4b06232414031a32140212140432061a774a64265a96493645164a654 box12864_11_gram26_run0_eq (box12864_11_gram26_run32_eq)

def box12864_11_gram26 : Tree 12 := .close 40 0x60a7a674a054a0737043506260414031a321402121407430213043207465a394604375a132414031402121402130432063a770b4b06232414031a32140212140432061a774a64265a96493645164a654
private theorem box12864_11_gram26_checked : box12864_11_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram26_run (by decide +kernel)

private def box12864_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram25_right.bind (run row12864Orientation.signs 32 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395516481738753b04360435362b06250626152613275a132414031402121402130432085b686956395b465b2654265536451646043536261523241403121304320))).map Grid.toRows)
private def box12864_11_gram27_run0 : Option (Grid 12) := box12864_11_gram27_run0Rows.map Grid.ofRows
private theorem box12864_11_gram27_run0_eq : (box12864_11_gram25_right.bind (run row12864Orientation.signs 32 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395516481738753b04360435362b06250626152613275a132414031402121402130432085b686956395b465b2654265536451646043536261523241403121304320)) = box12864_11_gram27_run0 := by decide +kernel

private def box12864_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram27_run0.bind (run row12864Orientation.signs 20 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395))).map Grid.toRows)
private def box12864_11_gram27_run32 : Option (Grid 12) := box12864_11_gram27_run32Rows.map Grid.ofRows
private theorem box12864_11_gram27_run32_eq : (box12864_11_gram27_run0.bind (run row12864Orientation.signs 20 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395)) = box12864_11_gram27_run32 := by decide +kernel

private theorem box12864_11_gram27_run : box12864_11_gram25_right.bind (run row12864Orientation.signs 52 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395516481738753b04360435362b06250626152613275a132414031402121402130432085b686956395b465b2654265536451646043536261523241403121304320) = box12864_11_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 20 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395516481738753b04360435362b06250626152613275a132414031402121402130432085b686956395b465b2654265536451646043536261523241403121304320 box12864_11_gram27_run0_eq (box12864_11_gram27_run32_eq)

def box12864_11_gram27 : Tree 12 := .close 52 0x87508520508782b5708580757583857387535362506275a13241823185b021408230213043206395516481738753b04360435362b06250626152613275a132414031402121402130432085b686956395b465b2654265536451646043536261523241403121304320
private theorem box12864_11_gram27_checked : box12864_11_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram27_run (by decide +kernel)

def box12864_11_gram25 : Tree 12 := .split 60 0x63a7516432414031a3212140213043205120506232414031213043206043324140312130432063a73241a321402121402130324140314021213043203241403121304320324140314320324140312130432061a761b4b1a232414031213043203241403121304320426532414031432042b66194b364a654 5 6 (83279475264134) box12864_11_gram26 box12864_11_gram27
private theorem box12864_11_gram25_checked : box12864_11_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram25_run box12864_11_gram25_left_eq box12864_11_gram25_right_eq box12864_11_gram26_checked box12864_11_gram27_checked

def box12864_11_gram19 : Tree 12 := .split 2 0xb1a2b265 4 6 (-48336613357175) box12864_11_gram20 box12864_11_gram25
private theorem box12864_11_gram19_checked : box12864_11_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram19_run box12864_11_gram19_left_eq box12864_11_gram19_right_eq box12864_11_gram20_checked box12864_11_gram25_checked

def box12864_11_gram17 : Tree 12 := .split 0 0x0 5 6 (64018306977789) box12864_11_gram18 box12864_11_gram19
private theorem box12864_11_gram17_checked : box12864_11_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram17_run box12864_11_gram17_left_eq box12864_11_gram17_right_eq box12864_11_gram18_checked box12864_11_gram19_checked

def box12864_11_gram5 : Tree 12 := .split 0 0x0 4 6 (-71177256309251) box12864_11_gram6 box12864_11_gram17
private theorem box12864_11_gram5_checked : box12864_11_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram5_run box12864_11_gram5_left_eq box12864_11_gram5_right_eq box12864_11_gram6_checked box12864_11_gram17_checked

private def box12864_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram4_right.bind (run row12864Orientation.signs 5 0x8173b987879686959765))).map Grid.toRows)
private def box12864_11_gram28_run0 : Option (Grid 12) := box12864_11_gram28_run0Rows.map Grid.ofRows
private theorem box12864_11_gram28_run0_eq : (box12864_11_gram4_right.bind (run row12864Orientation.signs 5 0x8173b987879686959765)) = box12864_11_gram28_run0 := by decide +kernel

private theorem box12864_11_gram28_run : box12864_11_gram4_right.bind (run row12864Orientation.signs 5 0x8173b987879686959765) = box12864_11_gram28_run0 :=
  box12864_11_gram28_run0_eq

private def box12864_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram28_run0 0 0 4 6 (-71177256309251) false).map Grid.toRows)
private def box12864_11_gram28_left : Option (Grid 12) := box12864_11_gram28_leftRows.map Grid.ofRows
private theorem box12864_11_gram28_left_eq : splitChild? row12864Orientation.signs box12864_11_gram28_run0 0 0 4 6 (-71177256309251) false = box12864_11_gram28_left := by decide +kernel

private def box12864_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram28_run0 0 0 4 6 (-71177256309251) true).map Grid.toRows)
private def box12864_11_gram28_right : Option (Grid 12) := box12864_11_gram28_rightRows.map Grid.ofRows
private theorem box12864_11_gram28_right_eq : splitChild? row12864Orientation.signs box12864_11_gram28_run0 0 0 4 6 (-71177256309251) true = box12864_11_gram28_right := by decide +kernel

private def box12864_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram28_left.bind (run row12864Orientation.signs 32 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a992b674a5b9756475b26575a465a4a974a6749574a9649764a65474a5647563b475a474a575a4213074a575a4324074a575a4403143b774a57465426565a47564))).map Grid.toRows)
private def box12864_11_gram29_run0 : Option (Grid 12) := box12864_11_gram29_run0Rows.map Grid.ofRows
private theorem box12864_11_gram29_run0_eq : (box12864_11_gram28_left.bind (run row12864Orientation.signs 32 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a992b674a5b9756475b26575a465a4a974a6749574a9649764a65474a5647563b475a474a575a4213074a575a4324074a575a4403143b774a57465426565a47564)) = box12864_11_gram29_run0 := by decide +kernel

private def box12864_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram29_run0.bind (run row12864Orientation.signs 21 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a9))).map Grid.toRows)
private def box12864_11_gram29_run32 : Option (Grid 12) := box12864_11_gram29_run32Rows.map Grid.ofRows
private theorem box12864_11_gram29_run32_eq : (box12864_11_gram29_run0.bind (run row12864Orientation.signs 21 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a9)) = box12864_11_gram29_run32 := by decide +kernel

private theorem box12864_11_gram29_run : box12864_11_gram28_left.bind (run row12864Orientation.signs 53 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a992b674a5b9756475b26575a465a4a974a6749574a9649764a65474a5647563b475a474a575a4213074a575a4324074a575a4403143b774a57465426565a47564) = box12864_11_gram29_run32 :=
  run_from_eq row12864Orientation.signs 32 21 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a992b674a5b9756475b26575a465a4a974a6749574a9649764a65474a5647563b475a474a575a4213074a575a4324074a575a4403143b774a57465426565a47564 box12864_11_gram29_run0_eq (box12864_11_gram29_run32_eq)

def box12864_11_gram29 : Tree 12 := .close 53 0x63526532321021a992b6b975b26575a465a4a974a6749574a96497645364a654635453622130321021a992b674a5b9756475b26575a465a4a974a6749574a9649764a65474a5647563b475a474a575a4213074a575a4324074a575a4403143b774a57465426565a47564
private theorem box12864_11_gram29_checked : box12864_11_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram29_run (by decide +kernel)

private theorem box12864_11_gram30_run : box12864_11_gram28_right.bind (run row12864Orientation.signs 0 0x0) = box12864_11_gram28_right :=
  run_from_zero row12864Orientation.signs 0 box12864_11_gram28_right

private def box12864_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram28_right 0 0 5 6 (133806163852711) false).map Grid.toRows)
private def box12864_11_gram30_left : Option (Grid 12) := box12864_11_gram30_leftRows.map Grid.ofRows
private theorem box12864_11_gram30_left_eq : splitChild? row12864Orientation.signs box12864_11_gram28_right 0 0 5 6 (133806163852711) false = box12864_11_gram30_left := by decide +kernel

private def box12864_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram28_right 0 0 5 6 (133806163852711) true).map Grid.toRows)
private def box12864_11_gram30_right : Option (Grid 12) := box12864_11_gram30_rightRows.map Grid.ofRows
private theorem box12864_11_gram30_right_eq : splitChild? row12864Orientation.signs box12864_11_gram28_right 0 0 5 6 (133806163852711) true = box12864_11_gram30_right := by decide +kernel

private def box12864_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram30_left.bind (run row12864Orientation.signs 5 0x85b686b585b692b6b265))).map Grid.toRows)
private def box12864_11_gram31_run0 : Option (Grid 12) := box12864_11_gram31_run0Rows.map Grid.ofRows
private theorem box12864_11_gram31_run0_eq : (box12864_11_gram30_left.bind (run row12864Orientation.signs 5 0x85b686b585b692b6b265)) = box12864_11_gram31_run0 := by decide +kernel

private theorem box12864_11_gram31_run : box12864_11_gram30_left.bind (run row12864Orientation.signs 5 0x85b686b585b692b6b265) = box12864_11_gram31_run0 :=
  box12864_11_gram31_run0_eq

private def box12864_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram31_run0 0 0 4 6 (-48336613357175) false).map Grid.toRows)
private def box12864_11_gram31_left : Option (Grid 12) := box12864_11_gram31_leftRows.map Grid.ofRows
private theorem box12864_11_gram31_left_eq : splitChild? row12864Orientation.signs box12864_11_gram31_run0 0 0 4 6 (-48336613357175) false = box12864_11_gram31_left := by decide +kernel

private def box12864_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram31_run0 0 0 4 6 (-48336613357175) true).map Grid.toRows)
private def box12864_11_gram31_right : Option (Grid 12) := box12864_11_gram31_rightRows.map Grid.ofRows
private theorem box12864_11_gram31_right_eq : splitChild? row12864Orientation.signs box12864_11_gram31_run0 0 0 4 6 (-48336613357175) true = box12864_11_gram31_right := by decide +kernel

private def box12864_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2403143b77465a964b3645364a654))).map Grid.toRows)
private def box12864_11_gram32_run0 : Option (Grid 12) := box12864_11_gram32_run0Rows.map Grid.ofRows
private theorem box12864_11_gram32_run0_eq : (box12864_11_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2403143b77465a964b3645364a654)) = box12864_11_gram32_run0 := by decide +kernel

private theorem box12864_11_gram32_run : box12864_11_gram31_left.bind (run row12864Orientation.signs 9 0x619491a2403143b77465a964b3645364a654) = box12864_11_gram32_run0 :=
  box12864_11_gram32_run0_eq

private def box12864_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram32_run0 0 0 5 6 (118173403701595) false).map Grid.toRows)
private def box12864_11_gram32_left : Option (Grid 12) := box12864_11_gram32_leftRows.map Grid.ofRows
private theorem box12864_11_gram32_left_eq : splitChild? row12864Orientation.signs box12864_11_gram32_run0 0 0 5 6 (118173403701595) false = box12864_11_gram32_left := by decide +kernel

private def box12864_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram32_run0 0 0 5 6 (118173403701595) true).map Grid.toRows)
private def box12864_11_gram32_right : Option (Grid 12) := box12864_11_gram32_rightRows.map Grid.ofRows
private theorem box12864_11_gram32_right_eq : splitChild? row12864Orientation.signs box12864_11_gram32_run0 0 0 5 6 (118173403701595) true = box12864_11_gram32_right := by decide +kernel

private def box12864_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram32_left.bind (run row12864Orientation.signs 32 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164b1a253626152324140312130432051b76395b1a2536232414031213043206395ba755362324140312130432075ba426563b4ba64b164324142b6b465b2655164))).map Grid.toRows)
private def box12864_11_gram33_run0 : Option (Grid 12) := box12864_11_gram33_run0Rows.map Grid.ofRows
private theorem box12864_11_gram33_run0_eq : (box12864_11_gram32_left.bind (run row12864Orientation.signs 32 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164b1a253626152324140312130432051b76395b1a2536232414031213043206395ba755362324140312130432075ba426563b4ba64b164324142b6b465b2655164)) = box12864_11_gram33_run0 := by decide +kernel

private def box12864_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram33_run0.bind (run row12864Orientation.signs 20 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164))).map Grid.toRows)
private def box12864_11_gram33_run32 : Option (Grid 12) := box12864_11_gram33_run32Rows.map Grid.ofRows
private theorem box12864_11_gram33_run32_eq : (box12864_11_gram33_run0.bind (run row12864Orientation.signs 20 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164)) = box12864_11_gram33_run32 := by decide +kernel

private theorem box12864_11_gram33_run : box12864_11_gram32_left.bind (run row12864Orientation.signs 52 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164b1a253626152324140312130432051b76395b1a2536232414031213043206395ba755362324140312130432075ba426563b4ba64b164324142b6b465b2655164) = box12864_11_gram33_run32 :=
  run_from_eq row12864Orientation.signs 32 20 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164b1a253626152324140312130432051b76395b1a2536232414031213043206395ba755362324140312130432075ba426563b4ba64b164324142b6b465b2655164 box12864_11_gram33_run0_eq (box12864_11_gram33_run32_eq)

def box12864_11_gram33 : Tree 12 := .close 52 0x645353626352324121304320321021b632b5639553626152324140312130432051b721a66395a164b1a253626152324140312130432051b76395b1a2536232414031213043206395ba755362324140312130432075ba426563b4ba64b164324142b6b465b2655164
private theorem box12864_11_gram33_checked : box12864_11_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram33_run (by decide +kernel)

private def box12864_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram32_right.bind (run row12864Orientation.signs 14 0x8231213081203210218782b6879686b572b5869582959765b2657564))).map Grid.toRows)
private def box12864_11_gram34_run0 : Option (Grid 12) := box12864_11_gram34_run0Rows.map Grid.ofRows
private theorem box12864_11_gram34_run0_eq : (box12864_11_gram32_right.bind (run row12864Orientation.signs 14 0x8231213081203210218782b6879686b572b5869582959765b2657564)) = box12864_11_gram34_run0 := by decide +kernel

private theorem box12864_11_gram34_run : box12864_11_gram32_right.bind (run row12864Orientation.signs 14 0x8231213081203210218782b6879686b572b5869582959765b2657564) = box12864_11_gram34_run0 :=
  box12864_11_gram34_run0_eq

def box12864_11_gram34 : Tree 12 := .close 14 0x8231213081203210218782b6879686b572b5869582959765b2657564
private theorem box12864_11_gram34_checked : box12864_11_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram34_run (by decide +kernel)

def box12864_11_gram32 : Tree 12 := .split 9 0x619491a2403143b77465a964b3645364a654 5 6 (118173403701595) box12864_11_gram33 box12864_11_gram34
private theorem box12864_11_gram32_checked : box12864_11_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram32_run box12864_11_gram32_left_eq box12864_11_gram32_right_eq box12864_11_gram33_checked box12864_11_gram34_checked

private def box12864_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram31_right.bind (run row12864Orientation.signs 32 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a13241213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_11_gram35_run0 : Option (Grid 12) := box12864_11_gram35_run0Rows.map Grid.ofRows
private theorem box12864_11_gram35_run0_eq : (box12864_11_gram31_right.bind (run row12864Orientation.signs 32 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a13241213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364)) = box12864_11_gram35_run0 := by decide +kernel

private def box12864_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram35_run0.bind (run row12864Orientation.signs 29 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a132412130432051206395))).map Grid.toRows)
private def box12864_11_gram35_run32 : Option (Grid 12) := box12864_11_gram35_run32Rows.map Grid.ofRows
private theorem box12864_11_gram35_run32_eq : (box12864_11_gram35_run0.bind (run row12864Orientation.signs 29 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a132412130432051206395)) = box12864_11_gram35_run32 := by decide +kernel

private theorem box12864_11_gram35_run : box12864_11_gram31_right.bind (run row12864Orientation.signs 61 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a13241213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364) = box12864_11_gram35_run32 :=
  run_from_eq row12864Orientation.signs 32 29 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a13241213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364 box12864_11_gram35_run0_eq (box12864_11_gram35_run32_eq)

def box12864_11_gram35 : Tree 12 := .close 61 0xa475746575a47580875085b774a570857465507387535362506275a132417580213051207085875360435362506275a13241213043205120639560435362506232414031213043206395604353623241403121304320639553623241403121304320639553623241403121304320426532414031432042b65364
private theorem box12864_11_gram35_checked : box12864_11_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram35_run (by decide +kernel)

def box12864_11_gram31 : Tree 12 := .split 5 0x85b686b585b692b6b265 4 6 (-48336613357175) box12864_11_gram32 box12864_11_gram35
private theorem box12864_11_gram31_checked : box12864_11_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram31_run box12864_11_gram31_left_eq box12864_11_gram31_right_eq box12864_11_gram32_checked box12864_11_gram35_checked

private def box12864_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram30_right.bind (run row12864Orientation.signs 2 0x90879765))).map Grid.toRows)
private def box12864_11_gram36_run0 : Option (Grid 12) := box12864_11_gram36_run0Rows.map Grid.ofRows
private theorem box12864_11_gram36_run0_eq : (box12864_11_gram30_right.bind (run row12864Orientation.signs 2 0x90879765)) = box12864_11_gram36_run0 := by decide +kernel

private theorem box12864_11_gram36_run : box12864_11_gram30_right.bind (run row12864Orientation.signs 2 0x90879765) = box12864_11_gram36_run0 :=
  box12864_11_gram36_run0_eq

def box12864_11_gram36 : Tree 12 := .close 2 0x90879765
private theorem box12864_11_gram36_checked : box12864_11_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram36_run (by decide +kernel)

def box12864_11_gram30 : Tree 12 := .split 0 0x0 5 6 (133806163852711) box12864_11_gram31 box12864_11_gram36
private theorem box12864_11_gram30_checked : box12864_11_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram30_run box12864_11_gram30_left_eq box12864_11_gram30_right_eq box12864_11_gram31_checked box12864_11_gram36_checked

def box12864_11_gram28 : Tree 12 := .split 5 0x8173b987879686959765 4 6 (-71177256309251) box12864_11_gram29 box12864_11_gram30
private theorem box12864_11_gram28_checked : box12864_11_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram28_run box12864_11_gram28_left_eq box12864_11_gram28_right_eq box12864_11_gram29_checked box12864_11_gram30_checked

def box12864_11_gram4 : Tree 12 := .split 0 0x0 5 6 (102540643550480) box12864_11_gram5 box12864_11_gram28
theorem box12864_11_gram4_checked : box12864_11_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_11_gram4_run box12864_11_gram4_left_eq box12864_11_gram4_right_eq box12864_11_gram5_checked box12864_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
