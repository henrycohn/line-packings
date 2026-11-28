module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13172_7_start : Option (Grid 12) := box13172_7_startRows.map Grid.ofRows
private theorem box13172_7_start_eq : (some (angleStart row13172Pattern row13172Cuts (206373934487043, 206743370393976))) = box13172_7_start := by decide +kernel

private def box13172_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_start.bind (run row13172Orientation.signs 12 0x9286b08686b964b942a7a9b642a6a276b085a3726372a072))).map Grid.toRows)
private def box13172_7_gram0_run0 : Option (Grid 12) := box13172_7_gram0_run0Rows.map Grid.ofRows
private theorem box13172_7_gram0_run0_eq : (box13172_7_start.bind (run row13172Orientation.signs 12 0x9286b08686b964b942a7a9b642a6a276b085a3726372a072)) = box13172_7_gram0_run0 := by decide +kernel

private theorem box13172_7_gram0_run : box13172_7_start.bind (run row13172Orientation.signs 12 0x9286b08686b964b942a7a9b642a6a276b085a3726372a072) = box13172_7_gram0_run0 :=
  box13172_7_gram0_run0_eq

private def box13172_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram0_run0 0 0 3 4 (111399679385710) false).map Grid.toRows)
private def box13172_7_gram0_left : Option (Grid 12) := box13172_7_gram0_leftRows.map Grid.ofRows
private theorem box13172_7_gram0_left_eq : splitChild? row13172Orientation.signs box13172_7_gram0_run0 0 0 3 4 (111399679385710) false = box13172_7_gram0_left := by decide +kernel

private def box13172_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram0_run0 0 0 3 4 (111399679385710) true).map Grid.toRows)
private def box13172_7_gram0_right : Option (Grid 12) := box13172_7_gram0_rightRows.map Grid.ofRows
private theorem box13172_7_gram0_right_eq : splitChild? row13172Orientation.signs box13172_7_gram0_run0 0 0 3 4 (111399679385710) true = box13172_7_gram0_right := by decide +kernel

private def box13172_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574))).map Grid.toRows)
private def box13172_7_gram1_run0 : Option (Grid 12) := box13172_7_gram1_run0Rows.map Grid.ofRows
private theorem box13172_7_gram1_run0_eq : (box13172_7_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574)) = box13172_7_gram1_run0 := by decide +kernel

private theorem box13172_7_gram1_run : box13172_7_gram0_left.bind (run row13172Orientation.signs 3 0xa57454baa574) = box13172_7_gram1_run0 :=
  box13172_7_gram1_run0_eq

private def box13172_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram1_run0 0 0 3 10 (-118744426852853) false).map Grid.toRows)
private def box13172_7_gram1_left : Option (Grid 12) := box13172_7_gram1_leftRows.map Grid.ofRows
private theorem box13172_7_gram1_left_eq : splitChild? row13172Orientation.signs box13172_7_gram1_run0 0 0 3 10 (-118744426852853) false = box13172_7_gram1_left := by decide +kernel

private def box13172_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram1_run0 0 0 3 10 (-118744426852853) true).map Grid.toRows)
private def box13172_7_gram1_right : Option (Grid 12) := box13172_7_gram1_rightRows.map Grid.ofRows
private theorem box13172_7_gram1_right_eq : splitChild? row13172Orientation.signs box13172_7_gram1_run0 0 0 3 10 (-118744426852853) true = box13172_7_gram1_right := by decide +kernel

private def box13172_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_7_gram2_run0 : Option (Grid 12) := box13172_7_gram2_run0Rows.map Grid.ofRows
private theorem box13172_7_gram2_run0_eq : (box13172_7_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_7_gram2_run0 := by decide +kernel

private theorem box13172_7_gram2_run : box13172_7_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_7_gram2_run0 :=
  box13172_7_gram2_run0_eq

private def box13172_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram2_run0 0 0 3 4 (66273140429245) false).map Grid.toRows)
private def box13172_7_gram2_left : Option (Grid 12) := box13172_7_gram2_leftRows.map Grid.ofRows
private theorem box13172_7_gram2_left_eq : splitChild? row13172Orientation.signs box13172_7_gram2_run0 0 0 3 4 (66273140429245) false = box13172_7_gram2_left := by decide +kernel

private def box13172_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram2_run0 0 0 3 4 (66273140429245) true).map Grid.toRows)
private def box13172_7_gram2_right : Option (Grid 12) := box13172_7_gram2_rightRows.map Grid.ofRows
private theorem box13172_7_gram2_right_eq : splitChild? row13172Orientation.signs box13172_7_gram2_run0 0 0 3 4 (66273140429245) true = box13172_7_gram2_right := by decide +kernel

private def box13172_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram2_left.bind (run row13172Orientation.signs 29 0x5387b385a3b45374548387535387b38553745483875353745483537454835374548384738753537454838473875353a7a0b4a574548384734031))).map Grid.toRows)
private def box13172_7_gram3_run0 : Option (Grid 12) := box13172_7_gram3_run0Rows.map Grid.ofRows
private theorem box13172_7_gram3_run0_eq : (box13172_7_gram2_left.bind (run row13172Orientation.signs 29 0x5387b385a3b45374548387535387b38553745483875353745483537454835374548384738753537454838473875353a7a0b4a574548384734031)) = box13172_7_gram3_run0 := by decide +kernel

private theorem box13172_7_gram3_run : box13172_7_gram2_left.bind (run row13172Orientation.signs 29 0x5387b385a3b45374548387535387b38553745483875353745483537454835374548384738753537454838473875353a7a0b4a574548384734031) = box13172_7_gram3_run0 :=
  box13172_7_gram3_run0_eq

private def box13172_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram3_run0 0 0 3 10 (-159990307309367) false).map Grid.toRows)
private def box13172_7_gram3_left : Option (Grid 12) := box13172_7_gram3_leftRows.map Grid.ofRows
private theorem box13172_7_gram3_left_eq : splitChild? row13172Orientation.signs box13172_7_gram3_run0 0 0 3 10 (-159990307309367) false = box13172_7_gram3_left := by decide +kernel

private def box13172_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram3_run0 0 0 3 10 (-159990307309367) true).map Grid.toRows)
private def box13172_7_gram3_right : Option (Grid 12) := box13172_7_gram3_rightRows.map Grid.ofRows
private theorem box13172_7_gram3_right_eq : splitChild? row13172Orientation.signs box13172_7_gram3_run0 0 0 3 10 (-159990307309367) true = box13172_7_gram3_right := by decide +kernel

private def box13172_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram3_left.bind (run row13172Orientation.signs 32 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3a873875384537043a271427140713270217063b9a9b893b863b8b3a85387b385a3b4537454b3a873875370434071b3a8b385a3b4537470a35483a873a073a031))).map Grid.toRows)
private def box13172_7_gram4_run0 : Option (Grid 12) := box13172_7_gram4_run0Rows.map Grid.ofRows
private theorem box13172_7_gram4_run0_eq : (box13172_7_gram3_left.bind (run row13172Orientation.signs 32 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3a873875384537043a271427140713270217063b9a9b893b863b8b3a85387b385a3b4537454b3a873875370434071b3a8b385a3b4537470a35483a873a073a031)) = box13172_7_gram4_run0 := by decide +kernel

private def box13172_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram4_run0.bind (run row13172Orientation.signs 32 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3))).map Grid.toRows)
private def box13172_7_gram4_run32 : Option (Grid 12) := box13172_7_gram4_run32Rows.map Grid.ofRows
private theorem box13172_7_gram4_run32_eq : (box13172_7_gram4_run0.bind (run row13172Orientation.signs 32 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3)) = box13172_7_gram4_run32 := by decide +kernel

private def box13172_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram4_run32.bind (run row13172Orientation.signs 17 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a7))).map Grid.toRows)
private def box13172_7_gram4_run64 : Option (Grid 12) := box13172_7_gram4_run64Rows.map Grid.ofRows
private theorem box13172_7_gram4_run64_eq : (box13172_7_gram4_run32.bind (run row13172Orientation.signs 17 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a7)) = box13172_7_gram4_run64 := by decide +kernel

private theorem box13172_7_gram4_run : box13172_7_gram3_left.bind (run row13172Orientation.signs 81 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3a873875384537043a271427140713270217063b9a9b893b863b8b3a85387b385a3b4537454b3a873875370434071b3a8b385a3b4537470a35483a873a073a031) = box13172_7_gram4_run64 :=
  run_from_eq row13172Orientation.signs 32 49 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3a873875384537043a271427140713270217063b9a9b893b863b8b3a85387b385a3b4537454b3a873875370434071b3a8b385a3b4537470a35483a873a073a031 box13172_7_gram4_run0_eq (run_from_eq row13172Orientation.signs 32 17 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3 box13172_7_gram4_run32_eq (box13172_7_gram4_run64_eq))

def box13172_7_gram4 : Tree 12 := .close 81 0x7241213032a7a29672b542b5a3b4b7839243a271427121703240a9b893b8b3a832a792a642a6b296a296b385a3b45374a8b354b3a87392437043a27142714071648021703240a9b893b8b3a8538792a642a6a276b385a3b45374b254a8b354b376a3a873875384537043a271427140713270217063b9a9b893b863b8b3a85387b385a3b4537454b3a873875370434071b3a8b385a3b4537470a35483a873a073a031
private theorem box13172_7_gram4_checked : box13172_7_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13172_7_gram4_run (by decide +kernel)

private def box13172_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram3_right.bind (run row13172Orientation.signs 32 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a271427140716480217032403210a9b892a642a6a2969286825454b3a873875384537043a271427140712170a9b853a8a574537454b37043407193b8b3a870a3a873a0738753))).map Grid.toRows)
private def box13172_7_gram5_run0 : Option (Grid 12) := box13172_7_gram5_run0Rows.map Grid.ofRows
private theorem box13172_7_gram5_run0_eq : (box13172_7_gram3_right.bind (run row13172Orientation.signs 32 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a271427140716480217032403210a9b892a642a6a2969286825454b3a873875384537043a271427140712170a9b853a8a574537454b37043407193b8b3a870a3a873a0738753)) = box13172_7_gram5_run0 := by decide +kernel

private def box13172_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram5_run0.bind (run row13172Orientation.signs 29 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a27142714071))).map Grid.toRows)
private def box13172_7_gram5_run32 : Option (Grid 12) := box13172_7_gram5_run32Rows.map Grid.ofRows
private theorem box13172_7_gram5_run32_eq : (box13172_7_gram5_run0.bind (run row13172Orientation.signs 29 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a27142714071)) = box13172_7_gram5_run32 := by decide +kernel

private theorem box13172_7_gram5_run : box13172_7_gram3_right.bind (run row13172Orientation.signs 61 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a271427140716480217032403210a9b892a642a6a2969286825454b3a873875384537043a271427140712170a9b853a8a574537454b37043407193b8b3a870a3a873a0738753) = box13172_7_gram5_run32 :=
  run_from_eq row13172Orientation.signs 32 29 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a271427140716480217032403210a9b892a642a6a2969286825454b3a873875384537043a271427140712170a9b853a8a574537454b37043407193b8b3a870a3a873a0738753 box13172_7_gram5_run0_eq (box13172_7_gram5_run32_eq)

def box13172_7_gram5 : Tree 12 := .close 61 0x7421213032a7a29672b542b52174b7839243b35242712170324032a7b296a29642b5537492437043324092a642a6b296a2969243a271427140716480217032403210a9b892a642a6a2969286825454b3a873875384537043a271427140712170a9b853a8a574537454b37043407193b8b3a870a3a873a0738753
private theorem box13172_7_gram5_checked : box13172_7_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram5_run (by decide +kernel)

def box13172_7_gram3 : Tree 12 := .split 29 0x5387b385a3b45374548387535387b38553745483875353745483537454835374548384738753537454838473875353a7a0b4a574548384734031 3 10 (-159990307309367) box13172_7_gram4 box13172_7_gram5
private theorem box13172_7_gram3_checked : box13172_7_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram3_run box13172_7_gram3_left_eq box13172_7_gram3_right_eq box13172_7_gram4_checked box13172_7_gram5_checked

private def box13172_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram2_right.bind (run row13172Orientation.signs 10 0x9041914393b893b663b8b341b340b14070434031))).map Grid.toRows)
private def box13172_7_gram6_run0 : Option (Grid 12) := box13172_7_gram6_run0Rows.map Grid.ofRows
private theorem box13172_7_gram6_run0_eq : (box13172_7_gram2_right.bind (run row13172Orientation.signs 10 0x9041914393b893b663b8b341b340b14070434031)) = box13172_7_gram6_run0 := by decide +kernel

private theorem box13172_7_gram6_run : box13172_7_gram2_right.bind (run row13172Orientation.signs 10 0x9041914393b893b663b8b341b340b14070434031) = box13172_7_gram6_run0 :=
  box13172_7_gram6_run0_eq

private def box13172_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram6_run0 0 0 3 10 (-155012094899086) false).map Grid.toRows)
private def box13172_7_gram6_left : Option (Grid 12) := box13172_7_gram6_leftRows.map Grid.ofRows
private theorem box13172_7_gram6_left_eq : splitChild? row13172Orientation.signs box13172_7_gram6_run0 0 0 3 10 (-155012094899086) false = box13172_7_gram6_left := by decide +kernel

private def box13172_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram6_run0 0 0 3 10 (-155012094899086) true).map Grid.toRows)
private def box13172_7_gram6_right : Option (Grid 12) := box13172_7_gram6_rightRows.map Grid.ofRows
private theorem box13172_7_gram6_right_eq : splitChild? row13172Orientation.signs box13172_7_gram6_run0 0 0 3 10 (-155012094899086) true = box13172_7_gram6_right := by decide +kernel

private def box13172_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram6_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_7_gram7_run0 : Option (Grid 12) := box13172_7_gram7_run0Rows.map Grid.ofRows
private theorem box13172_7_gram7_run0_eq : (box13172_7_gram6_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_7_gram7_run0 := by decide +kernel

private theorem box13172_7_gram7_run : box13172_7_gram6_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_7_gram7_run0 :=
  box13172_7_gram7_run0_eq

def box13172_7_gram7 : Tree 12 := .close 1 0xa043
private theorem box13172_7_gram7_checked : box13172_7_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_7_gram7_run (by decide +kernel)

private def box13172_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram6_right.bind (run row13172Orientation.signs 18 0xb3a7b741b1a742a6a2764271b74187402130b1a776a3b7418470327063b8b3a7b1a7b741))).map Grid.toRows)
private def box13172_7_gram8_run0 : Option (Grid 12) := box13172_7_gram8_run0Rows.map Grid.ofRows
private theorem box13172_7_gram8_run0_eq : (box13172_7_gram6_right.bind (run row13172Orientation.signs 18 0xb3a7b741b1a742a6a2764271b74187402130b1a776a3b7418470327063b8b3a7b1a7b741)) = box13172_7_gram8_run0 := by decide +kernel

private theorem box13172_7_gram8_run : box13172_7_gram6_right.bind (run row13172Orientation.signs 18 0xb3a7b741b1a742a6a2764271b74187402130b1a776a3b7418470327063b8b3a7b1a7b741) = box13172_7_gram8_run0 :=
  box13172_7_gram8_run0_eq

private def box13172_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram8_run0 0 0 3 4 (88836409907477) false).map Grid.toRows)
private def box13172_7_gram8_left : Option (Grid 12) := box13172_7_gram8_leftRows.map Grid.ofRows
private theorem box13172_7_gram8_left_eq : splitChild? row13172Orientation.signs box13172_7_gram8_run0 0 0 3 4 (88836409907477) false = box13172_7_gram8_left := by decide +kernel

private def box13172_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram8_run0 0 0 3 4 (88836409907477) true).map Grid.toRows)
private def box13172_7_gram8_right : Option (Grid 12) := box13172_7_gram8_rightRows.map Grid.ofRows
private theorem box13172_7_gram8_right_eq : splitChild? row13172Orientation.signs box13172_7_gram8_run0 0 0 3 4 (88836409907477) true = box13172_7_gram8_right := by decide +kernel

private def box13172_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram8_left.bind (run row13172Orientation.signs 32 0x97839743934242319740324042302130432093b832a7a29642b59785875392439062b34195803240b140a9b860a8b29642965374a8739243904364805480847042708740324093b853a7a0b4a5745074a8b35483847370435043b341b0414031))).map Grid.toRows)
private def box13172_7_gram9_run0 : Option (Grid 12) := box13172_7_gram9_run0Rows.map Grid.ofRows
private theorem box13172_7_gram9_run0_eq : (box13172_7_gram8_left.bind (run row13172Orientation.signs 32 0x97839743934242319740324042302130432093b832a7a29642b59785875392439062b34195803240b140a9b860a8b29642965374a8739243904364805480847042708740324093b853a7a0b4a5745074a8b35483847370435043b341b0414031)) = box13172_7_gram9_run0 := by decide +kernel

private def box13172_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram9_run0.bind (run row13172Orientation.signs 16 0x97839743934242319740324042302130432093b832a7a29642b5978587539243))).map Grid.toRows)
private def box13172_7_gram9_run32 : Option (Grid 12) := box13172_7_gram9_run32Rows.map Grid.ofRows
private theorem box13172_7_gram9_run32_eq : (box13172_7_gram9_run0.bind (run row13172Orientation.signs 16 0x97839743934242319740324042302130432093b832a7a29642b5978587539243)) = box13172_7_gram9_run32 := by decide +kernel

private theorem box13172_7_gram9_run : box13172_7_gram8_left.bind (run row13172Orientation.signs 48 0x97839743934242319740324042302130432093b832a7a29642b59785875392439062b34195803240b140a9b860a8b29642965374a8739243904364805480847042708740324093b853a7a0b4a5745074a8b35483847370435043b341b0414031) = box13172_7_gram9_run32 :=
  run_from_eq row13172Orientation.signs 32 16 0x97839743934242319740324042302130432093b832a7a29642b59785875392439062b34195803240b140a9b860a8b29642965374a8739243904364805480847042708740324093b853a7a0b4a5745074a8b35483847370435043b341b0414031 box13172_7_gram9_run0_eq (box13172_7_gram9_run32_eq)

def box13172_7_gram9 : Tree 12 := .close 48 0x97839743934242319740324042302130432093b832a7a29642b59785875392439062b34195803240b140a9b860a8b29642965374a8739243904364805480847042708740324093b853a7a0b4a5745074a8b35483847370435043b341b0414031
private theorem box13172_7_gram9_checked : box13172_7_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_7_gram9_run (by decide +kernel)

private def box13172_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram8_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_7_gram10_run0 : Option (Grid 12) := box13172_7_gram10_run0Rows.map Grid.ofRows
private theorem box13172_7_gram10_run0_eq : (box13172_7_gram8_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_7_gram10_run0 := by decide +kernel

private theorem box13172_7_gram10_run : box13172_7_gram8_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_7_gram10_run0 :=
  box13172_7_gram10_run0_eq

def box13172_7_gram10 : Tree 12 := .close 1 0xa043
private theorem box13172_7_gram10_checked : box13172_7_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram10_run (by decide +kernel)

def box13172_7_gram8 : Tree 12 := .split 18 0xb3a7b741b1a742a6a2764271b74187402130b1a776a3b7418470327063b8b3a7b1a7b741 3 4 (88836409907477) box13172_7_gram9 box13172_7_gram10
private theorem box13172_7_gram8_checked : box13172_7_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_7_gram8_run box13172_7_gram8_left_eq box13172_7_gram8_right_eq box13172_7_gram9_checked box13172_7_gram10_checked

def box13172_7_gram6 : Tree 12 := .split 10 0x9041914393b893b663b8b341b340b14070434031 3 10 (-155012094899086) box13172_7_gram7 box13172_7_gram8
private theorem box13172_7_gram6_checked : box13172_7_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_7_gram6_run box13172_7_gram6_left_eq box13172_7_gram6_right_eq box13172_7_gram7_checked box13172_7_gram8_checked

def box13172_7_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (66273140429245) box13172_7_gram3 box13172_7_gram6
private theorem box13172_7_gram2_checked : box13172_7_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram2_run box13172_7_gram2_left_eq box13172_7_gram2_right_eq box13172_7_gram3_checked box13172_7_gram6_checked

private theorem box13172_7_gram11_run : box13172_7_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_7_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_7_gram1_right

private def box13172_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram1_right 0 0 3 4 (66273140429245) false).map Grid.toRows)
private def box13172_7_gram11_left : Option (Grid 12) := box13172_7_gram11_leftRows.map Grid.ofRows
private theorem box13172_7_gram11_left_eq : splitChild? row13172Orientation.signs box13172_7_gram1_right 0 0 3 4 (66273140429245) false = box13172_7_gram11_left := by decide +kernel

private def box13172_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram1_right 0 0 3 4 (66273140429245) true).map Grid.toRows)
private def box13172_7_gram11_right : Option (Grid 12) := box13172_7_gram11_rightRows.map Grid.ofRows
private theorem box13172_7_gram11_right_eq : splitChild? row13172Orientation.signs box13172_7_gram1_right 0 0 3 4 (66273140429245) true = box13172_7_gram11_right := by decide +kernel

private def box13172_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram11_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_7_gram12_run0 : Option (Grid 12) := box13172_7_gram12_run0Rows.map Grid.ofRows
private theorem box13172_7_gram12_run0_eq : (box13172_7_gram11_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_7_gram12_run0 := by decide +kernel

private theorem box13172_7_gram12_run : box13172_7_gram11_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_7_gram12_run0 :=
  box13172_7_gram12_run0_eq

private def box13172_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram12_run0 0 0 3 10 (-74744955082291) false).map Grid.toRows)
private def box13172_7_gram12_left : Option (Grid 12) := box13172_7_gram12_leftRows.map Grid.ofRows
private theorem box13172_7_gram12_left_eq : splitChild? row13172Orientation.signs box13172_7_gram12_run0 0 0 3 10 (-74744955082291) false = box13172_7_gram12_left := by decide +kernel

private def box13172_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram12_run0 0 0 3 10 (-74744955082291) true).map Grid.toRows)
private def box13172_7_gram12_right : Option (Grid 12) := box13172_7_gram12_rightRows.map Grid.ofRows
private theorem box13172_7_gram12_right_eq : splitChild? row13172Orientation.signs box13172_7_gram12_run0 0 0 3 10 (-74744955082291) true = box13172_7_gram12_right := by decide +kernel

private theorem box13172_7_gram13_run : box13172_7_gram12_left.bind (run row13172Orientation.signs 0 0x0) = box13172_7_gram12_left :=
  run_from_zero row13172Orientation.signs 0 box13172_7_gram12_left

private def box13172_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram12_left 0 0 3 4 (43709870951012) false).map Grid.toRows)
private def box13172_7_gram13_left : Option (Grid 12) := box13172_7_gram13_leftRows.map Grid.ofRows
private theorem box13172_7_gram13_left_eq : splitChild? row13172Orientation.signs box13172_7_gram12_left 0 0 3 4 (43709870951012) false = box13172_7_gram13_left := by decide +kernel

private def box13172_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram12_left 0 0 3 4 (43709870951012) true).map Grid.toRows)
private def box13172_7_gram13_right : Option (Grid 12) := box13172_7_gram13_rightRows.map Grid.ofRows
private theorem box13172_7_gram13_right_eq : splitChild? row13172Orientation.signs box13172_7_gram12_left 0 0 3 4 (43709870951012) true = box13172_7_gram13_right := by decide +kernel

private def box13172_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram13_left.bind (run row13172Orientation.signs 8 0xa073a0437043a0714071a07370434031))).map Grid.toRows)
private def box13172_7_gram14_run0 : Option (Grid 12) := box13172_7_gram14_run0Rows.map Grid.ofRows
private theorem box13172_7_gram14_run0_eq : (box13172_7_gram13_left.bind (run row13172Orientation.signs 8 0xa073a0437043a0714071a07370434031)) = box13172_7_gram14_run0 := by decide +kernel

private theorem box13172_7_gram14_run : box13172_7_gram13_left.bind (run row13172Orientation.signs 8 0xa073a0437043a0714071a07370434031) = box13172_7_gram14_run0 :=
  box13172_7_gram14_run0_eq

def box13172_7_gram14 : Tree 12 := .close 8 0xa073a0437043a0714071a07370434031
private theorem box13172_7_gram14_checked : box13172_7_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box13172_7_gram14_run (by decide +kernel)

private def box13172_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram13_right.bind (run row13172Orientation.signs 17 0x30b4b3a4b0a440a3a043a031a130b3a7b741b341a031b140b0a4a0737043a0414031))).map Grid.toRows)
private def box13172_7_gram15_run0 : Option (Grid 12) := box13172_7_gram15_run0Rows.map Grid.ofRows
private theorem box13172_7_gram15_run0_eq : (box13172_7_gram13_right.bind (run row13172Orientation.signs 17 0x30b4b3a4b0a440a3a043a031a130b3a7b741b341a031b140b0a4a0737043a0414031)) = box13172_7_gram15_run0 := by decide +kernel

private theorem box13172_7_gram15_run : box13172_7_gram13_right.bind (run row13172Orientation.signs 17 0x30b4b3a4b0a440a3a043a031a130b3a7b741b341a031b140b0a4a0737043a0414031) = box13172_7_gram15_run0 :=
  box13172_7_gram15_run0_eq

def box13172_7_gram15 : Tree 12 := .close 17 0x30b4b3a4b0a440a3a043a031a130b3a7b741b341a031b140b0a4a0737043a0414031
private theorem box13172_7_gram15_checked : box13172_7_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram15_run (by decide +kernel)

def box13172_7_gram13 : Tree 12 := .split 0 0x0 3 4 (43709870951012) box13172_7_gram14 box13172_7_gram15
private theorem box13172_7_gram13_checked : box13172_7_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram13_run box13172_7_gram13_left_eq box13172_7_gram13_right_eq box13172_7_gram14_checked box13172_7_gram15_checked

private def box13172_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031))).map Grid.toRows)
private def box13172_7_gram16_run0 : Option (Grid 12) := box13172_7_gram16_run0Rows.map Grid.ofRows
private theorem box13172_7_gram16_run0_eq : (box13172_7_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031)) = box13172_7_gram16_run0 := by decide +kernel

private theorem box13172_7_gram16_run : box13172_7_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031) = box13172_7_gram16_run0 :=
  box13172_7_gram16_run0_eq

def box13172_7_gram16 : Tree 12 := .close 5 0x7043703232a770a3a031
private theorem box13172_7_gram16_checked : box13172_7_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram16_run (by decide +kernel)

def box13172_7_gram12 : Tree 12 := .split 1 0x4031 3 10 (-74744955082291) box13172_7_gram13 box13172_7_gram16
private theorem box13172_7_gram12_checked : box13172_7_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram12_run box13172_7_gram12_left_eq box13172_7_gram12_right_eq box13172_7_gram13_checked box13172_7_gram16_checked

private def box13172_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram11_right.bind (run row13172Orientation.signs 8 0x90b8b0a4a031b140a0b4a04190414031))).map Grid.toRows)
private def box13172_7_gram17_run0 : Option (Grid 12) := box13172_7_gram17_run0Rows.map Grid.ofRows
private theorem box13172_7_gram17_run0_eq : (box13172_7_gram11_right.bind (run row13172Orientation.signs 8 0x90b8b0a4a031b140a0b4a04190414031)) = box13172_7_gram17_run0 := by decide +kernel

private theorem box13172_7_gram17_run : box13172_7_gram11_right.bind (run row13172Orientation.signs 8 0x90b8b0a4a031b140a0b4a04190414031) = box13172_7_gram17_run0 :=
  box13172_7_gram17_run0_eq

private def box13172_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram17_run0 0 0 3 10 (-74744955082291) false).map Grid.toRows)
private def box13172_7_gram17_left : Option (Grid 12) := box13172_7_gram17_leftRows.map Grid.ofRows
private theorem box13172_7_gram17_left_eq : splitChild? row13172Orientation.signs box13172_7_gram17_run0 0 0 3 10 (-74744955082291) false = box13172_7_gram17_left := by decide +kernel

private def box13172_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram17_run0 0 0 3 10 (-74744955082291) true).map Grid.toRows)
private def box13172_7_gram17_right : Option (Grid 12) := box13172_7_gram17_rightRows.map Grid.ofRows
private theorem box13172_7_gram17_right_eq : splitChild? row13172Orientation.signs box13172_7_gram17_run0 0 0 3 10 (-74744955082291) true = box13172_7_gram17_right := by decide +kernel

private def box13172_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram17_left.bind (run row13172Orientation.signs 9 0xb3a7b1a74271b7412130b1a7b74132a0a031))).map Grid.toRows)
private def box13172_7_gram18_run0 : Option (Grid 12) := box13172_7_gram18_run0Rows.map Grid.ofRows
private theorem box13172_7_gram18_run0_eq : (box13172_7_gram17_left.bind (run row13172Orientation.signs 9 0xb3a7b1a74271b7412130b1a7b74132a0a031)) = box13172_7_gram18_run0 := by decide +kernel

private theorem box13172_7_gram18_run : box13172_7_gram17_left.bind (run row13172Orientation.signs 9 0xb3a7b1a74271b7412130b1a7b74132a0a031) = box13172_7_gram18_run0 :=
  box13172_7_gram18_run0_eq

private def box13172_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram18_run0 0 0 3 4 (88836409907477) false).map Grid.toRows)
private def box13172_7_gram18_left : Option (Grid 12) := box13172_7_gram18_leftRows.map Grid.ofRows
private theorem box13172_7_gram18_left_eq : splitChild? row13172Orientation.signs box13172_7_gram18_run0 0 0 3 4 (88836409907477) false = box13172_7_gram18_left := by decide +kernel

private def box13172_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_7_gram18_run0 0 0 3 4 (88836409907477) true).map Grid.toRows)
private def box13172_7_gram18_right : Option (Grid 12) := box13172_7_gram18_rightRows.map Grid.ofRows
private theorem box13172_7_gram18_right_eq : splitChild? row13172Orientation.signs box13172_7_gram18_run0 0 0 3 4 (88836409907477) true = box13172_7_gram18_right := by decide +kernel

private def box13172_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram18_left.bind (run row13172Orientation.signs 32 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b29642b55074924390439062b74154805340324093b860a8b29642965074a8b3a87384739243b341648054808470427087403240b14093b860b870435043b3414031))).map Grid.toRows)
private def box13172_7_gram19_run0 : Option (Grid 12) := box13172_7_gram19_run0Rows.map Grid.ofRows
private theorem box13172_7_gram19_run0_eq : (box13172_7_gram18_left.bind (run row13172Orientation.signs 32 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b29642b55074924390439062b74154805340324093b860a8b29642965074a8b3a87384739243b341648054808470427087403240b14093b860b870435043b3414031)) = box13172_7_gram19_run0 := by decide +kernel

private def box13172_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram19_run0.bind (run row13172Orientation.signs 19 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b296))).map Grid.toRows)
private def box13172_7_gram19_run32 : Option (Grid 12) := box13172_7_gram19_run32Rows.map Grid.ofRows
private theorem box13172_7_gram19_run32_eq : (box13172_7_gram19_run0.bind (run row13172Orientation.signs 19 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b296)) = box13172_7_gram19_run32 := by decide +kernel

private theorem box13172_7_gram19_run : box13172_7_gram18_left.bind (run row13172Orientation.signs 51 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b29642b55074924390439062b74154805340324093b860a8b29642965074a8b3a87384739243b341648054808470427087403240b14093b860b870435043b3414031) = box13172_7_gram19_run32 :=
  run_from_eq row13172Orientation.signs 32 19 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b29642b55074924390439062b74154805340324093b860a8b29642965074a8b3a87384739243b341648054808470427087403240b14093b860b870435043b3414031 box13172_7_gram19_run0_eq (box13172_7_gram19_run32_eq)

def box13172_7_gram19 : Tree 12 := .close 51 0x82b992b6b2758275b7a474838273b253874384907240b3a742b553749062548092403240b29642b55074924390439062b74154805340324093b860a8b29642965074a8b3a87384739243b341648054808470427087403240b14093b860b870435043b3414031
private theorem box13172_7_gram19_checked : box13172_7_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box13172_7_gram19_run (by decide +kernel)

private def box13172_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram18_right.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b3419231403132a0648042702130431093b860b8b3a790a6a0b4a9b3a87384739143b0437043b741b3414031847087403240b140431093b860b87043b34142314031))).map Grid.toRows)
private def box13172_7_gram20_run0 : Option (Grid 12) := box13172_7_gram20_run0Rows.map Grid.ofRows
private theorem box13172_7_gram20_run0_eq : (box13172_7_gram18_right.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b3419231403132a0648042702130431093b860b8b3a790a6a0b4a9b3a87384739143b0437043b741b3414031847087403240b140431093b860b87043b34142314031)) = box13172_7_gram20_run0 := by decide +kernel

private def box13172_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram20_run0.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b341))).map Grid.toRows)
private def box13172_7_gram20_run32 : Option (Grid 12) := box13172_7_gram20_run32Rows.map Grid.ofRows
private theorem box13172_7_gram20_run32_eq : (box13172_7_gram20_run0.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b341)) = box13172_7_gram20_run32 := by decide +kernel

private def box13172_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram20_run32.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096))).map Grid.toRows)
private def box13172_7_gram20_run64 : Option (Grid 12) := box13172_7_gram20_run64Rows.map Grid.ofRows
private theorem box13172_7_gram20_run64_eq : (box13172_7_gram20_run32.bind (run row13172Orientation.signs 32 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096)) = box13172_7_gram20_run64 := by decide +kernel

private def box13172_7_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram20_run64.bind (run row13172Orientation.signs 7 0xa086a094a974a9b397837483a873))).map Grid.toRows)
private def box13172_7_gram20_run96 : Option (Grid 12) := box13172_7_gram20_run96Rows.map Grid.ofRows
private theorem box13172_7_gram20_run96_eq : (box13172_7_gram20_run64.bind (run row13172Orientation.signs 7 0xa086a094a974a9b397837483a873)) = box13172_7_gram20_run96 := by decide +kernel

private theorem box13172_7_gram20_run : box13172_7_gram18_right.bind (run row13172Orientation.signs 103 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b3419231403132a0648042702130431093b860b8b3a790a6a0b4a9b3a87384739143b0437043b741b3414031847087403240b140431093b860b87043b34142314031) = box13172_7_gram20_run96 :=
  run_from_eq row13172Orientation.signs 32 71 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b3419231403132a0648042702130431093b860b8b3a790a6a0b4a9b3a87384739143b0437043b741b3414031847087403240b140431093b860b87043b34142314031 box13172_7_gram20_run0_eq (run_from_eq row13172Orientation.signs 32 39 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b341 box13172_7_gram20_run32_eq (run_from_eq row13172Orientation.signs 32 7 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096 box13172_7_gram20_run64_eq (box13172_7_gram20_run96_eq)))

def box13172_7_gram20 : Tree 12 := .close 103 0xa086a094a974a9b397837483a87384738043a37290628490b9409740934092403240431086b993b8a29642b5b9a4a9b380439062927184904270a9409740b3409730213093b890a6b296b096a096a086a0b4a9b3a8b397838473924391437143b04390437043b341403142708740b34093403240431093b860b890a64296b096a0b4a9b39243b04390437043b3419231403132a0648042702130431093b860b8b3a790a6a0b4a9b3a87384739143b0437043b741b3414031847087403240b140431093b860b87043b34142314031
private theorem box13172_7_gram20_checked : box13172_7_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram20_run (by decide +kernel)

def box13172_7_gram18 : Tree 12 := .split 9 0xb3a7b1a74271b7412130b1a7b74132a0a031 3 4 (88836409907477) box13172_7_gram19 box13172_7_gram20
private theorem box13172_7_gram18_checked : box13172_7_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram18_run box13172_7_gram18_left_eq box13172_7_gram18_right_eq box13172_7_gram19_checked box13172_7_gram20_checked

private def box13172_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram17_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a23063b8b3a7b341a03132a0))).map Grid.toRows)
private def box13172_7_gram21_run0 : Option (Grid 12) := box13172_7_gram21_run0Rows.map Grid.ofRows
private theorem box13172_7_gram21_run0_eq : (box13172_7_gram17_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a23063b8b3a7b341a03132a0)) = box13172_7_gram21_run0 := by decide +kernel

private theorem box13172_7_gram21_run : box13172_7_gram17_right.bind (run row13172Orientation.signs 9 0xa36263a032a0a23063b8b3a7b341a03132a0) = box13172_7_gram21_run0 :=
  box13172_7_gram21_run0_eq

def box13172_7_gram21 : Tree 12 := .close 9 0xa36263a032a0a23063b8b3a7b341a03132a0
private theorem box13172_7_gram21_checked : box13172_7_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram21_run (by decide +kernel)

def box13172_7_gram17 : Tree 12 := .split 8 0x90b8b0a4a031b140a0b4a04190414031 3 10 (-74744955082291) box13172_7_gram18 box13172_7_gram21
private theorem box13172_7_gram17_checked : box13172_7_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box13172_7_gram17_run box13172_7_gram17_left_eq box13172_7_gram17_right_eq box13172_7_gram18_checked box13172_7_gram21_checked

def box13172_7_gram11 : Tree 12 := .split 0 0x0 3 4 (66273140429245) box13172_7_gram12 box13172_7_gram17
private theorem box13172_7_gram11_checked : box13172_7_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_7_gram11_run box13172_7_gram11_left_eq box13172_7_gram11_right_eq box13172_7_gram12_checked box13172_7_gram17_checked

def box13172_7_gram1 : Tree 12 := .split 3 0xa57454baa574 3 10 (-118744426852853) box13172_7_gram2 box13172_7_gram11
private theorem box13172_7_gram1_checked : box13172_7_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_7_gram1_run box13172_7_gram1_left_eq box13172_7_gram1_right_eq box13172_7_gram2_checked box13172_7_gram11_checked

private def box13172_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_7_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_7_gram22_run0 : Option (Grid 12) := box13172_7_gram22_run0Rows.map Grid.ofRows
private theorem box13172_7_gram22_run0_eq : (box13172_7_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_7_gram22_run0 := by decide +kernel

private theorem box13172_7_gram22_run : box13172_7_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_7_gram22_run0 :=
  box13172_7_gram22_run0_eq

def box13172_7_gram22 : Tree 12 := .close 1 0x3041
private theorem box13172_7_gram22_checked : box13172_7_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_7_gram22_run (by decide +kernel)

def box13172_7_gram0 : Tree 12 := .split 12 0x9286b08686b964b942a7a9b642a6a276b085a3726372a072 3 4 (111399679385710) box13172_7_gram1 box13172_7_gram22
private theorem box13172_7_gram0_checked : box13172_7_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_7_start = true :=
  Tree.checkToFrom_split_eq box13172_7_gram0_run box13172_7_gram0_left_eq box13172_7_gram0_right_eq box13172_7_gram1_checked box13172_7_gram22_checked

def box13172_7 : CoherenceTree 12 := .box box13172_7_gram0

theorem box13172_7_checked : box13172_7.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13172_7_gram0)
    box13172_7_start_eq box13172_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
