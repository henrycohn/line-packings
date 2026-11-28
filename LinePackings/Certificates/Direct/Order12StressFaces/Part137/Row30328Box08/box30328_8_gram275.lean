module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram263_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_8_gram275_run0 : Option (Grid 12) := box30328_8_gram275_run0Rows.map Grid.ofRows
private theorem box30328_8_gram275_run0_eq : (box30328_8_gram263_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_8_gram275_run0 := by decide +kernel

private theorem box30328_8_gram275_run : box30328_8_gram263_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_8_gram275_run0 :=
  box30328_8_gram275_run0_eq

private def box30328_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram275_run0 0 0 0 7 (135120817922785) false).map Grid.toRows)
private def box30328_8_gram275_left : Option (Grid 12) := box30328_8_gram275_leftRows.map Grid.ofRows
private theorem box30328_8_gram275_left_eq : splitChild? row30328Orientation.signs box30328_8_gram275_run0 0 0 0 7 (135120817922785) false = box30328_8_gram275_left := by decide +kernel

private def box30328_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram275_run0 0 0 0 7 (135120817922785) true).map Grid.toRows)
private def box30328_8_gram275_right : Option (Grid 12) := box30328_8_gram275_rightRows.map Grid.ofRows
private theorem box30328_8_gram275_right_eq : splitChild? row30328Orientation.signs box30328_8_gram275_run0 0 0 0 7 (135120817922785) true = box30328_8_gram275_right := by decide +kernel

private def box30328_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram275_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0))).map Grid.toRows)
private def box30328_8_gram276_run0 : Option (Grid 12) := box30328_8_gram276_run0Rows.map Grid.ofRows
private theorem box30328_8_gram276_run0_eq : (box30328_8_gram275_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0)) = box30328_8_gram276_run0 := by decide +kernel

private theorem box30328_8_gram276_run : box30328_8_gram275_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0) = box30328_8_gram276_run0 :=
  box30328_8_gram276_run0_eq

private def box30328_8_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram276_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram276_left : Option (Grid 12) := box30328_8_gram276_leftRows.map Grid.ofRows
private theorem box30328_8_gram276_left_eq : splitChild? row30328Orientation.signs box30328_8_gram276_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram276_left := by decide +kernel

private def box30328_8_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram276_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram276_right : Option (Grid 12) := box30328_8_gram276_rightRows.map Grid.ofRows
private theorem box30328_8_gram276_right_eq : splitChild? row30328Orientation.signs box30328_8_gram276_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram276_right := by decide +kernel

private def box30328_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram276_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0))).map Grid.toRows)
private def box30328_8_gram277_run0 : Option (Grid 12) := box30328_8_gram277_run0Rows.map Grid.ofRows
private theorem box30328_8_gram277_run0_eq : (box30328_8_gram276_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0)) = box30328_8_gram277_run0 := by decide +kernel

private def box30328_8_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram277_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0))).map Grid.toRows)
private def box30328_8_gram277_run32 : Option (Grid 12) := box30328_8_gram277_run32Rows.map Grid.ofRows
private theorem box30328_8_gram277_run32_eq : (box30328_8_gram277_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0)) = box30328_8_gram277_run32 := by decide +kernel

private def box30328_8_gram277_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram277_run32.bind (run row30328Orientation.signs 23 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0))).map Grid.toRows)
private def box30328_8_gram277_run64 : Option (Grid 12) := box30328_8_gram277_run64Rows.map Grid.ofRows
private theorem box30328_8_gram277_run64_eq : (box30328_8_gram277_run32.bind (run row30328Orientation.signs 23 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0)) = box30328_8_gram277_run64 := by decide +kernel

private theorem box30328_8_gram277_run : box30328_8_gram276_left.bind (run row30328Orientation.signs 87 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0) = box30328_8_gram277_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0 box30328_8_gram277_run0_eq (run_from_eq row30328Orientation.signs 32 23 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0 box30328_8_gram277_run32_eq (box30328_8_gram277_run64_eq))

private def box30328_8_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram277_run64 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram277_left : Option (Grid 12) := box30328_8_gram277_leftRows.map Grid.ofRows
private theorem box30328_8_gram277_left_eq : splitChild? row30328Orientation.signs box30328_8_gram277_run64 0 0 0 5 (146842405722272) false = box30328_8_gram277_left := by decide +kernel

private def box30328_8_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram277_run64 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram277_right : Option (Grid 12) := box30328_8_gram277_rightRows.map Grid.ofRows
private theorem box30328_8_gram277_right_eq : splitChild? row30328Orientation.signs box30328_8_gram277_run64 0 0 0 5 (146842405722272) true = box30328_8_gram277_right := by decide +kernel

private def box30328_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram277_left.bind (run row30328Orientation.signs 32 0x60b880b68073876286b086a0a85382538053a672a372607272a0823053103210a8b780738753a253a37272a0317071305310321053b771a5b0733172a051a1b0b3a072a032a071303120a0b571a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_8_gram278_run0 : Option (Grid 12) := box30328_8_gram278_run0Rows.map Grid.ofRows
private theorem box30328_8_gram278_run0_eq : (box30328_8_gram277_left.bind (run row30328Orientation.signs 32 0x60b880b68073876286b086a0a85382538053a672a372607272a0823053103210a8b780738753a253a37272a0317071305310321053b771a5b0733172a051a1b0b3a072a032a071303120a0b571a5b052a051a1b0b2a02150)) = box30328_8_gram278_run0 := by decide +kernel

private def box30328_8_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram278_run0.bind (run row30328Orientation.signs 12 0x60b880b68073876286b086a0a85382538053a672a3726072))).map Grid.toRows)
private def box30328_8_gram278_run32 : Option (Grid 12) := box30328_8_gram278_run32Rows.map Grid.ofRows
private theorem box30328_8_gram278_run32_eq : (box30328_8_gram278_run0.bind (run row30328Orientation.signs 12 0x60b880b68073876286b086a0a85382538053a672a3726072)) = box30328_8_gram278_run32 := by decide +kernel

private theorem box30328_8_gram278_run : box30328_8_gram277_left.bind (run row30328Orientation.signs 44 0x60b880b68073876286b086a0a85382538053a672a372607272a0823053103210a8b780738753a253a37272a0317071305310321053b771a5b0733172a051a1b0b3a072a032a071303120a0b571a5b052a051a1b0b2a02150) = box30328_8_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x60b880b68073876286b086a0a85382538053a672a372607272a0823053103210a8b780738753a253a37272a0317071305310321053b771a5b0733172a051a1b0b3a072a032a071303120a0b571a5b052a051a1b0b2a02150 box30328_8_gram278_run0_eq (box30328_8_gram278_run32_eq)

def box30328_8_gram278 : Tree 12 := .close 44 0x60b880b68073876286b086a0a85382538053a672a372607272a0823053103210a8b780738753a253a37272a0317071305310321053b771a5b0733172a051a1b0b3a072a032a071303120a0b571a5b052a051a1b0b2a02150
private theorem box30328_8_gram278_checked : box30328_8_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram277_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram278_run (by decide +kernel)

private def box30328_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram277_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310a3b753b7a0b571a5b0733172b0526052a05165b0a1b0b3a0b2a072a032a0637071306520a0b571a5b0a5a3723172b0526052a05165b0a1b0b2a072a032a02150))).map Grid.toRows)
private def box30328_8_gram279_run0 : Option (Grid 12) := box30328_8_gram279_run0Rows.map Grid.ofRows
private theorem box30328_8_gram279_run0_eq : (box30328_8_gram277_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310a3b753b7a0b571a5b0733172b0526052a05165b0a1b0b3a0b2a072a032a0637071306520a0b571a5b0a5a3723172b0526052a05165b0a1b0b2a072a032a02150)) = box30328_8_gram279_run0 := by decide +kernel

private def box30328_8_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram279_run0.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310))).map Grid.toRows)
private def box30328_8_gram279_run32 : Option (Grid 12) := box30328_8_gram279_run32Rows.map Grid.ofRows
private theorem box30328_8_gram279_run32_eq : (box30328_8_gram279_run0.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310)) = box30328_8_gram279_run32 := by decide +kernel

private def box30328_8_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram279_run32.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520))).map Grid.toRows)
private def box30328_8_gram279_run64 : Option (Grid 12) := box30328_8_gram279_run64Rows.map Grid.ofRows
private theorem box30328_8_gram279_run64_eq : (box30328_8_gram279_run32.bind (run row30328Orientation.signs 32 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520)) = box30328_8_gram279_run64 := by decide +kernel

private def box30328_8_gram279_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram279_run64.bind (run row30328Orientation.signs 10 0x7086807676858675876580736073605287b065b0))).map Grid.toRows)
private def box30328_8_gram279_run96 : Option (Grid 12) := box30328_8_gram279_run96Rows.map Grid.ofRows
private theorem box30328_8_gram279_run96_eq : (box30328_8_gram279_run64.bind (run row30328Orientation.signs 10 0x7086807676858675876580736073605287b065b0)) = box30328_8_gram279_run96 := by decide +kernel

private theorem box30328_8_gram279_run : box30328_8_gram277_right.bind (run row30328Orientation.signs 106 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310a3b753b7a0b571a5b0733172b0526052a05165b0a1b0b3a0b2a072a032a0637071306520a0b571a5b0a5a3723172b0526052a05165b0a1b0b2a072a032a02150) = box30328_8_gram279_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310a3b753b7a0b571a5b0733172b0526052a05165b0a1b0b3a0b2a072a032a0637071306520a0b571a5b0a5a3723172b0526052a05165b0a1b0b2a072a032a02150 box30328_8_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310 box30328_8_gram279_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520 box30328_8_gram279_run64_eq (box30328_8_gram279_run96_eq)))

def box30328_8_gram279 : Tree 12 := .close 106 0x7086807676858675876580736073605287b065b08730652063b860738052605265b086a0652063b882b6a853b052605265b086a0b2a06520a3b7a0b5a853a672b0526052a051a8b065b0a1b0b3a0b2a072a06520a8b7a3b7a0b5807387538253b0526052a05165b0a1b0b2a0b370823065205310321053b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a0317065205310a3b753b7a0b571a5b0733172b0526052a05165b0a1b0b3a0b2a072a032a0637071306520a0b571a5b0a5a3723172b0526052a05165b0a1b0b2a072a032a02150
private theorem box30328_8_gram279_checked : box30328_8_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram277_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram279_run (by decide +kernel)

def box30328_8_gram277 : Tree 12 := .split 87 0xa0b571a5b073a3726072b052b3a0b2a032a0a0b5b073a372b052a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270b2a5b0a5ba75a07272a0 0 5 (146842405722272) box30328_8_gram278 box30328_8_gram279
private theorem box30328_8_gram277_checked : box30328_8_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram277_run box30328_8_gram277_left_eq box30328_8_gram277_right_eq box30328_8_gram278_checked box30328_8_gram279_checked

private def box30328_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram276_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_8_gram280_run0 : Option (Grid 12) := box30328_8_gram280_run0Rows.map Grid.ofRows
private theorem box30328_8_gram280_run0_eq : (box30328_8_gram276_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75)) = box30328_8_gram280_run0 := by decide +kernel

private theorem box30328_8_gram280_run : box30328_8_gram276_right.bind (run row30328Orientation.signs 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75) = box30328_8_gram280_run0 :=
  box30328_8_gram280_run0_eq

private def box30328_8_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram280_run0 0 0 0 5 (146842405722272) false).map Grid.toRows)
private def box30328_8_gram280_left : Option (Grid 12) := box30328_8_gram280_leftRows.map Grid.ofRows
private theorem box30328_8_gram280_left_eq : splitChild? row30328Orientation.signs box30328_8_gram280_run0 0 0 0 5 (146842405722272) false = box30328_8_gram280_left := by decide +kernel

private def box30328_8_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram280_run0 0 0 0 5 (146842405722272) true).map Grid.toRows)
private def box30328_8_gram280_right : Option (Grid 12) := box30328_8_gram280_rightRows.map Grid.ofRows
private theorem box30328_8_gram280_right_eq : splitChild? row30328Orientation.signs box30328_8_gram280_run0 0 0 0 5 (146842405722272) true = box30328_8_gram280_right := by decide +kernel

private def box30328_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram280_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150))).map Grid.toRows)
private def box30328_8_gram281_run0 : Option (Grid 12) := box30328_8_gram281_run0Rows.map Grid.ofRows
private theorem box30328_8_gram281_run0_eq : (box30328_8_gram280_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150)) = box30328_8_gram281_run0 := by decide +kernel

private theorem box30328_8_gram281_run : box30328_8_gram280_left.bind (run row30328Orientation.signs 9 0x71a572a0a1b7a0b7b05271203120b2102150) = box30328_8_gram281_run0 :=
  box30328_8_gram281_run0_eq

private def box30328_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram281_run0 0 0 0 7 (123399230123297) false).map Grid.toRows)
private def box30328_8_gram281_left : Option (Grid 12) := box30328_8_gram281_leftRows.map Grid.ofRows
private theorem box30328_8_gram281_left_eq : splitChild? row30328Orientation.signs box30328_8_gram281_run0 0 0 0 7 (123399230123297) false = box30328_8_gram281_left := by decide +kernel

private def box30328_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram281_run0 0 0 0 7 (123399230123297) true).map Grid.toRows)
private def box30328_8_gram281_right : Option (Grid 12) := box30328_8_gram281_rightRows.map Grid.ofRows
private theorem box30328_8_gram281_right_eq : splitChild? row30328Orientation.signs box30328_8_gram281_run0 0 0 0 7 (123399230123297) true = box30328_8_gram281_right := by decide +kernel

private def box30328_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram281_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738653657263725372607232708650b3105310721063b853a7b0a7b37672b5b1a571a5a372a17231726072b052b27172a086706370327071207210))).map Grid.toRows)
private def box30328_8_gram282_run0 : Option (Grid 12) := box30328_8_gram282_run0Rows.map Grid.ofRows
private theorem box30328_8_gram282_run0_eq : (box30328_8_gram281_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b0738653657263725372607232708650b3105310721063b853a7b0a7b37672b5b1a571a5a372a17231726072b052b27172a086706370327071207210)) = box30328_8_gram282_run0 := by decide +kernel

private def box30328_8_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram282_run0.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_8_gram282_run32 : Option (Grid 12) := box30328_8_gram282_run32Rows.map Grid.ofRows
private theorem box30328_8_gram282_run32_eq : (box30328_8_gram282_run0.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_8_gram282_run32 := by decide +kernel

private theorem box30328_8_gram282_run : box30328_8_gram281_left.bind (run row30328Orientation.signs 34 0x763063b860b880b6b0738653657263725372607232708650b3105310721063b853a7b0a7b37672b5b1a571a5a372a17231726072b052b27172a086706370327071207210) = box30328_8_gram282_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x763063b860b880b6b0738653657263725372607232708650b3105310721063b853a7b0a7b37672b5b1a571a5a372a17231726072b052b27172a086706370327071207210 box30328_8_gram282_run0_eq (box30328_8_gram282_run32_eq)

def box30328_8_gram282 : Tree 12 := .close 34 0x763063b860b880b6b0738653657263725372607232708650b3105310721063b853a7b0a7b37672b5b1a571a5a372a17231726072b052b27172a086706370327071207210
private theorem box30328_8_gram282_checked : box30328_8_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram281_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram282_run (by decide +kernel)

private def box30328_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram281_right.bind (run row30328Orientation.signs 28 0x76535382653232a0825063b8a0b753a782b680b6a2b5b3a58675b2756572a3726072b05272a05310b210b0a7a0733172a072327082307230))).map Grid.toRows)
private def box30328_8_gram283_run0 : Option (Grid 12) := box30328_8_gram283_run0Rows.map Grid.ofRows
private theorem box30328_8_gram283_run0_eq : (box30328_8_gram281_right.bind (run row30328Orientation.signs 28 0x76535382653232a0825063b8a0b753a782b680b6a2b5b3a58675b2756572a3726072b05272a05310b210b0a7a0733172a072327082307230)) = box30328_8_gram283_run0 := by decide +kernel

private theorem box30328_8_gram283_run : box30328_8_gram281_right.bind (run row30328Orientation.signs 28 0x76535382653232a0825063b8a0b753a782b680b6a2b5b3a58675b2756572a3726072b05272a05310b210b0a7a0733172a072327082307230) = box30328_8_gram283_run0 :=
  box30328_8_gram283_run0_eq

def box30328_8_gram283 : Tree 12 := .close 28 0x76535382653232a0825063b8a0b753a782b680b6a2b5b3a58675b2756572a3726072b05272a05310b210b0a7a0733172a072327082307230
private theorem box30328_8_gram283_checked : box30328_8_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram281_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram283_run (by decide +kernel)

def box30328_8_gram281 : Tree 12 := .split 9 0x71a572a0a1b7a0b7b05271203120b2102150 0 7 (123399230123297) box30328_8_gram282 box30328_8_gram283
private theorem box30328_8_gram281_checked : box30328_8_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram280_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram281_run box30328_8_gram281_left_eq box30328_8_gram281_right_eq box30328_8_gram282_checked box30328_8_gram283_checked

private def box30328_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram280_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150))).map Grid.toRows)
private def box30328_8_gram284_run0 : Option (Grid 12) := box30328_8_gram284_run0Rows.map Grid.ofRows
private theorem box30328_8_gram284_run0_eq : (box30328_8_gram280_right.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150)) = box30328_8_gram284_run0 := by decide +kernel

private def box30328_8_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram284_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a0))).map Grid.toRows)
private def box30328_8_gram284_run32 : Option (Grid 12) := box30328_8_gram284_run32Rows.map Grid.ofRows
private theorem box30328_8_gram284_run32_eq : (box30328_8_gram284_run0.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a0)) = box30328_8_gram284_run32 := by decide +kernel

private def box30328_8_gram284_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram284_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5))).map Grid.toRows)
private def box30328_8_gram284_run64 : Option (Grid 12) := box30328_8_gram284_run64Rows.map Grid.ofRows
private theorem box30328_8_gram284_run64_eq : (box30328_8_gram284_run32.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5)) = box30328_8_gram284_run64 := by decide +kernel

private def box30328_8_gram284_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram284_run64.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130))).map Grid.toRows)
private def box30328_8_gram284_run96 : Option (Grid 12) := box30328_8_gram284_run96Rows.map Grid.ofRows
private theorem box30328_8_gram284_run96_eq : (box30328_8_gram284_run64.bind (run row30328Orientation.signs 32 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130)) = box30328_8_gram284_run96 := by decide +kernel

private def box30328_8_gram284_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram284_run96.bind (run row30328Orientation.signs 21 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210))).map Grid.toRows)
private def box30328_8_gram284_run128 : Option (Grid 12) := box30328_8_gram284_run128Rows.map Grid.ofRows
private theorem box30328_8_gram284_run128_eq : (box30328_8_gram284_run96.bind (run row30328Orientation.signs 21 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210)) = box30328_8_gram284_run128 := by decide +kernel

private theorem box30328_8_gram284_run : box30328_8_gram280_right.bind (run row30328Orientation.signs 149 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150) = box30328_8_gram284_run128 :=
  run_from_eq row30328Orientation.signs 32 117 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150 box30328_8_gram284_run0_eq (run_from_eq row30328Orientation.signs 32 85 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a0 box30328_8_gram284_run32_eq (run_from_eq row30328Orientation.signs 32 53 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5 box30328_8_gram284_run64_eq (run_from_eq row30328Orientation.signs 32 21 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130 box30328_8_gram284_run96_eq (box30328_8_gram284_run128_eq))))

def box30328_8_gram284 : Tree 12 := .close 149 0x76535382653232a063b8a3b753b782b6a2b5a0b58675b07387538253b052a05132a08730b3105310b210a3b753b7a2b5a0b5b1a5a175b0733172b0528052b271a05172a032a07130b310a3b7a1b782b6a2b572b5a0b5b1a571a58673b0733172b052b27172a032a07130b31063b8a3b7a1b7a0b5b1a571a58673b073a1723172b052b271b3a072a032a0713063b8a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5b073a372a1723172b052b271b3a072a032a07130a0b571a5a372a1723172b052b2a072a032a0825082307130a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0a0b571a5b0a5a372a172b052b2a072a032a0867063707120a0b571a5b0a5a372a152b052605232702150
private theorem box30328_8_gram284_checked : box30328_8_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram284_run (by decide +kernel)

def box30328_8_gram280 : Tree 12 := .split 11 0xb2a772a0a0b58073605265b765a7b3a7b0a787b5ba75 0 5 (146842405722272) box30328_8_gram281 box30328_8_gram284
private theorem box30328_8_gram280_checked : box30328_8_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram276_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram280_run box30328_8_gram280_left_eq box30328_8_gram280_right_eq box30328_8_gram281_checked box30328_8_gram284_checked

def box30328_8_gram276 : Tree 12 := .split 6 0x6372a07272a03270a07272a0 5 7 (-138080568547050) box30328_8_gram277 box30328_8_gram280
private theorem box30328_8_gram276_checked : box30328_8_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram275_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram276_run box30328_8_gram276_left_eq box30328_8_gram276_right_eq box30328_8_gram277_checked box30328_8_gram280_checked

private def box30328_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram275_right.bind (run row30328Orientation.signs 29 0x71a53172a07272a0a172a07272a071303172a072327072a0a07272a07120a07272a0a07272a0a07272a06372a07272a0a120a073807332707230))).map Grid.toRows)
private def box30328_8_gram285_run0 : Option (Grid 12) := box30328_8_gram285_run0Rows.map Grid.ofRows
private theorem box30328_8_gram285_run0_eq : (box30328_8_gram275_right.bind (run row30328Orientation.signs 29 0x71a53172a07272a0a172a07272a071303172a072327072a0a07272a07120a07272a0a07272a0a07272a06372a07272a0a120a073807332707230)) = box30328_8_gram285_run0 := by decide +kernel

private theorem box30328_8_gram285_run : box30328_8_gram275_right.bind (run row30328Orientation.signs 29 0x71a53172a07272a0a172a07272a071303172a072327072a0a07272a07120a07272a0a07272a0a07272a06372a07272a0a120a073807332707230) = box30328_8_gram285_run0 :=
  box30328_8_gram285_run0_eq

private def box30328_8_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram285_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram285_left : Option (Grid 12) := box30328_8_gram285_leftRows.map Grid.ofRows
private theorem box30328_8_gram285_left_eq : splitChild? row30328Orientation.signs box30328_8_gram285_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram285_left := by decide +kernel

private def box30328_8_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram285_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram285_right : Option (Grid 12) := box30328_8_gram285_rightRows.map Grid.ofRows
private theorem box30328_8_gram285_right_eq : splitChild? row30328Orientation.signs box30328_8_gram285_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram285_right := by decide +kernel

private def box30328_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram285_left.bind (run row30328Orientation.signs 24 0x7063637263b886a0b3a072a032a0a8b7a0b58073a672b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b0756572a372))).map Grid.toRows)
private def box30328_8_gram286_run0 : Option (Grid 12) := box30328_8_gram286_run0Rows.map Grid.ofRows
private theorem box30328_8_gram286_run0_eq : (box30328_8_gram285_left.bind (run row30328Orientation.signs 24 0x7063637263b886a0b3a072a032a0a8b7a0b58073a672b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b0756572a372)) = box30328_8_gram286_run0 := by decide +kernel

private theorem box30328_8_gram286_run : box30328_8_gram285_left.bind (run row30328Orientation.signs 24 0x7063637263b886a0b3a072a032a0a8b7a0b58073a672b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b0756572a372) = box30328_8_gram286_run0 :=
  box30328_8_gram286_run0_eq

def box30328_8_gram286 : Tree 12 := .close 24 0x7063637263b886a0b3a072a032a0a8b7a0b58073a672b0526052a8b087b0b2a0b2a7b0a7a0b5b0a5ba75b0756572a372
private theorem box30328_8_gram286_checked : box30328_8_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram286_run (by decide +kernel)

private def box30328_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram285_right.bind (run row30328Orientation.signs 32 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b086a0b2a072a032a05310a0b571a58073a672a372a1723172b0526052a8b0b2a07130a8b7b3a7b2a7b0a787b571a5b0a5ba756572a1723172a07272a032707130))).map Grid.toRows)
private def box30328_8_gram287_run0 : Option (Grid 12) := box30328_8_gram287_run0Rows.map Grid.ofRows
private theorem box30328_8_gram287_run0_eq : (box30328_8_gram285_right.bind (run row30328Orientation.signs 32 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b086a0b2a072a032a05310a0b571a58073a672a372a1723172b0526052a8b0b2a07130a8b7b3a7b2a7b0a787b571a5b0a5ba756572a1723172a07272a032707130)) = box30328_8_gram287_run0 := by decide +kernel

private def box30328_8_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram287_run0.bind (run row30328Orientation.signs 28 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b0))).map Grid.toRows)
private def box30328_8_gram287_run32 : Option (Grid 12) := box30328_8_gram287_run32Rows.map Grid.ofRows
private theorem box30328_8_gram287_run32_eq : (box30328_8_gram287_run0.bind (run row30328Orientation.signs 28 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b0)) = box30328_8_gram287_run32 := by decide +kernel

private theorem box30328_8_gram287_run : box30328_8_gram285_right.bind (run row30328Orientation.signs 60 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b086a0b2a072a032a05310a0b571a58073a672a372a1723172b0526052a8b0b2a07130a8b7b3a7b2a7b0a787b571a5b0a5ba756572a1723172a07272a032707130) = box30328_8_gram287_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b086a0b2a072a032a05310a0b571a58073a672a372a1723172b0526052a8b0b2a07130a8b7b3a7b2a7b0a787b571a5b0a5ba756572a1723172a07272a032707130 box30328_8_gram287_run0_eq (box30328_8_gram287_run32_eq)

def box30328_8_gram287 : Tree 12 := .close 60 0x7063637260727062605232707260762063b8b3a560736572a372605286a072a032a06370531063b8a0b5b3a5a6726572a3723172b052a8b086a0b2a072a032a05310a0b571a58073a672a372a1723172b0526052a8b0b2a07130a8b7b3a7b2a7b0a787b571a5b0a5ba756572a1723172a07272a032707130
private theorem box30328_8_gram287_checked : box30328_8_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram285_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram287_run (by decide +kernel)

def box30328_8_gram285 : Tree 12 := .split 29 0x71a53172a07272a0a172a07272a071303172a072327072a0a07272a07120a07272a0a07272a0a07272a06372a07272a0a120a073807332707230 5 7 (-138080568547050) box30328_8_gram286 box30328_8_gram287
private theorem box30328_8_gram285_checked : box30328_8_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram275_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram285_run box30328_8_gram285_left_eq box30328_8_gram285_right_eq box30328_8_gram286_checked box30328_8_gram287_checked

def box30328_8_gram275 : Tree 12 := .split 2 0xa0522150 0 7 (135120817922785) box30328_8_gram276 box30328_8_gram285
theorem box30328_8_gram275_checked : box30328_8_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram263_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram275_run box30328_8_gram275_left_eq box30328_8_gram275_right_eq box30328_8_gram276_checked box30328_8_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
