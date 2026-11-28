module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram223_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_6_gram224_run0 : Option (Grid 12) := box30328_6_gram224_run0Rows.map Grid.ofRows
private theorem box30328_6_gram224_run0_eq : (box30328_6_gram223_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_6_gram224_run0 := by decide +kernel

private theorem box30328_6_gram224_run : box30328_6_gram223_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_6_gram224_run0 :=
  box30328_6_gram224_run0_eq

private def box30328_6_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram224_run0 0 0 0 5 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram224_left : Option (Grid 12) := box30328_6_gram224_leftRows.map Grid.ofRows
private theorem box30328_6_gram224_left_eq : splitChild? row30328Orientation.signs box30328_6_gram224_run0 0 0 0 5 (134486167441727) false = box30328_6_gram224_left := by decide +kernel

private def box30328_6_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram224_run0 0 0 0 5 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram224_right : Option (Grid 12) := box30328_6_gram224_rightRows.map Grid.ofRows
private theorem box30328_6_gram224_right_eq : splitChild? row30328Orientation.signs box30328_6_gram224_run0 0 0 0 5 (134486167441727) true = box30328_6_gram224_right := by decide +kernel

private def box30328_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram224_left.bind (run row30328Orientation.signs 3 0x6152b0522150))).map Grid.toRows)
private def box30328_6_gram225_run0 : Option (Grid 12) := box30328_6_gram225_run0Rows.map Grid.ofRows
private theorem box30328_6_gram225_run0_eq : (box30328_6_gram224_left.bind (run row30328Orientation.signs 3 0x6152b0522150)) = box30328_6_gram225_run0 := by decide +kernel

private theorem box30328_6_gram225_run : box30328_6_gram224_left.bind (run row30328Orientation.signs 3 0x6152b0522150) = box30328_6_gram225_run0 :=
  box30328_6_gram225_run0_eq

private def box30328_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram225_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram225_left : Option (Grid 12) := box30328_6_gram225_leftRows.map Grid.ofRows
private theorem box30328_6_gram225_left_eq : splitChild? row30328Orientation.signs box30328_6_gram225_run0 0 0 0 7 (134486167441727) false = box30328_6_gram225_left := by decide +kernel

private def box30328_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram225_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram225_right : Option (Grid 12) := box30328_6_gram225_rightRows.map Grid.ofRows
private theorem box30328_6_gram225_right_eq : splitChild? row30328Orientation.signs box30328_6_gram225_run0 0 0 0 7 (134486167441727) true = box30328_6_gram225_right := by decide +kernel

private theorem box30328_6_gram226_run : box30328_6_gram225_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram225_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram225_left

private def box30328_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram225_left 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram226_left : Option (Grid 12) := box30328_6_gram226_leftRows.map Grid.ofRows
private theorem box30328_6_gram226_left_eq : splitChild? row30328Orientation.signs box30328_6_gram225_left 0 0 5 7 (-182428832058430) false = box30328_6_gram226_left := by decide +kernel

private def box30328_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram225_left 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram226_right : Option (Grid 12) := box30328_6_gram226_rightRows.map Grid.ofRows
private theorem box30328_6_gram226_right_eq : splitChild? row30328Orientation.signs box30328_6_gram225_left 0 0 5 7 (-182428832058430) true = box30328_6_gram226_right := by decide +kernel

private def box30328_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram226_left.bind (run row30328Orientation.signs 32 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0b3708650b25072b5b07365a2b0526052a051a6b0a1b0b3a0b250b210b073b3a26572a372a072b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250))).map Grid.toRows)
private def box30328_6_gram227_run0 : Option (Grid 12) := box30328_6_gram227_run0Rows.map Grid.ofRows
private theorem box30328_6_gram227_run0_eq : (box30328_6_gram226_left.bind (run row30328Orientation.signs 32 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0b3708650b25072b5b07365a2b0526052a051a6b0a1b0b3a0b250b210b073b3a26572a372a072b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250)) = box30328_6_gram227_run0 := by decide +kernel

private def box30328_6_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram227_run0.bind (run row30328Orientation.signs 32 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0))).map Grid.toRows)
private def box30328_6_gram227_run32 : Option (Grid 12) := box30328_6_gram227_run32Rows.map Grid.ofRows
private theorem box30328_6_gram227_run32_eq : (box30328_6_gram227_run0.bind (run row30328Orientation.signs 32 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0)) = box30328_6_gram227_run32 := by decide +kernel

private def box30328_6_gram227_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram227_run32.bind (run row30328Orientation.signs 4 0x6520651061a99184))).map Grid.toRows)
private def box30328_6_gram227_run64 : Option (Grid 12) := box30328_6_gram227_run64Rows.map Grid.ofRows
private theorem box30328_6_gram227_run64_eq : (box30328_6_gram227_run32.bind (run row30328Orientation.signs 4 0x6520651061a99184)) = box30328_6_gram227_run64 := by decide +kernel

private theorem box30328_6_gram227_run : box30328_6_gram226_left.bind (run row30328Orientation.signs 68 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0b3708650b25072b5b07365a2b0526052a051a6b0a1b0b3a0b250b210b073b3a26572a372a072b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250) = box30328_6_gram227_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0b3708650b25072b5b07365a2b0526052a051a6b0a1b0b3a0b250b210b073b3a26572a372a072b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250 box30328_6_gram227_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0 box30328_6_gram227_run32_eq (box30328_6_gram227_run64_eq))

def box30328_6_gram227 : Tree 12 := .close 68 0x6520651061a991846073987291728172605287328230321063b882b692a671a531a56583865397a2a3726372a6b065b0a1b032a063b853b792a672b565a2a672a372a072a6b032a0b3708650b25072b5b07365a2b0526052a051a6b0a1b0b3a0b250b210b073b3a26572a372a072b0526052a05132a072b5a1b5b2a5ba756572a372a07232707250
private theorem box30328_6_gram227_checked : box30328_6_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram227_run (by decide +kernel)

private def box30328_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram226_right.bind (run row30328Orientation.signs 13 0xb073b3a0a0b5b073b3a2a372b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram228_run0 : Option (Grid 12) := box30328_6_gram228_run0Rows.map Grid.ofRows
private theorem box30328_6_gram228_run0_eq : (box30328_6_gram226_right.bind (run row30328Orientation.signs 13 0xb073b3a0a0b5b073b3a2a372b052a051327072b5a1b5b2a5ba75)) = box30328_6_gram228_run0 := by decide +kernel

private theorem box30328_6_gram228_run : box30328_6_gram226_right.bind (run row30328Orientation.signs 13 0xb073b3a0a0b5b073b3a2a372b052a051327072b5a1b5b2a5ba75) = box30328_6_gram228_run0 :=
  box30328_6_gram228_run0_eq

private def box30328_6_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram228_run0 0 0 0 5 (122720377213218) false).map Grid.toRows)
private def box30328_6_gram228_left : Option (Grid 12) := box30328_6_gram228_leftRows.map Grid.ofRows
private theorem box30328_6_gram228_left_eq : splitChild? row30328Orientation.signs box30328_6_gram228_run0 0 0 0 5 (122720377213218) false = box30328_6_gram228_left := by decide +kernel

private def box30328_6_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram228_run0 0 0 0 5 (122720377213218) true).map Grid.toRows)
private def box30328_6_gram228_right : Option (Grid 12) := box30328_6_gram228_rightRows.map Grid.ofRows
private theorem box30328_6_gram228_right_eq : splitChild? row30328Orientation.signs box30328_6_gram228_run0 0 0 0 5 (122720377213218) true = box30328_6_gram228_right := by decide +kernel

private def box30328_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram228_left.bind (run row30328Orientation.signs 32 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172b370b2507130b31031b772b571a5b073a172b052b3a0b21072b5a0b571a5b073a372b052b3a072a071203120b210a0b5b073a372b052a051b3a0327072502150))).map Grid.toRows)
private def box30328_6_gram229_run0 : Option (Grid 12) := box30328_6_gram229_run0Rows.map Grid.ofRows
private theorem box30328_6_gram229_run0_eq : (box30328_6_gram228_left.bind (run row30328Orientation.signs 32 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172b370b2507130b31031b772b571a5b073a172b052b3a0b21072b5a0b571a5b073a372b052b3a072a071203120b210a0b5b073a372b052a051b3a0327072502150)) = box30328_6_gram229_run0 := by decide +kernel

private def box30328_6_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram229_run0.bind (run row30328Orientation.signs 27 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172))).map Grid.toRows)
private def box30328_6_gram229_run32 : Option (Grid 12) := box30328_6_gram229_run32Rows.map Grid.ofRows
private theorem box30328_6_gram229_run32_eq : (box30328_6_gram229_run0.bind (run row30328Orientation.signs 27 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172)) = box30328_6_gram229_run32 := by decide +kernel

private theorem box30328_6_gram229_run : box30328_6_gram228_left.bind (run row30328Orientation.signs 59 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172b370b2507130b31031b772b571a5b073a172b052b3a0b21072b5a0b571a5b073a372b052b3a072a071203120b210a0b5b073a372b052a051b3a0327072502150) = box30328_6_gram229_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172b370b2507130b31031b772b571a5b073a172b052b3a0b21072b5a0b571a5b073a372b052b3a072a071203120b210a0b5b073a372b052a051b3a0327072502150 box30328_6_gram229_run0_eq (box30328_6_gram229_run32_eq)

def box30328_6_gram229 : Tree 12 := .close 59 0x80656583807363726072876286b065b086505320321072b58253805365726072b250315082305310321053b731b772b571a5b073a172b370b2507130b31031b772b571a5b073a172b052b3a0b21072b5a0b571a5b073a372b052b3a072a071203120b210a0b5b073a372b052a051b3a0327072502150
private theorem box30328_6_gram229_checked : box30328_6_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram228_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram229_run (by decide +kernel)

private def box30328_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram228_right.bind (run row30328Orientation.signs 32 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a032a0b370a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5b073b3a2a372a051327072502150))).map Grid.toRows)
private def box30328_6_gram230_run0 : Option (Grid 12) := box30328_6_gram230_run0Rows.map Grid.ofRows
private theorem box30328_6_gram230_run0_eq : (box30328_6_gram228_right.bind (run row30328Orientation.signs 32 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a032a0b370a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5b073b3a2a372a051327072502150)) = box30328_6_gram230_run0 := by decide +kernel

private def box30328_6_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram230_run0.bind (run row30328Orientation.signs 32 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a0))).map Grid.toRows)
private def box30328_6_gram230_run32 : Option (Grid 12) := box30328_6_gram230_run32Rows.map Grid.ofRows
private theorem box30328_6_gram230_run32_eq : (box30328_6_gram230_run0.bind (run row30328Orientation.signs 32 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a0)) = box30328_6_gram230_run32 := by decide +kernel

private def box30328_6_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram230_run32.bind (run row30328Orientation.signs 5 0x768386738762873287b0))).map Grid.toRows)
private def box30328_6_gram230_run64 : Option (Grid 12) := box30328_6_gram230_run64Rows.map Grid.ofRows
private theorem box30328_6_gram230_run64_eq : (box30328_6_gram230_run32.bind (run row30328Orientation.signs 5 0x768386738762873287b0)) = box30328_6_gram230_run64 := by decide +kernel

private theorem box30328_6_gram230_run : box30328_6_gram228_right.bind (run row30328Orientation.signs 69 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a032a0b370a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5b073b3a2a372a051327072502150) = box30328_6_gram230_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a032a0b370a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5b073b3a2a372a051327072502150 box30328_6_gram230_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a0 box30328_6_gram230_run32_eq (box30328_6_gram230_run64_eq))

def box30328_6_gram230 : Tree 12 := .close 69 0x768386738762873287b086a063b882b687a3a85382538053a3726372865053103210a8b772b580738753a25365b2a6726572a372b250315082305310321053b7b0733172607271b072a032a0b370a0b571a5b073a372b052a051a1b0b3a072a032a0b210a0b5b073a372b052a051a1b0b3a0b2a072a032a03120a0b5b073b3a2a372a051327072502150
private theorem box30328_6_gram230_checked : box30328_6_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram228_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram230_run (by decide +kernel)

def box30328_6_gram228 : Tree 12 := .split 13 0xb073b3a0a0b5b073b3a2a372b052a051327072b5a1b5b2a5ba75 0 5 (122720377213218) box30328_6_gram229 box30328_6_gram230
private theorem box30328_6_gram228_checked : box30328_6_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram226_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram228_run box30328_6_gram228_left_eq box30328_6_gram228_right_eq box30328_6_gram229_checked box30328_6_gram230_checked

def box30328_6_gram226 : Tree 12 := .split 0 0x0 5 7 (-182428832058430) box30328_6_gram227 box30328_6_gram228
private theorem box30328_6_gram226_checked : box30328_6_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram225_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram226_run box30328_6_gram226_left_eq box30328_6_gram226_right_eq box30328_6_gram227_checked box30328_6_gram228_checked

private def box30328_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram225_right.bind (run row30328Orientation.signs 32 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_6_gram231_run0 : Option (Grid 12) := box30328_6_gram231_run0Rows.map Grid.ofRows
private theorem box30328_6_gram231_run0_eq : (box30328_6_gram225_right.bind (run row30328Orientation.signs 32 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_6_gram231_run0 := by decide +kernel

private def box30328_6_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram231_run0.bind (run row30328Orientation.signs 25 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b6))).map Grid.toRows)
private def box30328_6_gram231_run32 : Option (Grid 12) := box30328_6_gram231_run32Rows.map Grid.ofRows
private theorem box30328_6_gram231_run32_eq : (box30328_6_gram231_run0.bind (run row30328Orientation.signs 25 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b6)) = box30328_6_gram231_run32 := by decide +kernel

private theorem box30328_6_gram231_run : box30328_6_gram225_right.bind (run row30328Orientation.signs 57 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_6_gram231_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_6_gram231_run0_eq (box30328_6_gram231_run32_eq)

def box30328_6_gram231 : Tree 12 := .close 57 0x8520821080b6827672b58765b265b07380736073876370636572756287b086b0b3a063707260865087307630652063b882b680b6b376b0736073b0526052b3a063708650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_6_gram231_checked : box30328_6_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram231_run (by decide +kernel)

def box30328_6_gram225 : Tree 12 := .split 3 0x6152b0522150 0 7 (134486167441727) box30328_6_gram226 box30328_6_gram231
private theorem box30328_6_gram225_checked : box30328_6_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram224_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram225_run box30328_6_gram225_left_eq box30328_6_gram225_right_eq box30328_6_gram226_checked box30328_6_gram231_checked

private theorem box30328_6_gram232_run : box30328_6_gram224_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram224_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram224_right

private def box30328_6_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram224_right 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram232_left : Option (Grid 12) := box30328_6_gram232_leftRows.map Grid.ofRows
private theorem box30328_6_gram232_left_eq : splitChild? row30328Orientation.signs box30328_6_gram224_right 0 0 0 7 (134486167441727) false = box30328_6_gram232_left := by decide +kernel

private def box30328_6_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram224_right 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram232_right : Option (Grid 12) := box30328_6_gram232_rightRows.map Grid.ofRows
private theorem box30328_6_gram232_right_eq : splitChild? row30328Orientation.signs box30328_6_gram224_right 0 0 0 7 (134486167441727) true = box30328_6_gram232_right := by decide +kernel

private def box30328_6_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram232_left.bind (run row30328Orientation.signs 2 0x32707250))).map Grid.toRows)
private def box30328_6_gram233_run0 : Option (Grid 12) := box30328_6_gram233_run0Rows.map Grid.ofRows
private theorem box30328_6_gram233_run0_eq : (box30328_6_gram232_left.bind (run row30328Orientation.signs 2 0x32707250)) = box30328_6_gram233_run0 := by decide +kernel

private theorem box30328_6_gram233_run : box30328_6_gram232_left.bind (run row30328Orientation.signs 2 0x32707250) = box30328_6_gram233_run0 :=
  box30328_6_gram233_run0_eq

private def box30328_6_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram233_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram233_left : Option (Grid 12) := box30328_6_gram233_leftRows.map Grid.ofRows
private theorem box30328_6_gram233_left_eq : splitChild? row30328Orientation.signs box30328_6_gram233_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram233_left := by decide +kernel

private def box30328_6_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram233_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram233_right : Option (Grid 12) := box30328_6_gram233_rightRows.map Grid.ofRows
private theorem box30328_6_gram233_right_eq : splitChild? row30328Orientation.signs box30328_6_gram233_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram233_right := by decide +kernel

private def box30328_6_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram233_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram234_run0 : Option (Grid 12) := box30328_6_gram234_run0Rows.map Grid.ofRows
private theorem box30328_6_gram234_run0_eq : (box30328_6_gram233_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram234_run0 := by decide +kernel

private theorem box30328_6_gram234_run : box30328_6_gram233_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram234_run0 :=
  box30328_6_gram234_run0_eq

def box30328_6_gram234 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram234_checked : box30328_6_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram233_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram234_run (by decide +kernel)

private def box30328_6_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram233_right.bind (run row30328Orientation.signs 30 0x53b7a372b3a032a060526572a37272b571a5a051a1b0b2a032a0b073a051a1b0b3a0a0b5a372b052a051a1b0b2a032a0a0b5a372b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram235_run0 : Option (Grid 12) := box30328_6_gram235_run0Rows.map Grid.ofRows
private theorem box30328_6_gram235_run0_eq : (box30328_6_gram233_right.bind (run row30328Orientation.signs 30 0x53b7a372b3a032a060526572a37272b571a5a051a1b0b2a032a0b073a051a1b0b3a0a0b5a372b052a051a1b0b2a032a0a0b5a372b052b2a5b0a5ba75)) = box30328_6_gram235_run0 := by decide +kernel

private theorem box30328_6_gram235_run : box30328_6_gram233_right.bind (run row30328Orientation.signs 30 0x53b7a372b3a032a060526572a37272b571a5a051a1b0b2a032a0b073a051a1b0b3a0a0b5a372b052a051a1b0b2a032a0a0b5a372b052b2a5b0a5ba75) = box30328_6_gram235_run0 :=
  box30328_6_gram235_run0_eq

private def box30328_6_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram235_run0 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram235_left : Option (Grid 12) := box30328_6_gram235_leftRows.map Grid.ofRows
private theorem box30328_6_gram235_left_eq : splitChild? row30328Orientation.signs box30328_6_gram235_run0 0 0 0 5 (146251957670235) false = box30328_6_gram235_left := by decide +kernel

private def box30328_6_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram235_run0 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram235_right : Option (Grid 12) := box30328_6_gram235_rightRows.map Grid.ofRows
private theorem box30328_6_gram235_right_eq : splitChild? row30328Orientation.signs box30328_6_gram235_run0 0 0 0 5 (146251957670235) true = box30328_6_gram235_right := by decide +kernel

private def box30328_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram235_left.bind (run row30328Orientation.signs 32 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b872b5a253a372b2a032a0865080738753a2536572a372605265a032a0531072b56572a372a6b0b2a072a032a03170823071303120a0b53172b052a05132a02150))).map Grid.toRows)
private def box30328_6_gram236_run0 : Option (Grid 12) := box30328_6_gram236_run0Rows.map Grid.ofRows
private theorem box30328_6_gram236_run0_eq : (box30328_6_gram235_left.bind (run row30328Orientation.signs 32 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b872b5a253a372b2a032a0865080738753a2536572a372605265a032a0531072b56572a372a6b0b2a072a032a03170823071303120a0b53172b052a05132a02150)) = box30328_6_gram236_run0 := by decide +kernel

private def box30328_6_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram236_run0.bind (run row30328Orientation.signs 32 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b8))).map Grid.toRows)
private def box30328_6_gram236_run32 : Option (Grid 12) := box30328_6_gram236_run32Rows.map Grid.ofRows
private theorem box30328_6_gram236_run32_eq : (box30328_6_gram236_run0.bind (run row30328Orientation.signs 32 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b8)) = box30328_6_gram236_run32 := by decide +kernel

private def box30328_6_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram236_run32.bind (run row30328Orientation.signs 2 0x80b68673))).map Grid.toRows)
private def box30328_6_gram236_run64 : Option (Grid 12) := box30328_6_gram236_run64Rows.map Grid.ofRows
private theorem box30328_6_gram236_run64_eq : (box30328_6_gram236_run32.bind (run row30328Orientation.signs 2 0x80b68673)) = box30328_6_gram236_run64 := by decide +kernel

private theorem box30328_6_gram236_run : box30328_6_gram235_left.bind (run row30328Orientation.signs 66 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b872b5a253a372b2a032a0865080738753a2536572a372605265a032a0531072b56572a372a6b0b2a072a032a03170823071303120a0b53172b052a05132a02150) = box30328_6_gram236_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b872b5a253a372b2a032a0865080738753a2536572a372605265a032a0531072b56572a372a6b0b2a072a032a03170823071303120a0b53172b052a05132a02150 box30328_6_gram236_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b8 box30328_6_gram236_run32_eq (box30328_6_gram236_run64_eq))

def box30328_6_gram236 : Tree 12 := .close 66 0x80b68673807363728762605232a0865063b882b672b587b365838673a253825365a2a37263726052a6b0b3a0b2a032a063b872b58673a2536572a3726372b2a032a063b872b5a253a372b2a032a0865080738753a2536572a372605265a032a0531072b56572a372a6b0b2a072a032a03170823071303120a0b53172b052a05132a02150
private theorem box30328_6_gram236_checked : box30328_6_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram235_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram236_run (by decide +kernel)

private def box30328_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram235_right.bind (run row30328Orientation.signs 32 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5b0a5a253a372b0526052a051a6b0a1b086a0b3a0b2a032a0823065205310a8b7a0b5b0a58073a8538753a6726572a3723172b0526052a05132a0725021506520))).map Grid.toRows)
private def box30328_6_gram237_run0 : Option (Grid 12) := box30328_6_gram237_run0Rows.map Grid.ofRows
private theorem box30328_6_gram237_run0_eq : (box30328_6_gram235_right.bind (run row30328Orientation.signs 32 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5b0a5a253a372b0526052a051a6b0a1b086a0b3a0b2a032a0823065205310a8b7a0b5b0a58073a8538753a6726572a3723172b0526052a05132a0725021506520)) = box30328_6_gram237_run0 := by decide +kernel

private def box30328_6_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram237_run0.bind (run row30328Orientation.signs 32 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5))).map Grid.toRows)
private def box30328_6_gram237_run32 : Option (Grid 12) := box30328_6_gram237_run32Rows.map Grid.ofRows
private theorem box30328_6_gram237_run32_eq : (box30328_6_gram237_run0.bind (run row30328Orientation.signs 32 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5)) = box30328_6_gram237_run32 := by decide +kernel

private def box30328_6_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram237_run32.bind (run row30328Orientation.signs 17 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253))).map Grid.toRows)
private def box30328_6_gram237_run64 : Option (Grid 12) := box30328_6_gram237_run64Rows.map Grid.ofRows
private theorem box30328_6_gram237_run64_eq : (box30328_6_gram237_run32.bind (run row30328Orientation.signs 17 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253)) = box30328_6_gram237_run64 := by decide +kernel

private theorem box30328_6_gram237_run : box30328_6_gram235_right.bind (run row30328Orientation.signs 81 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5b0a5a253a372b0526052a051a6b0a1b086a0b3a0b2a032a0823065205310a8b7a0b5b0a58073a8538753a6726572a3723172b0526052a05132a0725021506520) = box30328_6_gram237_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5b0a5a253a372b0526052a051a6b0a1b086a0b3a0b2a032a0823065205310a8b7a0b5b0a58073a8538753a6726572a3723172b0526052a05132a0725021506520 box30328_6_gram237_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5 box30328_6_gram237_run32_eq (box30328_6_gram237_run64_eq))

def box30328_6_gram237 : Tree 12 := .close 81 0x80b660856583867380738762653286a065a032a0a83063b853b7a0b586738753a253a3726372b05280526052a051a6b0a1b0b3a032a063b882b672b5a25382536572a3726052b2a032a0865053b772b580738753a25365a0b3a0b2a032a053b7a0b5b0a5a253a372b0526052a051a6b0a1b086a0b3a0b2a032a0823065205310a8b7a0b5b0a58073a8538753a6726572a3723172b0526052a05132a0725021506520
private theorem box30328_6_gram237_checked : box30328_6_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram235_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram237_run (by decide +kernel)

def box30328_6_gram235 : Tree 12 := .split 30 0x53b7a372b3a032a060526572a37272b571a5a051a1b0b2a032a0b073a051a1b0b3a0a0b5a372b052a051a1b0b2a032a0a0b5a372b052b2a5b0a5ba75 0 5 (146251957670235) box30328_6_gram236 box30328_6_gram237
private theorem box30328_6_gram235_checked : box30328_6_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram233_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram235_run box30328_6_gram235_left_eq box30328_6_gram235_right_eq box30328_6_gram236_checked box30328_6_gram237_checked

def box30328_6_gram233 : Tree 12 := .split 2 0x32707250 5 7 (-182428832058430) box30328_6_gram234 box30328_6_gram235
private theorem box30328_6_gram233_checked : box30328_6_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram233_run box30328_6_gram233_left_eq box30328_6_gram233_right_eq box30328_6_gram234_checked box30328_6_gram235_checked

private def box30328_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram232_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_6_gram238_run0 : Option (Grid 12) := box30328_6_gram238_run0Rows.map Grid.ofRows
private theorem box30328_6_gram238_run0_eq : (box30328_6_gram232_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_6_gram238_run0 := by decide +kernel

private theorem box30328_6_gram238_run : box30328_6_gram232_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_6_gram238_run0 :=
  box30328_6_gram238_run0_eq

def box30328_6_gram238 : Tree 12 := .close 1 0x7150
private theorem box30328_6_gram238_checked : box30328_6_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram232_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram238_run (by decide +kernel)

def box30328_6_gram232 : Tree 12 := .split 0 0x0 0 7 (134486167441727) box30328_6_gram233 box30328_6_gram238
private theorem box30328_6_gram232_checked : box30328_6_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram224_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram232_run box30328_6_gram232_left_eq box30328_6_gram232_right_eq box30328_6_gram233_checked box30328_6_gram238_checked

def box30328_6_gram224 : Tree 12 := .split 2 0xb2a5ba75 0 5 (134486167441727) box30328_6_gram225 box30328_6_gram232
theorem box30328_6_gram224_checked : box30328_6_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram223_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram224_run box30328_6_gram224_left_eq box30328_6_gram224_right_eq box30328_6_gram225_checked box30328_6_gram232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
