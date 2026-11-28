module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box09.Bounds

/-! # Gram checks for row 27823 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram0_left.bind (run row27823Orientation.signs 1 0xb253))).map Grid.toRows)
private def box27823_9_gram1_run0 : Option (Grid 12) := box27823_9_gram1_run0Rows.map Grid.ofRows
private theorem box27823_9_gram1_run0_eq : (box27823_9_gram0_left.bind (run row27823Orientation.signs 1 0xb253)) = box27823_9_gram1_run0 := by decide +kernel

private theorem box27823_9_gram1_run : box27823_9_gram0_left.bind (run row27823Orientation.signs 1 0xb253) = box27823_9_gram1_run0 :=
  box27823_9_gram1_run0_eq

private def box27823_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram1_run0 0 0 1 11 (99421194086173) false).map Grid.toRows)
private def box27823_9_gram1_left : Option (Grid 12) := box27823_9_gram1_leftRows.map Grid.ofRows
private theorem box27823_9_gram1_left_eq : splitChild? row27823Orientation.signs box27823_9_gram1_run0 0 0 1 11 (99421194086173) false = box27823_9_gram1_left := by decide +kernel

private def box27823_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram1_run0 0 0 1 11 (99421194086173) true).map Grid.toRows)
private def box27823_9_gram1_right : Option (Grid 12) := box27823_9_gram1_rightRows.map Grid.ofRows
private theorem box27823_9_gram1_right_eq : splitChild? row27823Orientation.signs box27823_9_gram1_run0 0 0 1 11 (99421194086173) true = box27823_9_gram1_right := by decide +kernel

private theorem box27823_9_gram2_run : box27823_9_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_9_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_9_gram1_left

private def box27823_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram1_left 0 0 3 11 (-136313786074084) false).map Grid.toRows)
private def box27823_9_gram2_left : Option (Grid 12) := box27823_9_gram2_leftRows.map Grid.ofRows
private theorem box27823_9_gram2_left_eq : splitChild? row27823Orientation.signs box27823_9_gram1_left 0 0 3 11 (-136313786074084) false = box27823_9_gram2_left := by decide +kernel

private def box27823_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram1_left 0 0 3 11 (-136313786074084) true).map Grid.toRows)
private def box27823_9_gram2_right : Option (Grid 12) := box27823_9_gram2_rightRows.map Grid.ofRows
private theorem box27823_9_gram2_right_eq : splitChild? row27823Orientation.signs box27823_9_gram1_left 0 0 3 11 (-136313786074084) true = box27823_9_gram2_right := by decide +kernel

private def box27823_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b4937493b073975353b242312130421032b973b8a2b742a77493b783978397539253b0414031213043b973b8a2b7ba8792b632b598b3b753b25343b1))).map Grid.toRows)
private def box27823_9_gram3_run0 : Option (Grid 12) := box27823_9_gram3_run0Rows.map Grid.ofRows
private theorem box27823_9_gram3_run0_eq : (box27823_9_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b4937493b073975353b242312130421032b973b8a2b742a77493b783978397539253b0414031213043b973b8a2b7ba8792b632b598b3b753b25343b1)) = box27823_9_gram3_run0 := by decide +kernel

private def box27823_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram3_run0.bind (run row27823Orientation.signs 1 0xb420))).map Grid.toRows)
private def box27823_9_gram3_run32 : Option (Grid 12) := box27823_9_gram3_run32Rows.map Grid.ofRows
private theorem box27823_9_gram3_run32_eq : (box27823_9_gram3_run0.bind (run row27823Orientation.signs 1 0xb420)) = box27823_9_gram3_run32 := by decide +kernel

private theorem box27823_9_gram3_run : box27823_9_gram2_left.bind (run row27823Orientation.signs 33 0xb42042a7a2b4b4937493b073975353b242312130421032b973b8a2b742a77493b783978397539253b0414031213043b973b8a2b7ba8792b632b598b3b753b25343b1) = box27823_9_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 1 0xb42042a7a2b4b4937493b073975353b242312130421032b973b8a2b742a77493b783978397539253b0414031213043b973b8a2b7ba8792b632b598b3b753b25343b1 box27823_9_gram3_run0_eq (box27823_9_gram3_run32_eq)

def box27823_9_gram3 : Tree 12 := .close 33 0xb42042a7a2b4b4937493b073975353b242312130421032b973b8a2b742a77493b783978397539253b0414031213043b973b8a2b7ba8792b632b598b3b753b25343b1
private theorem box27823_9_gram3_checked : box27823_9_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram3_run (by decide +kernel)

private theorem box27823_9_gram4_run : box27823_9_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_9_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_9_gram2_right

private def box27823_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram2_right 0 0 1 11 (67229561245822) false).map Grid.toRows)
private def box27823_9_gram4_left : Option (Grid 12) := box27823_9_gram4_leftRows.map Grid.ofRows
private theorem box27823_9_gram4_left_eq : splitChild? row27823Orientation.signs box27823_9_gram2_right 0 0 1 11 (67229561245822) false = box27823_9_gram4_left := by decide +kernel

private def box27823_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram2_right 0 0 1 11 (67229561245822) true).map Grid.toRows)
private def box27823_9_gram4_right : Option (Grid 12) := box27823_9_gram4_rightRows.map Grid.ofRows
private theorem box27823_9_gram4_right_eq : splitChild? row27823Orientation.signs box27823_9_gram2_right 0 0 1 11 (67229561245822) true = box27823_9_gram4_right := by decide +kernel

private def box27823_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5))).map Grid.toRows)
private def box27823_9_gram5_run0 : Option (Grid 12) := box27823_9_gram5_run0Rows.map Grid.ofRows
private theorem box27823_9_gram5_run0_eq : (box27823_9_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5)) = box27823_9_gram5_run0 := by decide +kernel

private theorem box27823_9_gram5_run : box27823_9_gram4_left.bind (run row27823Orientation.signs 3 0x5021321021b5) = box27823_9_gram5_run0 :=
  box27823_9_gram5_run0_eq

private def box27823_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram5_run0 0 0 3 11 (-117481056205389) false).map Grid.toRows)
private def box27823_9_gram5_left : Option (Grid 12) := box27823_9_gram5_leftRows.map Grid.ofRows
private theorem box27823_9_gram5_left_eq : splitChild? row27823Orientation.signs box27823_9_gram5_run0 0 0 3 11 (-117481056205389) false = box27823_9_gram5_left := by decide +kernel

private def box27823_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram5_run0 0 0 3 11 (-117481056205389) true).map Grid.toRows)
private def box27823_9_gram5_right : Option (Grid 12) := box27823_9_gram5_rightRows.map Grid.ofRows
private theorem box27823_9_gram5_right_eq : splitChild? row27823Orientation.signs box27823_9_gram5_run0 0 0 3 11 (-117481056205389) true = box27823_9_gram5_right := by decide +kernel

private def box27823_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253))).map Grid.toRows)
private def box27823_9_gram6_run0 : Option (Grid 12) := box27823_9_gram6_run0Rows.map Grid.ofRows
private theorem box27823_9_gram6_run0_eq : (box27823_9_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253)) = box27823_9_gram6_run0 := by decide +kernel

private theorem box27823_9_gram6_run : box27823_9_gram5_left.bind (run row27823Orientation.signs 4 0x63b943b998b3b253) = box27823_9_gram6_run0 :=
  box27823_9_gram6_run0_eq

private def box27823_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram6_run0 0 0 1 11 (51133744825647) false).map Grid.toRows)
private def box27823_9_gram6_left : Option (Grid 12) := box27823_9_gram6_leftRows.map Grid.ofRows
private theorem box27823_9_gram6_left_eq : splitChild? row27823Orientation.signs box27823_9_gram6_run0 0 0 1 11 (51133744825647) false = box27823_9_gram6_left := by decide +kernel

private def box27823_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram6_run0 0 0 1 11 (51133744825647) true).map Grid.toRows)
private def box27823_9_gram6_right : Option (Grid 12) := box27823_9_gram6_rightRows.map Grid.ofRows
private theorem box27823_9_gram6_right_eq : splitChild? row27823Orientation.signs box27823_9_gram6_run0 0 0 1 11 (51133744825647) true = box27823_9_gram6_right := by decide +kernel

private def box27823_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram6_left.bind (run row27823Orientation.signs 32 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251b051502121b05310321063b932b992b663b561b59685a19492b391b3859385b265b291b282b152b132b1b251b0514031502121b092b6925343b150b1b251b031))).map Grid.toRows)
private def box27823_9_gram7_run0 : Option (Grid 12) := box27823_9_gram7_run0Rows.map Grid.ofRows
private theorem box27823_9_gram7_run0_eq : (box27823_9_gram6_left.bind (run row27823Orientation.signs 32 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251b051502121b05310321063b932b992b663b561b59685a19492b391b3859385b265b291b282b152b132b1b251b0514031502121b092b6925343b150b1b251b031)) = box27823_9_gram7_run0 := by decide +kernel

private def box27823_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram7_run0.bind (run row27823Orientation.signs 26 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251))).map Grid.toRows)
private def box27823_9_gram7_run32 : Option (Grid 12) := box27823_9_gram7_run32Rows.map Grid.ofRows
private theorem box27823_9_gram7_run32_eq : (box27823_9_gram7_run0.bind (run row27823Orientation.signs 26 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251)) = box27823_9_gram7_run32 := by decide +kernel

private theorem box27823_9_gram7_run : box27823_9_gram6_left.bind (run row27823Orientation.signs 58 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251b051502121b05310321063b932b992b663b561b59685a19492b391b3859385b265b291b282b152b132b1b251b0514031502121b092b6925343b150b1b251b031) = box27823_9_gram7_run32 :=
  run_from_eq row27823Orientation.signs 32 26 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251b051502121b05310321063b932b992b663b561b59685a19492b391b3859385b265b291b282b152b132b1b251b0514031502121b092b6925343b150b1b251b031 box27823_9_gram7_run0_eq (box27823_9_gram7_run32_eq)

def box27823_9_gram7 : Tree 12 := .close 58 0x913090a4a062a981a281a194605365b260b2a98163b9915282b152b19681b251b05163215321502121b065b392b361b38193b251b051502121b05310321063b932b992b663b561b59685a19492b391b3859385b265b291b282b152b132b1b251b0514031502121b092b6925343b150b1b251b031
private theorem box27823_9_gram7_checked : box27823_9_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram7_run (by decide +kernel)

private def box27823_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_9_gram8_run0 : Option (Grid 12) := box27823_9_gram8_run0Rows.map Grid.ofRows
private theorem box27823_9_gram8_run0_eq : (box27823_9_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031)) = box27823_9_gram8_run0 := by decide +kernel

private theorem box27823_9_gram8_run : box27823_9_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031) = box27823_9_gram8_run0 :=
  box27823_9_gram8_run0_eq

def box27823_9_gram8 : Tree 12 := .close 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031
private theorem box27823_9_gram8_checked : box27823_9_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram8_run (by decide +kernel)

def box27823_9_gram6 : Tree 12 := .split 4 0x63b943b998b3b253 1 11 (51133744825647) box27823_9_gram7 box27823_9_gram8
private theorem box27823_9_gram6_checked : box27823_9_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram6_run box27823_9_gram6_left_eq box27823_9_gram6_right_eq box27823_9_gram7_checked box27823_9_gram8_checked

private def box27823_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3))).map Grid.toRows)
private def box27823_9_gram9_run0 : Option (Grid 12) := box27823_9_gram9_run0Rows.map Grid.ofRows
private theorem box27823_9_gram9_run0_eq : (box27823_9_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3)) = box27823_9_gram9_run0 := by decide +kernel

private theorem box27823_9_gram9_run : box27823_9_gram5_right.bind (run row27823Orientation.signs 3 0x91b898b381b3) = box27823_9_gram9_run0 :=
  box27823_9_gram9_run0_eq

private def box27823_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram9_run0 0 0 1 11 (51133744825647) false).map Grid.toRows)
private def box27823_9_gram9_left : Option (Grid 12) := box27823_9_gram9_leftRows.map Grid.ofRows
private theorem box27823_9_gram9_left_eq : splitChild? row27823Orientation.signs box27823_9_gram9_run0 0 0 1 11 (51133744825647) false = box27823_9_gram9_left := by decide +kernel

private def box27823_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram9_run0 0 0 1 11 (51133744825647) true).map Grid.toRows)
private def box27823_9_gram9_right : Option (Grid 12) := box27823_9_gram9_rightRows.map Grid.ofRows
private theorem box27823_9_gram9_right_eq : splitChild? row27823Orientation.signs box27823_9_gram9_run0 0 0 1 11 (51133744825647) true = box27823_9_gram9_right := by decide +kernel

private def box27823_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram9_left.bind (run row27823Orientation.signs 22 0xa82121303210a18484938193a18284b143b182b132b14391a281b25121b0b210a19491b381b3b251b051b031))).map Grid.toRows)
private def box27823_9_gram10_run0 : Option (Grid 12) := box27823_9_gram10_run0Rows.map Grid.ofRows
private theorem box27823_9_gram10_run0_eq : (box27823_9_gram9_left.bind (run row27823Orientation.signs 22 0xa82121303210a18484938193a18284b143b182b132b14391a281b25121b0b210a19491b381b3b251b051b031)) = box27823_9_gram10_run0 := by decide +kernel

private theorem box27823_9_gram10_run : box27823_9_gram9_left.bind (run row27823Orientation.signs 22 0xa82121303210a18484938193a18284b143b182b132b14391a281b25121b0b210a19491b381b3b251b051b031) = box27823_9_gram10_run0 :=
  box27823_9_gram10_run0_eq

def box27823_9_gram10 : Tree 12 := .close 22 0xa82121303210a18484938193a18284b143b182b132b14391a281b25121b0b210a19491b381b3b251b051b031
private theorem box27823_9_gram10_checked : box27823_9_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram10_run (by decide +kernel)

private def box27823_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram9_right.bind (run row27823Orientation.signs 32 0xb0a6b0a4a094a9b3a062a352a5b132b160b1b2a1a981a381a281ba21a82121b061a861b5a184a19482b1ba81a981a281b25121b0819365b282b1b25121b0a19491b3b49091b881b3b493849384b143b1b031))).map Grid.toRows)
private def box27823_9_gram11_run0 : Option (Grid 12) := box27823_9_gram11_run0Rows.map Grid.ofRows
private theorem box27823_9_gram11_run0_eq : (box27823_9_gram9_right.bind (run row27823Orientation.signs 32 0xb0a6b0a4a094a9b3a062a352a5b132b160b1b2a1a981a381a281ba21a82121b061a861b5a184a19482b1ba81a981a281b25121b0819365b282b1b25121b0a19491b3b49091b881b3b493849384b143b1b031)) = box27823_9_gram11_run0 := by decide +kernel

private def box27823_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram11_run0.bind (run row27823Orientation.signs 9 0xb0a6b0a4a094a9b3a062a352a5b132b160b1))).map Grid.toRows)
private def box27823_9_gram11_run32 : Option (Grid 12) := box27823_9_gram11_run32Rows.map Grid.ofRows
private theorem box27823_9_gram11_run32_eq : (box27823_9_gram11_run0.bind (run row27823Orientation.signs 9 0xb0a6b0a4a094a9b3a062a352a5b132b160b1)) = box27823_9_gram11_run32 := by decide +kernel

private theorem box27823_9_gram11_run : box27823_9_gram9_right.bind (run row27823Orientation.signs 41 0xb0a6b0a4a094a9b3a062a352a5b132b160b1b2a1a981a381a281ba21a82121b061a861b5a184a19482b1ba81a981a281b25121b0819365b282b1b25121b0a19491b3b49091b881b3b493849384b143b1b031) = box27823_9_gram11_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0xb0a6b0a4a094a9b3a062a352a5b132b160b1b2a1a981a381a281ba21a82121b061a861b5a184a19482b1ba81a981a281b25121b0819365b282b1b25121b0a19491b3b49091b881b3b493849384b143b1b031 box27823_9_gram11_run0_eq (box27823_9_gram11_run32_eq)

def box27823_9_gram11 : Tree 12 := .close 41 0xb0a6b0a4a094a9b3a062a352a5b132b160b1b2a1a981a381a281ba21a82121b061a861b5a184a19482b1ba81a981a281b25121b0819365b282b1b25121b0a19491b3b49091b881b3b493849384b143b1b031
private theorem box27823_9_gram11_checked : box27823_9_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram11_run (by decide +kernel)

def box27823_9_gram9 : Tree 12 := .split 3 0x91b898b381b3 1 11 (51133744825647) box27823_9_gram10 box27823_9_gram11
private theorem box27823_9_gram9_checked : box27823_9_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram9_run box27823_9_gram9_left_eq box27823_9_gram9_right_eq box27823_9_gram10_checked box27823_9_gram11_checked

def box27823_9_gram5 : Tree 12 := .split 3 0x5021321021b5 3 11 (-117481056205389) box27823_9_gram6 box27823_9_gram9
private theorem box27823_9_gram5_checked : box27823_9_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram5_run box27823_9_gram5_left_eq box27823_9_gram5_right_eq box27823_9_gram6_checked box27823_9_gram9_checked

private def box27823_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram4_right.bind (run row27823Orientation.signs 3 0x61b884b1b041))).map Grid.toRows)
private def box27823_9_gram12_run0 : Option (Grid 12) := box27823_9_gram12_run0Rows.map Grid.ofRows
private theorem box27823_9_gram12_run0_eq : (box27823_9_gram4_right.bind (run row27823Orientation.signs 3 0x61b884b1b041)) = box27823_9_gram12_run0 := by decide +kernel

private theorem box27823_9_gram12_run : box27823_9_gram4_right.bind (run row27823Orientation.signs 3 0x61b884b1b041) = box27823_9_gram12_run0 :=
  box27823_9_gram12_run0_eq

private def box27823_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram12_run0 0 0 3 11 (-117481056205389) false).map Grid.toRows)
private def box27823_9_gram12_left : Option (Grid 12) := box27823_9_gram12_leftRows.map Grid.ofRows
private theorem box27823_9_gram12_left_eq : splitChild? row27823Orientation.signs box27823_9_gram12_run0 0 0 3 11 (-117481056205389) false = box27823_9_gram12_left := by decide +kernel

private def box27823_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram12_run0 0 0 3 11 (-117481056205389) true).map Grid.toRows)
private def box27823_9_gram12_right : Option (Grid 12) := box27823_9_gram12_rightRows.map Grid.ofRows
private theorem box27823_9_gram12_right_eq : splitChild? row27823Orientation.signs box27823_9_gram12_run0 0 0 3 11 (-117481056205389) true = box27823_9_gram12_right := by decide +kernel

private def box27823_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram12_left.bind (run row27823Orientation.signs 23 0x312032a721a7a394a981a28121b082b5a184859384938273b041403143b973b871b598b391b3b753b25343b1b031))).map Grid.toRows)
private def box27823_9_gram13_run0 : Option (Grid 12) := box27823_9_gram13_run0Rows.map Grid.ofRows
private theorem box27823_9_gram13_run0_eq : (box27823_9_gram12_left.bind (run row27823Orientation.signs 23 0x312032a721a7a394a981a28121b082b5a184859384938273b041403143b973b871b598b391b3b753b25343b1b031)) = box27823_9_gram13_run0 := by decide +kernel

private theorem box27823_9_gram13_run : box27823_9_gram12_left.bind (run row27823Orientation.signs 23 0x312032a721a7a394a981a28121b082b5a184859384938273b041403143b973b871b598b391b3b753b25343b1b031) = box27823_9_gram13_run0 :=
  box27823_9_gram13_run0_eq

def box27823_9_gram13 : Tree 12 := .close 23 0x312032a721a7a394a981a28121b082b5a184859384938273b041403143b973b871b598b391b3b753b25343b1b031
private theorem box27823_9_gram13_checked : box27823_9_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram13_run (by decide +kernel)

private def box27823_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram12_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_9_gram14_run0 : Option (Grid 12) := box27823_9_gram14_run0Rows.map Grid.ofRows
private theorem box27823_9_gram14_run0_eq : (box27823_9_gram12_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_9_gram14_run0 := by decide +kernel

private theorem box27823_9_gram14_run : box27823_9_gram12_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_9_gram14_run0 :=
  box27823_9_gram14_run0_eq

private def box27823_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram14_run0 0 0 1 11 (83325377665997) false).map Grid.toRows)
private def box27823_9_gram14_left : Option (Grid 12) := box27823_9_gram14_leftRows.map Grid.ofRows
private theorem box27823_9_gram14_left_eq : splitChild? row27823Orientation.signs box27823_9_gram14_run0 0 0 1 11 (83325377665997) false = box27823_9_gram14_left := by decide +kernel

private def box27823_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram14_run0 0 0 1 11 (83325377665997) true).map Grid.toRows)
private def box27823_9_gram14_right : Option (Grid 12) := box27823_9_gram14_rightRows.map Grid.ofRows
private theorem box27823_9_gram14_right_eq : splitChild? row27823Orientation.signs box27823_9_gram14_run0 0 0 1 11 (83325377665997) true = box27823_9_gram14_right := by decide +kernel

private def box27823_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram14_left.bind (run row27823Orientation.signs 6 0xa186618464a821b5849343b1))).map Grid.toRows)
private def box27823_9_gram15_run0 : Option (Grid 12) := box27823_9_gram15_run0Rows.map Grid.ofRows
private theorem box27823_9_gram15_run0_eq : (box27823_9_gram14_left.bind (run row27823Orientation.signs 6 0xa186618464a821b5849343b1)) = box27823_9_gram15_run0 := by decide +kernel

private theorem box27823_9_gram15_run : box27823_9_gram14_left.bind (run row27823Orientation.signs 6 0xa186618464a821b5849343b1) = box27823_9_gram15_run0 :=
  box27823_9_gram15_run0_eq

private def box27823_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram15_run0 0 0 3 11 (-108064691271042) false).map Grid.toRows)
private def box27823_9_gram15_left : Option (Grid 12) := box27823_9_gram15_leftRows.map Grid.ofRows
private theorem box27823_9_gram15_left_eq : splitChild? row27823Orientation.signs box27823_9_gram15_run0 0 0 3 11 (-108064691271042) false = box27823_9_gram15_left := by decide +kernel

private def box27823_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram15_run0 0 0 3 11 (-108064691271042) true).map Grid.toRows)
private def box27823_9_gram15_right : Option (Grid 12) := box27823_9_gram15_rightRows.map Grid.ofRows
private theorem box27823_9_gram15_right_eq : splitChild? row27823Orientation.signs box27823_9_gram15_run0 0 0 3 11 (-108064691271042) true = box27823_9_gram15_right := by decide +kernel

private def box27823_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram15_left.bind (run row27823Orientation.signs 22 0x913090a49083a062a2b160b18091a981b031914061a8a1848493ba81b041403143b998b391b381b3b25343b1))).map Grid.toRows)
private def box27823_9_gram16_run0 : Option (Grid 12) := box27823_9_gram16_run0Rows.map Grid.ofRows
private theorem box27823_9_gram16_run0_eq : (box27823_9_gram15_left.bind (run row27823Orientation.signs 22 0x913090a49083a062a2b160b18091a981b031914061a8a1848493ba81b041403143b998b391b381b3b25343b1)) = box27823_9_gram16_run0 := by decide +kernel

private theorem box27823_9_gram16_run : box27823_9_gram15_left.bind (run row27823Orientation.signs 22 0x913090a49083a062a2b160b18091a981b031914061a8a1848493ba81b041403143b998b391b381b3b25343b1) = box27823_9_gram16_run0 :=
  box27823_9_gram16_run0_eq

def box27823_9_gram16 : Tree 12 := .close 22 0x913090a49083a062a2b160b18091a981b031914061a8a1848493ba81b041403143b998b391b381b3b25343b1
private theorem box27823_9_gram16_checked : box27823_9_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram16_run (by decide +kernel)

private def box27823_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram15_right.bind (run row27823Orientation.signs 23 0x90b880b4b0a490a480a4a0948493a062a2b160b1ba81a981ba2121b091b861a8a18498b381b3b493b25353b1b031))).map Grid.toRows)
private def box27823_9_gram17_run0 : Option (Grid 12) := box27823_9_gram17_run0Rows.map Grid.ofRows
private theorem box27823_9_gram17_run0_eq : (box27823_9_gram15_right.bind (run row27823Orientation.signs 23 0x90b880b4b0a490a480a4a0948493a062a2b160b1ba81a981ba2121b091b861a8a18498b381b3b493b25353b1b031)) = box27823_9_gram17_run0 := by decide +kernel

private theorem box27823_9_gram17_run : box27823_9_gram15_right.bind (run row27823Orientation.signs 23 0x90b880b4b0a490a480a4a0948493a062a2b160b1ba81a981ba2121b091b861a8a18498b381b3b493b25353b1b031) = box27823_9_gram17_run0 :=
  box27823_9_gram17_run0_eq

def box27823_9_gram17 : Tree 12 := .close 23 0x90b880b4b0a490a480a4a0948493a062a2b160b1ba81a981ba2121b091b861a8a18498b381b3b493b25353b1b031
private theorem box27823_9_gram17_checked : box27823_9_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram17_run (by decide +kernel)

def box27823_9_gram15 : Tree 12 := .split 6 0xa186618464a821b5849343b1 3 11 (-108064691271042) box27823_9_gram16 box27823_9_gram17
private theorem box27823_9_gram15_checked : box27823_9_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram15_run box27823_9_gram15_left_eq box27823_9_gram15_right_eq box27823_9_gram16_checked box27823_9_gram17_checked

private def box27823_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram14_right.bind (run row27823Orientation.signs 30 0x913090a49083a062a2b080a4a0949083a0628091a2b0a094a062a2b1a98160b4a18440312150a1b864a891b3b493849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_9_gram18_run0 : Option (Grid 12) := box27823_9_gram18_run0Rows.map Grid.ofRows
private theorem box27823_9_gram18_run0_eq : (box27823_9_gram14_right.bind (run row27823Orientation.signs 30 0x913090a49083a062a2b080a4a0949083a0628091a2b0a094a062a2b1a98160b4a18440312150a1b864a891b3b493849384b143b150b1ba81b041b031)) = box27823_9_gram18_run0 := by decide +kernel

private theorem box27823_9_gram18_run : box27823_9_gram14_right.bind (run row27823Orientation.signs 30 0x913090a49083a062a2b080a4a0949083a0628091a2b0a094a062a2b1a98160b4a18440312150a1b864a891b3b493849384b143b150b1ba81b041b031) = box27823_9_gram18_run0 :=
  box27823_9_gram18_run0_eq

def box27823_9_gram18 : Tree 12 := .close 30 0x913090a49083a062a2b080a4a0949083a0628091a2b0a094a062a2b1a98160b4a18440312150a1b864a891b3b493849384b143b150b1ba81b041b031
private theorem box27823_9_gram18_checked : box27823_9_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram18_run (by decide +kernel)

def box27823_9_gram14 : Tree 12 := .split 1 0x98b3 1 11 (83325377665997) box27823_9_gram15 box27823_9_gram18
private theorem box27823_9_gram14_checked : box27823_9_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram14_run box27823_9_gram14_left_eq box27823_9_gram14_right_eq box27823_9_gram15_checked box27823_9_gram18_checked

def box27823_9_gram12 : Tree 12 := .split 3 0x61b884b1b041 3 11 (-117481056205389) box27823_9_gram13 box27823_9_gram14
private theorem box27823_9_gram12_checked : box27823_9_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram12_run box27823_9_gram12_left_eq box27823_9_gram12_right_eq box27823_9_gram13_checked box27823_9_gram14_checked

def box27823_9_gram4 : Tree 12 := .split 0 0x0 1 11 (67229561245822) box27823_9_gram5 box27823_9_gram12
private theorem box27823_9_gram4_checked : box27823_9_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram4_run box27823_9_gram4_left_eq box27823_9_gram4_right_eq box27823_9_gram5_checked box27823_9_gram12_checked

def box27823_9_gram2 : Tree 12 := .split 0 0x0 3 11 (-136313786074084) box27823_9_gram3 box27823_9_gram4
private theorem box27823_9_gram2_checked : box27823_9_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram2_run box27823_9_gram2_left_eq box27823_9_gram2_right_eq box27823_9_gram3_checked box27823_9_gram4_checked

private def box27823_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2b060b4a094b493a062a981a281b0319140b31060b4b184a18498b3b03140312150b310a1b864a8b4938493b193914398b184b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_9_gram19_run0 : Option (Grid 12) := box27823_9_gram19_run0Rows.map Grid.ofRows
private theorem box27823_9_gram19_run0_eq : (box27823_9_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2b060b4a094b493a062a981a281b0319140b31060b4b184a18498b3b03140312150b310a1b864a8b4938493b193914398b184b143b150b1ba81b041b031)) = box27823_9_gram19_run0 := by decide +kernel

private theorem box27823_9_gram19_run : box27823_9_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2b060b4a094b493a062a981a281b0319140b31060b4b184a18498b3b03140312150b310a1b864a8b4938493b193914398b184b143b150b1ba81b041b031) = box27823_9_gram19_run0 :=
  box27823_9_gram19_run0_eq

def box27823_9_gram19 : Tree 12 := .close 32 0xa062a2b060b4a094b493a062a981a281b0319140b31060b4b184a18498b3b03140312150b310a1b864a8b4938493b193914398b184b143b150b1ba81b041b031
private theorem box27823_9_gram19_checked : box27823_9_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram19_run (by decide +kernel)

def box27823_9_gram1 : Tree 12 := .split 1 0xb253 1 11 (99421194086173) box27823_9_gram2 box27823_9_gram19
theorem box27823_9_gram1_checked : box27823_9_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram1_run box27823_9_gram1_left_eq box27823_9_gram1_right_eq box27823_9_gram2_checked box27823_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
