module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box07.Bounds

/-! # Gram checks for row 27823 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram0_left.bind (run row27823Orientation.signs 5 0x43b973b8b183b753b253))).map Grid.toRows)
private def box27823_7_gram1_run0 : Option (Grid 12) := box27823_7_gram1_run0Rows.map Grid.ofRows
private theorem box27823_7_gram1_run0_eq : (box27823_7_gram0_left.bind (run row27823Orientation.signs 5 0x43b973b8b183b753b253)) = box27823_7_gram1_run0 := by decide +kernel

private theorem box27823_7_gram1_run : box27823_7_gram0_left.bind (run row27823Orientation.signs 5 0x43b973b8b183b753b253) = box27823_7_gram1_run0 :=
  box27823_7_gram1_run0_eq

private def box27823_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram1_run0 0 0 1 11 (96825438696207) false).map Grid.toRows)
private def box27823_7_gram1_left : Option (Grid 12) := box27823_7_gram1_leftRows.map Grid.ofRows
private theorem box27823_7_gram1_left_eq : splitChild? row27823Orientation.signs box27823_7_gram1_run0 0 0 1 11 (96825438696207) false = box27823_7_gram1_left := by decide +kernel

private def box27823_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram1_run0 0 0 1 11 (96825438696207) true).map Grid.toRows)
private def box27823_7_gram1_right : Option (Grid 12) := box27823_7_gram1_rightRows.map Grid.ofRows
private theorem box27823_7_gram1_right_eq : splitChild? row27823Orientation.signs box27823_7_gram1_run0 0 0 1 11 (96825438696207) true = box27823_7_gram1_right := by decide +kernel

private theorem box27823_7_gram2_run : box27823_7_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_7_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_7_gram1_left

private def box27823_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram1_left 0 0 3 11 (-138756986243494) false).map Grid.toRows)
private def box27823_7_gram2_left : Option (Grid 12) := box27823_7_gram2_leftRows.map Grid.ofRows
private theorem box27823_7_gram2_left_eq : splitChild? row27823Orientation.signs box27823_7_gram1_left 0 0 3 11 (-138756986243494) false = box27823_7_gram2_left := by decide +kernel

private def box27823_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram1_left 0 0 3 11 (-138756986243494) true).map Grid.toRows)
private def box27823_7_gram2_right : Option (Grid 12) := box27823_7_gram2_rightRows.map Grid.ofRows
private theorem box27823_7_gram2_right_eq : splitChild? row27823Orientation.signs box27823_7_gram1_left 0 0 3 11 (-138756986243494) true = box27823_7_gram2_right := by decide +kernel

private def box27823_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b493b083ba72b35242a774935273b07380739753b25353b232b973b8a2b792b6b783b253925353b2b35242312130421032b9925353b2403143b997b873b892b632b598b3b753b25343b1))).map Grid.toRows)
private def box27823_7_gram3_run0 : Option (Grid 12) := box27823_7_gram3_run0Rows.map Grid.ofRows
private theorem box27823_7_gram3_run0_eq : (box27823_7_gram2_left.bind (run row27823Orientation.signs 32 0xb42042a7a2b4b493b083ba72b35242a774935273b07380739753b25353b232b973b8a2b792b6b783b253925353b2b35242312130421032b9925353b2403143b997b873b892b632b598b3b753b25343b1)) = box27823_7_gram3_run0 := by decide +kernel

private def box27823_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram3_run0.bind (run row27823Orientation.signs 8 0xb42042a7a2b4b493b083ba72b35242a7))).map Grid.toRows)
private def box27823_7_gram3_run32 : Option (Grid 12) := box27823_7_gram3_run32Rows.map Grid.ofRows
private theorem box27823_7_gram3_run32_eq : (box27823_7_gram3_run0.bind (run row27823Orientation.signs 8 0xb42042a7a2b4b493b083ba72b35242a7)) = box27823_7_gram3_run32 := by decide +kernel

private theorem box27823_7_gram3_run : box27823_7_gram2_left.bind (run row27823Orientation.signs 40 0xb42042a7a2b4b493b083ba72b35242a774935273b07380739753b25353b232b973b8a2b792b6b783b253925353b2b35242312130421032b9925353b2403143b997b873b892b632b598b3b753b25343b1) = box27823_7_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0xb42042a7a2b4b493b083ba72b35242a774935273b07380739753b25353b232b973b8a2b792b6b783b253925353b2b35242312130421032b9925353b2403143b997b873b892b632b598b3b753b25343b1 box27823_7_gram3_run0_eq (box27823_7_gram3_run32_eq)

def box27823_7_gram3 : Tree 12 := .close 40 0xb42042a7a2b4b493b083ba72b35242a774935273b07380739753b25353b232b973b8a2b792b6b783b253925353b2b35242312130421032b9925353b2403143b997b873b892b632b598b3b753b25343b1
private theorem box27823_7_gram3_checked : box27823_7_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram3_run (by decide +kernel)

private theorem box27823_7_gram4_run : box27823_7_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_7_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_7_gram2_right

private def box27823_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram2_right 0 0 1 11 (63785461003968) false).map Grid.toRows)
private def box27823_7_gram4_left : Option (Grid 12) := box27823_7_gram4_leftRows.map Grid.ofRows
private theorem box27823_7_gram4_left_eq : splitChild? row27823Orientation.signs box27823_7_gram2_right 0 0 1 11 (63785461003968) false = box27823_7_gram4_left := by decide +kernel

private def box27823_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram2_right 0 0 1 11 (63785461003968) true).map Grid.toRows)
private def box27823_7_gram4_right : Option (Grid 12) := box27823_7_gram4_rightRows.map Grid.ofRows
private theorem box27823_7_gram4_right_eq : splitChild? row27823Orientation.signs box27823_7_gram2_right 0 0 1 11 (63785461003968) true = box27823_7_gram4_right := by decide +kernel

private def box27823_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5))).map Grid.toRows)
private def box27823_7_gram5_run0 : Option (Grid 12) := box27823_7_gram5_run0Rows.map Grid.ofRows
private theorem box27823_7_gram5_run0_eq : (box27823_7_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5)) = box27823_7_gram5_run0 := by decide +kernel

private theorem box27823_7_gram5_run : box27823_7_gram4_left.bind (run row27823Orientation.signs 2 0x502121b5) = box27823_7_gram5_run0 :=
  box27823_7_gram5_run0_eq

private def box27823_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram5_run0 0 0 3 11 (-119155255448375) false).map Grid.toRows)
private def box27823_7_gram5_left : Option (Grid 12) := box27823_7_gram5_leftRows.map Grid.ofRows
private theorem box27823_7_gram5_left_eq : splitChild? row27823Orientation.signs box27823_7_gram5_run0 0 0 3 11 (-119155255448375) false = box27823_7_gram5_left := by decide +kernel

private def box27823_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram5_run0 0 0 3 11 (-119155255448375) true).map Grid.toRows)
private def box27823_7_gram5_right : Option (Grid 12) := box27823_7_gram5_rightRows.map Grid.ofRows
private theorem box27823_7_gram5_right_eq : splitChild? row27823Orientation.signs box27823_7_gram5_run0 0 0 3 11 (-119155255448375) true = box27823_7_gram5_right := by decide +kernel

private def box27823_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram5_left.bind (run row27823Orientation.signs 3 0x63b943b998b3))).map Grid.toRows)
private def box27823_7_gram6_run0 : Option (Grid 12) := box27823_7_gram6_run0Rows.map Grid.ofRows
private theorem box27823_7_gram6_run0_eq : (box27823_7_gram5_left.bind (run row27823Orientation.signs 3 0x63b943b998b3)) = box27823_7_gram6_run0 := by decide +kernel

private theorem box27823_7_gram6_run : box27823_7_gram5_left.bind (run row27823Orientation.signs 3 0x63b943b998b3) = box27823_7_gram6_run0 :=
  box27823_7_gram6_run0_eq

private def box27823_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram6_run0 0 0 1 11 (47265472157848) false).map Grid.toRows)
private def box27823_7_gram6_left : Option (Grid 12) := box27823_7_gram6_leftRows.map Grid.ofRows
private theorem box27823_7_gram6_left_eq : splitChild? row27823Orientation.signs box27823_7_gram6_run0 0 0 1 11 (47265472157848) false = box27823_7_gram6_left := by decide +kernel

private def box27823_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram6_run0 0 0 1 11 (47265472157848) true).map Grid.toRows)
private def box27823_7_gram6_right : Option (Grid 12) := box27823_7_gram6_rightRows.map Grid.ofRows
private theorem box27823_7_gram6_right_eq : splitChild? row27823Orientation.signs box27823_7_gram6_run0 0 0 1 11 (47265472157848) true = box27823_7_gram6_right := by decide +kernel

private def box27823_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram6_left.bind (run row27823Orientation.signs 24 0xb2a1ba61ba5161a861b5a18461b3819365b252b1b25121b0a19491b3b251b051502121b091b8849384b143b1b251b031))).map Grid.toRows)
private def box27823_7_gram7_run0 : Option (Grid 12) := box27823_7_gram7_run0Rows.map Grid.ofRows
private theorem box27823_7_gram7_run0_eq : (box27823_7_gram6_left.bind (run row27823Orientation.signs 24 0xb2a1ba61ba5161a861b5a18461b3819365b252b1b25121b0a19491b3b251b051502121b091b8849384b143b1b251b031)) = box27823_7_gram7_run0 := by decide +kernel

private theorem box27823_7_gram7_run : box27823_7_gram6_left.bind (run row27823Orientation.signs 24 0xb2a1ba61ba5161a861b5a18461b3819365b252b1b25121b0a19491b3b251b051502121b091b8849384b143b1b251b031) = box27823_7_gram7_run0 :=
  box27823_7_gram7_run0_eq

def box27823_7_gram7 : Tree 12 := .close 24 0xb2a1ba61ba5161a861b5a18461b3819365b252b1b25121b0a19491b3b251b051502121b091b8849384b143b1b251b031
private theorem box27823_7_gram7_checked : box27823_7_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram7_run (by decide +kernel)

private def box27823_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031))).map Grid.toRows)
private def box27823_7_gram8_run0 : Option (Grid 12) := box27823_7_gram8_run0Rows.map Grid.ofRows
private theorem box27823_7_gram8_run0_eq : (box27823_7_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031)) = box27823_7_gram8_run0 := by decide +kernel

private theorem box27823_7_gram8_run : box27823_7_gram6_right.bind (run row27823Orientation.signs 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031) = box27823_7_gram8_run0 :=
  box27823_7_gram8_run0_eq

def box27823_7_gram8 : Tree 12 := .close 19 0xa094a062a2b1a981a184a18660b46184b041403164a891b361b3b493849384b143b1ba81b031
private theorem box27823_7_gram8_checked : box27823_7_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram8_run (by decide +kernel)

def box27823_7_gram6 : Tree 12 := .split 3 0x63b943b998b3 1 11 (47265472157848) box27823_7_gram7 box27823_7_gram8
private theorem box27823_7_gram6_checked : box27823_7_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram6_run box27823_7_gram6_left_eq box27823_7_gram6_right_eq box27823_7_gram7_checked box27823_7_gram8_checked

private def box27823_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram5_right.bind (run row27823Orientation.signs 2 0x91b898b3))).map Grid.toRows)
private def box27823_7_gram9_run0 : Option (Grid 12) := box27823_7_gram9_run0Rows.map Grid.ofRows
private theorem box27823_7_gram9_run0_eq : (box27823_7_gram5_right.bind (run row27823Orientation.signs 2 0x91b898b3)) = box27823_7_gram9_run0 := by decide +kernel

private theorem box27823_7_gram9_run : box27823_7_gram5_right.bind (run row27823Orientation.signs 2 0x91b898b3) = box27823_7_gram9_run0 :=
  box27823_7_gram9_run0_eq

private def box27823_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram9_run0 0 0 1 11 (47265472157848) false).map Grid.toRows)
private def box27823_7_gram9_left : Option (Grid 12) := box27823_7_gram9_leftRows.map Grid.ofRows
private theorem box27823_7_gram9_left_eq : splitChild? row27823Orientation.signs box27823_7_gram9_run0 0 0 1 11 (47265472157848) false = box27823_7_gram9_left := by decide +kernel

private def box27823_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram9_run0 0 0 1 11 (47265472157848) true).map Grid.toRows)
private def box27823_7_gram9_right : Option (Grid 12) := box27823_7_gram9_rightRows.map Grid.ofRows
private theorem box27823_7_gram9_right_eq : splitChild? row27823Orientation.signs box27823_7_gram9_run0 0 0 1 11 (47265472157848) true = box27823_7_gram9_right := by decide +kernel

private def box27823_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram9_left.bind (run row27823Orientation.signs 22 0x312032b992b6965365b2b251923121b063205310b2105210321063b921b591b3605232b150b1b251b051b031))).map Grid.toRows)
private def box27823_7_gram10_run0 : Option (Grid 12) := box27823_7_gram10_run0Rows.map Grid.ofRows
private theorem box27823_7_gram10_run0_eq : (box27823_7_gram9_left.bind (run row27823Orientation.signs 22 0x312032b992b6965365b2b251923121b063205310b2105210321063b921b591b3605232b150b1b251b051b031)) = box27823_7_gram10_run0 := by decide +kernel

private theorem box27823_7_gram10_run : box27823_7_gram9_left.bind (run row27823Orientation.signs 22 0x312032b992b6965365b2b251923121b063205310b2105210321063b921b591b3605232b150b1b251b051b031) = box27823_7_gram10_run0 :=
  box27823_7_gram10_run0_eq

def box27823_7_gram10 : Tree 12 := .close 22 0x312032b992b6965365b2b251923121b063205310b2105210321063b921b591b3605232b150b1b251b051b031
private theorem box27823_7_gram10_checked : box27823_7_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram10_run (by decide +kernel)

private def box27823_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram9_right.bind (run row27823Orientation.signs 29 0xa094a953a062a352a5b1a3b160b1a281ba21a82121b0321061a861b5a394a184a19482b1a981a281b25121b08193a19491b3849384b143b1b031))).map Grid.toRows)
private def box27823_7_gram11_run0 : Option (Grid 12) := box27823_7_gram11_run0Rows.map Grid.ofRows
private theorem box27823_7_gram11_run0_eq : (box27823_7_gram9_right.bind (run row27823Orientation.signs 29 0xa094a953a062a352a5b1a3b160b1a281ba21a82121b0321061a861b5a394a184a19482b1a981a281b25121b08193a19491b3849384b143b1b031)) = box27823_7_gram11_run0 := by decide +kernel

private theorem box27823_7_gram11_run : box27823_7_gram9_right.bind (run row27823Orientation.signs 29 0xa094a953a062a352a5b1a3b160b1a281ba21a82121b0321061a861b5a394a184a19482b1a981a281b25121b08193a19491b3849384b143b1b031) = box27823_7_gram11_run0 :=
  box27823_7_gram11_run0_eq

def box27823_7_gram11 : Tree 12 := .close 29 0xa094a953a062a352a5b1a3b160b1a281ba21a82121b0321061a861b5a394a184a19482b1a981a281b25121b08193a19491b3849384b143b1b031
private theorem box27823_7_gram11_checked : box27823_7_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram11_run (by decide +kernel)

def box27823_7_gram9 : Tree 12 := .split 2 0x91b898b3 1 11 (47265472157848) box27823_7_gram10 box27823_7_gram11
private theorem box27823_7_gram9_checked : box27823_7_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram9_run box27823_7_gram9_left_eq box27823_7_gram9_right_eq box27823_7_gram10_checked box27823_7_gram11_checked

def box27823_7_gram5 : Tree 12 := .split 2 0x502121b5 3 11 (-119155255448375) box27823_7_gram6 box27823_7_gram9
private theorem box27823_7_gram5_checked : box27823_7_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram5_run box27823_7_gram5_left_eq box27823_7_gram5_right_eq box27823_7_gram6_checked box27823_7_gram9_checked

private def box27823_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1))).map Grid.toRows)
private def box27823_7_gram12_run0 : Option (Grid 12) := box27823_7_gram12_run0Rows.map Grid.ofRows
private theorem box27823_7_gram12_run0_eq : (box27823_7_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1)) = box27823_7_gram12_run0 := by decide +kernel

private theorem box27823_7_gram12_run : box27823_7_gram4_right.bind (run row27823Orientation.signs 5 0xb041403161b884b143b1) = box27823_7_gram12_run0 :=
  box27823_7_gram12_run0_eq

private def box27823_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram12_run0 0 0 3 11 (-119155255448375) false).map Grid.toRows)
private def box27823_7_gram12_left : Option (Grid 12) := box27823_7_gram12_leftRows.map Grid.ofRows
private theorem box27823_7_gram12_left_eq : splitChild? row27823Orientation.signs box27823_7_gram12_run0 0 0 3 11 (-119155255448375) false = box27823_7_gram12_left := by decide +kernel

private def box27823_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram12_run0 0 0 3 11 (-119155255448375) true).map Grid.toRows)
private def box27823_7_gram12_right : Option (Grid 12) := box27823_7_gram12_rightRows.map Grid.ofRows
private theorem box27823_7_gram12_right_eq : splitChild? row27823Orientation.signs box27823_7_gram12_run0 0 0 3 11 (-119155255448375) true = box27823_7_gram12_right := by decide +kernel

private def box27823_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram12_left.bind (run row27823Orientation.signs 28 0x312032a721a7a394a253a5b1a341534154903210a387a9b4ba84a184b493849350b1b0414031215043b973b871b598b3b75343b150b1b031))).map Grid.toRows)
private def box27823_7_gram13_run0 : Option (Grid 12) := box27823_7_gram13_run0Rows.map Grid.ofRows
private theorem box27823_7_gram13_run0_eq : (box27823_7_gram12_left.bind (run row27823Orientation.signs 28 0x312032a721a7a394a253a5b1a341534154903210a387a9b4ba84a184b493849350b1b0414031215043b973b871b598b3b75343b150b1b031)) = box27823_7_gram13_run0 := by decide +kernel

private theorem box27823_7_gram13_run : box27823_7_gram12_left.bind (run row27823Orientation.signs 28 0x312032a721a7a394a253a5b1a341534154903210a387a9b4ba84a184b493849350b1b0414031215043b973b871b598b3b75343b150b1b031) = box27823_7_gram13_run0 :=
  box27823_7_gram13_run0_eq

def box27823_7_gram13 : Tree 12 := .close 28 0x312032a721a7a394a253a5b1a341534154903210a387a9b4ba84a184b493849350b1b0414031215043b973b871b598b3b75343b150b1b031
private theorem box27823_7_gram13_checked : box27823_7_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram13_run (by decide +kernel)

private def box27823_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3))).map Grid.toRows)
private def box27823_7_gram14_run0 : Option (Grid 12) := box27823_7_gram14_run0Rows.map Grid.ofRows
private theorem box27823_7_gram14_run0_eq : (box27823_7_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3)) = box27823_7_gram14_run0 := by decide +kernel

private theorem box27823_7_gram14_run : box27823_7_gram12_right.bind (run row27823Orientation.signs 6 0xa186618464a8849398b391b3) = box27823_7_gram14_run0 :=
  box27823_7_gram14_run0_eq

private def box27823_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram14_run0 0 0 1 11 (80305449850087) false).map Grid.toRows)
private def box27823_7_gram14_left : Option (Grid 12) := box27823_7_gram14_leftRows.map Grid.ofRows
private theorem box27823_7_gram14_left_eq : splitChild? row27823Orientation.signs box27823_7_gram14_run0 0 0 1 11 (80305449850087) false = box27823_7_gram14_left := by decide +kernel

private def box27823_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram14_run0 0 0 1 11 (80305449850087) true).map Grid.toRows)
private def box27823_7_gram14_right : Option (Grid 12) := box27823_7_gram14_rightRows.map Grid.ofRows
private theorem box27823_7_gram14_right_eq : splitChild? row27823Orientation.signs box27823_7_gram14_run0 0 0 1 11 (80305449850087) true = box27823_7_gram14_right := by decide +kernel

private def box27823_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram14_left.bind (run row27823Orientation.signs 17 0xa253a372a253a394a372a5b1a2b1ba81a981321061a821b5a18481b3849384b143b1))).map Grid.toRows)
private def box27823_7_gram15_run0 : Option (Grid 12) := box27823_7_gram15_run0Rows.map Grid.ofRows
private theorem box27823_7_gram15_run0_eq : (box27823_7_gram14_left.bind (run row27823Orientation.signs 17 0xa253a372a253a394a372a5b1a2b1ba81a981321061a821b5a18481b3849384b143b1)) = box27823_7_gram15_run0 := by decide +kernel

private theorem box27823_7_gram15_run : box27823_7_gram14_left.bind (run row27823Orientation.signs 17 0xa253a372a253a394a372a5b1a2b1ba81a981321061a821b5a18481b3849384b143b1) = box27823_7_gram15_run0 :=
  box27823_7_gram15_run0_eq

private def box27823_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram15_run0 0 0 3 11 (-109354390050816) false).map Grid.toRows)
private def box27823_7_gram15_left : Option (Grid 12) := box27823_7_gram15_leftRows.map Grid.ofRows
private theorem box27823_7_gram15_left_eq : splitChild? row27823Orientation.signs box27823_7_gram15_run0 0 0 3 11 (-109354390050816) false = box27823_7_gram15_left := by decide +kernel

private def box27823_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram15_run0 0 0 3 11 (-109354390050816) true).map Grid.toRows)
private def box27823_7_gram15_right : Option (Grid 12) := box27823_7_gram15_rightRows.map Grid.ofRows
private theorem box27823_7_gram15_right_eq : splitChild? row27823Orientation.signs box27823_7_gram15_run0 0 0 3 11 (-109354390050816) true = box27823_7_gram15_right := by decide +kernel

private def box27823_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram15_left.bind (run row27823Orientation.signs 12 0xa0949083a0628091a981403143b960b498b391b3b493b031))).map Grid.toRows)
private def box27823_7_gram16_run0 : Option (Grid 12) := box27823_7_gram16_run0Rows.map Grid.ofRows
private theorem box27823_7_gram16_run0_eq : (box27823_7_gram15_left.bind (run row27823Orientation.signs 12 0xa0949083a0628091a981403143b960b498b391b3b493b031)) = box27823_7_gram16_run0 := by decide +kernel

private theorem box27823_7_gram16_run : box27823_7_gram15_left.bind (run row27823Orientation.signs 12 0xa0949083a0628091a981403143b960b498b391b3b493b031) = box27823_7_gram16_run0 :=
  box27823_7_gram16_run0_eq

def box27823_7_gram16 : Tree 12 := .close 12 0xa0949083a0628091a981403143b960b498b391b3b493b031
private theorem box27823_7_gram16_checked : box27823_7_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram16_run (by decide +kernel)

private def box27823_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram15_right.bind (run row27823Orientation.signs 15 0x94a0a940a91091b8a094a18498b391b381b39053a06253b160b150b1b031))).map Grid.toRows)
private def box27823_7_gram17_run0 : Option (Grid 12) := box27823_7_gram17_run0Rows.map Grid.ofRows
private theorem box27823_7_gram17_run0_eq : (box27823_7_gram15_right.bind (run row27823Orientation.signs 15 0x94a0a940a91091b8a094a18498b391b381b39053a06253b160b150b1b031)) = box27823_7_gram17_run0 := by decide +kernel

private theorem box27823_7_gram17_run : box27823_7_gram15_right.bind (run row27823Orientation.signs 15 0x94a0a940a91091b8a094a18498b391b381b39053a06253b160b150b1b031) = box27823_7_gram17_run0 :=
  box27823_7_gram17_run0_eq

def box27823_7_gram17 : Tree 12 := .close 15 0x94a0a940a91091b8a094a18498b391b381b39053a06253b160b150b1b031
private theorem box27823_7_gram17_checked : box27823_7_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram17_run (by decide +kernel)

def box27823_7_gram15 : Tree 12 := .split 17 0xa253a372a253a394a372a5b1a2b1ba81a981321061a821b5a18481b3849384b143b1 3 11 (-109354390050816) box27823_7_gram16 box27823_7_gram17
private theorem box27823_7_gram15_checked : box27823_7_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram15_run box27823_7_gram15_left_eq box27823_7_gram15_right_eq box27823_7_gram16_checked box27823_7_gram17_checked

private def box27823_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram14_right.bind (run row27823Orientation.signs 30 0x94a0a94090a4a094a9839083a062a31060b480a4a394a0949083a062a2b18091a981215064a860b4a18491b3b493849384b143b150b1ba81b041b031))).map Grid.toRows)
private def box27823_7_gram18_run0 : Option (Grid 12) := box27823_7_gram18_run0Rows.map Grid.ofRows
private theorem box27823_7_gram18_run0_eq : (box27823_7_gram14_right.bind (run row27823Orientation.signs 30 0x94a0a94090a4a094a9839083a062a31060b480a4a394a0949083a062a2b18091a981215064a860b4a18491b3b493849384b143b150b1ba81b041b031)) = box27823_7_gram18_run0 := by decide +kernel

private theorem box27823_7_gram18_run : box27823_7_gram14_right.bind (run row27823Orientation.signs 30 0x94a0a94090a4a094a9839083a062a31060b480a4a394a0949083a062a2b18091a981215064a860b4a18491b3b493849384b143b150b1ba81b041b031) = box27823_7_gram18_run0 :=
  box27823_7_gram18_run0_eq

def box27823_7_gram18 : Tree 12 := .close 30 0x94a0a94090a4a094a9839083a062a31060b480a4a394a0949083a062a2b18091a981215064a860b4a18491b3b493849384b143b150b1ba81b041b031
private theorem box27823_7_gram18_checked : box27823_7_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram18_run (by decide +kernel)

def box27823_7_gram14 : Tree 12 := .split 6 0xa186618464a8849398b391b3 1 11 (80305449850087) box27823_7_gram15 box27823_7_gram18
private theorem box27823_7_gram14_checked : box27823_7_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram14_run box27823_7_gram14_left_eq box27823_7_gram14_right_eq box27823_7_gram15_checked box27823_7_gram18_checked

def box27823_7_gram12 : Tree 12 := .split 5 0xb041403161b884b143b1 3 11 (-119155255448375) box27823_7_gram13 box27823_7_gram14
private theorem box27823_7_gram12_checked : box27823_7_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram12_run box27823_7_gram12_left_eq box27823_7_gram12_right_eq box27823_7_gram13_checked box27823_7_gram14_checked

def box27823_7_gram4 : Tree 12 := .split 0 0x0 1 11 (63785461003968) box27823_7_gram5 box27823_7_gram12
private theorem box27823_7_gram4_checked : box27823_7_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram4_run box27823_7_gram4_left_eq box27823_7_gram4_right_eq box27823_7_gram5_checked box27823_7_gram12_checked

def box27823_7_gram2 : Tree 12 := .split 0 0x0 3 11 (-138756986243494) box27823_7_gram3 box27823_7_gram4
private theorem box27823_7_gram2_checked : box27823_7_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram2_run box27823_7_gram2_left_eq box27823_7_gram2_right_eq box27823_7_gram3_checked box27823_7_gram4_checked

private def box27823_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram1_right.bind (run row27823Orientation.signs 32 0xa094a062a981a2b060b4a094a18498b3b4938493a06298b1a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a8b1848493914398b143b1ba81b041b031))).map Grid.toRows)
private def box27823_7_gram19_run0 : Option (Grid 12) := box27823_7_gram19_run0Rows.map Grid.ofRows
private theorem box27823_7_gram19_run0_eq : (box27823_7_gram1_right.bind (run row27823Orientation.signs 32 0xa094a062a981a2b060b4a094a18498b3b4938493a06298b1a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a8b1848493914398b143b1ba81b041b031)) = box27823_7_gram19_run0 := by decide +kernel

private def box27823_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram19_run0.bind (run row27823Orientation.signs 6 0xa094a062a981a2b060b4a094))).map Grid.toRows)
private def box27823_7_gram19_run32 : Option (Grid 12) := box27823_7_gram19_run32Rows.map Grid.ofRows
private theorem box27823_7_gram19_run32_eq : (box27823_7_gram19_run0.bind (run row27823Orientation.signs 6 0xa094a062a981a2b060b4a094)) = box27823_7_gram19_run32 := by decide +kernel

private theorem box27823_7_gram19_run : box27823_7_gram1_right.bind (run row27823Orientation.signs 38 0xa094a062a981a2b060b4a094a18498b3b4938493a06298b1a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a8b1848493914398b143b1ba81b041b031) = box27823_7_gram19_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0xa094a062a981a2b060b4a094a18498b3b4938493a06298b1a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a8b1848493914398b143b1ba81b041b031 box27823_7_gram19_run0_eq (box27823_7_gram19_run32_eq)

def box27823_7_gram19 : Tree 12 := .close 38 0xa094a062a981a2b060b4a094a18498b3b4938493a06298b1a981a281b03121509140b31060b4b184a18498b3b49384b150b1b0314031b310a1b864a8b1848493914398b143b1ba81b041b031
private theorem box27823_7_gram19_checked : box27823_7_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram19_run (by decide +kernel)

def box27823_7_gram1 : Tree 12 := .split 5 0x43b973b8b183b753b253 1 11 (96825438696207) box27823_7_gram2 box27823_7_gram19
theorem box27823_7_gram1_checked : box27823_7_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram1_run box27823_7_gram1_left_eq box27823_7_gram1_right_eq box27823_7_gram2_checked box27823_7_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
