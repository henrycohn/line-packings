module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram733_left.bind (run row27686Orientation.signs 8 0x954192304375a974a471547197417031))).map Grid.toRows)
private def box27686_10_gram734_run0 : Option (Grid 12) := box27686_10_gram734_run0Rows.map Grid.ofRows
private theorem box27686_10_gram734_run0_eq : (box27686_10_gram733_left.bind (run row27686Orientation.signs 8 0x954192304375a974a471547197417031)) = box27686_10_gram734_run0 := by decide +kernel

private theorem box27686_10_gram734_run : box27686_10_gram733_left.bind (run row27686Orientation.signs 8 0x954192304375a974a471547197417031) = box27686_10_gram734_run0 :=
  box27686_10_gram734_run0_eq

private def box27686_10_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram734_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram734_left : Option (Grid 12) := box27686_10_gram734_leftRows.map Grid.ofRows
private theorem box27686_10_gram734_left_eq : splitChild? row27686Orientation.signs box27686_10_gram734_run0 0 0 1 10 (135756195730783) false = box27686_10_gram734_left := by decide +kernel

private def box27686_10_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram734_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram734_right : Option (Grid 12) := box27686_10_gram734_rightRows.map Grid.ofRows
private theorem box27686_10_gram734_right_eq : splitChild? row27686Orientation.signs box27686_10_gram734_run0 0 0 1 10 (135756195730783) true = box27686_10_gram734_right := by decide +kernel

private def box27686_10_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram734_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_10_gram735_run0 : Option (Grid 12) := box27686_10_gram735_run0Rows.map Grid.ofRows
private theorem box27686_10_gram735_run0_eq : (box27686_10_gram734_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_10_gram735_run0 := by decide +kernel

private theorem box27686_10_gram735_run : box27686_10_gram734_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_10_gram735_run0 :=
  box27686_10_gram735_run0_eq

private def box27686_10_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram735_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram735_left : Option (Grid 12) := box27686_10_gram735_leftRows.map Grid.ofRows
private theorem box27686_10_gram735_left_eq : splitChild? row27686Orientation.signs box27686_10_gram735_run0 0 0 3 7 (25494626666839) false = box27686_10_gram735_left := by decide +kernel

private def box27686_10_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram735_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram735_right : Option (Grid 12) := box27686_10_gram735_rightRows.map Grid.ofRows
private theorem box27686_10_gram735_right_eq : splitChild? row27686Orientation.signs box27686_10_gram735_run0 0 0 3 7 (25494626666839) true = box27686_10_gram735_right := by decide +kernel

private theorem box27686_10_gram736_run : box27686_10_gram735_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram735_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram735_left

private def box27686_10_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram735_left 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram736_left : Option (Grid 12) := box27686_10_gram736_leftRows.map Grid.ofRows
private theorem box27686_10_gram736_left_eq : splitChild? row27686Orientation.signs box27686_10_gram735_left 0 0 1 7 (-100724403282856) false = box27686_10_gram736_left := by decide +kernel

private def box27686_10_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram735_left 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram736_right : Option (Grid 12) := box27686_10_gram736_rightRows.map Grid.ofRows
private theorem box27686_10_gram736_right_eq : splitChild? row27686Orientation.signs box27686_10_gram735_left 0 0 1 7 (-100724403282856) true = box27686_10_gram736_right := by decide +kernel

private def box27686_10_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram736_left.bind (run row27686Orientation.signs 18 0xa094a0848493a983a07380738091a3414031981087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram737_run0 : Option (Grid 12) := box27686_10_gram737_run0Rows.map Grid.ofRows
private theorem box27686_10_gram737_run0_eq : (box27686_10_gram736_left.bind (run row27686Orientation.signs 18 0xa094a0848493a983a07380738091a3414031981087a380a3a0739143a471a37143717031)) = box27686_10_gram737_run0 := by decide +kernel

private theorem box27686_10_gram737_run : box27686_10_gram736_left.bind (run row27686Orientation.signs 18 0xa094a0848493a983a07380738091a3414031981087a380a3a0739143a471a37143717031) = box27686_10_gram737_run0 :=
  box27686_10_gram737_run0_eq

def box27686_10_gram737 : Tree 12 := .close 18 0xa094a0848493a983a07380738091a3414031981087a380a3a0739143a471a37143717031
private theorem box27686_10_gram737_checked : box27686_10_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram737_run (by decide +kernel)

private def box27686_10_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram736_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9839873809184718741a341a490a940974091748493a9839783a073807398719731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram738_run0 : Option (Grid 12) := box27686_10_gram738_run0Rows.map Grid.ofRows
private theorem box27686_10_gram738_run0_eq : (box27686_10_gram736_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9839873809184718741a341a490a940974091748493a9839783a073807398719731403187a39143a471a37143717031)) = box27686_10_gram738_run0 := by decide +kernel

private theorem box27686_10_gram738_run : box27686_10_gram736_right.bind (run row27686Orientation.signs 27 0xa094a0848493a9839873809184718741a341a490a940974091748493a9839783a073807398719731403187a39143a471a37143717031) = box27686_10_gram738_run0 :=
  box27686_10_gram738_run0_eq

def box27686_10_gram738 : Tree 12 := .close 27 0xa094a0848493a9839873809184718741a341a490a940974091748493a9839783a073807398719731403187a39143a471a37143717031
private theorem box27686_10_gram738_checked : box27686_10_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram738_run (by decide +kernel)

def box27686_10_gram736 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram737 box27686_10_gram738
private theorem box27686_10_gram736_checked : box27686_10_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram735_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram736_run box27686_10_gram736_left_eq box27686_10_gram736_right_eq box27686_10_gram737_checked box27686_10_gram738_checked

private def box27686_10_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram735_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_10_gram739_run0 : Option (Grid 12) := box27686_10_gram739_run0Rows.map Grid.ofRows
private theorem box27686_10_gram739_run0_eq : (box27686_10_gram735_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_10_gram739_run0 := by decide +kernel

private theorem box27686_10_gram739_run : box27686_10_gram735_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_10_gram739_run0 :=
  box27686_10_gram739_run0_eq

private def box27686_10_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram739_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram739_left : Option (Grid 12) := box27686_10_gram739_leftRows.map Grid.ofRows
private theorem box27686_10_gram739_left_eq : splitChild? row27686Orientation.signs box27686_10_gram739_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram739_left := by decide +kernel

private def box27686_10_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram739_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram739_right : Option (Grid 12) := box27686_10_gram739_rightRows.map Grid.ofRows
private theorem box27686_10_gram739_right_eq : splitChild? row27686Orientation.signs box27686_10_gram739_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram739_right := by decide +kernel

private def box27686_10_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram739_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341974087a3a073a471a37143717031))).map Grid.toRows)
private def box27686_10_gram740_run0 : Option (Grid 12) := box27686_10_gram740_run0Rows.map Grid.ofRows
private theorem box27686_10_gram740_run0_eq : (box27686_10_gram739_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341974087a3a073a471a37143717031)) = box27686_10_gram740_run0 := by decide +kernel

private theorem box27686_10_gram740_run : box27686_10_gram739_left.bind (run row27686Orientation.signs 11 0xa094a9839871a341974087a3a073a471a37143717031) = box27686_10_gram740_run0 :=
  box27686_10_gram740_run0_eq

def box27686_10_gram740 : Tree 12 := .close 11 0xa094a9839871a341974087a3a073a471a37143717031
private theorem box27686_10_gram740_checked : box27686_10_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram740_run (by decide +kernel)

private def box27686_10_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram739_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_10_gram741_run0 : Option (Grid 12) := box27686_10_gram741_run0Rows.map Grid.ofRows
private theorem box27686_10_gram741_run0_eq : (box27686_10_gram739_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031)) = box27686_10_gram741_run0 := by decide +kernel

private theorem box27686_10_gram741_run : box27686_10_gram739_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031) = box27686_10_gram741_run0 :=
  box27686_10_gram741_run0_eq

def box27686_10_gram741 : Tree 12 := .close 16 0xa094a0848493a9839873a07380739871a3414031974087a3a471a37143717031
private theorem box27686_10_gram741_checked : box27686_10_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram741_run (by decide +kernel)

def box27686_10_gram739 : Tree 12 := .split 4 0x9731403191434371 1 7 (-100724403282856) box27686_10_gram740 box27686_10_gram741
private theorem box27686_10_gram739_checked : box27686_10_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram735_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram739_run box27686_10_gram739_left_eq box27686_10_gram739_right_eq box27686_10_gram740_checked box27686_10_gram741_checked

def box27686_10_gram735 : Tree 12 := .split 3 0xa051507375a1 3 7 (25494626666839) box27686_10_gram736 box27686_10_gram739
private theorem box27686_10_gram735_checked : box27686_10_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram735_run box27686_10_gram735_left_eq box27686_10_gram735_right_eq box27686_10_gram736_checked box27686_10_gram739_checked

private def box27686_10_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram734_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_10_gram742_run0 : Option (Grid 12) := box27686_10_gram742_run0Rows.map Grid.ofRows
private theorem box27686_10_gram742_run0_eq : (box27686_10_gram734_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_10_gram742_run0 := by decide +kernel

private theorem box27686_10_gram742_run : box27686_10_gram734_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_10_gram742_run0 :=
  box27686_10_gram742_run0_eq

private def box27686_10_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram742_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram742_left : Option (Grid 12) := box27686_10_gram742_leftRows.map Grid.ofRows
private theorem box27686_10_gram742_left_eq : splitChild? row27686Orientation.signs box27686_10_gram742_run0 0 0 3 7 (25494626666839) false = box27686_10_gram742_left := by decide +kernel

private def box27686_10_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram742_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram742_right : Option (Grid 12) := box27686_10_gram742_rightRows.map Grid.ofRows
private theorem box27686_10_gram742_right_eq : splitChild? row27686Orientation.signs box27686_10_gram742_run0 0 0 3 7 (25494626666839) true = box27686_10_gram742_right := by decide +kernel

private def box27686_10_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram742_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_10_gram743_run0 : Option (Grid 12) := box27686_10_gram743_run0Rows.map Grid.ofRows
private theorem box27686_10_gram743_run0_eq : (box27686_10_gram742_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_10_gram743_run0 := by decide +kernel

private theorem box27686_10_gram743_run : box27686_10_gram742_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_10_gram743_run0 :=
  box27686_10_gram743_run0_eq

private def box27686_10_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram743_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram743_left : Option (Grid 12) := box27686_10_gram743_leftRows.map Grid.ofRows
private theorem box27686_10_gram743_left_eq : splitChild? row27686Orientation.signs box27686_10_gram743_run0 0 0 1 10 (147433459880093) false = box27686_10_gram743_left := by decide +kernel

private def box27686_10_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram743_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram743_right : Option (Grid 12) := box27686_10_gram743_rightRows.map Grid.ofRows
private theorem box27686_10_gram743_right_eq : splitChild? row27686Orientation.signs box27686_10_gram743_run0 0 0 1 10 (147433459880093) true = box27686_10_gram743_right := by decide +kernel

private def box27686_10_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram743_left.bind (run row27686Orientation.signs 13 0x8493984084939840849398a38073a94084a787a3a073a341a471))).map Grid.toRows)
private def box27686_10_gram744_run0 : Option (Grid 12) := box27686_10_gram744_run0Rows.map Grid.ofRows
private theorem box27686_10_gram744_run0_eq : (box27686_10_gram743_left.bind (run row27686Orientation.signs 13 0x8493984084939840849398a38073a94084a787a3a073a341a471)) = box27686_10_gram744_run0 := by decide +kernel

private theorem box27686_10_gram744_run : box27686_10_gram743_left.bind (run row27686Orientation.signs 13 0x8493984084939840849398a38073a94084a787a3a073a341a471) = box27686_10_gram744_run0 :=
  box27686_10_gram744_run0_eq

private def box27686_10_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram744_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram744_left : Option (Grid 12) := box27686_10_gram744_leftRows.map Grid.ofRows
private theorem box27686_10_gram744_left_eq : splitChild? row27686Orientation.signs box27686_10_gram744_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram744_left := by decide +kernel

private def box27686_10_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram744_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram744_right : Option (Grid 12) := box27686_10_gram744_rightRows.map Grid.ofRows
private theorem box27686_10_gram744_right_eq : splitChild? row27686Orientation.signs box27686_10_gram744_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram744_right := by decide +kernel

private def box27686_10_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram744_left.bind (run row27686Orientation.signs 15 0xa094a9839873a341a0419840974084a797a387a380a3a471a37143717031))).map Grid.toRows)
private def box27686_10_gram745_run0 : Option (Grid 12) := box27686_10_gram745_run0Rows.map Grid.ofRows
private theorem box27686_10_gram745_run0_eq : (box27686_10_gram744_left.bind (run row27686Orientation.signs 15 0xa094a9839873a341a0419840974084a797a387a380a3a471a37143717031)) = box27686_10_gram745_run0 := by decide +kernel

private theorem box27686_10_gram745_run : box27686_10_gram744_left.bind (run row27686Orientation.signs 15 0xa094a9839873a341a0419840974084a797a387a380a3a471a37143717031) = box27686_10_gram745_run0 :=
  box27686_10_gram745_run0_eq

def box27686_10_gram745 : Tree 12 := .close 15 0xa094a9839873a341a0419840974084a797a387a380a3a471a37143717031
private theorem box27686_10_gram745_checked : box27686_10_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram745_run (by decide +kernel)

private def box27686_10_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram744_right.bind (run row27686Orientation.signs 32 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b794917497a387a392a390a3a9839873a2735273a051a341a04140313270a9409840974084a797a387a380a38493a983a0738073507387a175a1a471a371437170319840))).map Grid.toRows)
private def box27686_10_gram746_run0 : Option (Grid 12) := box27686_10_gram746_run0Rows.map Grid.ofRows
private theorem box27686_10_gram746_run0_eq : (box27686_10_gram744_right.bind (run row27686Orientation.signs 32 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b794917497a387a392a390a3a9839873a2735273a051a341a04140313270a9409840974084a797a387a380a38493a983a0738073507387a175a1a471a371437170319840)) = box27686_10_gram746_run0 := by decide +kernel

private def box27686_10_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram746_run0.bind (run row27686Orientation.signs 32 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b7949174))).map Grid.toRows)
private def box27686_10_gram746_run32 : Option (Grid 12) := box27686_10_gram746_run32Rows.map Grid.ofRows
private theorem box27686_10_gram746_run32_eq : (box27686_10_gram746_run0.bind (run row27686Orientation.signs 32 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b7949174)) = box27686_10_gram746_run32 := by decide +kernel

private def box27686_10_gram746_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram746_run32.bind (run row27686Orientation.signs 2 0xb265b2a3))).map Grid.toRows)
private def box27686_10_gram746_run64 : Option (Grid 12) := box27686_10_gram746_run64Rows.map Grid.ofRows
private theorem box27686_10_gram746_run64_eq : (box27686_10_gram746_run32.bind (run row27686Orientation.signs 2 0xb265b2a3)) = box27686_10_gram746_run64 := by decide +kernel

private theorem box27686_10_gram746_run : box27686_10_gram744_right.bind (run row27686Orientation.signs 66 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b794917497a387a392a390a3a9839873a2735273a051a341a04140313270a9409840974084a797a387a380a38493a983a0738073507387a175a1a471a371437170319840) = box27686_10_gram746_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b794917497a387a392a390a3a9839873a2735273a051a341a04140313270a9409840974084a797a387a380a38493a983a0738073507387a175a1a471a371437170319840 box27686_10_gram746_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b7949174 box27686_10_gram746_run32_eq (box27686_10_gram746_run64_eq))

def box27686_10_gram746 : Tree 12 := .close 66 0xb265b2a3ba73b573a2735273b732b78132a0b398b198b265b794a09498a390a38793b193a98397839873b573a273b792a091a34192a0a490a94097409140b398b794917497a387a392a390a3a9839873a2735273a051a341a04140313270a9409840974084a797a387a380a38493a983a0738073507387a175a1a471a371437170319840
private theorem box27686_10_gram746_checked : box27686_10_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram746_run (by decide +kernel)

def box27686_10_gram744 : Tree 12 := .split 13 0x8493984084939840849398a38073a94084a787a3a073a341a471 1 7 (-100724403282856) box27686_10_gram745 box27686_10_gram746
private theorem box27686_10_gram744_checked : box27686_10_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram744_run box27686_10_gram744_left_eq box27686_10_gram744_right_eq box27686_10_gram745_checked box27686_10_gram746_checked

private def box27686_10_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram743_right.bind (run row27686Orientation.signs 8 0x98a397a387a3a341a940a073a471a341))).map Grid.toRows)
private def box27686_10_gram747_run0 : Option (Grid 12) := box27686_10_gram747_run0Rows.map Grid.ofRows
private theorem box27686_10_gram747_run0_eq : (box27686_10_gram743_right.bind (run row27686Orientation.signs 8 0x98a397a387a3a341a940a073a471a341)) = box27686_10_gram747_run0 := by decide +kernel

private theorem box27686_10_gram747_run : box27686_10_gram743_right.bind (run row27686Orientation.signs 8 0x98a397a387a3a341a940a073a471a341) = box27686_10_gram747_run0 :=
  box27686_10_gram747_run0_eq

private def box27686_10_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram747_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram747_left : Option (Grid 12) := box27686_10_gram747_leftRows.map Grid.ofRows
private theorem box27686_10_gram747_left_eq : splitChild? row27686Orientation.signs box27686_10_gram747_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram747_left := by decide +kernel

private def box27686_10_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram747_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram747_right : Option (Grid 12) := box27686_10_gram747_rightRows.map Grid.ofRows
private theorem box27686_10_gram747_right_eq : splitChild? row27686Orientation.signs box27686_10_gram747_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram747_right := by decide +kernel

private def box27686_10_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram747_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5b7949873a621a9409740917497a387a392a390a38793a983a27352732173a051a341a04140313270a9409740981061a5a67580735073914375a1a47143717031))).map Grid.toRows)
private def box27686_10_gram748_run0 : Option (Grid 12) := box27686_10_gram748_run0Rows.map Grid.ofRows
private theorem box27686_10_gram748_run0_eq : (box27686_10_gram747_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5b7949873a621a9409740917497a387a392a390a38793a983a27352732173a051a341a04140313270a9409740981061a5a67580735073914375a1a47143717031)) = box27686_10_gram748_run0 := by decide +kernel

private def box27686_10_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram748_run0.bind (run row27686Orientation.signs 15 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5))).map Grid.toRows)
private def box27686_10_gram748_run32 : Option (Grid 12) := box27686_10_gram748_run32Rows.map Grid.ofRows
private theorem box27686_10_gram748_run32_eq : (box27686_10_gram748_run0.bind (run row27686Orientation.signs 15 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5)) = box27686_10_gram748_run32 := by decide +kernel

private theorem box27686_10_gram748_run : box27686_10_gram747_left.bind (run row27686Orientation.signs 47 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5b7949873a621a9409740917497a387a392a390a38793a983a27352732173a051a341a04140313270a9409740981061a5a67580735073914375a1a47143717031) = box27686_10_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5b7949873a621a9409740917497a387a392a390a38793a983a27352732173a051a341a04140313270a9409740981061a5a67580735073914375a1a47143717031 box27686_10_gram748_run0_eq (box27686_10_gram748_run32_eq)

def box27686_10_gram748 : Tree 12 := .close 47 0x21b6b1a561a5b265b2a3b193b573b792ba32a62192a032a0b3a9b39861a5b7949873a621a9409740917497a387a392a390a38793a983a27352732173a051a341a04140313270a9409740981061a5a67580735073914375a1a47143717031
private theorem box27686_10_gram748_checked : box27686_10_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram748_run (by decide +kernel)

private def box27686_10_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram747_right.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621a9409740914061a592a390a38793a983a621a9409840974087a38493a2732173a07384715371a051a3414031327084a761a5a6758073507375a1a47143717031))).map Grid.toRows)
private def box27686_10_gram749_run0 : Option (Grid 12) := box27686_10_gram749_run0Rows.map Grid.ofRows
private theorem box27686_10_gram749_run0_eq : (box27686_10_gram747_right.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621a9409740914061a592a390a38793a983a621a9409840974087a38493a2732173a07384715371a051a3414031327084a761a5a6758073507375a1a47143717031)) = box27686_10_gram749_run0 := by decide +kernel

private def box27686_10_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram749_run0.bind (run row27686Orientation.signs 26 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621))).map Grid.toRows)
private def box27686_10_gram749_run32 : Option (Grid 12) := box27686_10_gram749_run32Rows.map Grid.ofRows
private theorem box27686_10_gram749_run32_eq : (box27686_10_gram749_run0.bind (run row27686Orientation.signs 26 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621)) = box27686_10_gram749_run32 := by decide +kernel

private theorem box27686_10_gram749_run : box27686_10_gram747_right.bind (run row27686Orientation.signs 58 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621a9409740914061a592a390a38793a983a621a9409840974087a38493a2732173a07384715371a051a3414031327084a761a5a6758073507375a1a47143717031) = box27686_10_gram749_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621a9409740914061a592a390a38793a983a621a9409840974087a38493a2732173a07384715371a051a3414031327084a761a5a6758073507375a1a47143717031 box27686_10_gram749_run0_eq (box27686_10_gram749_run32_eq)

def box27686_10_gram749 : Tree 12 := .close 58 0x7693967376926372976276919671976192617621632196b896a561a576a29671a651a621862161a5987395738273917376a2a621a9409740914061a592a390a38793a983a621a9409840974087a38493a2732173a07384715371a051a3414031327084a761a5a6758073507375a1a47143717031
private theorem box27686_10_gram749_checked : box27686_10_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram749_run (by decide +kernel)

def box27686_10_gram747 : Tree 12 := .split 8 0x98a397a387a3a341a940a073a471a341 1 7 (-100724403282856) box27686_10_gram748 box27686_10_gram749
private theorem box27686_10_gram747_checked : box27686_10_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram747_run box27686_10_gram747_left_eq box27686_10_gram747_right_eq box27686_10_gram748_checked box27686_10_gram749_checked

def box27686_10_gram743 : Tree 12 := .split 3 0x403143717031 1 10 (147433459880093) box27686_10_gram744 box27686_10_gram747
private theorem box27686_10_gram743_checked : box27686_10_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram743_run box27686_10_gram743_left_eq box27686_10_gram743_right_eq box27686_10_gram744_checked box27686_10_gram747_checked

private def box27686_10_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram742_right.bind (run row27686Orientation.signs 14 0x985395738573974087a39741a3414031917350739143537143717031))).map Grid.toRows)
private def box27686_10_gram750_run0 : Option (Grid 12) := box27686_10_gram750_run0Rows.map Grid.ofRows
private theorem box27686_10_gram750_run0_eq : (box27686_10_gram742_right.bind (run row27686Orientation.signs 14 0x985395738573974087a39741a3414031917350739143537143717031)) = box27686_10_gram750_run0 := by decide +kernel

private theorem box27686_10_gram750_run : box27686_10_gram742_right.bind (run row27686Orientation.signs 14 0x985395738573974087a39741a3414031917350739143537143717031) = box27686_10_gram750_run0 :=
  box27686_10_gram750_run0_eq

private def box27686_10_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram750_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram750_left : Option (Grid 12) := box27686_10_gram750_leftRows.map Grid.ofRows
private theorem box27686_10_gram750_left_eq : splitChild? row27686Orientation.signs box27686_10_gram750_run0 0 0 1 10 (147433459880093) false = box27686_10_gram750_left := by decide +kernel

private def box27686_10_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram750_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram750_right : Option (Grid 12) := box27686_10_gram750_rightRows.map Grid.ofRows
private theorem box27686_10_gram750_right_eq : splitChild? row27686Orientation.signs box27686_10_gram750_run0 0 0 1 10 (147433459880093) true = box27686_10_gram750_right := by decide +kernel

private def box27686_10_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram750_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a94090a3a9839873a273a073a341a490984084a790a387938493a983a940984084a787a380a38493a073a34175a1a471a051))).map Grid.toRows)
private def box27686_10_gram751_run0 : Option (Grid 12) := box27686_10_gram751_run0Rows.map Grid.ofRows
private theorem box27686_10_gram751_run0_eq : (box27686_10_gram750_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a94090a3a9839873a273a073a341a490984084a790a387938493a983a940984084a787a380a38493a073a34175a1a471a051)) = box27686_10_gram751_run0 := by decide +kernel

private def box27686_10_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram751_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a940))).map Grid.toRows)
private def box27686_10_gram751_run32 : Option (Grid 12) := box27686_10_gram751_run32Rows.map Grid.ofRows
private theorem box27686_10_gram751_run32_eq : (box27686_10_gram751_run0.bind (run row27686Orientation.signs 32 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a940)) = box27686_10_gram751_run32 := by decide +kernel

private def box27686_10_gram751_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram751_run32.bind (run row27686Orientation.signs 19 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b794))).map Grid.toRows)
private def box27686_10_gram751_run64 : Option (Grid 12) := box27686_10_gram751_run64Rows.map Grid.ofRows
private theorem box27686_10_gram751_run64_eq : (box27686_10_gram751_run32.bind (run row27686Orientation.signs 19 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b794)) = box27686_10_gram751_run64 := by decide +kernel

private theorem box27686_10_gram751_run : box27686_10_gram750_left.bind (run row27686Orientation.signs 83 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a94090a3a9839873a273a073a341a490984084a790a387938493a983a940984084a787a380a38493a073a34175a1a471a051) = box27686_10_gram751_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a94090a3a9839873a273a073a341a490984084a790a387938493a983a940984084a787a380a38493a073a34175a1a471a051 box27686_10_gram751_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a940 box27686_10_gram751_run32_eq (box27686_10_gram751_run64_eq))

def box27686_10_gram751 : Tree 12 := .close 83 0xa15252b6b2a3ba83b573a27352732173b792a34192a032a0a490a9409740b3a9b39843a7b79497a390a3a9839873a273a073a341403132a0a490a94043a787a390a3a983a273a073a341403132a0a490a940974043a790a3a983a273a073a34132a0a490a94090a3a983a273a073a34132a0a490a94090a3a9839873a273a073a341a490984084a790a387938493a983a940984084a787a380a38493a073a34175a1a471a051
private theorem box27686_10_gram751_checked : box27686_10_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram750_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram751_run (by decide +kernel)

private def box27686_10_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram750_right.bind (run row27686Orientation.signs 32 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a587938493a27321738073637232a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341))).map Grid.toRows)
private def box27686_10_gram752_run0 : Option (Grid 12) := box27686_10_gram752_run0Rows.map Grid.ofRows
private theorem box27686_10_gram752_run0_eq : (box27686_10_gram750_right.bind (run row27686Orientation.signs 32 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a587938493a27321738073637232a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341)) = box27686_10_gram752_run0 := by decide +kernel

private def box27686_10_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram752_run0.bind (run row27686Orientation.signs 30 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a58793))).map Grid.toRows)
private def box27686_10_gram752_run32 : Option (Grid 12) := box27686_10_gram752_run32Rows.map Grid.ofRows
private theorem box27686_10_gram752_run32_eq : (box27686_10_gram752_run0.bind (run row27686Orientation.signs 30 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a58793)) = box27686_10_gram752_run32 := by decide +kernel

private theorem box27686_10_gram752_run : box27686_10_gram750_right.bind (run row27686Orientation.signs 62 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a587938493a27321738073637232a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341) = box27686_10_gram752_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a587938493a27321738073637232a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341 box27686_10_gram752_run0_eq (box27686_10_gram752_run32_eq)

private def box27686_10_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram752_run32 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram752_left : Option (Grid 12) := box27686_10_gram752_leftRows.map Grid.ofRows
private theorem box27686_10_gram752_left_eq : splitChild? row27686Orientation.signs box27686_10_gram752_run32 0 0 1 7 (-100724403282856) false = box27686_10_gram752_left := by decide +kernel

private def box27686_10_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram752_run32 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram752_right : Option (Grid 12) := box27686_10_gram752_rightRows.map Grid.ofRows
private theorem box27686_10_gram752_right_eq : splitChild? row27686Orientation.signs box27686_10_gram752_run32 0 0 1 7 (-100724403282856) true = box27686_10_gram752_right := by decide +kernel

private def box27686_10_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram752_left.bind (run row27686Orientation.signs 32 0x98b696a595a3a983987395735371a341a6218621a940974086b961a587a396a390a3a983a27382732173a07375a19671a471a371637143718261a6517031a6216321))).map Grid.toRows)
private def box27686_10_gram753_run0 : Option (Grid 12) := box27686_10_gram753_run0Rows.map Grid.ofRows
private theorem box27686_10_gram753_run0_eq : (box27686_10_gram752_left.bind (run row27686Orientation.signs 32 0x98b696a595a3a983987395735371a341a6218621a940974086b961a587a396a390a3a983a27382732173a07375a19671a471a371637143718261a6517031a6216321)) = box27686_10_gram753_run0 := by decide +kernel

private def box27686_10_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram753_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_10_gram753_run32 : Option (Grid 12) := box27686_10_gram753_run32Rows.map Grid.ofRows
private theorem box27686_10_gram753_run32_eq : (box27686_10_gram753_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_10_gram753_run32 := by decide +kernel

private theorem box27686_10_gram753_run : box27686_10_gram752_left.bind (run row27686Orientation.signs 33 0x98b696a595a3a983987395735371a341a6218621a940974086b961a587a396a390a3a983a27382732173a07375a19671a471a371637143718261a6517031a6216321) = box27686_10_gram753_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696a595a3a983987395735371a341a6218621a940974086b961a587a396a390a3a983a27382732173a07375a19671a471a371637143718261a6517031a6216321 box27686_10_gram753_run0_eq (box27686_10_gram753_run32_eq)

def box27686_10_gram753 : Tree 12 := .close 33 0x98b696a595a3a983987395735371a341a6218621a940974086b961a587a396a390a3a983a27382732173a07375a19671a471a371637143718261a6517031a6216321
private theorem box27686_10_gram753_checked : box27686_10_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram753_run (by decide +kernel)

private def box27686_10_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram752_right.bind (run row27686Orientation.signs 28 0x63a996b898b6a98398739671a3418621762163213270a9409740914086b996a390a3a98391439671a471a371637143718261a65170316321))).map Grid.toRows)
private def box27686_10_gram754_run0 : Option (Grid 12) := box27686_10_gram754_run0Rows.map Grid.ofRows
private theorem box27686_10_gram754_run0_eq : (box27686_10_gram752_right.bind (run row27686Orientation.signs 28 0x63a996b898b6a98398739671a3418621762163213270a9409740914086b996a390a3a98391439671a471a371637143718261a65170316321)) = box27686_10_gram754_run0 := by decide +kernel

private theorem box27686_10_gram754_run : box27686_10_gram752_right.bind (run row27686Orientation.signs 28 0x63a996b898b6a98398739671a3418621762163213270a9409740914086b996a390a3a98391439671a471a371637143718261a65170316321) = box27686_10_gram754_run0 :=
  box27686_10_gram754_run0_eq

def box27686_10_gram754 : Tree 12 := .close 28 0x63a996b898b6a98398739671a3418621762163213270a9409740914086b996a390a3a98391439671a471a371637143718261a65170316321
private theorem box27686_10_gram754_checked : box27686_10_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram752_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram754_run (by decide +kernel)

def box27686_10_gram752 : Tree 12 := .split 62 0x61a5217376a2a651a62132a061a5a2732173a651a62132a061a5a273a62132a061a5a2732173a62132a061a5a2738273a62132a0984084a761a587938493a27321738073637232a0984084a787938493a27332a098408493a273807332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341 1 7 (-100724403282856) box27686_10_gram753 box27686_10_gram754
private theorem box27686_10_gram752_checked : box27686_10_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram750_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram752_run box27686_10_gram752_left_eq box27686_10_gram752_right_eq box27686_10_gram753_checked box27686_10_gram754_checked

def box27686_10_gram750 : Tree 12 := .split 14 0x985395738573974087a39741a3414031917350739143537143717031 1 10 (147433459880093) box27686_10_gram751 box27686_10_gram752
private theorem box27686_10_gram750_checked : box27686_10_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram750_run box27686_10_gram750_left_eq box27686_10_gram750_right_eq box27686_10_gram751_checked box27686_10_gram752_checked

def box27686_10_gram742 : Tree 12 := .split 1 0x75a1 3 7 (25494626666839) box27686_10_gram743 box27686_10_gram750
private theorem box27686_10_gram742_checked : box27686_10_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram734_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram742_run box27686_10_gram742_left_eq box27686_10_gram742_right_eq box27686_10_gram743_checked box27686_10_gram750_checked

def box27686_10_gram734 : Tree 12 := .split 8 0x954192304375a974a471547197417031 1 10 (135756195730783) box27686_10_gram735 box27686_10_gram742
theorem box27686_10_gram734_checked : box27686_10_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram734_run box27686_10_gram734_left_eq box27686_10_gram734_right_eq box27686_10_gram735_checked box27686_10_gram742_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
