module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram732_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371))).map Grid.toRows)
private def box27686_26_gram733_run0 : Option (Grid 12) := box27686_26_gram733_run0Rows.map Grid.ofRows
private theorem box27686_26_gram733_run0_eq : (box27686_26_gram732_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371)) = box27686_26_gram733_run0 := by decide +kernel

private theorem box27686_26_gram733_run : box27686_26_gram732_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371) = box27686_26_gram733_run0 :=
  box27686_26_gram733_run0_eq

private def box27686_26_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram733_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram733_left : Option (Grid 12) := box27686_26_gram733_leftRows.map Grid.ofRows
private theorem box27686_26_gram733_left_eq : splitChild? row27686Orientation.signs box27686_26_gram733_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram733_left := by decide +kernel

private def box27686_26_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram733_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram733_right : Option (Grid 12) := box27686_26_gram733_rightRows.map Grid.ofRows
private theorem box27686_26_gram733_right_eq : splitChild? row27686Orientation.signs box27686_26_gram733_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram733_right := by decide +kernel

private def box27686_26_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram733_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031))).map Grid.toRows)
private def box27686_26_gram734_run0 : Option (Grid 12) := box27686_26_gram734_run0Rows.map Grid.ofRows
private theorem box27686_26_gram734_run0_eq : (box27686_26_gram733_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031)) = box27686_26_gram734_run0 := by decide +kernel

private theorem box27686_26_gram734_run : box27686_26_gram733_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031) = box27686_26_gram734_run0 :=
  box27686_26_gram734_run0_eq

private def box27686_26_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram734_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram734_left : Option (Grid 12) := box27686_26_gram734_leftRows.map Grid.ofRows
private theorem box27686_26_gram734_left_eq : splitChild? row27686Orientation.signs box27686_26_gram734_run0 0 0 1 10 (151863933498162) false = box27686_26_gram734_left := by decide +kernel

private def box27686_26_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram734_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram734_right : Option (Grid 12) := box27686_26_gram734_rightRows.map Grid.ofRows
private theorem box27686_26_gram734_right_eq : splitChild? row27686Orientation.signs box27686_26_gram734_run0 0 0 1 10 (151863933498162) true = box27686_26_gram734_right := by decide +kernel

private def box27686_26_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram734_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_26_gram735_run0 : Option (Grid 12) := box27686_26_gram735_run0Rows.map Grid.ofRows
private theorem box27686_26_gram735_run0_eq : (box27686_26_gram734_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_26_gram735_run0 := by decide +kernel

private theorem box27686_26_gram735_run : box27686_26_gram734_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_26_gram735_run0 :=
  box27686_26_gram735_run0_eq

private def box27686_26_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram735_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram735_left : Option (Grid 12) := box27686_26_gram735_leftRows.map Grid.ofRows
private theorem box27686_26_gram735_left_eq : splitChild? row27686Orientation.signs box27686_26_gram735_run0 0 0 3 7 (2419439949055) false = box27686_26_gram735_left := by decide +kernel

private def box27686_26_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram735_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram735_right : Option (Grid 12) := box27686_26_gram735_rightRows.map Grid.ofRows
private theorem box27686_26_gram735_right_eq : splitChild? row27686Orientation.signs box27686_26_gram735_run0 0 0 3 7 (2419439949055) true = box27686_26_gram735_right := by decide +kernel

private def box27686_26_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram735_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b3a9a9b8b397ba73b732b265b573b7a8b3988793ba81b781a9409740b1988793b19398739173817390739740b39887a38793a98398735273a0739073a34140313270974087a39073537143717031))).map Grid.toRows)
private def box27686_26_gram736_run0 : Option (Grid 12) := box27686_26_gram736_run0Rows.map Grid.ofRows
private theorem box27686_26_gram736_run0_eq : (box27686_26_gram735_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b3a9a9b8b397ba73b732b265b573b7a8b3988793ba81b781a9409740b1988793b19398739173817390739740b39887a38793a98398735273a0739073a34140313270974087a39073537143717031)) = box27686_26_gram736_run0 := by decide +kernel

private def box27686_26_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram736_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b3a9a9b8b397ba73b732b265b573))).map Grid.toRows)
private def box27686_26_gram736_run32 : Option (Grid 12) := box27686_26_gram736_run32Rows.map Grid.ofRows
private theorem box27686_26_gram736_run32_eq : (box27686_26_gram736_run0.bind (run row27686Orientation.signs 10 0x52b6b573b273b3a9a9b8b397ba73b732b265b573)) = box27686_26_gram736_run32 := by decide +kernel

private theorem box27686_26_gram736_run : box27686_26_gram735_left.bind (run row27686Orientation.signs 42 0x52b6b573b273b3a9a9b8b397ba73b732b265b573b7a8b3988793ba81b781a9409740b1988793b19398739173817390739740b39887a38793a98398735273a0739073a34140313270974087a39073537143717031) = box27686_26_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b273b3a9a9b8b397ba73b732b265b573b7a8b3988793ba81b781a9409740b1988793b19398739173817390739740b39887a38793a98398735273a0739073a34140313270974087a39073537143717031 box27686_26_gram736_run0_eq (box27686_26_gram736_run32_eq)

def box27686_26_gram736 : Tree 12 := .close 42 0x52b6b573b273b3a9a9b8b397ba73b732b265b573b7a8b3988793ba81b781a9409740b1988793b19398739173817390739740b39887a38793a98398735273a0739073a34140313270974087a39073537143717031
private theorem box27686_26_gram736_checked : box27686_26_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram736_run (by decide +kernel)

private def box27686_26_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram735_right.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b781b3a9a9b8b7a887938173ba81a9409740b1988793b19398739173817390739740b398879398739073974087a35273a0739073a3415031403132705073537143717031))).map Grid.toRows)
private def box27686_26_gram737_run0 : Option (Grid 12) := box27686_26_gram737_run0Rows.map Grid.ofRows
private theorem box27686_26_gram737_run0_eq : (box27686_26_gram735_right.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b781b3a9a9b8b7a887938173ba81a9409740b1988793b19398739173817390739740b398879398739073974087a35273a0739073a3415031403132705073537143717031)) = box27686_26_gram737_run0 := by decide +kernel

private def box27686_26_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram737_run0.bind (run row27686Orientation.signs 8 0x7052753252b6b265b573b273b781b3a9))).map Grid.toRows)
private def box27686_26_gram737_run32 : Option (Grid 12) := box27686_26_gram737_run32Rows.map Grid.ofRows
private theorem box27686_26_gram737_run32_eq : (box27686_26_gram737_run0.bind (run row27686Orientation.signs 8 0x7052753252b6b265b573b273b781b3a9)) = box27686_26_gram737_run32 := by decide +kernel

private theorem box27686_26_gram737_run : box27686_26_gram735_right.bind (run row27686Orientation.signs 40 0x7052753252b6b265b573b273b781b3a9a9b8b7a887938173ba81a9409740b1988793b19398739173817390739740b398879398739073974087a35273a0739073a3415031403132705073537143717031) = box27686_26_gram737_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7052753252b6b265b573b273b781b3a9a9b8b7a887938173ba81a9409740b1988793b19398739173817390739740b398879398739073974087a35273a0739073a3415031403132705073537143717031 box27686_26_gram737_run0_eq (box27686_26_gram737_run32_eq)

def box27686_26_gram737 : Tree 12 := .close 40 0x7052753252b6b265b573b273b781b3a9a9b8b7a887938173ba81a9409740b1988793b19398739173817390739740b398879398739073974087a35273a0739073a3415031403132705073537143717031
private theorem box27686_26_gram737_checked : box27686_26_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram737_run (by decide +kernel)

def box27686_26_gram735 : Tree 12 := .split 2 0x75a1a471 3 7 (2419439949055) box27686_26_gram736 box27686_26_gram737
private theorem box27686_26_gram735_checked : box27686_26_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram735_run box27686_26_gram735_left_eq box27686_26_gram735_right_eq box27686_26_gram736_checked box27686_26_gram737_checked

private def box27686_26_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram734_right.bind (run row27686Orientation.signs 6 0x9740a34187a375a1a471a341))).map Grid.toRows)
private def box27686_26_gram738_run0 : Option (Grid 12) := box27686_26_gram738_run0Rows.map Grid.ofRows
private theorem box27686_26_gram738_run0_eq : (box27686_26_gram734_right.bind (run row27686Orientation.signs 6 0x9740a34187a375a1a471a341)) = box27686_26_gram738_run0 := by decide +kernel

private theorem box27686_26_gram738_run : box27686_26_gram734_right.bind (run row27686Orientation.signs 6 0x9740a34187a375a1a471a341) = box27686_26_gram738_run0 :=
  box27686_26_gram738_run0_eq

private def box27686_26_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram738_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram738_left : Option (Grid 12) := box27686_26_gram738_leftRows.map Grid.ofRows
private theorem box27686_26_gram738_left_eq : splitChild? row27686Orientation.signs box27686_26_gram738_run0 0 0 3 7 (2419439949055) false = box27686_26_gram738_left := by decide +kernel

private def box27686_26_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram738_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram738_right : Option (Grid 12) := box27686_26_gram738_rightRows.map Grid.ofRows
private theorem box27686_26_gram738_right_eq : splitChild? row27686Orientation.signs box27686_26_gram738_run0 0 0 3 7 (2419439949055) true = box27686_26_gram738_right := by decide +kernel

private def box27686_26_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram738_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a0735371a341403132709740b39887a387939873907343717031))).map Grid.toRows)
private def box27686_26_gram739_run0 : Option (Grid 12) := box27686_26_gram739_run0Rows.map Grid.ofRows
private theorem box27686_26_gram739_run0_eq : (box27686_26_gram738_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a0735371a341403132709740b39887a387939873907343717031)) = box27686_26_gram739_run0 := by decide +kernel

private def box27686_26_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram739_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793))).map Grid.toRows)
private def box27686_26_gram739_run32 : Option (Grid 12) := box27686_26_gram739_run32Rows.map Grid.ofRows
private theorem box27686_26_gram739_run32_eq : (box27686_26_gram739_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793)) = box27686_26_gram739_run32 := by decide +kernel

private theorem box27686_26_gram739_run : box27686_26_gram738_left.bind (run row27686Orientation.signs 56 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a0735371a341403132709740b39887a387939873907343717031) = box27686_26_gram739_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a0735371a341403132709740b39887a387939873907343717031 box27686_26_gram739_run0_eq (box27686_26_gram739_run32_eq)

def box27686_26_gram739 : Tree 12 := .close 56 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b2659873b5738273b732ba81b781a9409740b7a8b398b198b2658793b193ba839873b57352739173817390739740b7a8b39887a375a38793ba83b78397839873a273a0735371a341403132709740b39887a387939873907343717031
private theorem box27686_26_gram739_checked : box27686_26_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram739_run (by decide +kernel)

private def box27686_26_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram738_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a3879397839873a273a0739073a34140313270974087a39073537143717031))).map Grid.toRows)
private def box27686_26_gram740_run0 : Option (Grid 12) := box27686_26_gram740_run0Rows.map Grid.ofRows
private theorem box27686_26_gram740_run0_eq : (box27686_26_gram738_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a3879397839873a273a0739073a34140313270974087a39073537143717031)) = box27686_26_gram740_run0 := by decide +kernel

private def box27686_26_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram740_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81))).map Grid.toRows)
private def box27686_26_gram740_run32 : Option (Grid 12) := box27686_26_gram740_run32Rows.map Grid.ofRows
private theorem box27686_26_gram740_run32_eq : (box27686_26_gram740_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81)) = box27686_26_gram740_run32 := by decide +kernel

private theorem box27686_26_gram740_run : box27686_26_gram738_right.bind (run row27686Orientation.signs 47 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a3879397839873a273a0739073a34140313270974087a39073537143717031) = box27686_26_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a3879397839873a273a0739073a34140313270974087a39073537143717031 box27686_26_gram740_run0_eq (box27686_26_gram740_run32_eq)

def box27686_26_gram740 : Tree 12 := .close 47 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8b375b265b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a3879397839873a273a0739073a34140313270974087a39073537143717031
private theorem box27686_26_gram740_checked : box27686_26_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram738_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram740_run (by decide +kernel)

def box27686_26_gram738 : Tree 12 := .split 6 0x9740a34187a375a1a471a341 3 7 (2419439949055) box27686_26_gram739 box27686_26_gram740
private theorem box27686_26_gram738_checked : box27686_26_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram734_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram738_run box27686_26_gram738_left_eq box27686_26_gram738_right_eq box27686_26_gram739_checked box27686_26_gram740_checked

def box27686_26_gram734 : Tree 12 := .split 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031 1 10 (151863933498162) box27686_26_gram735 box27686_26_gram738
private theorem box27686_26_gram734_checked : box27686_26_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram734_run box27686_26_gram734_left_eq box27686_26_gram734_right_eq box27686_26_gram735_checked box27686_26_gram738_checked

private def box27686_26_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram733_right.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914387a1a471437197317031))).map Grid.toRows)
private def box27686_26_gram741_run0 : Option (Grid 12) := box27686_26_gram741_run0Rows.map Grid.ofRows
private theorem box27686_26_gram741_run0_eq : (box27686_26_gram733_right.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914387a1a471437197317031)) = box27686_26_gram741_run0 := by decide +kernel

private theorem box27686_26_gram741_run : box27686_26_gram733_right.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914387a1a471437197317031) = box27686_26_gram741_run0 :=
  box27686_26_gram741_run0_eq

private def box27686_26_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram741_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram741_left : Option (Grid 12) := box27686_26_gram741_leftRows.map Grid.ofRows
private theorem box27686_26_gram741_left_eq : splitChild? row27686Orientation.signs box27686_26_gram741_run0 0 0 1 10 (151863933498162) false = box27686_26_gram741_left := by decide +kernel

private def box27686_26_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram741_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram741_right : Option (Grid 12) := box27686_26_gram741_rightRows.map Grid.ofRows
private theorem box27686_26_gram741_right_eq : splitChild? row27686Orientation.signs box27686_26_gram741_run0 0 0 1 10 (151863933498162) true = box27686_26_gram741_right := by decide +kernel

private def box27686_26_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram741_left.bind (run row27686Orientation.signs 3 0xa98375a1a471))).map Grid.toRows)
private def box27686_26_gram742_run0 : Option (Grid 12) := box27686_26_gram742_run0Rows.map Grid.ofRows
private theorem box27686_26_gram742_run0_eq : (box27686_26_gram741_left.bind (run row27686Orientation.signs 3 0xa98375a1a471)) = box27686_26_gram742_run0 := by decide +kernel

private theorem box27686_26_gram742_run : box27686_26_gram741_left.bind (run row27686Orientation.signs 3 0xa98375a1a471) = box27686_26_gram742_run0 :=
  box27686_26_gram742_run0_eq

private def box27686_26_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram742_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram742_left : Option (Grid 12) := box27686_26_gram742_leftRows.map Grid.ofRows
private theorem box27686_26_gram742_left_eq : splitChild? row27686Orientation.signs box27686_26_gram742_run0 0 0 3 7 (2419439949055) false = box27686_26_gram742_left := by decide +kernel

private def box27686_26_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram742_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram742_right : Option (Grid 12) := box27686_26_gram742_rightRows.map Grid.ofRows
private theorem box27686_26_gram742_right_eq : splitChild? row27686Orientation.signs box27686_26_gram742_run0 0 0 3 7 (2419439949055) true = box27686_26_gram742_right := by decide +kernel

private def box27686_26_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram742_left.bind (run row27686Orientation.signs 32 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073a62161a5a621974061a5a62161a58793a62161a5a62161a59073a653635253716320605287a3a27352732173a073a341503140313270974075a3537143717031))).map Grid.toRows)
private def box27686_26_gram743_run0 : Option (Grid 12) := box27686_26_gram743_run0Rows.map Grid.ofRows
private theorem box27686_26_gram743_run0_eq : (box27686_26_gram742_left.bind (run row27686Orientation.signs 32 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073a62161a5a621974061a5a62161a58793a62161a5a62161a59073a653635253716320605287a3a27352732173a073a341503140313270974075a3537143717031)) = box27686_26_gram743_run0 := by decide +kernel

private def box27686_26_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram743_run0.bind (run row27686Orientation.signs 19 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073))).map Grid.toRows)
private def box27686_26_gram743_run32 : Option (Grid 12) := box27686_26_gram743_run32Rows.map Grid.ofRows
private theorem box27686_26_gram743_run32_eq : (box27686_26_gram743_run0.bind (run row27686Orientation.signs 19 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073)) = box27686_26_gram743_run32 := by decide +kernel

private theorem box27686_26_gram743_run : box27686_26_gram742_left.bind (run row27686Orientation.signs 51 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073a62161a5a621974061a5a62161a58793a62161a5a62161a59073a653635253716320605287a3a27352732173a073a341503140313270974075a3537143717031) = box27686_26_gram743_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073a62161a5a621974061a5a62161a58793a62161a5a62161a59073a653635253716320605287a3a27352732173a073a341503140313270974075a3537143717031 box27686_26_gram743_run0_eq (box27686_26_gram743_run32_eq)

private def box27686_26_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram743_run32 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram743_left : Option (Grid 12) := box27686_26_gram743_leftRows.map Grid.ofRows
private theorem box27686_26_gram743_left_eq : splitChild? row27686Orientation.signs box27686_26_gram743_run32 0 0 1 7 (-101251313512863) false = box27686_26_gram743_left := by decide +kernel

private def box27686_26_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram743_run32 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram743_right : Option (Grid 12) := box27686_26_gram743_rightRows.map Grid.ofRows
private theorem box27686_26_gram743_right_eq : splitChild? row27686Orientation.signs box27686_26_gram743_run32 0 0 1 7 (-101251313512863) true = box27686_26_gram743_right := by decide +kernel

private def box27686_26_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram743_left.bind (run row27686Orientation.signs 32 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573a2735273769263525371a3414031862192a03270a940974086b987a375a392a390a3a983a273527381732173a073914375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram744_run0 : Option (Grid 12) := box27686_26_gram744_run0Rows.map Grid.ofRows
private theorem box27686_26_gram744_run0_eq : (box27686_26_gram743_left.bind (run row27686Orientation.signs 32 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573a2735273769263525371a3414031862192a03270a940974086b987a375a392a390a3a983a273527381732173a073914375a19671a471a3716371537143717031)) = box27686_26_gram744_run0 := by decide +kernel

private def box27686_26_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram744_run0.bind (run row27686Orientation.signs 16 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573))).map Grid.toRows)
private def box27686_26_gram744_run32 : Option (Grid 12) := box27686_26_gram744_run32Rows.map Grid.ofRows
private theorem box27686_26_gram744_run32_eq : (box27686_26_gram744_run0.bind (run row27686Orientation.signs 16 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573)) = box27686_26_gram744_run32 := by decide +kernel

private theorem box27686_26_gram744_run : box27686_26_gram743_left.bind (run row27686Orientation.signs 48 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573a2735273769263525371a3414031862192a03270a940974086b987a375a392a390a3a983a273527381732173a073914375a19671a471a3716371537143717031) = box27686_26_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573a2735273769263525371a3414031862192a03270a940974086b987a375a392a390a3a983a273527381732173a073914375a19671a471a3716371537143717031 box27686_26_gram744_run0_eq (box27686_26_gram744_run32_eq)

def box27686_26_gram744 : Tree 12 := .close 48 0x95629652957192a0a9409740914096b8529675a392a390a3a983987396739573a2735273769263525371a3414031862192a03270a940974086b987a375a392a390a3a983a273527381732173a073914375a19671a471a3716371537143717031
private theorem box27686_26_gram744_checked : box27686_26_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram744_run (by decide +kernel)

private def box27686_26_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram743_right.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691957153719621914096b861a575a392a398734031a621862192a03270a940974086b987a3a273527381732173a0739143904375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram745_run0 : Option (Grid 12) := box27686_26_gram745_run0Rows.map Grid.ofRows
private theorem box27686_26_gram745_run0_eq : (box27686_26_gram743_right.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691957153719621914096b861a575a392a398734031a621862192a03270a940974086b987a3a273527381732173a0739143904375a19671a471a3716371537143717031)) = box27686_26_gram745_run0 := by decide +kernel

private def box27686_26_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram745_run0.bind (run row27686Orientation.signs 9 0x926596735273975376929562635276919571))).map Grid.toRows)
private def box27686_26_gram745_run32 : Option (Grid 12) := box27686_26_gram745_run32Rows.map Grid.ofRows
private theorem box27686_26_gram745_run32_eq : (box27686_26_gram745_run0.bind (run row27686Orientation.signs 9 0x926596735273975376929562635276919571)) = box27686_26_gram745_run32 := by decide +kernel

private theorem box27686_26_gram745_run : box27686_26_gram743_right.bind (run row27686Orientation.signs 41 0x92659673527397537692956263527691957153719621914096b861a575a392a398734031a621862192a03270a940974086b987a3a273527381732173a0739143904375a19671a471a3716371537143717031) = box27686_26_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x92659673527397537692956263527691957153719621914096b861a575a392a398734031a621862192a03270a940974086b987a3a273527381732173a0739143904375a19671a471a3716371537143717031 box27686_26_gram745_run0_eq (box27686_26_gram745_run32_eq)

def box27686_26_gram745 : Tree 12 := .close 41 0x92659673527397537692956263527691957153719621914096b861a575a392a398734031a621862192a03270a940974086b987a3a273527381732173a0739143904375a19671a471a3716371537143717031
private theorem box27686_26_gram745_checked : box27686_26_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram745_run (by decide +kernel)

def box27686_26_gram743 : Tree 12 := .split 51 0x61a57653a6216321974061a5a621a94061a587939873827391739073a6219740914061a59073a62161a5a621974061a5a62161a58793a62161a5a62161a59073a653635253716320605287a3a27352732173a073a341503140313270974075a3537143717031 1 7 (-101251313512863) box27686_26_gram744 box27686_26_gram745
private theorem box27686_26_gram743_checked : box27686_26_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram743_run box27686_26_gram743_left_eq box27686_26_gram743_right_eq box27686_26_gram744_checked box27686_26_gram745_checked

private def box27686_26_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram742_right.bind (run row27686Orientation.signs 14 0xb783b39898738793a940974087a36372a34140313270a07343717031))).map Grid.toRows)
private def box27686_26_gram746_run0 : Option (Grid 12) := box27686_26_gram746_run0Rows.map Grid.ofRows
private theorem box27686_26_gram746_run0_eq : (box27686_26_gram742_right.bind (run row27686Orientation.signs 14 0xb783b39898738793a940974087a36372a34140313270a07343717031)) = box27686_26_gram746_run0 := by decide +kernel

private theorem box27686_26_gram746_run : box27686_26_gram742_right.bind (run row27686Orientation.signs 14 0xb783b39898738793a940974087a36372a34140313270a07343717031) = box27686_26_gram746_run0 :=
  box27686_26_gram746_run0_eq

private def box27686_26_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram746_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram746_left : Option (Grid 12) := box27686_26_gram746_leftRows.map Grid.ofRows
private theorem box27686_26_gram746_left_eq : splitChild? row27686Orientation.signs box27686_26_gram746_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram746_left := by decide +kernel

private def box27686_26_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram746_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram746_right : Option (Grid 12) := box27686_26_gram746_rightRows.map Grid.ofRows
private theorem box27686_26_gram746_right_eq : splitChild? row27686Orientation.signs box27686_26_gram746_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram746_right := by decide +kernel

private def box27686_26_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram746_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b79497a392a3a9839873b573a27352732173a653769263525371a341403192a03270a9409740b79497a390a3a983a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram747_run0 : Option (Grid 12) := box27686_26_gram747_run0Rows.map Grid.ofRows
private theorem box27686_26_gram747_run0_eq : (box27686_26_gram746_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b79497a392a3a9839873b573a27352732173a653769263525371a341403192a03270a9409740b79497a390a3a983a2735273a07375a1a471a3716371537143717031)) = box27686_26_gram747_run0 := by decide +kernel

private def box27686_26_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram747_run0.bind (run row27686Orientation.signs 18 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b794))).map Grid.toRows)
private def box27686_26_gram747_run32 : Option (Grid 12) := box27686_26_gram747_run32Rows.map Grid.ofRows
private theorem box27686_26_gram747_run32_eq : (box27686_26_gram747_run0.bind (run row27686Orientation.signs 18 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b794)) = box27686_26_gram747_run32 := by decide +kernel

private theorem box27686_26_gram747_run : box27686_26_gram746_left.bind (run row27686Orientation.signs 50 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b79497a392a3a9839873b573a27352732173a653769263525371a341403192a03270a9409740b79497a390a3a983a2735273a07375a1a471a3716371537143717031) = box27686_26_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b79497a392a3a9839873b573a27352732173a653769263525371a341403192a03270a9409740b79497a390a3a983a2735273a07375a1a471a3716371537143717031 box27686_26_gram747_run0_eq (box27686_26_gram747_run32_eq)

def box27686_26_gram747 : Tree 12 := .close 50 0x21b6b1a561a5b2a3ba73b573b763b792769263529671a6219740b3a9b39861a5b265b79497a392a3a9839873b573a27352732173a653769263525371a341403192a03270a9409740b79497a390a3a983a2735273a07375a1a471a3716371537143717031
private theorem box27686_26_gram747_checked : box27686_26_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram746_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram747_run (by decide +kernel)

private def box27686_26_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram746_right.bind (run row27686Orientation.signs 32 0x529696a595735273956296715371a621762192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a940974092a390a3a983a2735273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram748_run0 : Option (Grid 12) := box27686_26_gram748_run0Rows.map Grid.ofRows
private theorem box27686_26_gram748_run0_eq : (box27686_26_gram746_right.bind (run row27686Orientation.signs 32 0x529696a595735273956296715371a621762192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a940974092a390a3a983a2735273a073914375a1a471a371537143717031)) = box27686_26_gram748_run0 := by decide +kernel

private def box27686_26_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram748_run0.bind (run row27686Orientation.signs 13 0x529696a595735273956296715371a621762192a0a94097409140))).map Grid.toRows)
private def box27686_26_gram748_run32 : Option (Grid 12) := box27686_26_gram748_run32Rows.map Grid.ofRows
private theorem box27686_26_gram748_run32_eq : (box27686_26_gram748_run0.bind (run row27686Orientation.signs 13 0x529696a595735273956296715371a621762192a0a94097409140)) = box27686_26_gram748_run32 := by decide +kernel

private theorem box27686_26_gram748_run : box27686_26_gram746_right.bind (run row27686Orientation.signs 45 0x529696a595735273956296715371a621762192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a940974092a390a3a983a2735273a073914375a1a471a371537143717031) = box27686_26_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x529696a595735273956296715371a621762192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a940974092a390a3a983a2735273a073914375a1a471a371537143717031 box27686_26_gram748_run0_eq (box27686_26_gram748_run32_eq)

def box27686_26_gram748 : Tree 12 := .close 45 0x529696a595735273956296715371a621762192a0a9409740914061a575a392a390a3a983a27352732173a073a653769263525371a341403192a03270a940974092a390a3a983a2735273a073914375a1a471a371537143717031
private theorem box27686_26_gram748_checked : box27686_26_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram746_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram748_run (by decide +kernel)

def box27686_26_gram746 : Tree 12 := .split 14 0xb783b39898738793a940974087a36372a34140313270a07343717031 1 7 (-101251313512863) box27686_26_gram747 box27686_26_gram748
private theorem box27686_26_gram746_checked : box27686_26_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram746_run box27686_26_gram746_left_eq box27686_26_gram746_right_eq box27686_26_gram747_checked box27686_26_gram748_checked

def box27686_26_gram742 : Tree 12 := .split 3 0xa98375a1a471 3 7 (2419439949055) box27686_26_gram743 box27686_26_gram746
private theorem box27686_26_gram742_checked : box27686_26_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram742_run box27686_26_gram742_left_eq box27686_26_gram742_right_eq box27686_26_gram743_checked box27686_26_gram746_checked

private def box27686_26_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram741_right.bind (run row27686Orientation.signs 9 0xa940a341a03175a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_26_gram749_run0 : Option (Grid 12) := box27686_26_gram749_run0Rows.map Grid.ofRows
private theorem box27686_26_gram749_run0_eq : (box27686_26_gram741_right.bind (run row27686Orientation.signs 9 0xa940a341a03175a3a983a07375a1a471a341)) = box27686_26_gram749_run0 := by decide +kernel

private theorem box27686_26_gram749_run : box27686_26_gram741_right.bind (run row27686Orientation.signs 9 0xa940a341a03175a3a983a07375a1a471a341) = box27686_26_gram749_run0 :=
  box27686_26_gram749_run0_eq

private def box27686_26_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram749_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram749_left : Option (Grid 12) := box27686_26_gram749_leftRows.map Grid.ofRows
private theorem box27686_26_gram749_left_eq : splitChild? row27686Orientation.signs box27686_26_gram749_run0 0 0 3 7 (2419439949055) false = box27686_26_gram749_left := by decide +kernel

private def box27686_26_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram749_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram749_right : Option (Grid 12) := box27686_26_gram749_rightRows.map Grid.ofRows
private theorem box27686_26_gram749_right_eq : splitChild? row27686Orientation.signs box27686_26_gram749_run0 0 0 3 7 (2419439949055) true = box27686_26_gram749_right := by decide +kernel

private def box27686_26_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram749_left.bind (run row27686Orientation.signs 32 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a940974091406320b3a8b39887a375a392a390a39873a273527391738173a073605287a15371a341503140313270a940974087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_26_gram750_run0 : Option (Grid 12) := box27686_26_gram750_run0Rows.map Grid.ofRows
private theorem box27686_26_gram750_run0_eq : (box27686_26_gram749_left.bind (run row27686Orientation.signs 32 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a940974091406320b3a8b39887a375a392a390a39873a273527391738173a073605287a15371a341503140313270a940974087a375a390a35273a0735371437170313270)) = box27686_26_gram750_run0 := by decide +kernel

private def box27686_26_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram750_run0.bind (run row27686Orientation.signs 32 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a9409740))).map Grid.toRows)
private def box27686_26_gram750_run32 : Option (Grid 12) := box27686_26_gram750_run32Rows.map Grid.ofRows
private theorem box27686_26_gram750_run32_eq : (box27686_26_gram750_run0.bind (run row27686Orientation.signs 32 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a9409740)) = box27686_26_gram750_run32 := by decide +kernel

private def box27686_26_gram750_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram750_run32.bind (run row27686Orientation.signs 14 0x92659562965296b895b692a39673b573a273527396718621632192a0))).map Grid.toRows)
private def box27686_26_gram750_run64 : Option (Grid 12) := box27686_26_gram750_run64Rows.map Grid.ofRows
private theorem box27686_26_gram750_run64_eq : (box27686_26_gram750_run32.bind (run row27686Orientation.signs 14 0x92659562965296b895b692a39673b573a273527396718621632192a0)) = box27686_26_gram750_run64 := by decide +kernel

private theorem box27686_26_gram750_run : box27686_26_gram749_left.bind (run row27686Orientation.signs 78 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a940974091406320b3a8b39887a375a392a390a39873a273527391738173a073605287a15371a341503140313270a940974087a375a390a35273a0735371437170313270) = box27686_26_gram750_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a940974091406320b3a8b39887a375a392a390a39873a273527391738173a073605287a15371a341503140313270a940974087a375a390a35273a0735371437170313270 box27686_26_gram750_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a9409740 box27686_26_gram750_run32_eq (box27686_26_gram750_run64_eq))

def box27686_26_gram750 : Tree 12 := .close 78 0x92659562965296b895b692a39673b573a273527396718621632192a032a0a94086b996b8b7a861a5769287a1ba819671a621862161a5a67592a390a3b193b78398739573a273827381732173a6537692635287a192a032a0a940974091406320b3a8b39887a375a392a390a39873a273527391738173a073605287a15371a341503140313270a940974087a375a390a35273a0735371437170313270
private theorem box27686_26_gram750_checked : box27686_26_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram749_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram750_run (by decide +kernel)

private def box27686_26_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram749_right.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371503192a0a9409740b3a8b39887a375a392a390a39873a27352732173a0735371a051a341503140313270a940974087a375a390a3a07350736371537143717031))).map Grid.toRows)
private def box27686_26_gram751_run0 : Option (Grid 12) := box27686_26_gram751_run0Rows.map Grid.ofRows
private theorem box27686_26_gram751_run0_eq : (box27686_26_gram749_right.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371503192a0a9409740b3a8b39887a375a392a390a39873a27352732173a0735371a051a341503140313270a940974087a375a390a3a07350736371537143717031)) = box27686_26_gram751_run0 := by decide +kernel

private def box27686_26_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram751_run0.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371))).map Grid.toRows)
private def box27686_26_gram751_run32 : Option (Grid 12) := box27686_26_gram751_run32Rows.map Grid.ofRows
private theorem box27686_26_gram751_run32_eq : (box27686_26_gram751_run0.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371)) = box27686_26_gram751_run32 := by decide +kernel

private def box27686_26_gram751_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram751_run32.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a9409740))).map Grid.toRows)
private def box27686_26_gram751_run64 : Option (Grid 12) := box27686_26_gram751_run64Rows.map Grid.ofRows
private theorem box27686_26_gram751_run64_eq : (box27686_26_gram751_run32.bind (run row27686Orientation.signs 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a9409740)) = box27686_26_gram751_run64 := by decide +kernel

private theorem box27686_26_gram751_run : box27686_26_gram749_right.bind (run row27686Orientation.signs 96 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371503192a0a9409740b3a8b39887a375a392a390a39873a27352732173a0735371a051a341503140313270a940974087a375a390a3a07350736371537143717031) = box27686_26_gram751_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371503192a0a9409740b3a8b39887a375a392a390a39873a27352732173a0735371a051a341503140313270a940974087a375a390a3a07350736371537143717031 box27686_26_gram751_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371 box27686_26_gram751_run32_eq (box27686_26_gram751_run64_eq))

def box27686_26_gram751 : Tree 12 := .close 96 0x219661a59265a673967376537632632163b996b895b661a5b3759673b573b79276929671a6218621632186b961a5b26592a3b5739573b7929671a621a94097409140b7a861a5a675b26592a390a3ba83b5738173a6537692635292a09670a94097406320b398b79492a390a38793b783987382735273917360a2769260525371503192a0a9409740b3a8b39887a375a392a390a39873a27352732173a0735371a051a341503140313270a940974087a375a390a3a07350736371537143717031
private theorem box27686_26_gram751_checked : box27686_26_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram749_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram751_run (by decide +kernel)

def box27686_26_gram749 : Tree 12 := .split 9 0xa940a341a03175a3a983a07375a1a471a341 3 7 (2419439949055) box27686_26_gram750 box27686_26_gram751
private theorem box27686_26_gram749_checked : box27686_26_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram741_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram749_run box27686_26_gram749_left_eq box27686_26_gram749_right_eq box27686_26_gram750_checked box27686_26_gram751_checked

def box27686_26_gram741 : Tree 12 := .split 13 0x9840849384714031981084a78073914387a1a471437197317031 1 10 (151863933498162) box27686_26_gram742 box27686_26_gram749
private theorem box27686_26_gram741_checked : box27686_26_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram741_run box27686_26_gram741_left_eq box27686_26_gram741_right_eq box27686_26_gram742_checked box27686_26_gram749_checked

def box27686_26_gram733 : Tree 12 := .split 5 0x87a3a341403191434371 1 7 (-106910469005981) box27686_26_gram734 box27686_26_gram741
theorem box27686_26_gram733_checked : box27686_26_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram733_run box27686_26_gram733_left_eq box27686_26_gram733_right_eq box27686_26_gram734_checked box27686_26_gram741_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
