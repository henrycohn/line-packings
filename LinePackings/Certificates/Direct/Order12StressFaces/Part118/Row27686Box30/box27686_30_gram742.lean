module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram741_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram742_run0 : Option (Grid 12) := box27686_30_gram742_run0Rows.map Grid.ofRows
private theorem box27686_30_gram742_run0_eq : (box27686_30_gram741_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031)) = box27686_30_gram742_run0 := by decide +kernel

private theorem box27686_30_gram742_run : box27686_30_gram741_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031) = box27686_30_gram742_run0 :=
  box27686_30_gram742_run0_eq

private def box27686_30_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram742_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram742_left : Option (Grid 12) := box27686_30_gram742_leftRows.map Grid.ofRows
private theorem box27686_30_gram742_left_eq : splitChild? row27686Orientation.signs box27686_30_gram742_run0 0 0 1 10 (152108529444469) false = box27686_30_gram742_left := by decide +kernel

private def box27686_30_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram742_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram742_right : Option (Grid 12) := box27686_30_gram742_rightRows.map Grid.ofRows
private theorem box27686_30_gram742_right_eq : splitChild? row27686Orientation.signs box27686_30_gram742_run0 0 0 1 10 (152108529444469) true = box27686_30_gram742_right := by decide +kernel

private def box27686_30_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram742_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_30_gram743_run0 : Option (Grid 12) := box27686_30_gram743_run0Rows.map Grid.ofRows
private theorem box27686_30_gram743_run0_eq : (box27686_30_gram742_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_30_gram743_run0 := by decide +kernel

private theorem box27686_30_gram743_run : box27686_30_gram742_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_30_gram743_run0 :=
  box27686_30_gram743_run0_eq

private def box27686_30_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram743_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram743_left : Option (Grid 12) := box27686_30_gram743_leftRows.map Grid.ofRows
private theorem box27686_30_gram743_left_eq : splitChild? row27686Orientation.signs box27686_30_gram743_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram743_left := by decide +kernel

private def box27686_30_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram743_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram743_right : Option (Grid 12) := box27686_30_gram743_rightRows.map Grid.ofRows
private theorem box27686_30_gram743_right_eq : splitChild? row27686Orientation.signs box27686_30_gram743_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram743_right := by decide +kernel

private def box27686_30_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram743_left.bind (run row27686Orientation.signs 12 0xb39887939873974087a39073a34140313270974043717031))).map Grid.toRows)
private def box27686_30_gram744_run0 : Option (Grid 12) := box27686_30_gram744_run0Rows.map Grid.ofRows
private theorem box27686_30_gram744_run0_eq : (box27686_30_gram743_left.bind (run row27686Orientation.signs 12 0xb39887939873974087a39073a34140313270974043717031)) = box27686_30_gram744_run0 := by decide +kernel

private theorem box27686_30_gram744_run : box27686_30_gram743_left.bind (run row27686Orientation.signs 12 0xb39887939873974087a39073a34140313270974043717031) = box27686_30_gram744_run0 :=
  box27686_30_gram744_run0_eq

private def box27686_30_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram744_run0 0 0 1 7 (-114081575582838) false).map Grid.toRows)
private def box27686_30_gram744_left : Option (Grid 12) := box27686_30_gram744_leftRows.map Grid.ofRows
private theorem box27686_30_gram744_left_eq : splitChild? row27686Orientation.signs box27686_30_gram744_run0 0 0 1 7 (-114081575582838) false = box27686_30_gram744_left := by decide +kernel

private def box27686_30_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram744_run0 0 0 1 7 (-114081575582838) true).map Grid.toRows)
private def box27686_30_gram744_right : Option (Grid 12) := box27686_30_gram744_rightRows.map Grid.ofRows
private theorem box27686_30_gram744_right_eq : splitChild? row27686Orientation.signs box27686_30_gram744_run0 0 0 1 7 (-114081575582838) true = box27686_30_gram744_right := by decide +kernel

private def box27686_30_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram744_left.bind (run row27686Orientation.signs 32 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a9409740b7a8b398b19887939873a27352739173817321739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram745_run0 : Option (Grid 12) := box27686_30_gram745_run0Rows.map Grid.ofRows
private theorem box27686_30_gram745_run0_eq : (box27686_30_gram744_left.bind (run row27686Orientation.signs 32 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a9409740b7a8b398b19887939873a27352739173817321739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031)) = box27686_30_gram745_run0 := by decide +kernel

private def box27686_30_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram745_run0.bind (run row27686Orientation.signs 29 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a940))).map Grid.toRows)
private def box27686_30_gram745_run32 : Option (Grid 12) := box27686_30_gram745_run32Rows.map Grid.ofRows
private theorem box27686_30_gram745_run32_eq : (box27686_30_gram745_run0.bind (run row27686Orientation.signs 29 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a940)) = box27686_30_gram745_run32 := by decide +kernel

private theorem box27686_30_gram745_run : box27686_30_gram744_left.bind (run row27686Orientation.signs 61 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a9409740b7a8b398b19887939873a27352739173817321739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031) = box27686_30_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a9409740b7a8b398b19887939873a27352739173817321739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031 box27686_30_gram745_run0_eq (box27686_30_gram745_run32_eq)

def box27686_30_gram745 : Tree 12 := .close 61 0x726576b375b3b75376b2b5626352b732632132a06320b3a9a9b8b7a8b2a8b375b2659873b573a273827352736052ba81b781a051503132a0a9409740b7a8b398b19887939873a27352739173817321739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031
private theorem box27686_30_gram745_checked : box27686_30_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram745_run (by decide +kernel)

private def box27686_30_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram744_right.bind (run row27686Orientation.signs 32 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b57382738173a6536352ba81b7816320b7a8b398b1988793b1939873a27352739173817321736052537150313270a940974087a35273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram746_run0 : Option (Grid 12) := box27686_30_gram746_run0Rows.map Grid.ofRows
private theorem box27686_30_gram746_run0_eq : (box27686_30_gram744_right.bind (run row27686Orientation.signs 32 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b57382738173a6536352ba81b7816320b7a8b398b1988793b1939873a27352739173817321736052537150313270a940974087a35273a07375a1a471a371537143717031)) = box27686_30_gram746_run0 := by decide +kernel

private def box27686_30_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram746_run0.bind (run row27686Orientation.signs 17 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b5738273))).map Grid.toRows)
private def box27686_30_gram746_run32 : Option (Grid 12) := box27686_30_gram746_run32Rows.map Grid.ofRows
private theorem box27686_30_gram746_run32_eq : (box27686_30_gram746_run0.bind (run row27686Orientation.signs 17 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b5738273)) = box27686_30_gram746_run32 := by decide +kernel

private theorem box27686_30_gram746_run : box27686_30_gram744_right.bind (run row27686Orientation.signs 49 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b57382738173a6536352ba81b7816320b7a8b398b1988793b1939873a27352739173817321736052537150313270a940974087a35273a07375a1a471a371537143717031) = box27686_30_gram746_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b57382738173a6536352ba81b7816320b7a8b398b1988793b1939873a27352739173817321736052537150313270a940974087a35273a07375a1a471a371537143717031 box27686_30_gram746_run0_eq (box27686_30_gram746_run32_eq)

def box27686_30_gram746 : Tree 12 := .close 49 0xb753b562b352b732b532b261b3a9a9b8b7a8b2a8b19861a5b265b1848493b57382738173a6536352ba81b7816320b7a8b398b1988793b1939873a27352739173817321736052537150313270a940974087a35273a07375a1a471a371537143717031
private theorem box27686_30_gram746_checked : box27686_30_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram746_run (by decide +kernel)

def box27686_30_gram744 : Tree 12 := .split 12 0xb39887939873974087a39073a34140313270974043717031 1 7 (-114081575582838) box27686_30_gram745 box27686_30_gram746
private theorem box27686_30_gram744_checked : box27686_30_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram744_run box27686_30_gram744_left_eq box27686_30_gram744_right_eq box27686_30_gram745_checked box27686_30_gram746_checked

private def box27686_30_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram743_right.bind (run row27686Orientation.signs 32 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81b781b198b19398739173817397409140b39887939873907392a0a94097409073974087a3a27352739073a051a3415031403132709740a0735073537143717031))).map Grid.toRows)
private def box27686_30_gram747_run0 : Option (Grid 12) := box27686_30_gram747_run0Rows.map Grid.ofRows
private theorem box27686_30_gram747_run0_eq : (box27686_30_gram743_right.bind (run row27686Orientation.signs 32 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81b781b198b19398739173817397409140b39887939873907392a0a94097409073974087a3a27352739073a051a3415031403132709740a0735073537143717031)) = box27686_30_gram747_run0 := by decide +kernel

private def box27686_30_gram747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram747_run0.bind (run row27686Orientation.signs 17 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81))).map Grid.toRows)
private def box27686_30_gram747_run32 : Option (Grid 12) := box27686_30_gram747_run32Rows.map Grid.ofRows
private theorem box27686_30_gram747_run32_eq : (box27686_30_gram747_run0.bind (run row27686Orientation.signs 17 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81)) = box27686_30_gram747_run32 := by decide +kernel

private theorem box27686_30_gram747_run : box27686_30_gram743_right.bind (run row27686Orientation.signs 49 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81b781b198b19398739173817397409140b39887939873907392a0a94097409073974087a3a27352739073a051a3415031403132709740a0735073537143717031) = box27686_30_gram747_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81b781b198b19398739173817397409140b39887939873907392a0a94097409073974087a3a27352739073a051a3415031403132709740a0735073537143717031 box27686_30_gram747_run0_eq (box27686_30_gram747_run32_eq)

private def box27686_30_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram747_run32 0 0 1 7 (-114081575582838) false).map Grid.toRows)
private def box27686_30_gram747_left : Option (Grid 12) := box27686_30_gram747_leftRows.map Grid.ofRows
private theorem box27686_30_gram747_left_eq : splitChild? row27686Orientation.signs box27686_30_gram747_run32 0 0 1 7 (-114081575582838) false = box27686_30_gram747_left := by decide +kernel

private def box27686_30_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram747_run32 0 0 1 7 (-114081575582838) true).map Grid.toRows)
private def box27686_30_gram747_right : Option (Grid 12) := box27686_30_gram747_rightRows.map Grid.ofRows
private theorem box27686_30_gram747_right_eq : splitChild? row27686Orientation.signs box27686_30_gram747_run32 0 0 1 7 (-114081575582838) true = box27686_30_gram747_right := by decide +kernel

private def box27686_30_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram747_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b753b7329740b3a9a9b8b7a8b375ba9387939873b73254715371a34140313270a9409740b375b26587a3b5735273a0739073b79275a1a471a37153714371703192a0a940))).map Grid.toRows)
private def box27686_30_gram748_run0 : Option (Grid 12) := box27686_30_gram748_run0Rows.map Grid.ofRows
private theorem box27686_30_gram748_run0_eq : (box27686_30_gram747_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b753b7329740b3a9a9b8b7a8b375ba9387939873b73254715371a34140313270a9409740b375b26587a3b5735273a0739073b79275a1a471a37153714371703192a0a940)) = box27686_30_gram748_run0 := by decide +kernel

private def box27686_30_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram748_run0.bind (run row27686Orientation.signs 7 0xb75475b3b793b493b573b753b732))).map Grid.toRows)
private def box27686_30_gram748_run32 : Option (Grid 12) := box27686_30_gram748_run32Rows.map Grid.ofRows
private theorem box27686_30_gram748_run32_eq : (box27686_30_gram748_run0.bind (run row27686Orientation.signs 7 0xb75475b3b793b493b573b753b732)) = box27686_30_gram748_run32 := by decide +kernel

private theorem box27686_30_gram748_run : box27686_30_gram747_left.bind (run row27686Orientation.signs 39 0xb75475b3b793b493b573b753b7329740b3a9a9b8b7a8b375ba9387939873b73254715371a34140313270a9409740b375b26587a3b5735273a0739073b79275a1a471a37153714371703192a0a940) = box27686_30_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb75475b3b793b493b573b753b7329740b3a9a9b8b7a8b375ba9387939873b73254715371a34140313270a9409740b375b26587a3b5735273a0739073b79275a1a471a37153714371703192a0a940 box27686_30_gram748_run0_eq (box27686_30_gram748_run32_eq)

def box27686_30_gram748 : Tree 12 := .close 39 0xb75475b3b793b493b573b753b7329740b3a9a9b8b7a8b375ba9387939873b73254715371a34140313270a9409740b375b26587a3b5735273a0739073b79275a1a471a37153714371703192a0a940
private theorem box27686_30_gram748_checked : box27686_30_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram747_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram748_run (by decide +kernel)

private def box27686_30_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram747_right.bind (run row27686Orientation.signs 29 0xb253b562b3a9a9b8b2a8b397b375b265b573a27382735273ba32b73253713270a9409740b7a8b26587a3b573a273527375a1a471a37153717031))).map Grid.toRows)
private def box27686_30_gram749_run0 : Option (Grid 12) := box27686_30_gram749_run0Rows.map Grid.ofRows
private theorem box27686_30_gram749_run0_eq : (box27686_30_gram747_right.bind (run row27686Orientation.signs 29 0xb253b562b3a9a9b8b2a8b397b375b265b573a27382735273ba32b73253713270a9409740b7a8b26587a3b573a273527375a1a471a37153717031)) = box27686_30_gram749_run0 := by decide +kernel

private theorem box27686_30_gram749_run : box27686_30_gram747_right.bind (run row27686Orientation.signs 29 0xb253b562b3a9a9b8b2a8b397b375b265b573a27382735273ba32b73253713270a9409740b7a8b26587a3b573a273527375a1a471a37153717031) = box27686_30_gram749_run0 :=
  box27686_30_gram749_run0_eq

def box27686_30_gram749 : Tree 12 := .close 29 0xb253b562b3a9a9b8b2a8b397b375b265b573a27382735273ba32b73253713270a9409740b7a8b26587a3b573a273527375a1a471a37153717031
private theorem box27686_30_gram749_checked : box27686_30_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram747_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram749_run (by decide +kernel)

def box27686_30_gram747 : Tree 12 := .split 49 0xb265b5739073b792b265b573b792b265b573b792b26597a392a3b573a9b8b7a8ba81b781b198b19398739173817397409140b39887939873907392a0a94097409073974087a3a27352739073a051a3415031403132709740a0735073537143717031 1 7 (-114081575582838) box27686_30_gram748 box27686_30_gram749
private theorem box27686_30_gram747_checked : box27686_30_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram747_run box27686_30_gram747_left_eq box27686_30_gram747_right_eq box27686_30_gram748_checked box27686_30_gram749_checked

def box27686_30_gram743 : Tree 12 := .split 2 0x75a1a471 3 7 (-7520441791939) box27686_30_gram744 box27686_30_gram747
private theorem box27686_30_gram743_checked : box27686_30_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram743_run box27686_30_gram743_left_eq box27686_30_gram743_right_eq box27686_30_gram744_checked box27686_30_gram747_checked

private def box27686_30_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram742_right.bind (run row27686Orientation.signs 7 0xa940a051a0315073a34175a1a471))).map Grid.toRows)
private def box27686_30_gram750_run0 : Option (Grid 12) := box27686_30_gram750_run0Rows.map Grid.ofRows
private theorem box27686_30_gram750_run0_eq : (box27686_30_gram742_right.bind (run row27686Orientation.signs 7 0xa940a051a0315073a34175a1a471)) = box27686_30_gram750_run0 := by decide +kernel

private theorem box27686_30_gram750_run : box27686_30_gram742_right.bind (run row27686Orientation.signs 7 0xa940a051a0315073a34175a1a471) = box27686_30_gram750_run0 :=
  box27686_30_gram750_run0_eq

private def box27686_30_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram750_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram750_left : Option (Grid 12) := box27686_30_gram750_leftRows.map Grid.ofRows
private theorem box27686_30_gram750_left_eq : splitChild? row27686Orientation.signs box27686_30_gram750_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram750_left := by decide +kernel

private def box27686_30_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram750_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram750_right : Option (Grid 12) := box27686_30_gram750_rightRows.map Grid.ofRows
private theorem box27686_30_gram750_right_eq : splitChild? row27686Orientation.signs box27686_30_gram750_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram750_right := by decide +kernel

private def box27686_30_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram750_left.bind (run row27686Orientation.signs 32 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81b78132a0b7a8b398b1988793b193ba839873a2738273917381739740b3a8b39887a3879398735371a34140313270974087a375a390a3a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram751_run0 : Option (Grid 12) := box27686_30_gram751_run0Rows.map Grid.ofRows
private theorem box27686_30_gram751_run0_eq : (box27686_30_gram750_left.bind (run row27686Orientation.signs 32 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81b78132a0b7a8b398b1988793b193ba839873a2738273917381739740b3a8b39887a3879398735371a34140313270974087a375a390a3a073a371537143717031)) = box27686_30_gram751_run0 := by decide +kernel

private def box27686_30_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram751_run0.bind (run row27686Orientation.signs 24 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81))).map Grid.toRows)
private def box27686_30_gram751_run32 : Option (Grid 12) := box27686_30_gram751_run32Rows.map Grid.ofRows
private theorem box27686_30_gram751_run32_eq : (box27686_30_gram751_run0.bind (run row27686Orientation.signs 24 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81)) = box27686_30_gram751_run32 := by decide +kernel

private theorem box27686_30_gram751_run : box27686_30_gram750_left.bind (run row27686Orientation.signs 56 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81b78132a0b7a8b398b1988793b193ba839873a2738273917381739740b3a8b39887a3879398735371a34140313270974087a375a390a3a073a371537143717031) = box27686_30_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81b78132a0b7a8b398b1988793b193ba839873a2738273917381739740b3a8b39887a3879398735371a34140313270974087a375a390a3a073a371537143717031 box27686_30_gram751_run0_eq (box27686_30_gram751_run32_eq)

def box27686_30_gram751 : Tree 12 := .close 56 0xa152a25152b621a5b573b562b352b73252b6b265b5732173b732b781b7a8b2a8b198b265b573a2735273817382a1ba81b78132a0b7a8b398b1988793b193ba839873a2738273917381739740b3a8b39887a3879398735371a34140313270974087a375a390a3a073a371537143717031
private theorem box27686_30_gram751_checked : box27686_30_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram750_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram751_run (by decide +kernel)

private def box27686_30_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram750_right.bind (run row27686Orientation.signs 32 0xa15252b6b5732173b732b7a8b2a8b265b573527382a1ba81b78132a0b7a8b198b193ba83b39887939873a27382739173974087a381a390a3a9835371a3414031327075a3a073537143717031))).map Grid.toRows)
private def box27686_30_gram752_run0 : Option (Grid 12) := box27686_30_gram752_run0Rows.map Grid.ofRows
private theorem box27686_30_gram752_run0_eq : (box27686_30_gram750_right.bind (run row27686Orientation.signs 32 0xa15252b6b5732173b732b7a8b2a8b265b573527382a1ba81b78132a0b7a8b198b193ba83b39887939873a27382739173974087a381a390a3a9835371a3414031327075a3a073537143717031)) = box27686_30_gram752_run0 := by decide +kernel

private def box27686_30_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram752_run0.bind (run row27686Orientation.signs 6 0xa15252b6b5732173b732b7a8))).map Grid.toRows)
private def box27686_30_gram752_run32 : Option (Grid 12) := box27686_30_gram752_run32Rows.map Grid.ofRows
private theorem box27686_30_gram752_run32_eq : (box27686_30_gram752_run0.bind (run row27686Orientation.signs 6 0xa15252b6b5732173b732b7a8)) = box27686_30_gram752_run32 := by decide +kernel

private theorem box27686_30_gram752_run : box27686_30_gram750_right.bind (run row27686Orientation.signs 38 0xa15252b6b5732173b732b7a8b2a8b265b573527382a1ba81b78132a0b7a8b198b193ba83b39887939873a27382739173974087a381a390a3a9835371a3414031327075a3a073537143717031) = box27686_30_gram752_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa15252b6b5732173b732b7a8b2a8b265b573527382a1ba81b78132a0b7a8b198b193ba83b39887939873a27382739173974087a381a390a3a9835371a3414031327075a3a073537143717031 box27686_30_gram752_run0_eq (box27686_30_gram752_run32_eq)

def box27686_30_gram752 : Tree 12 := .close 38 0xa15252b6b5732173b732b7a8b2a8b265b573527382a1ba81b78132a0b7a8b198b193ba83b39887939873a27382739173974087a381a390a3a9835371a3414031327075a3a073537143717031
private theorem box27686_30_gram752_checked : box27686_30_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram750_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram752_run (by decide +kernel)

def box27686_30_gram750 : Tree 12 := .split 7 0xa940a051a0315073a34175a1a471 3 7 (-7520441791939) box27686_30_gram751 box27686_30_gram752
private theorem box27686_30_gram750_checked : box27686_30_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram750_run box27686_30_gram750_left_eq box27686_30_gram750_right_eq box27686_30_gram751_checked box27686_30_gram752_checked

def box27686_30_gram742 : Tree 12 := .split 14 0x984084938073987184714031974084a787a3a471a371437197417031 1 10 (152108529444469) box27686_30_gram743 box27686_30_gram750
theorem box27686_30_gram742_checked : box27686_30_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram741_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram742_run box27686_30_gram742_left_eq box27686_30_gram742_right_eq box27686_30_gram743_checked box27686_30_gram750_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
