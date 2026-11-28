module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram719_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031))).map Grid.toRows)
private def box27686_29_gram720_run0 : Option (Grid 12) := box27686_29_gram720_run0Rows.map Grid.ofRows
private theorem box27686_29_gram720_run0_eq : (box27686_29_gram719_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031)) = box27686_29_gram720_run0 := by decide +kernel

private theorem box27686_29_gram720_run : box27686_29_gram719_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031) = box27686_29_gram720_run0 :=
  box27686_29_gram720_run0_eq

private def box27686_29_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram720_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram720_left : Option (Grid 12) := box27686_29_gram720_leftRows.map Grid.ofRows
private theorem box27686_29_gram720_left_eq : splitChild? row27686Orientation.signs box27686_29_gram720_run0 0 0 1 10 (152048157180319) false = box27686_29_gram720_left := by decide +kernel

private def box27686_29_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram720_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram720_right : Option (Grid 12) := box27686_29_gram720_rightRows.map Grid.ofRows
private theorem box27686_29_gram720_right_eq : splitChild? row27686Orientation.signs box27686_29_gram720_run0 0 0 1 10 (152048157180319) true = box27686_29_gram720_right := by decide +kernel

private def box27686_29_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_29_gram721_run0 : Option (Grid 12) := box27686_29_gram721_run0Rows.map Grid.ofRows
private theorem box27686_29_gram721_run0_eq : (box27686_29_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_29_gram721_run0 := by decide +kernel

private theorem box27686_29_gram721_run : box27686_29_gram720_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_29_gram721_run0 :=
  box27686_29_gram721_run0_eq

private def box27686_29_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram721_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram721_left : Option (Grid 12) := box27686_29_gram721_leftRows.map Grid.ofRows
private theorem box27686_29_gram721_left_eq : splitChild? row27686Orientation.signs box27686_29_gram721_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram721_left := by decide +kernel

private def box27686_29_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram721_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram721_right : Option (Grid 12) := box27686_29_gram721_rightRows.map Grid.ofRows
private theorem box27686_29_gram721_right_eq : splitChild? row27686Orientation.signs box27686_29_gram721_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram721_right := by decide +kernel

private def box27686_29_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram721_left.bind (run row27686Orientation.signs 7 0xb39887939873974087a370313270))).map Grid.toRows)
private def box27686_29_gram722_run0 : Option (Grid 12) := box27686_29_gram722_run0Rows.map Grid.ofRows
private theorem box27686_29_gram722_run0_eq : (box27686_29_gram721_left.bind (run row27686Orientation.signs 7 0xb39887939873974087a370313270)) = box27686_29_gram722_run0 := by decide +kernel

private theorem box27686_29_gram722_run : box27686_29_gram721_left.bind (run row27686Orientation.signs 7 0xb39887939873974087a370313270) = box27686_29_gram722_run0 :=
  box27686_29_gram722_run0_eq

private def box27686_29_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram722_run0 0 0 1 7 (-113703201419465) false).map Grid.toRows)
private def box27686_29_gram722_left : Option (Grid 12) := box27686_29_gram722_leftRows.map Grid.ofRows
private theorem box27686_29_gram722_left_eq : splitChild? row27686Orientation.signs box27686_29_gram722_run0 0 0 1 7 (-113703201419465) false = box27686_29_gram722_left := by decide +kernel

private def box27686_29_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram722_run0 0 0 1 7 (-113703201419465) true).map Grid.toRows)
private def box27686_29_gram722_right : Option (Grid 12) := box27686_29_gram722_rightRows.map Grid.ofRows
private theorem box27686_29_gram722_right_eq : splitChild? row27686Orientation.signs box27686_29_gram722_run0 0 0 1 7 (-113703201419465) true = box27686_29_gram722_right := by decide +kernel

private def box27686_29_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram722_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0a9409740b7a8b398b19887939873a2735273917381739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram723_run0 : Option (Grid 12) := box27686_29_gram723_run0Rows.map Grid.ofRows
private theorem box27686_29_gram723_run0_eq : (box27686_29_gram722_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0a9409740b7a8b398b19887939873a2735273917381739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031)) = box27686_29_gram723_run0 := by decide +kernel

private def box27686_29_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram723_run0.bind (run row27686Orientation.signs 16 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0))).map Grid.toRows)
private def box27686_29_gram723_run32 : Option (Grid 12) := box27686_29_gram723_run32Rows.map Grid.ofRows
private theorem box27686_29_gram723_run32_eq : (box27686_29_gram723_run0.bind (run row27686Orientation.signs 16 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0)) = box27686_29_gram723_run32 := by decide +kernel

private theorem box27686_29_gram723_run : box27686_29_gram722_left.bind (run row27686Orientation.signs 48 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0a9409740b7a8b398b19887939873a2735273917381739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031) = box27686_29_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0a9409740b7a8b398b19887939873a2735273917381739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031 box27686_29_gram723_run0_eq (box27686_29_gram723_run32_eq)

def box27686_29_gram723 : Tree 12 := .close 48 0xb753b562b732b3a9a9b8b7a8b2a8b375b2659873b573a2738273ba81b78132a0a9409740b7a8b398b19887939873a2735273917381739073ba815371a051503140313270974087a3b1938173a07390735073914375a1a471a371537143717031
private theorem box27686_29_gram723_checked : box27686_29_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram722_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram723_run (by decide +kernel)

private def box27686_29_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram722_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352ba81b78197406320b7a8b398b1989873a27352739173817321736052503140313270a940974087a3b19390835273a0738073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram724_run0 : Option (Grid 12) := box27686_29_gram724_run0Rows.map Grid.ofRows
private theorem box27686_29_gram724_run0_eq : (box27686_29_gram722_right.bind (run row27686Orientation.signs 32 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352ba81b78197406320b7a8b398b1989873a27352739173817321736052503140313270a940974087a3b19390835273a0738073914375a1a471a371537143717031)) = box27686_29_gram724_run0 := by decide +kernel

private def box27686_29_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram724_run0.bind (run row27686Orientation.signs 19 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352))).map Grid.toRows)
private def box27686_29_gram724_run32 : Option (Grid 12) := box27686_29_gram724_run32Rows.map Grid.ofRows
private theorem box27686_29_gram724_run32_eq : (box27686_29_gram724_run0.bind (run row27686Orientation.signs 19 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352)) = box27686_29_gram724_run32 := by decide +kernel

private theorem box27686_29_gram724_run : box27686_29_gram722_right.bind (run row27686Orientation.signs 51 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352ba81b78197406320b7a8b398b1989873a27352739173817321736052503140313270a940974087a3b19390835273a0738073914375a1a471a371537143717031) = box27686_29_gram724_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352ba81b78197406320b7a8b398b1989873a27352739173817321736052503140313270a940974087a3b19390835273a0738073914375a1a471a371537143717031 box27686_29_gram724_run0_eq (box27686_29_gram724_run32_eq)

def box27686_29_gram724 : Tree 12 := .close 51 0xb753b562b732b261b3a9a9b8b7a8b2a8b19861a5b265b18484939873b57382739173a6536352ba81b78197406320b7a8b398b1989873a27352739173817321736052503140313270a940974087a3b19390835273a0738073914375a1a471a371537143717031
private theorem box27686_29_gram724_checked : box27686_29_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram722_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram724_run (by decide +kernel)

def box27686_29_gram722 : Tree 12 := .split 7 0xb39887939873974087a370313270 1 7 (-113703201419465) box27686_29_gram723 box27686_29_gram724
private theorem box27686_29_gram722_checked : box27686_29_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram721_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram722_run box27686_29_gram722_left_eq box27686_29_gram722_right_eq box27686_29_gram723_checked box27686_29_gram724_checked

private def box27686_29_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram721_right.bind (run row27686Orientation.signs 32 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8b7a8ba81b781b398b198b19398739173817397409140b39887939873907397409073974087a3a2735273a051a341503140313270a07390735073537143717031))).map Grid.toRows)
private def box27686_29_gram725_run0 : Option (Grid 12) := box27686_29_gram725_run0Rows.map Grid.ofRows
private theorem box27686_29_gram725_run0_eq : (box27686_29_gram721_right.bind (run row27686Orientation.signs 32 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8b7a8ba81b781b398b198b19398739173817397409140b39887939873907397409073974087a3a2735273a051a341503140313270a07390735073537143717031)) = box27686_29_gram725_run0 := by decide +kernel

private def box27686_29_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram725_run0.bind (run row27686Orientation.signs 25 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8))).map Grid.toRows)
private def box27686_29_gram725_run32 : Option (Grid 12) := box27686_29_gram725_run32Rows.map Grid.ofRows
private theorem box27686_29_gram725_run32_eq : (box27686_29_gram725_run0.bind (run row27686Orientation.signs 25 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8)) = box27686_29_gram725_run32 := by decide +kernel

private theorem box27686_29_gram725_run : box27686_29_gram721_right.bind (run row27686Orientation.signs 57 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8b7a8ba81b781b398b198b19398739173817397409140b39887939873907397409073974087a3a2735273a051a341503140313270a07390735073537143717031) = box27686_29_gram725_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8b7a8ba81b781b398b198b19398739173817397409140b39887939873907397409073974087a3a2735273a051a341503140313270a07390735073537143717031 box27686_29_gram725_run0_eq (box27686_29_gram725_run32_eq)

private def box27686_29_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram725_run32 0 0 1 7 (-113703201419465) false).map Grid.toRows)
private def box27686_29_gram725_left : Option (Grid 12) := box27686_29_gram725_leftRows.map Grid.ofRows
private theorem box27686_29_gram725_left_eq : splitChild? row27686Orientation.signs box27686_29_gram725_run32 0 0 1 7 (-113703201419465) false = box27686_29_gram725_left := by decide +kernel

private def box27686_29_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram725_run32 0 0 1 7 (-113703201419465) true).map Grid.toRows)
private def box27686_29_gram725_right : Option (Grid 12) := box27686_29_gram725_rightRows.map Grid.ofRows
private theorem box27686_29_gram725_right_eq : splitChild? row27686Orientation.signs box27686_29_gram725_run32 0 0 1 7 (-113703201419465) true = box27686_29_gram725_right := by decide +kernel

private def box27686_29_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram725_left.bind (run row27686Orientation.signs 26 0xa17575b4a1b4b174b7a3ba93b493ba835471a940b3a9a3b8b397b375b175ba93b793b193b573a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram726_run0 : Option (Grid 12) := box27686_29_gram726_run0Rows.map Grid.ofRows
private theorem box27686_29_gram726_run0_eq : (box27686_29_gram725_left.bind (run row27686Orientation.signs 26 0xa17575b4a1b4b174b7a3ba93b493ba835471a940b3a9a3b8b397b375b175ba93b793b193b573a07375a1a471a371537143717031)) = box27686_29_gram726_run0 := by decide +kernel

private theorem box27686_29_gram726_run : box27686_29_gram725_left.bind (run row27686Orientation.signs 26 0xa17575b4a1b4b174b7a3ba93b493ba835471a940b3a9a3b8b397b375b175ba93b793b193b573a07375a1a471a371537143717031) = box27686_29_gram726_run0 :=
  box27686_29_gram726_run0_eq

def box27686_29_gram726 : Tree 12 := .close 26 0xa17575b4a1b4b174b7a3ba93b493ba835471a940b3a9a3b8b397b375b175ba93b793b193b573a07375a1a471a371537143717031
private theorem box27686_29_gram726_checked : box27686_29_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram726_run (by decide +kernel)

private def box27686_29_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram725_right.bind (run row27686Orientation.signs 14 0xba93ba83a940a3b9a3b8b397b37590a3ba93b793a073a37153717031))).map Grid.toRows)
private def box27686_29_gram727_run0 : Option (Grid 12) := box27686_29_gram727_run0Rows.map Grid.ofRows
private theorem box27686_29_gram727_run0_eq : (box27686_29_gram725_right.bind (run row27686Orientation.signs 14 0xba93ba83a940a3b9a3b8b397b37590a3ba93b793a073a37153717031)) = box27686_29_gram727_run0 := by decide +kernel

private theorem box27686_29_gram727_run : box27686_29_gram725_right.bind (run row27686Orientation.signs 14 0xba93ba83a940a3b9a3b8b397b37590a3ba93b793a073a37153717031) = box27686_29_gram727_run0 :=
  box27686_29_gram727_run0_eq

def box27686_29_gram727 : Tree 12 := .close 14 0xba93ba83a940a3b9a3b8b397b37590a3ba93b793a073a37153717031
private theorem box27686_29_gram727_checked : box27686_29_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram727_run (by decide +kernel)

def box27686_29_gram725 : Tree 12 := .split 57 0xa9b8b7a8b375ba93b793b375b793b375b732b265b573b79292a0a940b265b5739073b792b26597a392a3b57392a0a940a9b8b7a8ba81b781b398b198b19398739173817397409140b39887939873907397409073974087a3a2735273a051a341503140313270a07390735073537143717031 1 7 (-113703201419465) box27686_29_gram726 box27686_29_gram727
private theorem box27686_29_gram725_checked : box27686_29_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram721_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram725_run box27686_29_gram725_left_eq box27686_29_gram725_right_eq box27686_29_gram726_checked box27686_29_gram727_checked

def box27686_29_gram721 : Tree 12 := .split 2 0x75a1a471 3 7 (-7985284099849) box27686_29_gram722 box27686_29_gram725
private theorem box27686_29_gram721_checked : box27686_29_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram720_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram721_run box27686_29_gram721_left_eq box27686_29_gram721_right_eq box27686_29_gram722_checked box27686_29_gram725_checked

private def box27686_29_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram720_right.bind (run row27686Orientation.signs 7 0xa940a051a983a341507375a1a471))).map Grid.toRows)
private def box27686_29_gram728_run0 : Option (Grid 12) := box27686_29_gram728_run0Rows.map Grid.ofRows
private theorem box27686_29_gram728_run0_eq : (box27686_29_gram720_right.bind (run row27686Orientation.signs 7 0xa940a051a983a341507375a1a471)) = box27686_29_gram728_run0 := by decide +kernel

private theorem box27686_29_gram728_run : box27686_29_gram720_right.bind (run row27686Orientation.signs 7 0xa940a051a983a341507375a1a471) = box27686_29_gram728_run0 :=
  box27686_29_gram728_run0_eq

private def box27686_29_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram728_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram728_left : Option (Grid 12) := box27686_29_gram728_leftRows.map Grid.ofRows
private theorem box27686_29_gram728_left_eq : splitChild? row27686Orientation.signs box27686_29_gram728_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram728_left := by decide +kernel

private def box27686_29_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram728_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram728_right : Option (Grid 12) := box27686_29_gram728_rightRows.map Grid.ofRows
private theorem box27686_29_gram728_right_eq : splitChild? row27686Orientation.signs box27686_29_gram728_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram728_right := by decide +kernel

private def box27686_29_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram728_left.bind (run row27686Orientation.signs 32 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265b573817382a1ba81b781b7a8b398b1988793b193ba839873a2738273527391739740b39887a398735371a34140313270974087a375a381a390a3537143717031))).map Grid.toRows)
private def box27686_29_gram729_run0 : Option (Grid 12) := box27686_29_gram729_run0Rows.map Grid.ofRows
private theorem box27686_29_gram729_run0_eq : (box27686_29_gram728_left.bind (run row27686Orientation.signs 32 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265b573817382a1ba81b781b7a8b398b1988793b193ba839873a2738273527391739740b39887a398735371a34140313270974087a375a381a390a3537143717031)) = box27686_29_gram729_run0 := by decide +kernel

private def box27686_29_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram729_run0.bind (run row27686Orientation.signs 16 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265))).map Grid.toRows)
private def box27686_29_gram729_run32 : Option (Grid 12) := box27686_29_gram729_run32Rows.map Grid.ofRows
private theorem box27686_29_gram729_run32_eq : (box27686_29_gram729_run0.bind (run row27686Orientation.signs 16 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265)) = box27686_29_gram729_run32 := by decide +kernel

private theorem box27686_29_gram729_run : box27686_29_gram728_left.bind (run row27686Orientation.signs 48 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265b573817382a1ba81b781b7a8b398b1988793b193ba839873a2738273527391739740b39887a398735371a34140313270974087a375a381a390a3537143717031) = box27686_29_gram729_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265b573817382a1ba81b781b7a8b398b1988793b193ba839873a2738273527391739740b39887a398735371a34140313270974087a375a381a390a3537143717031 box27686_29_gram729_run0_eq (box27686_29_gram729_run32_eq)

def box27686_29_gram729 : Tree 12 := .close 48 0xb793b7535372b562b352b2a852b6b265b573b732ba81b781b7a8b2a8b198b265b573817382a1ba81b781b7a8b398b1988793b193ba839873a2738273527391739740b39887a398735371a34140313270974087a375a381a390a3537143717031
private theorem box27686_29_gram729_checked : box27686_29_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram729_run (by decide +kernel)

private def box27686_29_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram728_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573a273827352732173ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a387939873a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_29_gram730_run0 : Option (Grid 12) := box27686_29_gram730_run0Rows.map Grid.ofRows
private theorem box27686_29_gram730_run0_eq : (box27686_29_gram728_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b7a8b2a8b265b573a273827352732173ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a387939873a34140313270a940974087a375a390a3a073537143717031)) = box27686_29_gram730_run0 := by decide +kernel

private def box27686_29_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram730_run0.bind (run row27686Orientation.signs 10 0xa15252b6b573b732b7a8b2a8b265b573a2738273))).map Grid.toRows)
private def box27686_29_gram730_run32 : Option (Grid 12) := box27686_29_gram730_run32Rows.map Grid.ofRows
private theorem box27686_29_gram730_run32_eq : (box27686_29_gram730_run0.bind (run row27686Orientation.signs 10 0xa15252b6b573b732b7a8b2a8b265b573a2738273)) = box27686_29_gram730_run32 := by decide +kernel

private theorem box27686_29_gram730_run : box27686_29_gram728_right.bind (run row27686Orientation.signs 42 0xa15252b6b573b732b7a8b2a8b265b573a273827352732173ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a387939873a34140313270a940974087a375a390a3a073537143717031) = box27686_29_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa15252b6b573b732b7a8b2a8b265b573a273827352732173ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a387939873a34140313270a940974087a375a390a3a073537143717031 box27686_29_gram730_run0_eq (box27686_29_gram730_run32_eq)

def box27686_29_gram730 : Tree 12 := .close 42 0xa15252b6b573b732b7a8b2a8b265b573a273827352732173ba81b781b7a8b398b1988793b193ba8398739173817397409140b39887a390a387939873a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_29_gram730_checked : box27686_29_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram730_run (by decide +kernel)

def box27686_29_gram728 : Tree 12 := .split 7 0xa940a051a983a341507375a1a471 3 7 (-7985284099849) box27686_29_gram729 box27686_29_gram730
private theorem box27686_29_gram728_checked : box27686_29_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram720_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram728_run box27686_29_gram728_left_eq box27686_29_gram728_right_eq box27686_29_gram729_checked box27686_29_gram730_checked

def box27686_29_gram720 : Tree 12 := .split 13 0x984084938073987184714031974087a38473a371437197417031 1 10 (152048157180319) box27686_29_gram721 box27686_29_gram728
theorem box27686_29_gram720_checked : box27686_29_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram720_run box27686_29_gram720_left_eq box27686_29_gram720_right_eq box27686_29_gram721_checked box27686_29_gram728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
