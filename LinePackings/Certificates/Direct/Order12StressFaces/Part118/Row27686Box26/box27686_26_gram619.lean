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
private def box27686_26_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram605_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_26_gram619_run0 : Option (Grid 12) := box27686_26_gram619_run0Rows.map Grid.ofRows
private theorem box27686_26_gram619_run0_eq : (box27686_26_gram605_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_26_gram619_run0 := by decide +kernel

private theorem box27686_26_gram619_run : box27686_26_gram605_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_26_gram619_run0 :=
  box27686_26_gram619_run0_eq

private def box27686_26_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram619_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram619_left : Option (Grid 12) := box27686_26_gram619_leftRows.map Grid.ofRows
private theorem box27686_26_gram619_left_eq : splitChild? row27686Orientation.signs box27686_26_gram619_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram619_left := by decide +kernel

private def box27686_26_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram619_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram619_right : Option (Grid 12) := box27686_26_gram619_rightRows.map Grid.ofRows
private theorem box27686_26_gram619_right_eq : splitChild? row27686Orientation.signs box27686_26_gram619_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram619_right := by decide +kernel

private def box27686_26_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram619_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031))).map Grid.toRows)
private def box27686_26_gram620_run0 : Option (Grid 12) := box27686_26_gram620_run0Rows.map Grid.ofRows
private theorem box27686_26_gram620_run0_eq : (box27686_26_gram619_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031)) = box27686_26_gram620_run0 := by decide +kernel

private theorem box27686_26_gram620_run : box27686_26_gram619_left.bind (run row27686Orientation.signs 13 0x984084938073987184714031974087a38473a371437197417031) = box27686_26_gram620_run0 :=
  box27686_26_gram620_run0_eq

private def box27686_26_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram620_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram620_left : Option (Grid 12) := box27686_26_gram620_leftRows.map Grid.ofRows
private theorem box27686_26_gram620_left_eq : splitChild? row27686Orientation.signs box27686_26_gram620_run0 0 0 1 10 (151863933498162) false = box27686_26_gram620_left := by decide +kernel

private def box27686_26_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram620_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram620_right : Option (Grid 12) := box27686_26_gram620_rightRows.map Grid.ofRows
private theorem box27686_26_gram620_right_eq : splitChild? row27686Orientation.signs box27686_26_gram620_run0 0 0 1 10 (151863933498162) true = box27686_26_gram620_right := by decide +kernel

private def box27686_26_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram620_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_26_gram621_run0 : Option (Grid 12) := box27686_26_gram621_run0Rows.map Grid.ofRows
private theorem box27686_26_gram621_run0_eq : (box27686_26_gram620_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_26_gram621_run0 := by decide +kernel

private theorem box27686_26_gram621_run : box27686_26_gram620_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_26_gram621_run0 :=
  box27686_26_gram621_run0_eq

private def box27686_26_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram621_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram621_left : Option (Grid 12) := box27686_26_gram621_leftRows.map Grid.ofRows
private theorem box27686_26_gram621_left_eq : splitChild? row27686Orientation.signs box27686_26_gram621_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram621_left := by decide +kernel

private def box27686_26_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram621_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram621_right : Option (Grid 12) := box27686_26_gram621_rightRows.map Grid.ofRows
private theorem box27686_26_gram621_right_eq : splitChild? row27686Orientation.signs box27686_26_gram621_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram621_right := by decide +kernel

private def box27686_26_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram621_left.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173ba8192a0a940b398b1988793b19398739073a0519740b3989873a273527391738173217390735073503140313270974087a375a38793a983a371537143717031))).map Grid.toRows)
private def box27686_26_gram622_run0 : Option (Grid 12) := box27686_26_gram622_run0Rows.map Grid.ofRows
private theorem box27686_26_gram622_run0_eq : (box27686_26_gram621_left.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173ba8192a0a940b398b1988793b19398739073a0519740b3989873a273527391738173217390735073503140313270974087a375a38793a983a371537143717031)) = box27686_26_gram622_run0 := by decide +kernel

private def box27686_26_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram622_run0.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173))).map Grid.toRows)
private def box27686_26_gram622_run32 : Option (Grid 12) := box27686_26_gram622_run32Rows.map Grid.ofRows
private theorem box27686_26_gram622_run32_eq : (box27686_26_gram622_run0.bind (run row27686Orientation.signs 32 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173)) = box27686_26_gram622_run32 := by decide +kernel

private def box27686_26_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram622_run32.bind (run row27686Orientation.signs 15 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940))).map Grid.toRows)
private def box27686_26_gram622_run64 : Option (Grid 12) := box27686_26_gram622_run64Rows.map Grid.ofRows
private theorem box27686_26_gram622_run64_eq : (box27686_26_gram622_run32.bind (run row27686Orientation.signs 15 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940)) = box27686_26_gram622_run64 := by decide +kernel

private theorem box27686_26_gram622_run : box27686_26_gram621_left.bind (run row27686Orientation.signs 79 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173ba8192a0a940b398b1988793b19398739073a0519740b3989873a273527391738173217390735073503140313270974087a375a38793a983a371537143717031) = box27686_26_gram622_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173ba8192a0a940b398b1988793b19398739073a0519740b3989873a273527391738173217390735073503140313270974087a375a38793a983a371537143717031 box27686_26_gram622_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173 box27686_26_gram622_run32_eq (box27686_26_gram622_run64_eq))

def box27686_26_gram622 : Tree 12 := .close 79 0xb2535372b562b3a9a3b8b2a8b38752b6b375b265ba93b793b57382b1a940a9b8b7a8b2a852b6b1a5b375b265ba93b793b5739073b732a940b375b26597a3b5739073b792a9b8b7a8b26597a392a3b573ba81b781a9b8b7a8b19882738173ba8192a0a940b398b1988793b19398739073a0519740b3989873a273527391738173217390735073503140313270974087a375a38793a983a371537143717031
private theorem box27686_26_gram622_checked : box27686_26_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram622_run (by decide +kernel)

private def box27686_26_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram621_right.bind (run row27686Orientation.signs 13 0xb39887939873a940974087a3a9839873a051a341403143717031))).map Grid.toRows)
private def box27686_26_gram623_run0 : Option (Grid 12) := box27686_26_gram623_run0Rows.map Grid.ofRows
private theorem box27686_26_gram623_run0_eq : (box27686_26_gram621_right.bind (run row27686Orientation.signs 13 0xb39887939873a940974087a3a9839873a051a341403143717031)) = box27686_26_gram623_run0 := by decide +kernel

private theorem box27686_26_gram623_run : box27686_26_gram621_right.bind (run row27686Orientation.signs 13 0xb39887939873a940974087a3a9839873a051a341403143717031) = box27686_26_gram623_run0 :=
  box27686_26_gram623_run0_eq

private def box27686_26_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram623_run0 0 0 1 7 (-112569624499099) false).map Grid.toRows)
private def box27686_26_gram623_left : Option (Grid 12) := box27686_26_gram623_leftRows.map Grid.ofRows
private theorem box27686_26_gram623_left_eq : splitChild? row27686Orientation.signs box27686_26_gram623_run0 0 0 1 7 (-112569624499099) false = box27686_26_gram623_left := by decide +kernel

private def box27686_26_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram623_run0 0 0 1 7 (-112569624499099) true).map Grid.toRows)
private def box27686_26_gram623_right : Option (Grid 12) := box27686_26_gram623_rightRows.map Grid.ofRows
private theorem box27686_26_gram623_right_eq : splitChild? row27686Orientation.signs box27686_26_gram623_run0 0 0 1 7 (-112569624499099) true = box27686_26_gram623_right := by decide +kernel

private def box27686_26_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram623_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram624_run0 : Option (Grid 12) := box27686_26_gram624_run0Rows.map Grid.ofRows
private theorem box27686_26_gram624_run0_eq : (box27686_26_gram623_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173a0739073914375a1a471a37143717031)) = box27686_26_gram624_run0 := by decide +kernel

private def box27686_26_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram624_run0.bind (run row27686Orientation.signs 4 0xb753b562b732b3a9))).map Grid.toRows)
private def box27686_26_gram624_run32 : Option (Grid 12) := box27686_26_gram624_run32Rows.map Grid.ofRows
private theorem box27686_26_gram624_run32_eq : (box27686_26_gram624_run0.bind (run row27686Orientation.signs 4 0xb753b562b732b3a9)) = box27686_26_gram624_run32 := by decide +kernel

private theorem box27686_26_gram624_run : box27686_26_gram623_left.bind (run row27686Orientation.signs 36 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173a0739073914375a1a471a37143717031) = box27686_26_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173a0739073914375a1a471a37143717031 box27686_26_gram624_run0_eq (box27686_26_gram624_run32_eq)

def box27686_26_gram624 : Tree 12 := .close 36 0xb753b562b732b3a9a9b8b7a8b2a882a7b26587939873b573a27382735273ba81b78153713270a9409740b198b79497a387a3b193a9838173a0739073914375a1a471a37143717031
private theorem box27686_26_gram624_checked : box27686_26_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram624_run (by decide +kernel)

private def box27686_26_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram623_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b198b79497a3b193a9838173a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram625_run0 : Option (Grid 12) := box27686_26_gram625_run0Rows.map Grid.ofRows
private theorem box27686_26_gram625_run0_eq : (box27686_26_gram623_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b198b79497a3b193a9838173a0739073914375a1a471a37143717031)) = box27686_26_gram625_run0 := by decide +kernel

private def box27686_26_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram625_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_26_gram625_run32 : Option (Grid 12) := box27686_26_gram625_run32Rows.map Grid.ofRows
private theorem box27686_26_gram625_run32_eq : (box27686_26_gram625_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_26_gram625_run32 := by decide +kernel

private theorem box27686_26_gram625_run : box27686_26_gram623_right.bind (run row27686Orientation.signs 33 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b198b79497a3b193a9838173a0739073914375a1a471a37143717031) = box27686_26_gram625_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b198b79497a3b193a9838173a0739073914375a1a471a37143717031 box27686_26_gram625_run0_eq (box27686_26_gram625_run32_eq)

def box27686_26_gram625 : Tree 12 := .close 33 0xb753b562b732b3a9a9b8b7a8b2a8b2659873b573a27382735273ba81b78153713270a9409740b198b79497a3b193a9838173a0739073914375a1a471a37143717031
private theorem box27686_26_gram625_checked : box27686_26_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram625_run (by decide +kernel)

def box27686_26_gram623 : Tree 12 := .split 13 0xb39887939873a940974087a3a9839873a051a341403143717031 1 7 (-112569624499099) box27686_26_gram624 box27686_26_gram625
private theorem box27686_26_gram623_checked : box27686_26_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram621_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram623_run box27686_26_gram623_left_eq box27686_26_gram623_right_eq box27686_26_gram624_checked box27686_26_gram625_checked

def box27686_26_gram621 : Tree 12 := .split 2 0x75a1a471 3 7 (-9372321647120) box27686_26_gram622 box27686_26_gram623
private theorem box27686_26_gram621_checked : box27686_26_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram621_run box27686_26_gram621_left_eq box27686_26_gram621_right_eq box27686_26_gram622_checked box27686_26_gram623_checked

private def box27686_26_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram620_right.bind (run row27686Orientation.signs 10 0x974090a3a94087a3a983a341a04175a1a471a031))).map Grid.toRows)
private def box27686_26_gram626_run0 : Option (Grid 12) := box27686_26_gram626_run0Rows.map Grid.ofRows
private theorem box27686_26_gram626_run0_eq : (box27686_26_gram620_right.bind (run row27686Orientation.signs 10 0x974090a3a94087a3a983a341a04175a1a471a031)) = box27686_26_gram626_run0 := by decide +kernel

private theorem box27686_26_gram626_run : box27686_26_gram620_right.bind (run row27686Orientation.signs 10 0x974090a3a94087a3a983a341a04175a1a471a031) = box27686_26_gram626_run0 :=
  box27686_26_gram626_run0_eq

private def box27686_26_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram626_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram626_left : Option (Grid 12) := box27686_26_gram626_leftRows.map Grid.ofRows
private theorem box27686_26_gram626_left_eq : splitChild? row27686Orientation.signs box27686_26_gram626_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram626_left := by decide +kernel

private def box27686_26_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram626_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram626_right : Option (Grid 12) := box27686_26_gram626_rightRows.map Grid.ofRows
private theorem box27686_26_gram626_right_eq : splitChild? row27686Orientation.signs box27686_26_gram626_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram626_right := by decide +kernel

private def box27686_26_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram626_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793b193ba83b7839873b5739740b7a8b3988793ba83b78398739573a2735273917381735371403132709740b39887a375a390a387939873a073a371537143717031))).map Grid.toRows)
private def box27686_26_gram627_run0 : Option (Grid 12) := box27686_26_gram627_run0Rows.map Grid.ofRows
private theorem box27686_26_gram627_run0_eq : (box27686_26_gram626_left.bind (run row27686Orientation.signs 32 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793b193ba83b7839873b5739740b7a8b3988793ba83b78398739573a2735273917381735371403132709740b39887a375a390a387939873a073a371537143717031)) = box27686_26_gram627_run0 := by decide +kernel

private def box27686_26_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram627_run0.bind (run row27686Orientation.signs 27 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793))).map Grid.toRows)
private def box27686_26_gram627_run32 : Option (Grid 12) := box27686_26_gram627_run32Rows.map Grid.ofRows
private theorem box27686_26_gram627_run32_eq : (box27686_26_gram627_run0.bind (run row27686Orientation.signs 27 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793)) = box27686_26_gram627_run32 := by decide +kernel

private theorem box27686_26_gram627_run : box27686_26_gram626_left.bind (run row27686Orientation.signs 59 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793b193ba83b7839873b5739740b7a8b3988793ba83b78398739573a2735273917381735371403132709740b39887a375a390a387939873a073a371537143717031) = box27686_26_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793b193ba83b7839873b5739740b7a8b3988793ba83b78398739573a2735273917381735371403132709740b39887a375a390a387939873a073a371537143717031 box27686_26_gram627_run0_eq (box27686_26_gram627_run32_eq)

def box27686_26_gram627 : Tree 12 := .close 59 0x73b5b79575b3b793b573b562b73295b8b7a8b2a852b6b375b265b7a3b57385738273b732ba81b7818571b7a8b398b198b375b2658793b193ba83b7839873b5739740b7a8b3988793ba83b78398739573a2735273917381735371403132709740b39887a375a390a387939873a073a371537143717031
private theorem box27686_26_gram627_checked : box27686_26_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram627_run (by decide +kernel)

private def box27686_26_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram626_right.bind (run row27686Orientation.signs 29 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba83987391739740b39887a39873a273527340313270974043717031))).map Grid.toRows)
private def box27686_26_gram628_run0 : Option (Grid 12) := box27686_26_gram628_run0Rows.map Grid.ofRows
private theorem box27686_26_gram628_run0_eq : (box27686_26_gram626_right.bind (run row27686Orientation.signs 29 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba83987391739740b39887a39873a273527340313270974043717031)) = box27686_26_gram628_run0 := by decide +kernel

private theorem box27686_26_gram628_run : box27686_26_gram626_right.bind (run row27686Orientation.signs 29 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba83987391739740b39887a39873a273527340313270974043717031) = box27686_26_gram628_run0 :=
  box27686_26_gram628_run0_eq

def box27686_26_gram628 : Tree 12 := .close 29 0x52b6b573b732b7a8b2a8b265b5738273ba81b781b7a8b398b1988793b193ba83987391739740b39887a39873a273527340313270974043717031
private theorem box27686_26_gram628_checked : box27686_26_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram628_run (by decide +kernel)

def box27686_26_gram626 : Tree 12 := .split 10 0x974090a3a94087a3a983a341a04175a1a471a031 3 7 (-9372321647120) box27686_26_gram627 box27686_26_gram628
private theorem box27686_26_gram626_checked : box27686_26_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram626_run box27686_26_gram626_left_eq box27686_26_gram626_right_eq box27686_26_gram627_checked box27686_26_gram628_checked

def box27686_26_gram620 : Tree 12 := .split 13 0x984084938073987184714031974087a38473a371437197417031 1 10 (151863933498162) box27686_26_gram621 box27686_26_gram626
private theorem box27686_26_gram620_checked : box27686_26_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram619_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram620_run box27686_26_gram620_left_eq box27686_26_gram620_right_eq box27686_26_gram621_checked box27686_26_gram626_checked

private def box27686_26_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram619_right.bind (run row27686Orientation.signs 20 0x984084939840847197314031327084a787a38493a073807398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram629_run0 : Option (Grid 12) := box27686_26_gram629_run0Rows.map Grid.ofRows
private theorem box27686_26_gram629_run0_eq : (box27686_26_gram619_right.bind (run row27686Orientation.signs 20 0x984084939840847197314031327084a787a38493a073807398539543a4715471a371537143717031)) = box27686_26_gram629_run0 := by decide +kernel

private theorem box27686_26_gram629_run : box27686_26_gram619_right.bind (run row27686Orientation.signs 20 0x984084939840847197314031327084a787a38493a073807398539543a4715471a371537143717031) = box27686_26_gram629_run0 :=
  box27686_26_gram629_run0_eq

private def box27686_26_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram629_run0 0 0 1 10 (151863933498162) false).map Grid.toRows)
private def box27686_26_gram629_left : Option (Grid 12) := box27686_26_gram629_leftRows.map Grid.ofRows
private theorem box27686_26_gram629_left_eq : splitChild? row27686Orientation.signs box27686_26_gram629_run0 0 0 1 10 (151863933498162) false = box27686_26_gram629_left := by decide +kernel

private def box27686_26_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram629_run0 0 0 1 10 (151863933498162) true).map Grid.toRows)
private def box27686_26_gram629_right : Option (Grid 12) := box27686_26_gram629_rightRows.map Grid.ofRows
private theorem box27686_26_gram629_right_eq : splitChild? row27686Orientation.signs box27686_26_gram629_run0 0 0 1 10 (151863933498162) true = box27686_26_gram629_right := by decide +kernel

private def box27686_26_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram629_left.bind (run row27686Orientation.signs 3 0xa98375a1a471))).map Grid.toRows)
private def box27686_26_gram630_run0 : Option (Grid 12) := box27686_26_gram630_run0Rows.map Grid.ofRows
private theorem box27686_26_gram630_run0_eq : (box27686_26_gram629_left.bind (run row27686Orientation.signs 3 0xa98375a1a471)) = box27686_26_gram630_run0 := by decide +kernel

private theorem box27686_26_gram630_run : box27686_26_gram629_left.bind (run row27686Orientation.signs 3 0xa98375a1a471) = box27686_26_gram630_run0 :=
  box27686_26_gram630_run0_eq

private def box27686_26_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram630_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram630_left : Option (Grid 12) := box27686_26_gram630_leftRows.map Grid.ofRows
private theorem box27686_26_gram630_left_eq : splitChild? row27686Orientation.signs box27686_26_gram630_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram630_left := by decide +kernel

private def box27686_26_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram630_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram630_right : Option (Grid 12) := box27686_26_gram630_rightRows.map Grid.ofRows
private theorem box27686_26_gram630_right_eq : splitChild? row27686Orientation.signs box27686_26_gram630_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram630_right := by decide +kernel

private def box27686_26_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram630_left.bind (run row27686Orientation.signs 21 0x987387939740632090a3527360525371a05140313270a94087a375a35273a0735073a371537143717031))).map Grid.toRows)
private def box27686_26_gram631_run0 : Option (Grid 12) := box27686_26_gram631_run0Rows.map Grid.ofRows
private theorem box27686_26_gram631_run0_eq : (box27686_26_gram630_left.bind (run row27686Orientation.signs 21 0x987387939740632090a3527360525371a05140313270a94087a375a35273a0735073a371537143717031)) = box27686_26_gram631_run0 := by decide +kernel

private theorem box27686_26_gram631_run : box27686_26_gram630_left.bind (run row27686Orientation.signs 21 0x987387939740632090a3527360525371a05140313270a94087a375a35273a0735073a371537143717031) = box27686_26_gram631_run0 :=
  box27686_26_gram631_run0_eq

private def box27686_26_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram631_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram631_left : Option (Grid 12) := box27686_26_gram631_leftRows.map Grid.ofRows
private theorem box27686_26_gram631_left_eq : splitChild? row27686Orientation.signs box27686_26_gram631_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram631_left := by decide +kernel

private def box27686_26_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram631_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram631_right : Option (Grid 12) := box27686_26_gram631_rightRows.map Grid.ofRows
private theorem box27686_26_gram631_right_eq : splitChild? row27686Orientation.signs box27686_26_gram631_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram631_right := by decide +kernel

private def box27686_26_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram631_left.bind (run row27686Orientation.signs 32 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a27382735273817321738073a6536352967153718741804140313270a9409740914061a587a375a390a38493a98352738173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram632_run0 : Option (Grid 12) := box27686_26_gram632_run0Rows.map Grid.ofRows
private theorem box27686_26_gram632_run0_eq : (box27686_26_gram631_left.bind (run row27686Orientation.signs 32 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a27382735273817321738073a6536352967153718741804140313270a9409740914061a587a375a390a38493a98352738173a073a65376539143635275a1a471a3716371537143717031)) = box27686_26_gram632_run0 := by decide +kernel

private def box27686_26_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram632_run0.bind (run row27686Orientation.signs 32 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a2738273527381732173))).map Grid.toRows)
private def box27686_26_gram632_run32 : Option (Grid 12) := box27686_26_gram632_run32Rows.map Grid.ofRows
private theorem box27686_26_gram632_run32_eq : (box27686_26_gram632_run0.bind (run row27686Orientation.signs 32 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a2738273527381732173)) = box27686_26_gram632_run32 := by decide +kernel

private def box27686_26_gram632_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram632_run32.bind (run row27686Orientation.signs 4 0x825185b998b695b6))).map Grid.toRows)
private def box27686_26_gram632_run64 : Option (Grid 12) := box27686_26_gram632_run64Rows.map Grid.ofRows
private theorem box27686_26_gram632_run64_eq : (box27686_26_gram632_run32.bind (run row27686Orientation.signs 4 0x825185b998b695b6)) = box27686_26_gram632_run64 := by decide +kernel

private theorem box27686_26_gram632_run : box27686_26_gram631_left.bind (run row27686Orientation.signs 68 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a27382735273817321738073a6536352967153718741804140313270a9409740914061a587a375a390a38493a98352738173a073a65376539143635275a1a471a3716371537143717031) = box27686_26_gram632_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a27382735273817321738073a6536352967153718741804140313270a9409740914061a587a375a390a38493a98352738173a073a65376539143635275a1a471a3716371537143717031 box27686_26_gram632_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a2738273527381732173 box27686_26_gram632_run32_eq (box27686_26_gram632_run64_eq))

def box27686_26_gram632 : Tree 12 := .close 68 0x825185b998b695b6529692a398739673b57395738173769263527632857153718621632192a0a940974086b9b39861a5b79475a392a38793b78390839873a27382735273817321738073a6536352967153718741804140313270a9409740914061a587a375a390a38493a98352738173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_26_gram632_checked : box27686_26_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram632_run (by decide +kernel)

private def box27686_26_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram631_right.bind (run row27686Orientation.signs 31 0x529692a396739573769263527632a9409740961061a592a390a3a2735273a6536352605240313270a940a0735073914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram633_run0 : Option (Grid 12) := box27686_26_gram633_run0Rows.map Grid.ofRows
private theorem box27686_26_gram633_run0_eq : (box27686_26_gram631_right.bind (run row27686Orientation.signs 31 0x529692a396739573769263527632a9409740961061a592a390a3a2735273a6536352605240313270a940a0735073914375a1a471a3716371537143717031)) = box27686_26_gram633_run0 := by decide +kernel

private theorem box27686_26_gram633_run : box27686_26_gram631_right.bind (run row27686Orientation.signs 31 0x529692a396739573769263527632a9409740961061a592a390a3a2735273a6536352605240313270a940a0735073914375a1a471a3716371537143717031) = box27686_26_gram633_run0 :=
  box27686_26_gram633_run0_eq

def box27686_26_gram633 : Tree 12 := .close 31 0x529692a396739573769263527632a9409740961061a592a390a3a2735273a6536352605240313270a940a0735073914375a1a471a3716371537143717031
private theorem box27686_26_gram633_checked : box27686_26_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram633_run (by decide +kernel)

def box27686_26_gram631 : Tree 12 := .split 21 0x987387939740632090a3527360525371a05140313270a94087a375a35273a0735073a371537143717031 1 7 (-101251313512863) box27686_26_gram632 box27686_26_gram633
private theorem box27686_26_gram631_checked : box27686_26_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram630_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram631_run box27686_26_gram631_left_eq box27686_26_gram631_right_eq box27686_26_gram632_checked box27686_26_gram633_checked

private def box27686_26_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram630_right.bind (run row27686Orientation.signs 19 0x8793974090a3a9406320527360525371a051a3414031327075a35273a0735073537143717031))).map Grid.toRows)
private def box27686_26_gram634_run0 : Option (Grid 12) := box27686_26_gram634_run0Rows.map Grid.ofRows
private theorem box27686_26_gram634_run0_eq : (box27686_26_gram630_right.bind (run row27686Orientation.signs 19 0x8793974090a3a9406320527360525371a051a3414031327075a35273a0735073537143717031)) = box27686_26_gram634_run0 := by decide +kernel

private theorem box27686_26_gram634_run : box27686_26_gram630_right.bind (run row27686Orientation.signs 19 0x8793974090a3a9406320527360525371a051a3414031327075a35273a0735073537143717031) = box27686_26_gram634_run0 :=
  box27686_26_gram634_run0_eq

private def box27686_26_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram634_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram634_left : Option (Grid 12) := box27686_26_gram634_leftRows.map Grid.ofRows
private theorem box27686_26_gram634_left_eq : splitChild? row27686Orientation.signs box27686_26_gram634_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram634_left := by decide +kernel

private def box27686_26_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram634_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram634_right : Option (Grid 12) := box27686_26_gram634_rightRows.map Grid.ofRows
private theorem box27686_26_gram634_right_eq : splitChild? row27686Orientation.signs box27686_26_gram634_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram634_right := by decide +kernel

private def box27686_26_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram634_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173217363529671537187414031a62132709740914061a587a375a390a38493a983a273527381732173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram635_run0 : Option (Grid 12) := box27686_26_gram635_run0Rows.map Grid.ofRows
private theorem box27686_26_gram635_run0_eq : (box27686_26_gram634_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173217363529671537187414031a62132709740914061a587a375a390a38493a983a273527381732173a073a65376539143635275a1a471a3716371537143717031)) = box27686_26_gram635_run0 := by decide +kernel

private def box27686_26_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram635_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173))).map Grid.toRows)
private def box27686_26_gram635_run32 : Option (Grid 12) := box27686_26_gram635_run32Rows.map Grid.ofRows
private theorem box27686_26_gram635_run32_eq : (box27686_26_gram635_run0.bind (run row27686Orientation.signs 26 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173)) = box27686_26_gram635_run32 := by decide +kernel

private theorem box27686_26_gram635_run : box27686_26_gram634_left.bind (run row27686Orientation.signs 58 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173217363529671537187414031a62132709740914061a587a375a390a38493a983a273527381732173a073a65376539143635275a1a471a3716371537143717031) = box27686_26_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173217363529671537187414031a62132709740914061a587a375a390a38493a983a273527381732173a073a65376539143635275a1a471a3716371537143717031 box27686_26_gram635_run0_eq (box27686_26_gram635_run32_eq)

def box27686_26_gram635 : Tree 12 := .close 58 0x862186b996b898b661a5987396738173769263527632a6218621632192a0a940974086b961a592a387939873a273827352738173217363529671537187414031a62132709740914061a587a375a390a38493a983a273527381732173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_26_gram635_checked : box27686_26_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram635_run (by decide +kernel)

private def box27686_26_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram634_right.bind (run row27686Orientation.signs 32 0x529692a39673957376926352632192a0a9409740961061a592a390a3a27352732173a65363526052503140313270a940a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram636_run0 : Option (Grid 12) := box27686_26_gram636_run0Rows.map Grid.ofRows
private theorem box27686_26_gram636_run0_eq : (box27686_26_gram634_right.bind (run row27686Orientation.signs 32 0x529692a39673957376926352632192a0a9409740961061a592a390a3a27352732173a65363526052503140313270a940a073914375a1a471a371537143717031)) = box27686_26_gram636_run0 := by decide +kernel

private theorem box27686_26_gram636_run : box27686_26_gram634_right.bind (run row27686Orientation.signs 32 0x529692a39673957376926352632192a0a9409740961061a592a390a3a27352732173a65363526052503140313270a940a073914375a1a471a371537143717031) = box27686_26_gram636_run0 :=
  box27686_26_gram636_run0_eq

def box27686_26_gram636 : Tree 12 := .close 32 0x529692a39673957376926352632192a0a9409740961061a592a390a3a27352732173a65363526052503140313270a940a073914375a1a471a371537143717031
private theorem box27686_26_gram636_checked : box27686_26_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram636_run (by decide +kernel)

def box27686_26_gram634 : Tree 12 := .split 19 0x8793974090a3a9406320527360525371a051a3414031327075a35273a0735073537143717031 1 7 (-101251313512863) box27686_26_gram635 box27686_26_gram636
private theorem box27686_26_gram634_checked : box27686_26_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram630_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram634_run box27686_26_gram634_left_eq box27686_26_gram634_right_eq box27686_26_gram635_checked box27686_26_gram636_checked

def box27686_26_gram630 : Tree 12 := .split 3 0xa98375a1a471 3 7 (-9372321647120) box27686_26_gram631 box27686_26_gram634
private theorem box27686_26_gram630_checked : box27686_26_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram630_run box27686_26_gram630_left_eq box27686_26_gram630_right_eq box27686_26_gram631_checked box27686_26_gram634_checked

private def box27686_26_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram629_right.bind (run row27686Orientation.signs 16 0xa273a03132a0a940632075a3a27360525371a341a0315273507375a1a471a371))).map Grid.toRows)
private def box27686_26_gram637_run0 : Option (Grid 12) := box27686_26_gram637_run0Rows.map Grid.ofRows
private theorem box27686_26_gram637_run0_eq : (box27686_26_gram629_right.bind (run row27686Orientation.signs 16 0xa273a03132a0a940632075a3a27360525371a341a0315273507375a1a471a371)) = box27686_26_gram637_run0 := by decide +kernel

private theorem box27686_26_gram637_run : box27686_26_gram629_right.bind (run row27686Orientation.signs 16 0xa273a03132a0a940632075a3a27360525371a341a0315273507375a1a471a371) = box27686_26_gram637_run0 :=
  box27686_26_gram637_run0_eq

private def box27686_26_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram637_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram637_left : Option (Grid 12) := box27686_26_gram637_leftRows.map Grid.ofRows
private theorem box27686_26_gram637_left_eq : splitChild? row27686Orientation.signs box27686_26_gram637_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram637_left := by decide +kernel

private def box27686_26_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram637_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram637_right : Option (Grid 12) := box27686_26_gram637_rightRows.map Grid.ofRows
private theorem box27686_26_gram637_right_eq : splitChild? row27686Orientation.signs box27686_26_gram637_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram637_right := by decide +kernel

private def box27686_26_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram637_left.bind (run row27686Orientation.signs 32 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b79490a3b7839873a2738273527381732173a6536352605287a15371a0315031403132a0a9409740b3a887a375a381a390a3a2735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram638_run0 : Option (Grid 12) := box27686_26_gram638_run0Rows.map Grid.ofRows
private theorem box27686_26_gram638_run0_eq : (box27686_26_gram637_left.bind (run row27686Orientation.signs 32 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b79490a3b7839873a2738273527381732173a6536352605287a15371a0315031403132a0a9409740b3a887a375a381a390a3a2735273a073a3715371437170313270)) = box27686_26_gram638_run0 := by decide +kernel

private def box27686_26_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram638_run0.bind (run row27686Orientation.signs 32 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b794))).map Grid.toRows)
private def box27686_26_gram638_run32 : Option (Grid 12) := box27686_26_gram638_run32Rows.map Grid.ofRows
private theorem box27686_26_gram638_run32_eq : (box27686_26_gram638_run0.bind (run row27686Orientation.signs 32 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b794)) = box27686_26_gram638_run32 := by decide +kernel

private def box27686_26_gram638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram638_run32.bind (run row27686Orientation.signs 18 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b26196218621))).map Grid.toRows)
private def box27686_26_gram638_run64 : Option (Grid 12) := box27686_26_gram638_run64Rows.map Grid.ofRows
private theorem box27686_26_gram638_run64_eq : (box27686_26_gram638_run32.bind (run row27686Orientation.signs 18 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b26196218621)) = box27686_26_gram638_run64 := by decide +kernel

private theorem box27686_26_gram638_run : box27686_26_gram637_left.bind (run row27686Orientation.signs 82 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b79490a3b7839873a2738273527381732173a6536352605287a15371a0315031403132a0a9409740b3a887a375a381a390a3a2735273a073a3715371437170313270) = box27686_26_gram638_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b79490a3b7839873a2738273527381732173a6536352605287a15371a0315031403132a0a9409740b3a887a375a381a390a3a2735273a073a3715371437170313270 box27686_26_gram638_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b794 box27686_26_gram638_run32_eq (box27686_26_gram638_run64_eq))

def box27686_26_gram638 : Tree 12 := .close 82 0x653232a063b996b8b39898b65296b3759673b573b7927692956263527632b261962186216321961086b996b8b19861a5b265b16592a3b1939873b5739573a2738273527391732173a65363526052862196a092a032a0a94097409140b39861a5a675b79490a3b7839873a2738273527381732173a6536352605287a15371a0315031403132a0a9409740b3a887a375a381a390a3a2735273a073a3715371437170313270
private theorem box27686_26_gram638_checked : box27686_26_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram638_run (by decide +kernel)

private def box27686_26_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram637_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740914061a587a392a390a3a2735273917381732173a6537653635287a15371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0))).map Grid.toRows)
private def box27686_26_gram639_run0 : Option (Grid 12) := box27686_26_gram639_run0Rows.map Grid.ofRows
private theorem box27686_26_gram639_run0_eq : (box27686_26_gram637_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740914061a587a392a390a3a2735273917381732173a6537653635287a15371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0)) = box27686_26_gram639_run0 := by decide +kernel

private def box27686_26_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram639_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740))).map Grid.toRows)
private def box27686_26_gram639_run32 : Option (Grid 12) := box27686_26_gram639_run32Rows.map Grid.ofRows
private theorem box27686_26_gram639_run32_eq : (box27686_26_gram639_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740)) = box27686_26_gram639_run32 := by decide +kernel

private def box27686_26_gram639_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram639_run32.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0))).map Grid.toRows)
private def box27686_26_gram639_run64 : Option (Grid 12) := box27686_26_gram639_run64Rows.map Grid.ofRows
private theorem box27686_26_gram639_run64_eq : (box27686_26_gram639_run32.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0)) = box27686_26_gram639_run64 := by decide +kernel

private theorem box27686_26_gram639_run : box27686_26_gram637_right.bind (run row27686Orientation.signs 82 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740914061a587a392a390a3a2735273917381732173a6537653635287a15371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0) = box27686_26_gram639_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740914061a587a392a390a3a2735273917381732173a6537653635287a15371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0 box27686_26_gram639_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740 box27686_26_gram639_run32_eq (box27686_26_gram639_run64_eq))

def box27686_26_gram639 : Tree 12 := .close 82 0x8691862186b996b898b661a5967382738173217376926352763287a1a621862192a032a0974086b996b861a592a390a3a273827321739671a621862132a086b961a59873a273827352739173817321737692635287a19671a031a62192a032a0a9409740914061a587a392a390a3a2735273917381732173a6537653635287a15371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0
private theorem box27686_26_gram639_checked : box27686_26_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram639_run (by decide +kernel)

def box27686_26_gram637 : Tree 12 := .split 16 0xa273a03132a0a940632075a3a27360525371a341a0315273507375a1a471a371 3 7 (-9372321647120) box27686_26_gram638 box27686_26_gram639
private theorem box27686_26_gram637_checked : box27686_26_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram637_run box27686_26_gram637_left_eq box27686_26_gram637_right_eq box27686_26_gram638_checked box27686_26_gram639_checked

def box27686_26_gram629 : Tree 12 := .split 20 0x984084939840847197314031327084a787a38493a073807398539543a4715471a371537143717031 1 10 (151863933498162) box27686_26_gram630 box27686_26_gram637
private theorem box27686_26_gram629_checked : box27686_26_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram629_run box27686_26_gram629_left_eq box27686_26_gram629_right_eq box27686_26_gram630_checked box27686_26_gram637_checked

def box27686_26_gram619 : Tree 12 := .split 1 0x87a3 1 7 (-106910469005981) box27686_26_gram620 box27686_26_gram629
theorem box27686_26_gram619_checked : box27686_26_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram619_run box27686_26_gram619_left_eq box27686_26_gram619_right_eq box27686_26_gram620_checked box27686_26_gram629_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
