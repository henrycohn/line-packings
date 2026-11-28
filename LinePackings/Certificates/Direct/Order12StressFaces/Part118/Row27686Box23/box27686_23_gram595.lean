module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram594_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_23_gram595_run0 : Option (Grid 12) := box27686_23_gram595_run0Rows.map Grid.ofRows
private theorem box27686_23_gram595_run0_eq : (box27686_23_gram594_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_23_gram595_run0 := by decide +kernel

private theorem box27686_23_gram595_run : box27686_23_gram594_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_23_gram595_run0 :=
  box27686_23_gram595_run0_eq

private def box27686_23_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram595_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram595_left : Option (Grid 12) := box27686_23_gram595_leftRows.map Grid.ofRows
private theorem box27686_23_gram595_left_eq : splitChild? row27686Orientation.signs box27686_23_gram595_run0 0 0 3 7 (7006116209494) false = box27686_23_gram595_left := by decide +kernel

private def box27686_23_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram595_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram595_right : Option (Grid 12) := box27686_23_gram595_rightRows.map Grid.ofRows
private theorem box27686_23_gram595_right_eq : splitChild? row27686Orientation.signs box27686_23_gram595_run0 0 0 3 7 (7006116209494) true = box27686_23_gram595_right := by decide +kernel

private def box27686_23_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram595_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_23_gram596_run0 : Option (Grid 12) := box27686_23_gram596_run0Rows.map Grid.ofRows
private theorem box27686_23_gram596_run0_eq : (box27686_23_gram595_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_23_gram596_run0 := by decide +kernel

private theorem box27686_23_gram596_run : box27686_23_gram595_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_23_gram596_run0 :=
  box27686_23_gram596_run0_eq

private def box27686_23_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram596_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram596_left : Option (Grid 12) := box27686_23_gram596_leftRows.map Grid.ofRows
private theorem box27686_23_gram596_left_eq : splitChild? row27686Orientation.signs box27686_23_gram596_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram596_left := by decide +kernel

private def box27686_23_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram596_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram596_right : Option (Grid 12) := box27686_23_gram596_rightRows.map Grid.ofRows
private theorem box27686_23_gram596_right_eq : splitChild? row27686Orientation.signs box27686_23_gram596_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram596_right := by decide +kernel

private def box27686_23_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram596_left.bind (run row27686Orientation.signs 22 0x80738793849398409740847184a78793849390738073987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram597_run0 : Option (Grid 12) := box27686_23_gram597_run0Rows.map Grid.ofRows
private theorem box27686_23_gram597_run0_eq : (box27686_23_gram596_left.bind (run row27686Orientation.signs 22 0x80738793849398409740847184a78793849390738073987140313270974087a39143a471a371437197417031)) = box27686_23_gram597_run0 := by decide +kernel

private theorem box27686_23_gram597_run : box27686_23_gram596_left.bind (run row27686Orientation.signs 22 0x80738793849398409740847184a78793849390738073987140313270974087a39143a471a371437197417031) = box27686_23_gram597_run0 :=
  box27686_23_gram597_run0_eq

private def box27686_23_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram597_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram597_left : Option (Grid 12) := box27686_23_gram597_leftRows.map Grid.ofRows
private theorem box27686_23_gram597_left_eq : splitChild? row27686Orientation.signs box27686_23_gram597_run0 0 0 1 10 (128517674419536) false = box27686_23_gram597_left := by decide +kernel

private def box27686_23_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram597_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram597_right : Option (Grid 12) := box27686_23_gram597_rightRows.map Grid.ofRows
private theorem box27686_23_gram597_right_eq : splitChild? row27686Orientation.signs box27686_23_gram597_run0 0 0 1 10 (128517674419536) true = box27686_23_gram597_right := by decide +kernel

private def box27686_23_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram597_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_23_gram598_run0 : Option (Grid 12) := box27686_23_gram598_run0Rows.map Grid.ofRows
private theorem box27686_23_gram598_run0_eq : (box27686_23_gram597_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341)) = box27686_23_gram598_run0 := by decide +kernel

private theorem box27686_23_gram598_run : box27686_23_gram597_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a983a073a471a371a341) = box27686_23_gram598_run0 :=
  box27686_23_gram598_run0_eq

def box27686_23_gram598 : Tree 12 := .close 8 0xa094a08480a3a983a073a471a371a341
private theorem box27686_23_gram598_checked : box27686_23_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram597_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram598_run (by decide +kernel)

private def box27686_23_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram597_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793b573ba81b781a341a490a9409740b3a9b198b193987381739073b398b794917497a387a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041))).map Grid.toRows)
private def box27686_23_gram599_run0 : Option (Grid 12) := box27686_23_gram599_run0Rows.map Grid.ofRows
private theorem box27686_23_gram599_run0_eq : (box27686_23_gram597_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793b573ba81b781a341a490a9409740b3a9b198b193987381739073b398b794917497a387a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041)) = box27686_23_gram599_run0 := by decide +kernel

private def box27686_23_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram599_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b732b3a9b7a8b26587a38793))).map Grid.toRows)
private def box27686_23_gram599_run32 : Option (Grid 12) := box27686_23_gram599_run32Rows.map Grid.ofRows
private theorem box27686_23_gram599_run32_eq : (box27686_23_gram599_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b732b3a9b7a8b26587a38793)) = box27686_23_gram599_run32 := by decide +kernel

private theorem box27686_23_gram599_run : box27686_23_gram597_right.bind (run row27686Orientation.signs 42 0x52b6b265b573b273b732b3a9b7a8b26587a38793b573ba81b781a341a490a9409740b3a9b198b193987381739073b398b794917497a387a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041) = box27686_23_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b265b573b273b732b3a9b7a8b26587a38793b573ba81b781a341a490a9409740b3a9b198b193987381739073b398b794917497a387a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041 box27686_23_gram599_run0_eq (box27686_23_gram599_run32_eq)

def box27686_23_gram599 : Tree 12 := .close 42 0x52b6b265b573b273b732b3a9b7a8b26587a38793b573ba81b781a341a490a9409740b3a9b198b193987381739073b398b794917497a387a3a983987352735371a341a041a94087a3a983a07375a1a471a341a041
private theorem box27686_23_gram599_checked : box27686_23_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram597_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram599_run (by decide +kernel)

def box27686_23_gram597 : Tree 12 := .split 22 0x80738793849398409740847184a78793849390738073987140313270974087a39143a471a371437197417031 1 10 (128517674419536) box27686_23_gram598 box27686_23_gram599
private theorem box27686_23_gram597_checked : box27686_23_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram596_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram597_run box27686_23_gram597_left_eq box27686_23_gram597_right_eq box27686_23_gram598_checked box27686_23_gram599_checked

private def box27686_23_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram596_right.bind (run row27686Orientation.signs 13 0x879398719740914087a39731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram600_run0 : Option (Grid 12) := box27686_23_gram600_run0Rows.map Grid.ofRows
private theorem box27686_23_gram600_run0_eq : (box27686_23_gram596_right.bind (run row27686Orientation.signs 13 0x879398719740914087a39731403132709143a471a37143717031)) = box27686_23_gram600_run0 := by decide +kernel

private theorem box27686_23_gram600_run : box27686_23_gram596_right.bind (run row27686Orientation.signs 13 0x879398719740914087a39731403132709143a471a37143717031) = box27686_23_gram600_run0 :=
  box27686_23_gram600_run0_eq

private def box27686_23_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram600_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram600_left : Option (Grid 12) := box27686_23_gram600_leftRows.map Grid.ofRows
private theorem box27686_23_gram600_left_eq : splitChild? row27686Orientation.signs box27686_23_gram600_run0 0 0 1 10 (128517674419536) false = box27686_23_gram600_left := by decide +kernel

private def box27686_23_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram600_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram600_right : Option (Grid 12) := box27686_23_gram600_rightRows.map Grid.ofRows
private theorem box27686_23_gram600_right_eq : splitChild? row27686Orientation.signs box27686_23_gram600_run0 0 0 1 10 (128517674419536) true = box27686_23_gram600_right := by decide +kernel

private def box27686_23_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram600_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b781a34132a0a490b398b19898a390a38793b193a3419731a490a940b398b794a0949174a9839783987398715371a341a04187a3a273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_23_gram601_run0 : Option (Grid 12) := box27686_23_gram601_run0Rows.map Grid.ofRows
private theorem box27686_23_gram601_run0_eq : (box27686_23_gram600_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b781a34132a0a490b398b19898a390a38793b193a3419731a490a940b398b794a0949174a9839783987398715371a341a04187a3a273a07375a1a471a371a341)) = box27686_23_gram601_run0 := by decide +kernel

private def box27686_23_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram601_run0.bind (run row27686Orientation.signs 7 0x52b6b265b2a3b573a2735273ba81))).map Grid.toRows)
private def box27686_23_gram601_run32 : Option (Grid 12) := box27686_23_gram601_run32Rows.map Grid.ofRows
private theorem box27686_23_gram601_run32_eq : (box27686_23_gram601_run0.bind (run row27686Orientation.signs 7 0x52b6b265b2a3b573a2735273ba81)) = box27686_23_gram601_run32 := by decide +kernel

private theorem box27686_23_gram601_run : box27686_23_gram600_left.bind (run row27686Orientation.signs 39 0x52b6b265b2a3b573a2735273ba81b781a34132a0a490b398b19898a390a38793b193a3419731a490a940b398b794a0949174a9839783987398715371a341a04187a3a273a07375a1a471a371a341) = box27686_23_gram601_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b2a3b573a2735273ba81b781a34132a0a490b398b19898a390a38793b193a3419731a490a940b398b794a0949174a9839783987398715371a341a04187a3a273a07375a1a471a371a341 box27686_23_gram601_run0_eq (box27686_23_gram601_run32_eq)

def box27686_23_gram601 : Tree 12 := .close 39 0x52b6b265b2a3b573a2735273ba81b781a34132a0a490b398b19898a390a38793b193a3419731a490a940b398b794a0949174a9839783987398715371a341a04187a3a273a07375a1a471a371a341
private theorem box27686_23_gram601_checked : box27686_23_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram601_run (by decide +kernel)

private def box27686_23_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram600_right.bind (run row27686Orientation.signs 16 0xa940984087a38493a983807398718471a341a04184a787a3a07375a1a471a341))).map Grid.toRows)
private def box27686_23_gram602_run0 : Option (Grid 12) := box27686_23_gram602_run0Rows.map Grid.ofRows
private theorem box27686_23_gram602_run0_eq : (box27686_23_gram600_right.bind (run row27686Orientation.signs 16 0xa940984087a38493a983807398718471a341a04184a787a3a07375a1a471a341)) = box27686_23_gram602_run0 := by decide +kernel

private theorem box27686_23_gram602_run : box27686_23_gram600_right.bind (run row27686Orientation.signs 16 0xa940984087a38493a983807398718471a341a04184a787a3a07375a1a471a341) = box27686_23_gram602_run0 :=
  box27686_23_gram602_run0_eq

private def box27686_23_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram602_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram602_left : Option (Grid 12) := box27686_23_gram602_leftRows.map Grid.ofRows
private theorem box27686_23_gram602_left_eq : splitChild? row27686Orientation.signs box27686_23_gram602_run0 0 0 3 7 (1088028038546) false = box27686_23_gram602_left := by decide +kernel

private def box27686_23_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram602_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram602_right : Option (Grid 12) := box27686_23_gram602_rightRows.map Grid.ofRows
private theorem box27686_23_gram602_right_eq : splitChild? row27686Orientation.signs box27686_23_gram602_run0 0 0 3 7 (1088028038546) true = box27686_23_gram602_right := by decide +kernel

private def box27686_23_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram602_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba32b732b781b198b26591748793b193b573b398b794b7839783987332709740b39887a390a387939873a2735273a371537170313270))).map Grid.toRows)
private def box27686_23_gram603_run0 : Option (Grid 12) := box27686_23_gram603_run0Rows.map Grid.ofRows
private theorem box27686_23_gram603_run0_eq : (box27686_23_gram602_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba32b732b781b198b26591748793b193b573b398b794b7839783987332709740b39887a390a387939873a2735273a371537170313270)) = box27686_23_gram603_run0 := by decide +kernel

private theorem box27686_23_gram603_run : box27686_23_gram602_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573ba32b732b781b198b26591748793b193b573b398b794b7839783987332709740b39887a390a387939873a2735273a371537170313270) = box27686_23_gram603_run0 :=
  box27686_23_gram603_run0_eq

def box27686_23_gram603 : Tree 12 := .close 30 0x52b6b2a3b573ba32b732b781b198b26591748793b193b573b398b794b7839783987332709740b39887a390a387939873a2735273a371537170313270
private theorem box27686_23_gram603_checked : box27686_23_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram602_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram603_run (by decide +kernel)

private def box27686_23_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram602_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781b398b198b79491748793b19397839873527391738173a34132709740b398917497a387a390a38793a9839873a371537143717031))).map Grid.toRows)
private def box27686_23_gram604_run0 : Option (Grid 12) := box27686_23_gram604_run0Rows.map Grid.ofRows
private theorem box27686_23_gram604_run0_eq : (box27686_23_gram602_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781b398b198b79491748793b19397839873527391738173a34132709740b398917497a387a390a38793a9839873a371537143717031)) = box27686_23_gram604_run0 := by decide +kernel

private def box27686_23_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram604_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_23_gram604_run32 : Option (Grid 12) := box27686_23_gram604_run32Rows.map Grid.ofRows
private theorem box27686_23_gram604_run32_eq : (box27686_23_gram604_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_23_gram604_run32 := by decide +kernel

private theorem box27686_23_gram604_run : box27686_23_gram602_right.bind (run row27686Orientation.signs 33 0x52b6b265b2a3b573a273ba81b781b398b198b79491748793b19397839873527391738173a34132709740b398917497a387a390a38793a9839873a371537143717031) = box27686_23_gram604_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b2a3b573a273ba81b781b398b198b79491748793b19397839873527391738173a34132709740b398917497a387a390a38793a9839873a371537143717031 box27686_23_gram604_run0_eq (box27686_23_gram604_run32_eq)

def box27686_23_gram604 : Tree 12 := .close 33 0x52b6b265b2a3b573a273ba81b781b398b198b79491748793b19397839873527391738173a34132709740b398917497a387a390a38793a9839873a371537143717031
private theorem box27686_23_gram604_checked : box27686_23_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram602_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram604_run (by decide +kernel)

def box27686_23_gram602 : Tree 12 := .split 16 0xa940984087a38493a983807398718471a341a04184a787a3a07375a1a471a341 3 7 (1088028038546) box27686_23_gram603 box27686_23_gram604
private theorem box27686_23_gram602_checked : box27686_23_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram602_run box27686_23_gram602_left_eq box27686_23_gram602_right_eq box27686_23_gram603_checked box27686_23_gram604_checked

def box27686_23_gram600 : Tree 12 := .split 13 0x879398719740914087a39731403132709143a471a37143717031 1 10 (128517674419536) box27686_23_gram601 box27686_23_gram602
private theorem box27686_23_gram600_checked : box27686_23_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram596_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram600_run box27686_23_gram600_left_eq box27686_23_gram600_right_eq box27686_23_gram601_checked box27686_23_gram602_checked

def box27686_23_gram596 : Tree 12 := .split 2 0x40314371 1 7 (-105745263104633) box27686_23_gram597 box27686_23_gram600
private theorem box27686_23_gram596_checked : box27686_23_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram595_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram596_run box27686_23_gram596_left_eq box27686_23_gram596_right_eq box27686_23_gram597_checked box27686_23_gram600_checked

private def box27686_23_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram595_right.bind (run row27686Orientation.signs 8 0x9230a051a34140315073437170313270))).map Grid.toRows)
private def box27686_23_gram605_run0 : Option (Grid 12) := box27686_23_gram605_run0Rows.map Grid.ofRows
private theorem box27686_23_gram605_run0_eq : (box27686_23_gram595_right.bind (run row27686Orientation.signs 8 0x9230a051a34140315073437170313270)) = box27686_23_gram605_run0 := by decide +kernel

private theorem box27686_23_gram605_run : box27686_23_gram595_right.bind (run row27686Orientation.signs 8 0x9230a051a34140315073437170313270) = box27686_23_gram605_run0 :=
  box27686_23_gram605_run0_eq

private def box27686_23_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram605_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram605_left : Option (Grid 12) := box27686_23_gram605_leftRows.map Grid.ofRows
private theorem box27686_23_gram605_left_eq : splitChild? row27686Orientation.signs box27686_23_gram605_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram605_left := by decide +kernel

private def box27686_23_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram605_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram605_right : Option (Grid 12) := box27686_23_gram605_rightRows.map Grid.ofRows
private theorem box27686_23_gram605_right_eq : splitChild? row27686Orientation.signs box27686_23_gram605_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram605_right := by decide +kernel

private def box27686_23_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram605_left.bind (run row27686Orientation.signs 32 0xa983a0739073a341a49097a3a983a94098409740a983907384719840974084a787a387938493a07380739871a3414031974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_23_gram606_run0 : Option (Grid 12) := box27686_23_gram606_run0Rows.map Grid.ofRows
private theorem box27686_23_gram606_run0_eq : (box27686_23_gram605_left.bind (run row27686Orientation.signs 32 0xa983a0739073a341a49097a3a983a94098409740a983907384719840974084a787a387938493a07380739871a3414031974087a391739143a471a371437197417031)) = box27686_23_gram606_run0 := by decide +kernel

private def box27686_23_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram606_run0.bind (run row27686Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27686_23_gram606_run32 : Option (Grid 12) := box27686_23_gram606_run32Rows.map Grid.ofRows
private theorem box27686_23_gram606_run32_eq : (box27686_23_gram606_run0.bind (run row27686Orientation.signs 1 0xa983)) = box27686_23_gram606_run32 := by decide +kernel

private theorem box27686_23_gram606_run : box27686_23_gram605_left.bind (run row27686Orientation.signs 33 0xa983a0739073a341a49097a3a983a94098409740a983907384719840974084a787a387938493a07380739871a3414031974087a391739143a471a371437197417031) = box27686_23_gram606_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa983a0739073a341a49097a3a983a94098409740a983907384719840974084a787a387938493a07380739871a3414031974087a391739143a471a371437197417031 box27686_23_gram606_run0_eq (box27686_23_gram606_run32_eq)

private def box27686_23_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram606_run32 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram606_left : Option (Grid 12) := box27686_23_gram606_leftRows.map Grid.ofRows
private theorem box27686_23_gram606_left_eq : splitChild? row27686Orientation.signs box27686_23_gram606_run32 0 0 1 10 (128517674419536) false = box27686_23_gram606_left := by decide +kernel

private def box27686_23_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram606_run32 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram606_right : Option (Grid 12) := box27686_23_gram606_rightRows.map Grid.ofRows
private theorem box27686_23_gram606_right_eq : splitChild? row27686Orientation.signs box27686_23_gram606_run32 0 0 1 10 (128517674419536) true = box27686_23_gram606_right := by decide +kernel

private def box27686_23_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram606_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_23_gram607_run0 : Option (Grid 12) := box27686_23_gram607_run0Rows.map Grid.ofRows
private theorem box27686_23_gram607_run0_eq : (box27686_23_gram606_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_23_gram607_run0 := by decide +kernel

private theorem box27686_23_gram607_run : box27686_23_gram606_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_23_gram607_run0 :=
  box27686_23_gram607_run0_eq

def box27686_23_gram607 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_23_gram607_checked : box27686_23_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram607_run (by decide +kernel)

private def box27686_23_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram606_right.bind (run row27686Orientation.signs 11 0xa083a073a37080a7a0948793a983a471a051a341a490))).map Grid.toRows)
private def box27686_23_gram608_run0 : Option (Grid 12) := box27686_23_gram608_run0Rows.map Grid.ofRows
private theorem box27686_23_gram608_run0_eq : (box27686_23_gram606_right.bind (run row27686Orientation.signs 11 0xa083a073a37080a7a0948793a983a471a051a341a490)) = box27686_23_gram608_run0 := by decide +kernel

private theorem box27686_23_gram608_run : box27686_23_gram606_right.bind (run row27686Orientation.signs 11 0xa083a073a37080a7a0948793a983a471a051a341a490) = box27686_23_gram608_run0 :=
  box27686_23_gram608_run0_eq

def box27686_23_gram608 : Tree 12 := .close 11 0xa083a073a37080a7a0948793a983a471a051a341a490
private theorem box27686_23_gram608_checked : box27686_23_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram608_run (by decide +kernel)

def box27686_23_gram606 : Tree 12 := .split 33 0xa983a0739073a341a49097a3a983a94098409740a983907384719840974084a787a387938493a07380739871a3414031974087a391739143a471a371437197417031 1 10 (128517674419536) box27686_23_gram607 box27686_23_gram608
private theorem box27686_23_gram606_checked : box27686_23_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram606_run box27686_23_gram606_left_eq box27686_23_gram606_right_eq box27686_23_gram607_checked box27686_23_gram608_checked

private def box27686_23_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram605_right.bind (run row27686Orientation.signs 21 0x849398739840847184a7879384938073809198719740914097314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram609_run0 : Option (Grid 12) := box27686_23_gram609_run0Rows.map Grid.ofRows
private theorem box27686_23_gram609_run0_eq : (box27686_23_gram605_right.bind (run row27686Orientation.signs 21 0x849398739840847184a7879384938073809198719740914097314031327087a39143a471a37143717031)) = box27686_23_gram609_run0 := by decide +kernel

private theorem box27686_23_gram609_run : box27686_23_gram605_right.bind (run row27686Orientation.signs 21 0x849398739840847184a7879384938073809198719740914097314031327087a39143a471a37143717031) = box27686_23_gram609_run0 :=
  box27686_23_gram609_run0_eq

private def box27686_23_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram609_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram609_left : Option (Grid 12) := box27686_23_gram609_leftRows.map Grid.ofRows
private theorem box27686_23_gram609_left_eq : splitChild? row27686Orientation.signs box27686_23_gram609_run0 0 0 1 10 (128517674419536) false = box27686_23_gram609_left := by decide +kernel

private def box27686_23_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram609_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram609_right : Option (Grid 12) := box27686_23_gram609_rightRows.map Grid.ofRows
private theorem box27686_23_gram609_right_eq : splitChild? row27686Orientation.signs box27686_23_gram609_run0 0 0 1 10 (128517674419536) true = box27686_23_gram609_right := by decide +kernel

private def box27686_23_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram609_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_23_gram610_run0 : Option (Grid 12) := box27686_23_gram610_run0Rows.map Grid.ofRows
private theorem box27686_23_gram610_run0_eq : (box27686_23_gram609_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341)) = box27686_23_gram610_run0 := by decide +kernel

private theorem box27686_23_gram610_run : box27686_23_gram609_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341) = box27686_23_gram610_run0 :=
  box27686_23_gram610_run0_eq

def box27686_23_gram610 : Tree 12 := .close 9 0x40a880a4a09480a3a983a073a471a371a341
private theorem box27686_23_gram610_checked : box27686_23_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram610_run (by decide +kernel)

private def box27686_23_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram609_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740b3a9b26590a3b573a940b39890a3b7839873a0515031a940b398b79497a387a392a390a38793a9839873a2735273a0735371a341a94087a3a98375a1a471a341))).map Grid.toRows)
private def box27686_23_gram611_run0 : Option (Grid 12) := box27686_23_gram611_run0Rows.map Grid.ofRows
private theorem box27686_23_gram611_run0_eq : (box27686_23_gram609_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740b3a9b26590a3b573a940b39890a3b7839873a0515031a940b398b79497a387a392a390a38793a9839873a2735273a0735371a341a94087a3a98375a1a471a341)) = box27686_23_gram611_run0 := by decide +kernel

private def box27686_23_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram611_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740))).map Grid.toRows)
private def box27686_23_gram611_run32 : Option (Grid 12) := box27686_23_gram611_run32Rows.map Grid.ofRows
private theorem box27686_23_gram611_run32_eq : (box27686_23_gram611_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740)) = box27686_23_gram611_run32 := by decide +kernel

private theorem box27686_23_gram611_run : box27686_23_gram609_right.bind (run row27686Orientation.signs 49 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740b3a9b26590a3b573a940b39890a3b7839873a0515031a940b398b79497a387a392a390a38793a9839873a2735273a0735371a341a94087a3a98375a1a471a341) = box27686_23_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740b3a9b26590a3b573a940b39890a3b7839873a0515031a940b398b79497a387a392a390a38793a9839873a2735273a0735371a341a94087a3a98375a1a471a341 box27686_23_gram611_run0_eq (box27686_23_gram611_run32_eq)

def box27686_23_gram611 : Tree 12 := .close 49 0x52b6b573b273b732b7a8b265b573b792ba32b3a9b2658793b573b79292a0a9409740b3a9b26590a3b573a940b39890a3b7839873a0515031a940b398b79497a387a392a390a38793a9839873a2735273a0735371a341a94087a3a98375a1a471a341
private theorem box27686_23_gram611_checked : box27686_23_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram609_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram611_run (by decide +kernel)

def box27686_23_gram609 : Tree 12 := .split 21 0x849398739840847184a7879384938073809198719740914097314031327087a39143a471a37143717031 1 10 (128517674419536) box27686_23_gram610 box27686_23_gram611
private theorem box27686_23_gram609_checked : box27686_23_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram609_run box27686_23_gram609_left_eq box27686_23_gram609_right_eq box27686_23_gram610_checked box27686_23_gram611_checked

def box27686_23_gram605 : Tree 12 := .split 8 0x9230a051a34140315073437170313270 1 7 (-105745263104633) box27686_23_gram606 box27686_23_gram609
private theorem box27686_23_gram605_checked : box27686_23_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram605_run box27686_23_gram605_left_eq box27686_23_gram605_right_eq box27686_23_gram606_checked box27686_23_gram609_checked

def box27686_23_gram595 : Tree 12 := .split 2 0x75a1a471 3 7 (7006116209494) box27686_23_gram596 box27686_23_gram605
theorem box27686_23_gram595_checked : box27686_23_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram594_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram595_run box27686_23_gram595_left_eq box27686_23_gram595_right_eq box27686_23_gram596_checked box27686_23_gram605_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
