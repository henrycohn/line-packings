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
private def box27686_29_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram699_left.bind (run row27686Orientation.signs 4 0x87a375a3a3715371))).map Grid.toRows)
private def box27686_29_gram700_run0 : Option (Grid 12) := box27686_29_gram700_run0Rows.map Grid.ofRows
private theorem box27686_29_gram700_run0_eq : (box27686_29_gram699_left.bind (run row27686Orientation.signs 4 0x87a375a3a3715371)) = box27686_29_gram700_run0 := by decide +kernel

private theorem box27686_29_gram700_run : box27686_29_gram699_left.bind (run row27686Orientation.signs 4 0x87a375a3a3715371) = box27686_29_gram700_run0 :=
  box27686_29_gram700_run0_eq

private def box27686_29_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram700_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram700_left : Option (Grid 12) := box27686_29_gram700_leftRows.map Grid.ofRows
private theorem box27686_29_gram700_left_eq : splitChild? row27686Orientation.signs box27686_29_gram700_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram700_left := by decide +kernel

private def box27686_29_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram700_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram700_right : Option (Grid 12) := box27686_29_gram700_rightRows.map Grid.ofRows
private theorem box27686_29_gram700_right_eq : splitChild? row27686Orientation.signs box27686_29_gram700_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram700_right := by decide +kernel

private def box27686_29_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram700_left.bind (run row27686Orientation.signs 16 0x9840849384714031981087a3849380739853954391435471a371437197417031))).map Grid.toRows)
private def box27686_29_gram701_run0 : Option (Grid 12) := box27686_29_gram701_run0Rows.map Grid.ofRows
private theorem box27686_29_gram701_run0_eq : (box27686_29_gram700_left.bind (run row27686Orientation.signs 16 0x9840849384714031981087a3849380739853954391435471a371437197417031)) = box27686_29_gram701_run0 := by decide +kernel

private theorem box27686_29_gram701_run : box27686_29_gram700_left.bind (run row27686Orientation.signs 16 0x9840849384714031981087a3849380739853954391435471a371437197417031) = box27686_29_gram701_run0 :=
  box27686_29_gram701_run0_eq

private def box27686_29_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram701_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram701_left : Option (Grid 12) := box27686_29_gram701_leftRows.map Grid.ofRows
private theorem box27686_29_gram701_left_eq : splitChild? row27686Orientation.signs box27686_29_gram701_run0 0 0 1 10 (152048157180319) false = box27686_29_gram701_left := by decide +kernel

private def box27686_29_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram701_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram701_right : Option (Grid 12) := box27686_29_gram701_rightRows.map Grid.ofRows
private theorem box27686_29_gram701_right_eq : splitChild? row27686Orientation.signs box27686_29_gram701_run0 0 0 1 10 (152048157180319) true = box27686_29_gram701_right := by decide +kernel

private def box27686_29_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram701_left.bind (run row27686Orientation.signs 6 0x974087a3a341a04175a1a471))).map Grid.toRows)
private def box27686_29_gram702_run0 : Option (Grid 12) := box27686_29_gram702_run0Rows.map Grid.ofRows
private theorem box27686_29_gram702_run0_eq : (box27686_29_gram701_left.bind (run row27686Orientation.signs 6 0x974087a3a341a04175a1a471)) = box27686_29_gram702_run0 := by decide +kernel

private theorem box27686_29_gram702_run : box27686_29_gram701_left.bind (run row27686Orientation.signs 6 0x974087a3a341a04175a1a471) = box27686_29_gram702_run0 :=
  box27686_29_gram702_run0_eq

private def box27686_29_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram702_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram702_left : Option (Grid 12) := box27686_29_gram702_leftRows.map Grid.ofRows
private theorem box27686_29_gram702_left_eq : splitChild? row27686Orientation.signs box27686_29_gram702_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram702_left := by decide +kernel

private def box27686_29_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram702_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram702_right : Option (Grid 12) := box27686_29_gram702_rightRows.map Grid.ofRows
private theorem box27686_29_gram702_right_eq : splitChild? row27686Orientation.signs box27686_29_gram702_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram702_right := by decide +kernel

private def box27686_29_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram702_left.bind (run row27686Orientation.signs 32 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781a9409740b398b198b7948793b193978390839873a273527391738173217380735371a041403132709740b39887a375a387939873a0739073a371537143717031))).map Grid.toRows)
private def box27686_29_gram703_run0 : Option (Grid 12) := box27686_29_gram703_run0Rows.map Grid.ofRows
private theorem box27686_29_gram703_run0_eq : (box27686_29_gram702_left.bind (run row27686Orientation.signs 32 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781a9409740b398b198b7948793b193978390839873a273527391738173217380735371a041403132709740b39887a375a387939873a0739073a371537143717031)) = box27686_29_gram703_run0 := by decide +kernel

private def box27686_29_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram703_run0.bind (run row27686Orientation.signs 32 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781))).map Grid.toRows)
private def box27686_29_gram703_run32 : Option (Grid 12) := box27686_29_gram703_run32Rows.map Grid.ofRows
private theorem box27686_29_gram703_run32_eq : (box27686_29_gram703_run0.bind (run row27686Orientation.signs 32 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781)) = box27686_29_gram703_run32 := by decide +kernel

private def box27686_29_gram703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram703_run32.bind (run row27686Orientation.signs 10 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375))).map Grid.toRows)
private def box27686_29_gram703_run64 : Option (Grid 12) := box27686_29_gram703_run64Rows.map Grid.ofRows
private theorem box27686_29_gram703_run64_eq : (box27686_29_gram703_run32.bind (run row27686Orientation.signs 10 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375)) = box27686_29_gram703_run64 := by decide +kernel

private theorem box27686_29_gram703_run : box27686_29_gram702_left.bind (run row27686Orientation.signs 74 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781a9409740b398b198b7948793b193978390839873a273527391738173217380735371a041403132709740b39887a375a387939873a0739073a371537143717031) = box27686_29_gram703_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781a9409740b398b198b7948793b193978390839873a273527391738173217380735371a041403132709740b39887a375a387939873a0739073a371537143717031 box27686_29_gram703_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781 box27686_29_gram703_run32_eq (box27686_29_gram703_run64_eq))

def box27686_29_gram703 : Tree 12 := .close 74 0xb253b562b28181b9b3a9a9b891b852b6b1a5b375b265b573b273b173ba32b732b321a940b3a9a9b8b7a852b6b1a5b26590a3b573b273b732ba81b3a9a9b8b7a8b198b375b2659873b573827391738173ba81b781a9409740b398b198b7948793b193978390839873a273527391738173217380735371a041403132709740b39887a375a387939873a0739073a371537143717031
private theorem box27686_29_gram703_checked : box27686_29_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram702_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram703_run (by decide +kernel)

private def box27686_29_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram702_right.bind (run row27686Orientation.signs 32 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b1988173ba81b398b1988793b1939873a273527391735371327097409140b39887a375a39873a0739073a37153717031))).map Grid.toRows)
private def box27686_29_gram704_run0 : Option (Grid 12) := box27686_29_gram704_run0Rows.map Grid.ofRows
private theorem box27686_29_gram704_run0_eq : (box27686_29_gram702_right.bind (run row27686Orientation.signs 32 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b1988173ba81b398b1988793b1939873a273527391735371327097409140b39887a375a39873a0739073a37153717031)) = box27686_29_gram704_run0 := by decide +kernel

private def box27686_29_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram704_run0.bind (run row27686Orientation.signs 16 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a3))).map Grid.toRows)
private def box27686_29_gram704_run32 : Option (Grid 12) := box27686_29_gram704_run32Rows.map Grid.ofRows
private theorem box27686_29_gram704_run32_eq : (box27686_29_gram704_run0.bind (run row27686Orientation.signs 16 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a3)) = box27686_29_gram704_run32 := by decide +kernel

private theorem box27686_29_gram704_run : box27686_29_gram702_right.bind (run row27686Orientation.signs 48 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b1988173ba81b398b1988793b1939873a273527391735371327097409140b39887a375a39873a0739073a37153717031) = box27686_29_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b1988173ba81b398b1988793b1939873a273527391735371327097409140b39887a375a39873a0739073a37153717031 box27686_29_gram704_run0_eq (box27686_29_gram704_run32_eq)

def box27686_29_gram704 : Tree 12 := .close 48 0x417343b9b375b793b573b7a8b375ba93b793b375b79292a0a940b7a8b26597a392a390a3b573ba81b781a940a9b8b7a8b1988173ba81b398b1988793b1939873a273527391735371327097409140b39887a375a39873a0739073a37153717031
private theorem box27686_29_gram704_checked : box27686_29_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram702_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram704_run (by decide +kernel)

def box27686_29_gram702 : Tree 12 := .split 6 0x974087a3a341a04175a1a471 3 7 (-19732024956193) box27686_29_gram703 box27686_29_gram704
private theorem box27686_29_gram702_checked : box27686_29_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram702_run box27686_29_gram702_left_eq box27686_29_gram702_right_eq box27686_29_gram703_checked box27686_29_gram704_checked

private def box27686_29_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram701_right.bind (run row27686Orientation.signs 12 0xba81b1939140b3a8b3989873a341974087a375a1a471a371))).map Grid.toRows)
private def box27686_29_gram705_run0 : Option (Grid 12) := box27686_29_gram705_run0Rows.map Grid.ofRows
private theorem box27686_29_gram705_run0_eq : (box27686_29_gram701_right.bind (run row27686Orientation.signs 12 0xba81b1939140b3a8b3989873a341974087a375a1a471a371)) = box27686_29_gram705_run0 := by decide +kernel

private theorem box27686_29_gram705_run : box27686_29_gram701_right.bind (run row27686Orientation.signs 12 0xba81b1939140b3a8b3989873a341974087a375a1a471a371) = box27686_29_gram705_run0 :=
  box27686_29_gram705_run0_eq

private def box27686_29_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram705_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram705_left : Option (Grid 12) := box27686_29_gram705_leftRows.map Grid.ofRows
private theorem box27686_29_gram705_left_eq : splitChild? row27686Orientation.signs box27686_29_gram705_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram705_left := by decide +kernel

private def box27686_29_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram705_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram705_right : Option (Grid 12) := box27686_29_gram705_rightRows.map Grid.ofRows
private theorem box27686_29_gram705_right_eq : splitChild? row27686Orientation.signs box27686_29_gram705_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram705_right := by decide +kernel

private def box27686_29_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram705_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b3a9a9b8b7a8b398b1988793a9739873ba81537132709740b19887a381a390a3b193a9839173a073a3717031))).map Grid.toRows)
private def box27686_29_gram706_run0 : Option (Grid 12) := box27686_29_gram706_run0Rows.map Grid.ofRows
private theorem box27686_29_gram706_run0_eq : (box27686_29_gram705_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b3a9a9b8b7a8b398b1988793a9739873ba81537132709740b19887a381a390a3b193a9839173a073a3717031)) = box27686_29_gram706_run0 := by decide +kernel

private theorem box27686_29_gram706_run : box27686_29_gram705_left.bind (run row27686Orientation.signs 30 0x52b6b265b2a3b573a2735273ba81b781b3a9a9b8b7a8b398b1988793a9739873ba81537132709740b19887a381a390a3b193a9839173a073a3717031) = box27686_29_gram706_run0 :=
  box27686_29_gram706_run0_eq

def box27686_29_gram706 : Tree 12 := .close 30 0x52b6b265b2a3b573a2735273ba81b781b3a9a9b8b7a8b398b1988793a9739873ba81537132709740b19887a381a390a3b193a9839173a073a3717031
private theorem box27686_29_gram706_checked : box27686_29_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram706_run (by decide +kernel)

private def box27686_29_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram705_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b781b7a8b2a8b398b26587939873b573a273827352732173ba81b781537132709740b7a8b398b19887a375a38793b193987391738173a37153717031))).map Grid.toRows)
private def box27686_29_gram707_run0 : Option (Grid 12) := box27686_29_gram707_run0Rows.map Grid.ofRows
private theorem box27686_29_gram707_run0_eq : (box27686_29_gram705_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b732b781b7a8b2a8b398b26587939873b573a273827352732173ba81b781537132709740b7a8b398b19887a375a38793b193987391738173a37153717031)) = box27686_29_gram707_run0 := by decide +kernel

private def box27686_29_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram707_run0.bind (run row27686Orientation.signs 2 0xa15252b6))).map Grid.toRows)
private def box27686_29_gram707_run32 : Option (Grid 12) := box27686_29_gram707_run32Rows.map Grid.ofRows
private theorem box27686_29_gram707_run32_eq : (box27686_29_gram707_run0.bind (run row27686Orientation.signs 2 0xa15252b6)) = box27686_29_gram707_run32 := by decide +kernel

private theorem box27686_29_gram707_run : box27686_29_gram705_right.bind (run row27686Orientation.signs 34 0xa15252b6b573b732b781b7a8b2a8b398b26587939873b573a273827352732173ba81b781537132709740b7a8b398b19887a375a38793b193987391738173a37153717031) = box27686_29_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa15252b6b573b732b781b7a8b2a8b398b26587939873b573a273827352732173ba81b781537132709740b7a8b398b19887a375a38793b193987391738173a37153717031 box27686_29_gram707_run0_eq (box27686_29_gram707_run32_eq)

def box27686_29_gram707 : Tree 12 := .close 34 0xa15252b6b573b732b781b7a8b2a8b398b26587939873b573a273827352732173ba81b781537132709740b7a8b398b19887a375a38793b193987391738173a37153717031
private theorem box27686_29_gram707_checked : box27686_29_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram707_run (by decide +kernel)

def box27686_29_gram705 : Tree 12 := .split 12 0xba81b1939140b3a8b3989873a341974087a375a1a471a371 3 7 (-19732024956193) box27686_29_gram706 box27686_29_gram707
private theorem box27686_29_gram705_checked : box27686_29_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram705_run box27686_29_gram705_left_eq box27686_29_gram705_right_eq box27686_29_gram706_checked box27686_29_gram707_checked

def box27686_29_gram701 : Tree 12 := .split 16 0x9840849384714031981087a3849380739853954391435471a371437197417031 1 10 (152048157180319) box27686_29_gram702 box27686_29_gram705
private theorem box27686_29_gram701_checked : box27686_29_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram701_run box27686_29_gram701_left_eq box27686_29_gram701_right_eq box27686_29_gram702_checked box27686_29_gram705_checked

private def box27686_29_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram700_right.bind (run row27686Orientation.signs 21 0x98409740807384719741503140313270a94087a38493a07398539543914387a15471a371537143717031))).map Grid.toRows)
private def box27686_29_gram708_run0 : Option (Grid 12) := box27686_29_gram708_run0Rows.map Grid.ofRows
private theorem box27686_29_gram708_run0_eq : (box27686_29_gram700_right.bind (run row27686Orientation.signs 21 0x98409740807384719741503140313270a94087a38493a07398539543914387a15471a371537143717031)) = box27686_29_gram708_run0 := by decide +kernel

private theorem box27686_29_gram708_run : box27686_29_gram700_right.bind (run row27686Orientation.signs 21 0x98409740807384719741503140313270a94087a38493a07398539543914387a15471a371537143717031) = box27686_29_gram708_run0 :=
  box27686_29_gram708_run0_eq

private def box27686_29_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram708_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram708_left : Option (Grid 12) := box27686_29_gram708_leftRows.map Grid.ofRows
private theorem box27686_29_gram708_left_eq : splitChild? row27686Orientation.signs box27686_29_gram708_run0 0 0 1 10 (152048157180319) false = box27686_29_gram708_left := by decide +kernel

private def box27686_29_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram708_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram708_right : Option (Grid 12) := box27686_29_gram708_rightRows.map Grid.ofRows
private theorem box27686_29_gram708_right_eq : splitChild? row27686Orientation.signs box27686_29_gram708_run0 0 0 1 10 (152048157180319) true = box27686_29_gram708_right := by decide +kernel

private def box27686_29_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram708_left.bind (run row27686Orientation.signs 5 0x6052a041527375a1a471))).map Grid.toRows)
private def box27686_29_gram709_run0 : Option (Grid 12) := box27686_29_gram709_run0Rows.map Grid.ofRows
private theorem box27686_29_gram709_run0_eq : (box27686_29_gram708_left.bind (run row27686Orientation.signs 5 0x6052a041527375a1a471)) = box27686_29_gram709_run0 := by decide +kernel

private theorem box27686_29_gram709_run : box27686_29_gram708_left.bind (run row27686Orientation.signs 5 0x6052a041527375a1a471) = box27686_29_gram709_run0 :=
  box27686_29_gram709_run0_eq

private def box27686_29_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram709_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram709_left : Option (Grid 12) := box27686_29_gram709_leftRows.map Grid.ofRows
private theorem box27686_29_gram709_left_eq : splitChild? row27686Orientation.signs box27686_29_gram709_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram709_left := by decide +kernel

private def box27686_29_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram709_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram709_right : Option (Grid 12) := box27686_29_gram709_rightRows.map Grid.ofRows
private theorem box27686_29_gram709_right_eq : splitChild? row27686Orientation.signs box27686_29_gram709_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram709_right := by decide +kernel

private def box27686_29_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram709_left.bind (run row27686Orientation.signs 32 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783987391738173a653635260525031a9409740b39890a3879398738573a27352735371a041973140313270a94097409140632087a375a3a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram710_run0 : Option (Grid 12) := box27686_29_gram710_run0Rows.map Grid.ofRows
private theorem box27686_29_gram710_run0_eq : (box27686_29_gram709_left.bind (run row27686Orientation.signs 32 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783987391738173a653635260525031a9409740b39890a3879398738573a27352735371a041973140313270a94097409140632087a375a3a073a371537143717031)) = box27686_29_gram710_run0 := by decide +kernel

private def box27686_29_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram710_run0.bind (run row27686Orientation.signs 32 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783))).map Grid.toRows)
private def box27686_29_gram710_run32 : Option (Grid 12) := box27686_29_gram710_run32Rows.map Grid.ofRows
private theorem box27686_29_gram710_run32_eq : (box27686_29_gram710_run0.bind (run row27686Orientation.signs 32 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783)) = box27686_29_gram710_run32 := by decide +kernel

private def box27686_29_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram710_run32.bind (run row27686Orientation.signs 24 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b573))).map Grid.toRows)
private def box27686_29_gram710_run64 : Option (Grid 12) := box27686_29_gram710_run64Rows.map Grid.ofRows
private theorem box27686_29_gram710_run64_eq : (box27686_29_gram710_run32.bind (run row27686Orientation.signs 24 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b573)) = box27686_29_gram710_run64 := by decide +kernel

private theorem box27686_29_gram710_run : box27686_29_gram709_left.bind (run row27686Orientation.signs 88 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783987391738173a653635260525031a9409740b39890a3879398738573a27352735371a041973140313270a94097409140632087a375a3a073a371537143717031) = box27686_29_gram710_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783987391738173a653635260525031a9409740b39890a3879398738573a27352735371a041973140313270a94097409140632087a375a3a073a371537143717031 box27686_29_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783 box27686_29_gram710_run32_eq (box27686_29_gram710_run64_eq))

private def box27686_29_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram710_run64 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram710_left : Option (Grid 12) := box27686_29_gram710_leftRows.map Grid.ofRows
private theorem box27686_29_gram710_left_eq : splitChild? row27686Orientation.signs box27686_29_gram710_run64 0 0 1 7 (-102453057852049) false = box27686_29_gram710_left := by decide +kernel

private def box27686_29_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram710_run64 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram710_right : Option (Grid 12) := box27686_29_gram710_rightRows.map Grid.ofRows
private theorem box27686_29_gram710_right_eq : splitChild? row27686Orientation.signs box27686_29_gram710_run64 0 0 1 7 (-102453057852049) true = box27686_29_gram710_right := by decide +kernel

private def box27686_29_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram710_left.bind (run row27686Orientation.signs 14 0x9265957492a35493a2735273a9539753965275a15471a37153714371))).map Grid.toRows)
private def box27686_29_gram711_run0 : Option (Grid 12) := box27686_29_gram711_run0Rows.map Grid.ofRows
private theorem box27686_29_gram711_run0_eq : (box27686_29_gram710_left.bind (run row27686Orientation.signs 14 0x9265957492a35493a2735273a9539753965275a15471a37153714371)) = box27686_29_gram711_run0 := by decide +kernel

private theorem box27686_29_gram711_run : box27686_29_gram710_left.bind (run row27686Orientation.signs 14 0x9265957492a35493a2735273a9539753965275a15471a37153714371) = box27686_29_gram711_run0 :=
  box27686_29_gram711_run0_eq

def box27686_29_gram711 : Tree 12 := .close 14 0x9265957492a35493a2735273a9539753965275a15471a37153714371
private theorem box27686_29_gram711_checked : box27686_29_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram711_run (by decide +kernel)

private def box27686_29_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram710_right.bind (run row27686Orientation.signs 12 0x9265957492a35493a273a953975396525471a37153714371))).map Grid.toRows)
private def box27686_29_gram712_run0 : Option (Grid 12) := box27686_29_gram712_run0Rows.map Grid.ofRows
private theorem box27686_29_gram712_run0_eq : (box27686_29_gram710_right.bind (run row27686Orientation.signs 12 0x9265957492a35493a273a953975396525471a37153714371)) = box27686_29_gram712_run0 := by decide +kernel

private theorem box27686_29_gram712_run : box27686_29_gram710_right.bind (run row27686Orientation.signs 12 0x9265957492a35493a273a953975396525471a37153714371) = box27686_29_gram712_run0 :=
  box27686_29_gram712_run0_eq

def box27686_29_gram712 : Tree 12 := .close 12 0x9265957492a35493a273a953975396525471a37153714371
private theorem box27686_29_gram712_checked : box27686_29_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram712_run (by decide +kernel)

def box27686_29_gram710 : Tree 12 := .split 88 0x95b6529696a3a65363b9a9b8b375b573b792ba8195b8b198b265b193b573b792b7a8b375b265b573b792ba32b265b5739610b7a8b792ba3292a0b265b573b792b265b79492a3b573b792a9409740b265b79492a390a3b5739573857192a0a9409740b39861a5a675b79490a38793b783987391738173a653635260525031a9409740b39890a3879398738573a27352735371a041973140313270a94097409140632087a375a3a073a371537143717031 1 7 (-102453057852049) box27686_29_gram711 box27686_29_gram712
private theorem box27686_29_gram710_checked : box27686_29_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram710_run box27686_29_gram710_left_eq box27686_29_gram710_right_eq box27686_29_gram711_checked box27686_29_gram712_checked

private def box27686_29_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram709_right.bind (run row27686Orientation.signs 4 0x5273327063207031))).map Grid.toRows)
private def box27686_29_gram713_run0 : Option (Grid 12) := box27686_29_gram713_run0Rows.map Grid.ofRows
private theorem box27686_29_gram713_run0_eq : (box27686_29_gram709_right.bind (run row27686Orientation.signs 4 0x5273327063207031)) = box27686_29_gram713_run0 := by decide +kernel

private theorem box27686_29_gram713_run : box27686_29_gram709_right.bind (run row27686Orientation.signs 4 0x5273327063207031) = box27686_29_gram713_run0 :=
  box27686_29_gram713_run0_eq

private def box27686_29_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram713_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram713_left : Option (Grid 12) := box27686_29_gram713_leftRows.map Grid.ofRows
private theorem box27686_29_gram713_left_eq : splitChild? row27686Orientation.signs box27686_29_gram713_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram713_left := by decide +kernel

private def box27686_29_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram713_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram713_right : Option (Grid 12) := box27686_29_gram713_rightRows.map Grid.ofRows
private theorem box27686_29_gram713_right_eq : splitChild? row27686Orientation.signs box27686_29_gram713_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram713_right := by decide +kernel

private def box27686_29_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram713_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a390a39873a27382735273817321735073a65363529671537140313270a9409740914061a587a35273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram714_run0 : Option (Grid 12) := box27686_29_gram714_run0Rows.map Grid.ofRows
private theorem box27686_29_gram714_run0_eq : (box27686_29_gram713_left.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a390a39873a27382735273817321735073a65363529671537140313270a9409740914061a587a35273a073a65376539143635275a1a471a3716371537143717031)) = box27686_29_gram714_run0 := by decide +kernel

private def box27686_29_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram714_run0.bind (run row27686Orientation.signs 27 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a3))).map Grid.toRows)
private def box27686_29_gram714_run32 : Option (Grid 12) := box27686_29_gram714_run32Rows.map Grid.ofRows
private theorem box27686_29_gram714_run32_eq : (box27686_29_gram714_run0.bind (run row27686Orientation.signs 27 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a3)) = box27686_29_gram714_run32 := by decide +kernel

private theorem box27686_29_gram714_run : box27686_29_gram713_left.bind (run row27686Orientation.signs 59 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a390a39873a27382735273817321735073a65363529671537140313270a9409740914061a587a35273a073a65376539143635275a1a471a3716371537143717031) = box27686_29_gram714_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a390a39873a27382735273817321735073a65363529671537140313270a9409740914061a587a35273a073a65376539143635275a1a471a3716371537143717031 box27686_29_gram714_run0_eq (box27686_29_gram714_run32_eq)

def box27686_29_gram714 : Tree 12 := .close 59 0x9562965292a0a94096b8529692a398739673957352737692635276325371a051503196218621632192a0a940974086b961a575a392a390a39873a27382735273817321735073a65363529671537140313270a9409740914061a587a35273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_29_gram714_checked : box27686_29_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram714_run (by decide +kernel)

private def box27686_29_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram713_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a398739573a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram715_run0 : Option (Grid 12) := box27686_29_gram715_run0Rows.map Grid.ofRows
private theorem box27686_29_gram715_run0_eq : (box27686_29_gram713_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a398739573a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_29_gram715_run0 := by decide +kernel

private def box27686_29_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram715_run0.bind (run row27686Orientation.signs 23 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a39873))).map Grid.toRows)
private def box27686_29_gram715_run32 : Option (Grid 12) := box27686_29_gram715_run32Rows.map Grid.ofRows
private theorem box27686_29_gram715_run32_eq : (box27686_29_gram715_run0.bind (run row27686Orientation.signs 23 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a39873)) = box27686_29_gram715_run32 := by decide +kernel

private theorem box27686_29_gram715_run : box27686_29_gram713_right.bind (run row27686Orientation.signs 55 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a398739573a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_29_gram715_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a398739573a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_29_gram715_run0_eq (box27686_29_gram715_run32_eq)

def box27686_29_gram715 : Tree 12 := .close 55 0x63a996b898b6a6959873967395737692956296526352a62196218621632192a0a940974086b961a592a390a398739573a2738273527381732173a65363529671537140313270a940974061a587a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_29_gram715_checked : box27686_29_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram715_run (by decide +kernel)

def box27686_29_gram713 : Tree 12 := .split 4 0x5273327063207031 1 7 (-102453057852049) box27686_29_gram714 box27686_29_gram715
private theorem box27686_29_gram713_checked : box27686_29_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram713_run box27686_29_gram713_left_eq box27686_29_gram713_right_eq box27686_29_gram714_checked box27686_29_gram715_checked

def box27686_29_gram709 : Tree 12 := .split 5 0x6052a041527375a1a471 3 7 (-19732024956193) box27686_29_gram710 box27686_29_gram713
private theorem box27686_29_gram709_checked : box27686_29_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram709_run box27686_29_gram709_left_eq box27686_29_gram709_right_eq box27686_29_gram710_checked box27686_29_gram713_checked

private def box27686_29_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram708_right.bind (run row27686Orientation.signs 32 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a65363526052ba81537132a06320b39875a3b1939873a2735273605287a15371a03132a0a94097409140b3a887a381a390a3a983a973a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram716_run0 : Option (Grid 12) := box27686_29_gram716_run0Rows.map Grid.ofRows
private theorem box27686_29_gram716_run0_eq : (box27686_29_gram708_right.bind (run row27686Orientation.signs 32 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a65363526052ba81537132a06320b39875a3b1939873a2735273605287a15371a03132a0a94097409140b3a887a381a390a3a983a973a273527375a1a471a371a031)) = box27686_29_gram716_run0 := by decide +kernel

private def box27686_29_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram716_run0.bind (run row27686Orientation.signs 18 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a653))).map Grid.toRows)
private def box27686_29_gram716_run32 : Option (Grid 12) := box27686_29_gram716_run32Rows.map Grid.ofRows
private theorem box27686_29_gram716_run32_eq : (box27686_29_gram716_run0.bind (run row27686Orientation.signs 18 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a653)) = box27686_29_gram716_run32 := by decide +kernel

private theorem box27686_29_gram716_run : box27686_29_gram708_right.bind (run row27686Orientation.signs 50 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a65363526052ba81537132a06320b39875a3b1939873a2735273605287a15371a03132a0a94097409140b3a887a381a390a3a983a973a273527375a1a471a371a031) = box27686_29_gram716_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a65363526052ba81537132a06320b39875a3b1939873a2735273605287a15371a03132a0a94097409140b3a887a381a390a3a983a973a273527375a1a471a371a031 box27686_29_gram716_run0_eq (box27686_29_gram716_run32_eq)

private def box27686_29_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram716_run32 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram716_left : Option (Grid 12) := box27686_29_gram716_leftRows.map Grid.ofRows
private theorem box27686_29_gram716_left_eq : splitChild? row27686Orientation.signs box27686_29_gram716_run32 0 0 3 7 (-19732024956193) false = box27686_29_gram716_left := by decide +kernel

private def box27686_29_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram716_run32 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram716_right : Option (Grid 12) := box27686_29_gram716_rightRows.map Grid.ofRows
private theorem box27686_29_gram716_right_eq : splitChild? row27686Orientation.signs box27686_29_gram716_run32 0 0 3 7 (-19732024956193) true = box27686_29_gram716_right := by decide +kernel

private def box27686_29_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram716_left.bind (run row27686Orientation.signs 25 0x926592a39573a2735273a9539562965292a032a0a940974095b652969673b5739573a2735273a07376926352a37153717031))).map Grid.toRows)
private def box27686_29_gram717_run0 : Option (Grid 12) := box27686_29_gram717_run0Rows.map Grid.ofRows
private theorem box27686_29_gram717_run0_eq : (box27686_29_gram716_left.bind (run row27686Orientation.signs 25 0x926592a39573a2735273a9539562965292a032a0a940974095b652969673b5739573a2735273a07376926352a37153717031)) = box27686_29_gram717_run0 := by decide +kernel

private theorem box27686_29_gram717_run : box27686_29_gram716_left.bind (run row27686Orientation.signs 25 0x926592a39573a2735273a9539562965292a032a0a940974095b652969673b5739573a2735273a07376926352a37153717031) = box27686_29_gram717_run0 :=
  box27686_29_gram717_run0_eq

def box27686_29_gram717 : Tree 12 := .close 25 0x926592a39573a2735273a9539562965292a032a0a940974095b652969673b5739573a2735273a07376926352a37153717031
private theorem box27686_29_gram717_checked : box27686_29_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram717_run (by decide +kernel)

private def box27686_29_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram716_right.bind (run row27686Orientation.signs 32 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a6539652635253719621862192a032a0a940974086b9b39895b661a587a375a381a390a3b78398739673b5739573a2738273527391732173a073a653769263527632a37163715371703132a0))).map Grid.toRows)
private def box27686_29_gram718_run0 : Option (Grid 12) := box27686_29_gram718_run0Rows.map Grid.ofRows
private theorem box27686_29_gram718_run0_eq : (box27686_29_gram716_right.bind (run row27686Orientation.signs 32 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a6539652635253719621862192a032a0a940974086b9b39895b661a587a375a381a390a3b78398739673b5739573a2738273527391732173a073a653769263527632a37163715371703132a0)) = box27686_29_gram718_run0 := by decide +kernel

private def box27686_29_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram718_run0.bind (run row27686Orientation.signs 21 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a65396526352537196218621))).map Grid.toRows)
private def box27686_29_gram718_run32 : Option (Grid 12) := box27686_29_gram718_run32Rows.map Grid.ofRows
private theorem box27686_29_gram718_run32_eq : (box27686_29_gram718_run0.bind (run row27686Orientation.signs 21 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a65396526352537196218621)) = box27686_29_gram718_run32 := by decide +kernel

private theorem box27686_29_gram718_run : box27686_29_gram716_right.bind (run row27686Orientation.signs 53 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a6539652635253719621862192a032a0a940974086b9b39895b661a587a375a381a390a3b78398739673b5739573a2738273527391732173a073a653769263527632a37163715371703132a0) = box27686_29_gram718_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a6539652635253719621862192a032a0a940974086b9b39895b661a587a375a381a390a3b78398739673b5739573a2738273527391732173a073a653769263527632a37163715371703132a0 box27686_29_gram718_run0_eq (box27686_29_gram718_run32_eq)

def box27686_29_gram718 : Tree 12 := .close 53 0x9652926196b898b695b6529661a592a39873b5739573a273527391732173a6539652635253719621862192a032a0a940974086b9b39895b661a587a375a381a390a3b78398739673b5739573a2738273527391732173a073a653769263527632a37163715371703132a0
private theorem box27686_29_gram718_checked : box27686_29_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram716_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram718_run (by decide +kernel)

def box27686_29_gram716 : Tree 12 := .split 50 0x92a096a392a3a273632196a032a0a9409740a620b7a821a390a3b783a27352732173a65363526052ba81537132a06320b39875a3b1939873a2735273605287a15371a03132a0a94097409140b3a887a381a390a3a983a973a273527375a1a471a371a031 3 7 (-19732024956193) box27686_29_gram717 box27686_29_gram718
private theorem box27686_29_gram716_checked : box27686_29_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram708_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram716_run box27686_29_gram716_left_eq box27686_29_gram716_right_eq box27686_29_gram717_checked box27686_29_gram718_checked

def box27686_29_gram708 : Tree 12 := .split 21 0x98409740807384719741503140313270a94087a38493a07398539543914387a15471a371537143717031 1 10 (152048157180319) box27686_29_gram709 box27686_29_gram716
private theorem box27686_29_gram708_checked : box27686_29_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram708_run box27686_29_gram708_left_eq box27686_29_gram708_right_eq box27686_29_gram709_checked box27686_29_gram716_checked

def box27686_29_gram700 : Tree 12 := .split 4 0x87a375a3a3715371 1 7 (-108078129635757) box27686_29_gram701 box27686_29_gram708
theorem box27686_29_gram700_checked : box27686_29_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram700_run box27686_29_gram700_left_eq box27686_29_gram700_right_eq box27686_29_gram701_checked box27686_29_gram708_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
