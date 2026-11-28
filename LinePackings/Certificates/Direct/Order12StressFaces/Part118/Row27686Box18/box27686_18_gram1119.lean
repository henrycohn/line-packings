module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1118_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_18_gram1119_run0 : Option (Grid 12) := box27686_18_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1119_run0_eq : (box27686_18_gram1118_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_18_gram1119_run0 := by decide +kernel

private theorem box27686_18_gram1119_run : box27686_18_gram1118_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_18_gram1119_run0 :=
  box27686_18_gram1119_run0_eq

private def box27686_18_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1119_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1119_left : Option (Grid 12) := box27686_18_gram1119_leftRows.map Grid.ofRows
private theorem box27686_18_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1119_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1119_left := by decide +kernel

private def box27686_18_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1119_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1119_right : Option (Grid 12) := box27686_18_gram1119_rightRows.map Grid.ofRows
private theorem box27686_18_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1119_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1119_right := by decide +kernel

private def box27686_18_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1119_left.bind (run row27686Orientation.signs 4 0x4031923091434371))).map Grid.toRows)
private def box27686_18_gram1120_run0 : Option (Grid 12) := box27686_18_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1120_run0_eq : (box27686_18_gram1119_left.bind (run row27686Orientation.signs 4 0x4031923091434371)) = box27686_18_gram1120_run0 := by decide +kernel

private theorem box27686_18_gram1120_run : box27686_18_gram1119_left.bind (run row27686Orientation.signs 4 0x4031923091434371) = box27686_18_gram1120_run0 :=
  box27686_18_gram1120_run0_eq

private def box27686_18_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1120_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1120_left : Option (Grid 12) := box27686_18_gram1120_leftRows.map Grid.ofRows
private theorem box27686_18_gram1120_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1120_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1120_left := by decide +kernel

private def box27686_18_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1120_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1120_right : Option (Grid 12) := box27686_18_gram1120_rightRows.map Grid.ofRows
private theorem box27686_18_gram1120_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1120_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1120_right := by decide +kernel

private def box27686_18_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1120_left.bind (run row27686Orientation.signs 32 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493819397839873907398409740914084a797a387a38493a983a27352732173a07380739871a34140313270a940974087a3914375a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_18_gram1121_run0 : Option (Grid 12) := box27686_18_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1121_run0_eq : (box27686_18_gram1120_left.bind (run row27686Orientation.signs 32 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493819397839873907398409740914084a797a387a38493a983a27352732173a07380739871a34140313270a940974087a3914375a1a471a3715371437197317031)) = box27686_18_gram1121_run0 := by decide +kernel

private def box27686_18_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1121_run0.bind (run row27686Orientation.signs 32 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493))).map Grid.toRows)
private def box27686_18_gram1121_run32 : Option (Grid 12) := box27686_18_gram1121_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1121_run32_eq : (box27686_18_gram1121_run0.bind (run row27686Orientation.signs 32 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493)) = box27686_18_gram1121_run32 := by decide +kernel

private def box27686_18_gram1121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1121_run32.bind (run row27686Orientation.signs 26 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b198))).map Grid.toRows)
private def box27686_18_gram1121_run64 : Option (Grid 12) := box27686_18_gram1121_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1121_run64_eq : (box27686_18_gram1121_run32.bind (run row27686Orientation.signs 26 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b198)) = box27686_18_gram1121_run64 := by decide +kernel

private theorem box27686_18_gram1121_run : box27686_18_gram1120_left.bind (run row27686Orientation.signs 90 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493819397839873907398409740914084a797a387a38493a983a27352732173a07380739871a34140313270a940974087a3914375a1a471a3715371437197317031) = box27686_18_gram1121_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493819397839873907398409740914084a797a387a38493a983a27352732173a07380739871a34140313270a940974087a3914375a1a471a3715371437197317031 box27686_18_gram1121_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493 box27686_18_gram1121_run32_eq (box27686_18_gram1121_run64_eq))

def box27686_18_gram1121 : Tree 12 := .close 90 0xb182b162615282b1b28121a0b19852b6b265b184a0849174819397839873b5738273807387a1b781a481b28184718741b398b19852b6b1849174b2a3819397839873b5738273917387a1ba81b781847187419740b398b19884a7b7949174b193819397839873907387a197409140b39887938493819397839873907398409740914084a797a387a38493a983a27352732173a07380739871a34140313270a940974087a3914375a1a471a3715371437197317031
private theorem box27686_18_gram1121_checked : box27686_18_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1120_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1121_run (by decide +kernel)

private def box27686_18_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1120_right.bind (run row27686Orientation.signs 23 0x849381939873984084a78793849380739871a9409740914087a3973140313270a073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1122_run0 : Option (Grid 12) := box27686_18_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1122_run0_eq : (box27686_18_gram1120_right.bind (run row27686Orientation.signs 23 0x849381939873984084a78793849380739871a9409740914087a3973140313270a073914387a1a471a37143717031)) = box27686_18_gram1122_run0 := by decide +kernel

private theorem box27686_18_gram1122_run : box27686_18_gram1120_right.bind (run row27686Orientation.signs 23 0x849381939873984084a78793849380739871a9409740914087a3973140313270a073914387a1a471a37143717031) = box27686_18_gram1122_run0 :=
  box27686_18_gram1122_run0_eq

private def box27686_18_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1122_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1122_left : Option (Grid 12) := box27686_18_gram1122_leftRows.map Grid.ofRows
private theorem box27686_18_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1122_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1122_left := by decide +kernel

private def box27686_18_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1122_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1122_right : Option (Grid 12) := box27686_18_gram1122_rightRows.map Grid.ofRows
private theorem box27686_18_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1122_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1122_right := by decide +kernel

private def box27686_18_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1122_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a341a490b398b19884a7917498a3b793b1938193a983978387a153718741a341a940b39898a38193a9839873a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_18_gram1123_run0 : Option (Grid 12) := box27686_18_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1123_run0_eq : (box27686_18_gram1122_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b7818741a341a490b398b19884a7917498a3b793b1938193a983978387a153718741a341a940b39898a38193a9839873a07387a175a1a471a371a341)) = box27686_18_gram1123_run0 := by decide +kernel

private def box27686_18_gram1123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1123_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573a273))).map Grid.toRows)
private def box27686_18_gram1123_run32 : Option (Grid 12) := box27686_18_gram1123_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1123_run32_eq : (box27686_18_gram1123_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573a273)) = box27686_18_gram1123_run32 := by decide +kernel

private theorem box27686_18_gram1123_run : box27686_18_gram1122_left.bind (run row27686Orientation.signs 36 0x52b6b2a3b573a2735273ba81b7818741a341a490b398b19884a7917498a3b793b1938193a983978387a153718741a341a940b39898a38193a9839873a07387a175a1a471a371a341) = box27686_18_gram1123_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573a2735273ba81b7818741a341a490b398b19884a7917498a3b793b1938193a983978387a153718741a341a940b39898a38193a9839873a07387a175a1a471a371a341 box27686_18_gram1123_run0_eq (box27686_18_gram1123_run32_eq)

def box27686_18_gram1123 : Tree 12 := .close 36 0x52b6b2a3b573a2735273ba81b7818741a341a490b398b19884a7917498a3b793b1938193a983978387a153718741a341a940b39898a38193a9839873a07387a175a1a471a371a341
private theorem box27686_18_gram1123_checked : box27686_18_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1123_run (by decide +kernel)

private def box27686_18_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1122_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398b79498a392a390a3b7838741a94090a381938471a0515031a9409140b39898a387a390a38193a9839873a27352735371a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1124_run0 : Option (Grid 12) := box27686_18_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1124_run0_eq : (box27686_18_gram1122_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398b79498a392a390a3b7838741a94090a381938471a0515031a9409140b39898a387a390a38193a9839873a27352735371a341a94087a3a07375a1a471a051a341)) = box27686_18_gram1124_run0 := by decide +kernel

private def box27686_18_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1124_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398))).map Grid.toRows)
private def box27686_18_gram1124_run32 : Option (Grid 12) := box27686_18_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1124_run32_eq : (box27686_18_gram1124_run0.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398)) = box27686_18_gram1124_run32 := by decide +kernel

private def box27686_18_gram1124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1124_run32.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b792b562b352ba32b7a852b6b265))).map Grid.toRows)
private def box27686_18_gram1124_run64 : Option (Grid 12) := box27686_18_gram1124_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1124_run64_eq : (box27686_18_gram1124_run32.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b792b562b352ba32b7a852b6b265)) = box27686_18_gram1124_run64 := by decide +kernel

private theorem box27686_18_gram1124_run : box27686_18_gram1122_right.bind (run row27686Orientation.signs 74 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398b79498a392a390a3b7838741a94090a381938471a0515031a9409140b39898a387a390a38193a9839873a27352735371a341a94087a3a07375a1a471a051a341) = box27686_18_gram1124_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398b79498a392a390a3b7838741a94090a381938471a0515031a9409140b39898a387a390a38193a9839873a27352735371a341a94087a3a07375a1a471a051a341 box27686_18_gram1124_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398 box27686_18_gram1124_run32_eq (box27686_18_gram1124_run64_eq))

def box27686_18_gram1124 : Tree 12 := .close 74 0x52b6b2a3b573b792b562b352ba32b7a852b6b265b2a39783b573b792ba3287a1b265b2a38193b573b7929140b398b265b79498a3b2a3b573b79292a0a940b398b26598a3b2a390a39783b57387a1a9409740b398b79498a392a390a3b7838741a94090a381938471a0515031a9409140b39898a387a390a38193a9839873a27352735371a341a94087a3a07375a1a471a051a341
private theorem box27686_18_gram1124_checked : box27686_18_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1122_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1124_run (by decide +kernel)

def box27686_18_gram1122 : Tree 12 := .split 23 0x849381939873984084a78793849380739871a9409740914087a3973140313270a073914387a1a471a37143717031 1 10 (126806222895172) box27686_18_gram1123 box27686_18_gram1124
private theorem box27686_18_gram1122_checked : box27686_18_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1120_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1122_run box27686_18_gram1122_left_eq box27686_18_gram1122_right_eq box27686_18_gram1123_checked box27686_18_gram1124_checked

def box27686_18_gram1120 : Tree 12 := .split 4 0x4031923091434371 1 7 (-80811193547058) box27686_18_gram1121 box27686_18_gram1122
private theorem box27686_18_gram1120_checked : box27686_18_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1119_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1120_run box27686_18_gram1120_left_eq box27686_18_gram1120_right_eq box27686_18_gram1121_checked box27686_18_gram1122_checked

private theorem box27686_18_gram1125_run : box27686_18_gram1119_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1119_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1119_right

private def box27686_18_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1119_right 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1125_left : Option (Grid 12) := box27686_18_gram1125_leftRows.map Grid.ofRows
private theorem box27686_18_gram1125_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1119_right 0 0 1 7 (-80811193547058) false = box27686_18_gram1125_left := by decide +kernel

private def box27686_18_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1119_right 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1125_right : Option (Grid 12) := box27686_18_gram1125_rightRows.map Grid.ofRows
private theorem box27686_18_gram1125_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1119_right 0 0 1 7 (-80811193547058) true = box27686_18_gram1125_right := by decide +kernel

private def box27686_18_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1125_left.bind (run row27686Orientation.signs 32 0xa981a971973181909180981091749783807387a1874190318193987391739174978387a184938193987398a0a94097409140981087a3a0738073a341403187a39143a471a371437197317031))).map Grid.toRows)
private def box27686_18_gram1126_run0 : Option (Grid 12) := box27686_18_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1126_run0_eq : (box27686_18_gram1125_left.bind (run row27686Orientation.signs 32 0xa981a971973181909180981091749783807387a1874190318193987391739174978387a184938193987398a0a94097409140981087a3a0738073a341403187a39143a471a371437197317031)) = box27686_18_gram1126_run0 := by decide +kernel

private def box27686_18_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1126_run0.bind (run row27686Orientation.signs 6 0xa981a9719731819091809810))).map Grid.toRows)
private def box27686_18_gram1126_run32 : Option (Grid 12) := box27686_18_gram1126_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1126_run32_eq : (box27686_18_gram1126_run0.bind (run row27686Orientation.signs 6 0xa981a9719731819091809810)) = box27686_18_gram1126_run32 := by decide +kernel

private theorem box27686_18_gram1126_run : box27686_18_gram1125_left.bind (run row27686Orientation.signs 38 0xa981a971973181909180981091749783807387a1874190318193987391739174978387a184938193987398a0a94097409140981087a3a0738073a341403187a39143a471a371437197317031) = box27686_18_gram1126_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa981a971973181909180981091749783807387a1874190318193987391739174978387a184938193987398a0a94097409140981087a3a0738073a341403187a39143a471a371437197317031 box27686_18_gram1126_run0_eq (box27686_18_gram1126_run32_eq)

def box27686_18_gram1126 : Tree 12 := .close 38 0xa981a971973181909180981091749783807387a1874190318193987391739174978387a184938193987398a0a94097409140981087a3a0738073a341403187a39143a471a371437197317031
private theorem box27686_18_gram1126_checked : box27686_18_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1125_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1126_run (by decide +kernel)

private def box27686_18_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1125_right.bind (run row27686Orientation.signs 31 0x819398408471849381939873874184a098408493807398a084a0a9409740914087a38493a983a07380739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1127_run0 : Option (Grid 12) := box27686_18_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1127_run0_eq : (box27686_18_gram1125_right.bind (run row27686Orientation.signs 31 0x819398408471849381939873874184a098408493807398a084a0a9409740914087a38493a983a07380739871a3419731403187a39143a471a37143717031)) = box27686_18_gram1127_run0 := by decide +kernel

private theorem box27686_18_gram1127_run : box27686_18_gram1125_right.bind (run row27686Orientation.signs 31 0x819398408471849381939873874184a098408493807398a084a0a9409740914087a38493a983a07380739871a3419731403187a39143a471a37143717031) = box27686_18_gram1127_run0 :=
  box27686_18_gram1127_run0_eq

private def box27686_18_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1127_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1127_left : Option (Grid 12) := box27686_18_gram1127_leftRows.map Grid.ofRows
private theorem box27686_18_gram1127_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1127_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1127_left := by decide +kernel

private def box27686_18_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1127_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1127_right : Option (Grid 12) := box27686_18_gram1127_rightRows.map Grid.ofRows
private theorem box27686_18_gram1127_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1127_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1127_right := by decide +kernel

private def box27686_18_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1127_left.bind (run row27686Orientation.signs 15 0x91749783917387a18741819397839873917387a1917481939783987387a1))).map Grid.toRows)
private def box27686_18_gram1128_run0 : Option (Grid 12) := box27686_18_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1128_run0_eq : (box27686_18_gram1127_left.bind (run row27686Orientation.signs 15 0x91749783917387a18741819397839873917387a1917481939783987387a1)) = box27686_18_gram1128_run0 := by decide +kernel

private theorem box27686_18_gram1128_run : box27686_18_gram1127_left.bind (run row27686Orientation.signs 15 0x91749783917387a18741819397839873917387a1917481939783987387a1) = box27686_18_gram1128_run0 :=
  box27686_18_gram1128_run0_eq

def box27686_18_gram1128 : Tree 12 := .close 15 0x91749783917387a18741819397839873917387a1917481939783987387a1
private theorem box27686_18_gram1128_checked : box27686_18_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1127_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1128_run (by decide +kernel)

private def box27686_18_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1127_right.bind (run row27686Orientation.signs 32 0xb39884a7917498a39783807387a187419031819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a184a18193b083a940b39884a798a3a98398738741a34187a375a1a471a341))).map Grid.toRows)
private def box27686_18_gram1129_run0 : Option (Grid 12) := box27686_18_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1129_run0_eq : (box27686_18_gram1127_right.bind (run row27686Orientation.signs 32 0xb39884a7917498a39783807387a187419031819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a184a18193b083a940b39884a798a3a98398738741a34187a375a1a471a341)) = box27686_18_gram1129_run0 := by decide +kernel

private def box27686_18_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1129_run0.bind (run row27686Orientation.signs 12 0xb39884a7917498a39783807387a187419031819391739174))).map Grid.toRows)
private def box27686_18_gram1129_run32 : Option (Grid 12) := box27686_18_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1129_run32_eq : (box27686_18_gram1129_run0.bind (run row27686Orientation.signs 12 0xb39884a7917498a39783807387a187419031819391739174)) = box27686_18_gram1129_run32 := by decide +kernel

private theorem box27686_18_gram1129_run : box27686_18_gram1127_right.bind (run row27686Orientation.signs 44 0xb39884a7917498a39783807387a187419031819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a184a18193b083a940b39884a798a3a98398738741a34187a375a1a471a341) = box27686_18_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb39884a7917498a39783807387a187419031819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a184a18193b083a940b39884a798a3a98398738741a34187a375a1a471a341 box27686_18_gram1129_run0_eq (box27686_18_gram1129_run32_eq)

private def box27686_18_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1129_run32 0 0 3 7 (58436791269316) false).map Grid.toRows)
private def box27686_18_gram1129_left : Option (Grid 12) := box27686_18_gram1129_leftRows.map Grid.ofRows
private theorem box27686_18_gram1129_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1129_run32 0 0 3 7 (58436791269316) false = box27686_18_gram1129_left := by decide +kernel

private def box27686_18_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1129_run32 0 0 3 7 (58436791269316) true).map Grid.toRows)
private def box27686_18_gram1129_right : Option (Grid 12) := box27686_18_gram1129_rightRows.map Grid.ofRows
private theorem box27686_18_gram1129_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1129_run32 0 0 3 7 (58436791269316) true = box27686_18_gram1129_right := by decide +kernel

private def box27686_18_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1129_left.bind (run row27686Orientation.signs 32 0xb0626052b281b198b09852b6b265b1849174b2a3819397839873b573a27382732173807387a1ba81b7818741a3419031503132709740b398b1989174b7938493b1938193978352739173537143719031703132709840))).map Grid.toRows)
private def box27686_18_gram1130_run0 : Option (Grid 12) := box27686_18_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1130_run0_eq : (box27686_18_gram1129_left.bind (run row27686Orientation.signs 32 0xb0626052b281b198b09852b6b265b1849174b2a3819397839873b573a27382732173807387a1ba81b7818741a3419031503132709740b398b1989174b7938493b1938193978352739173537143719031703132709840)) = box27686_18_gram1130_run0 := by decide +kernel

private def box27686_18_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1130_run0.bind (run row27686Orientation.signs 11 0xb0626052b281b198b09852b6b265b1849174b2a38193))).map Grid.toRows)
private def box27686_18_gram1130_run32 : Option (Grid 12) := box27686_18_gram1130_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1130_run32_eq : (box27686_18_gram1130_run0.bind (run row27686Orientation.signs 11 0xb0626052b281b198b09852b6b265b1849174b2a38193)) = box27686_18_gram1130_run32 := by decide +kernel

private theorem box27686_18_gram1130_run : box27686_18_gram1129_left.bind (run row27686Orientation.signs 43 0xb0626052b281b198b09852b6b265b1849174b2a3819397839873b573a27382732173807387a1ba81b7818741a3419031503132709740b398b1989174b7938493b1938193978352739173537143719031703132709840) = box27686_18_gram1130_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb0626052b281b198b09852b6b265b1849174b2a3819397839873b573a27382732173807387a1ba81b7818741a3419031503132709740b398b1989174b7938493b1938193978352739173537143719031703132709840 box27686_18_gram1130_run0_eq (box27686_18_gram1130_run32_eq)

def box27686_18_gram1130 : Tree 12 := .close 43 0xb0626052b281b198b09852b6b265b1849174b2a3819397839873b573a27382732173807387a1ba81b7818741a3419031503132709740b398b1989174b7938493b1938193978352739173537143719031703132709840
private theorem box27686_18_gram1130_checked : box27686_18_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1129_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1130_run (by decide +kernel)

private def box27686_18_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1129_right.bind (run row27686Orientation.signs 32 0xb0626052b281b198b09852b6b26581939873b573b2738273527391732173807387a1b78187419731903150313270b398b198b1849174b7938493b1938193978391735371437170319840))).map Grid.toRows)
private def box27686_18_gram1131_run0 : Option (Grid 12) := box27686_18_gram1131_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1131_run0_eq : (box27686_18_gram1129_right.bind (run row27686Orientation.signs 32 0xb0626052b281b198b09852b6b26581939873b573b2738273527391732173807387a1b78187419731903150313270b398b198b1849174b7938493b1938193978391735371437170319840)) = box27686_18_gram1131_run0 := by decide +kernel

private def box27686_18_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1131_run0.bind (run row27686Orientation.signs 5 0xb0626052b281b198b098))).map Grid.toRows)
private def box27686_18_gram1131_run32 : Option (Grid 12) := box27686_18_gram1131_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1131_run32_eq : (box27686_18_gram1131_run0.bind (run row27686Orientation.signs 5 0xb0626052b281b198b098)) = box27686_18_gram1131_run32 := by decide +kernel

private theorem box27686_18_gram1131_run : box27686_18_gram1129_right.bind (run row27686Orientation.signs 37 0xb0626052b281b198b09852b6b26581939873b573b2738273527391732173807387a1b78187419731903150313270b398b198b1849174b7938493b1938193978391735371437170319840) = box27686_18_gram1131_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb0626052b281b198b09852b6b26581939873b573b2738273527391732173807387a1b78187419731903150313270b398b198b1849174b7938493b1938193978391735371437170319840 box27686_18_gram1131_run0_eq (box27686_18_gram1131_run32_eq)

def box27686_18_gram1131 : Tree 12 := .close 37 0xb0626052b281b198b09852b6b26581939873b573b2738273527391732173807387a1b78187419731903150313270b398b198b1849174b7938493b1938193978391735371437170319840
private theorem box27686_18_gram1131_checked : box27686_18_gram1131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1129_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1131_run (by decide +kernel)

def box27686_18_gram1129 : Tree 12 := .split 44 0xb39884a7917498a39783807387a187419031819391739174978387a1819391739174978387a1819391739174978387a1819391739174978387a184a18193b083a940b39884a798a3a98398738741a34187a375a1a471a341 3 7 (58436791269316) box27686_18_gram1130 box27686_18_gram1131
private theorem box27686_18_gram1129_checked : box27686_18_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1127_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1129_run box27686_18_gram1129_left_eq box27686_18_gram1129_right_eq box27686_18_gram1130_checked box27686_18_gram1131_checked

def box27686_18_gram1127 : Tree 12 := .split 31 0x819398408471849381939873874184a098408493807398a084a0a9409740914087a38493a983a07380739871a3419731403187a39143a471a37143717031 1 10 (126806222895172) box27686_18_gram1128 box27686_18_gram1129
private theorem box27686_18_gram1127_checked : box27686_18_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1125_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1127_run box27686_18_gram1127_left_eq box27686_18_gram1127_right_eq box27686_18_gram1128_checked box27686_18_gram1129_checked

def box27686_18_gram1125 : Tree 12 := .split 0 0x0 1 7 (-80811193547058) box27686_18_gram1126 box27686_18_gram1127
private theorem box27686_18_gram1125_checked : box27686_18_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1125_run box27686_18_gram1125_left_eq box27686_18_gram1125_right_eq box27686_18_gram1126_checked box27686_18_gram1127_checked

def box27686_18_gram1119 : Tree 12 := .split 4 0xa051507375a1a941 3 7 (52482361949914) box27686_18_gram1120 box27686_18_gram1125
theorem box27686_18_gram1119_checked : box27686_18_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1118_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1119_run box27686_18_gram1119_left_eq box27686_18_gram1119_right_eq box27686_18_gram1120_checked box27686_18_gram1125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
