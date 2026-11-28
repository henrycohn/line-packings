module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1616_run : box27686_25_gram1615_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1615_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1615_left

private def box27686_25_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_left 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram1616_left : Option (Grid 12) := box27686_25_gram1616_leftRows.map Grid.ofRows
private theorem box27686_25_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_left 0 0 3 7 (31491043460220) false = box27686_25_gram1616_left := by decide +kernel

private def box27686_25_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1615_left 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram1616_right : Option (Grid 12) := box27686_25_gram1616_rightRows.map Grid.ofRows
private theorem box27686_25_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1615_left 0 0 3 7 (31491043460220) true = box27686_25_gram1616_right := by decide +kernel

private theorem box27686_25_gram1617_run : box27686_25_gram1616_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1616_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1616_left

private def box27686_25_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1616_left 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1617_left : Option (Grid 12) := box27686_25_gram1617_leftRows.map Grid.ofRows
private theorem box27686_25_gram1617_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1616_left 0 0 1 7 (-83839848594067) false = box27686_25_gram1617_left := by decide +kernel

private def box27686_25_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1616_left 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1617_right : Option (Grid 12) := box27686_25_gram1617_rightRows.map Grid.ofRows
private theorem box27686_25_gram1617_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1616_left 0 0 1 7 (-83839848594067) true = box27686_25_gram1617_right := by decide +kernel

private def box27686_25_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1617_left.bind (run row27686Orientation.signs 11 0x849398719740914087a3973140319143a37143717031))).map Grid.toRows)
private def box27686_25_gram1618_run0 : Option (Grid 12) := box27686_25_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1618_run0_eq : (box27686_25_gram1617_left.bind (run row27686Orientation.signs 11 0x849398719740914087a3973140319143a37143717031)) = box27686_25_gram1618_run0 := by decide +kernel

private theorem box27686_25_gram1618_run : box27686_25_gram1617_left.bind (run row27686Orientation.signs 11 0x849398719740914087a3973140319143a37143717031) = box27686_25_gram1618_run0 :=
  box27686_25_gram1618_run0_eq

private def box27686_25_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1618_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1618_left : Option (Grid 12) := box27686_25_gram1618_leftRows.map Grid.ofRows
private theorem box27686_25_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1618_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1618_left := by decide +kernel

private def box27686_25_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1618_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1618_right : Option (Grid 12) := box27686_25_gram1618_rightRows.map Grid.ofRows
private theorem box27686_25_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1618_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1618_right := by decide +kernel

private def box27686_25_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1618_left.bind (run row27686Orientation.signs 32 0x735252b6b265b2a3b573a2735273ba81b78187413270b398b198b794917498a3b193819397839173a940b398917498a387a390a38493a98397839873a0735371a341a940981087a380a3a983a07375a1a471a371a341))).map Grid.toRows)
private def box27686_25_gram1619_run0 : Option (Grid 12) := box27686_25_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1619_run0_eq : (box27686_25_gram1618_left.bind (run row27686Orientation.signs 32 0x735252b6b265b2a3b573a2735273ba81b78187413270b398b198b794917498a3b193819397839173a940b398917498a387a390a38493a98397839873a0735371a341a940981087a380a3a983a07375a1a471a371a341)) = box27686_25_gram1619_run0 := by decide +kernel

private def box27686_25_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1619_run0.bind (run row27686Orientation.signs 11 0x735252b6b265b2a3b573a2735273ba81b78187413270))).map Grid.toRows)
private def box27686_25_gram1619_run32 : Option (Grid 12) := box27686_25_gram1619_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1619_run32_eq : (box27686_25_gram1619_run0.bind (run row27686Orientation.signs 11 0x735252b6b265b2a3b573a2735273ba81b78187413270)) = box27686_25_gram1619_run32 := by decide +kernel

private theorem box27686_25_gram1619_run : box27686_25_gram1618_left.bind (run row27686Orientation.signs 43 0x735252b6b265b2a3b573a2735273ba81b78187413270b398b198b794917498a3b193819397839173a940b398917498a387a390a38493a98397839873a0735371a341a940981087a380a3a983a07375a1a471a371a341) = box27686_25_gram1619_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x735252b6b265b2a3b573a2735273ba81b78187413270b398b198b794917498a3b193819397839173a940b398917498a387a390a38493a98397839873a0735371a341a940981087a380a3a983a07375a1a471a371a341 box27686_25_gram1619_run0_eq (box27686_25_gram1619_run32_eq)

def box27686_25_gram1619 : Tree 12 := .close 43 0x735252b6b265b2a3b573a2735273ba81b78187413270b398b198b794917498a3b193819397839173a940b398917498a387a390a38493a98397839873a0735371a341a940981087a380a3a983a07375a1a471a371a341
private theorem box27686_25_gram1619_checked : box27686_25_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1619_run (by decide +kernel)

private def box27686_25_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1618_right.bind (run row27686Orientation.signs 11 0xa341a940984084a787a380a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_25_gram1620_run0 : Option (Grid 12) := box27686_25_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1620_run0_eq : (box27686_25_gram1618_right.bind (run row27686Orientation.signs 11 0xa341a940984084a787a380a3a983a07375a1a471a341)) = box27686_25_gram1620_run0 := by decide +kernel

private theorem box27686_25_gram1620_run : box27686_25_gram1618_right.bind (run row27686Orientation.signs 11 0xa341a940984084a787a380a3a983a07375a1a471a341) = box27686_25_gram1620_run0 :=
  box27686_25_gram1620_run0_eq

private def box27686_25_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1620_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1620_left : Option (Grid 12) := box27686_25_gram1620_leftRows.map Grid.ofRows
private theorem box27686_25_gram1620_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1620_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1620_left := by decide +kernel

private def box27686_25_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1620_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1620_right : Option (Grid 12) := box27686_25_gram1620_rightRows.map Grid.ofRows
private theorem box27686_25_gram1620_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1620_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1620_right := by decide +kernel

private def box27686_25_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1620_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740b398b79498a387a392a390a3b7839873a2735273a0738741a341403192a03270a9409740b39884a787a390a3879384938193a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram1621_run0 : Option (Grid 12) := box27686_25_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1621_run0_eq : (box27686_25_gram1620_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740b398b79498a387a392a390a3b7839873a2735273a0738741a341403192a03270a9409740b39884a787a390a3879384938193a9839873a073a371537143717031)) = box27686_25_gram1621_run0 := by decide +kernel

private def box27686_25_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1621_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740))).map Grid.toRows)
private def box27686_25_gram1621_run32 : Option (Grid 12) := box27686_25_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1621_run32_eq : (box27686_25_gram1621_run0.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740)) = box27686_25_gram1621_run32 := by decide +kernel

private theorem box27686_25_gram1621_run : box27686_25_gram1620_left.bind (run row27686Orientation.signs 46 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740b398b79498a387a392a390a3b7839873a2735273a0738741a341403192a03270a9409740b39884a787a390a3879384938193a9839873a073a371537143717031) = box27686_25_gram1621_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740b398b79498a387a392a390a3b7839873a2735273a0738741a341403192a03270a9409740b39884a787a390a3879384938193a9839873a073a371537143717031 box27686_25_gram1621_run0_eq (box27686_25_gram1621_run32_eq)

def box27686_25_gram1621 : Tree 12 := .close 46 0x52b6b2a3b573b792ba32b398b265b79498a3b2a39783b573a9409740b398b79498a387a392a390a3b7839873a2735273a0738741a341403192a03270a9409740b39884a787a390a3879384938193a9839873a073a371537143717031
private theorem box27686_25_gram1621_checked : box27686_25_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1620_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1621_run (by decide +kernel)

private def box27686_25_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1620_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b398b198b2658793b19381939873b573b79292a097409140b398b794917498a392a397839873a273527340313270a940974087a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram1622_run0 : Option (Grid 12) := box27686_25_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1622_run0_eq : (box27686_25_gram1620_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b398b198b2658793b19381939873b573b79292a097409140b398b794917498a392a397839873a273527340313270a940974087a390a3a983a073a371537143717031)) = box27686_25_gram1622_run0 := by decide +kernel

private def box27686_25_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1622_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573ba32b781b398))).map Grid.toRows)
private def box27686_25_gram1622_run32 : Option (Grid 12) := box27686_25_gram1622_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1622_run32_eq : (box27686_25_gram1622_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573ba32b781b398)) = box27686_25_gram1622_run32 := by decide +kernel

private theorem box27686_25_gram1622_run : box27686_25_gram1620_right.bind (run row27686Orientation.signs 38 0x52b6b2a3b573ba32b781b398b198b2658793b19381939873b573b79292a097409140b398b794917498a392a397839873a273527340313270a940974087a390a3a983a073a371537143717031) = box27686_25_gram1622_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b573ba32b781b398b198b2658793b19381939873b573b79292a097409140b398b794917498a392a397839873a273527340313270a940974087a390a3a983a073a371537143717031 box27686_25_gram1622_run0_eq (box27686_25_gram1622_run32_eq)

def box27686_25_gram1622 : Tree 12 := .close 38 0x52b6b2a3b573ba32b781b398b198b2658793b19381939873b573b79292a097409140b398b794917498a392a397839873a273527340313270a940974087a390a3a983a073a371537143717031
private theorem box27686_25_gram1622_checked : box27686_25_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1620_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1622_run (by decide +kernel)

def box27686_25_gram1620 : Tree 12 := .split 11 0xa341a940984084a787a380a3a983a07375a1a471a341 3 7 (25587726577939) box27686_25_gram1621 box27686_25_gram1622
private theorem box27686_25_gram1620_checked : box27686_25_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1618_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1620_run box27686_25_gram1620_left_eq box27686_25_gram1620_right_eq box27686_25_gram1621_checked box27686_25_gram1622_checked

def box27686_25_gram1618 : Tree 12 := .split 11 0x849398719740914087a3973140319143a37143717031 1 10 (129203739988456) box27686_25_gram1619 box27686_25_gram1620
private theorem box27686_25_gram1618_checked : box27686_25_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1617_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1618_run box27686_25_gram1618_left_eq box27686_25_gram1618_right_eq box27686_25_gram1619_checked box27686_25_gram1620_checked

private def box27686_25_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1617_right.bind (run row27686Orientation.signs 12 0x8493987197409741914087a340319143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1623_run0 : Option (Grid 12) := box27686_25_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1623_run0_eq : (box27686_25_gram1617_right.bind (run row27686Orientation.signs 12 0x8493987197409741914087a340319143a471a37143717031)) = box27686_25_gram1623_run0 := by decide +kernel

private theorem box27686_25_gram1623_run : box27686_25_gram1617_right.bind (run row27686Orientation.signs 12 0x8493987197409741914087a340319143a471a37143717031) = box27686_25_gram1623_run0 :=
  box27686_25_gram1623_run0_eq

private def box27686_25_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1623_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1623_left : Option (Grid 12) := box27686_25_gram1623_leftRows.map Grid.ofRows
private theorem box27686_25_gram1623_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1623_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1623_left := by decide +kernel

private def box27686_25_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1623_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1623_right : Option (Grid 12) := box27686_25_gram1623_rightRows.map Grid.ofRows
private theorem box27686_25_gram1623_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1623_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1623_right := by decide +kernel

private def box27686_25_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1623_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a9409840b79490a397838173a07380735073a0517051874150415031a94087a38493a983847154715371a341984084a787a380a3a073807387a175a1a471a371a341))).map Grid.toRows)
private def box27686_25_gram1624_run0 : Option (Grid 12) := box27686_25_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1624_run0_eq : (box27686_25_gram1623_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a9409840b79490a397838173a07380735073a0517051874150415031a94087a38493a983847154715371a341984084a787a380a3a073807387a175a1a471a371a341)) = box27686_25_gram1624_run0 := by decide +kernel

private def box27686_25_gram1624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1624_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a940))).map Grid.toRows)
private def box27686_25_gram1624_run32 : Option (Grid 12) := box27686_25_gram1624_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1624_run32_eq : (box27686_25_gram1624_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a940)) = box27686_25_gram1624_run32 := by decide +kernel

private def box27686_25_gram1624_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1624_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8))).map Grid.toRows)
private def box27686_25_gram1624_run64 : Option (Grid 12) := box27686_25_gram1624_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1624_run64_eq : (box27686_25_gram1624_run32.bind (run row27686Orientation.signs 14 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8)) = box27686_25_gram1624_run64 := by decide +kernel

private theorem box27686_25_gram1624_run : box27686_25_gram1623_left.bind (run row27686Orientation.signs 78 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a9409840b79490a397838173a07380735073a0517051874150415031a94087a38493a983847154715371a341984084a787a380a3a073807387a175a1a471a371a341) = box27686_25_gram1624_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a9409840b79490a397838173a07380735073a0517051874150415031a94087a38493a983847154715371a341984084a787a380a3a073807387a175a1a471a371a341 box27686_25_gram1624_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a940 box27686_25_gram1624_run32_eq (box27686_25_gram1624_run64_eq))

def box27686_25_gram1624 : Tree 12 := .close 78 0xb753b562b732b3a8b2a852b6b265b2a3b5738273b792ba328741b7a8b398b26598a3b5738173b792ba32a940b26590a3b573b792b398b26598a3b573b783874192a0a9409740b39898a392a390a3a27352738173a05187413270a9409840b79490a397838173a07380735073a0517051874150415031a94087a38493a983847154715371a341984084a787a380a3a073807387a175a1a471a371a341
private theorem box27686_25_gram1624_checked : box27686_25_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1623_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1624_run (by decide +kernel)

private def box27686_25_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1623_right.bind (run row27686Orientation.signs 27 0xa940984090a38493a983a940984090a38493a9408073a0515031984084a787a3a9835371a341984084a7a6758073507387a175a1a471))).map Grid.toRows)
private def box27686_25_gram1625_run0 : Option (Grid 12) := box27686_25_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1625_run0_eq : (box27686_25_gram1623_right.bind (run row27686Orientation.signs 27 0xa940984090a38493a983a940984090a38493a9408073a0515031984084a787a3a9835371a341984084a7a6758073507387a175a1a471)) = box27686_25_gram1625_run0 := by decide +kernel

private theorem box27686_25_gram1625_run : box27686_25_gram1623_right.bind (run row27686Orientation.signs 27 0xa940984090a38493a983a940984090a38493a9408073a0515031984084a787a3a9835371a341984084a7a6758073507387a175a1a471) = box27686_25_gram1625_run0 :=
  box27686_25_gram1625_run0_eq

private def box27686_25_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1625_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1625_left : Option (Grid 12) := box27686_25_gram1625_leftRows.map Grid.ofRows
private theorem box27686_25_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1625_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1625_left := by decide +kernel

private def box27686_25_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1625_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1625_right : Option (Grid 12) := box27686_25_gram1625_rightRows.map Grid.ofRows
private theorem box27686_25_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1625_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1625_right := by decide +kernel

private def box27686_25_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1625_left.bind (run row27686Orientation.signs 32 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940974061a587a392a390a38493a9839873a273827381732173a073a6536352a051a3419731503140313270984084a787a3527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1626_run0 : Option (Grid 12) := box27686_25_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1626_run0_eq : (box27686_25_gram1625_left.bind (run row27686Orientation.signs 32 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940974061a587a392a390a38493a9839873a273827381732173a073a6536352a051a3419731503140313270984084a787a3527391436372a3715371437170313270)) = box27686_25_gram1626_run0 := by decide +kernel

private def box27686_25_gram1626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1626_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940))).map Grid.toRows)
private def box27686_25_gram1626_run32 : Option (Grid 12) := box27686_25_gram1626_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1626_run32_eq : (box27686_25_gram1626_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940)) = box27686_25_gram1626_run32 := by decide +kernel

private def box27686_25_gram1626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1626_run32.bind (run row27686Orientation.signs 4 0xa165a693a983a382))).map Grid.toRows)
private def box27686_25_gram1626_run64 : Option (Grid 12) := box27686_25_gram1626_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1626_run64_eq : (box27686_25_gram1626_run32.bind (run row27686Orientation.signs 4 0xa165a693a983a382)) = box27686_25_gram1626_run64 := by decide +kernel

private theorem box27686_25_gram1626_run : box27686_25_gram1625_left.bind (run row27686Orientation.signs 68 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940974061a587a392a390a38493a9839873a273827381732173a073a6536352a051a3419731503140313270984084a787a3527391436372a3715371437170313270) = box27686_25_gram1626_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940974061a587a392a390a38493a9839873a273827381732173a073a6536352a051a3419731503140313270984084a787a3527391436372a3715371437170313270 box27686_25_gram1626_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940 box27686_25_gram1626_run32_eq (box27686_25_gram1626_run64_eq))

def box27686_25_gram1626 : Tree 12 := .close 68 0xa165a693a983a382618281328261632186b996b898b661a59873817396718741a62186217621a9409740914096b861a590a39783987382738173769287a18471a621862192a0a940974061a587a392a390a38493a9839873a273827381732173a073a6536352a051a3419731503140313270984084a787a3527391436372a3715371437170313270
private theorem box27686_25_gram1626_checked : box27686_25_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1625_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1626_run (by decide +kernel)

private def box27686_25_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1625_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a9839783a2738273527381732173a65376926352403192a03270a9409840974084a797a387a392a390a3a983a2735273a07391436372a37163715371437170313270))).map Grid.toRows)
private def box27686_25_gram1627_run0 : Option (Grid 12) := box27686_25_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1627_run0_eq : (box27686_25_gram1625_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a9839783a2738273527381732173a65376926352403192a03270a9409840974084a797a387a392a390a3a983a2735273a07391436372a37163715371437170313270)) = box27686_25_gram1627_run0 := by decide +kernel

private def box27686_25_gram1627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1627_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a983))).map Grid.toRows)
private def box27686_25_gram1627_run32 : Option (Grid 12) := box27686_25_gram1627_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1627_run32_eq : (box27686_25_gram1627_run0.bind (run row27686Orientation.signs 19 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a983)) = box27686_25_gram1627_run32 := by decide +kernel

private theorem box27686_25_gram1627_run : box27686_25_gram1625_right.bind (run row27686Orientation.signs 51 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a9839783a2738273527381732173a65376926352403192a03270a9409840974084a797a387a392a390a3a983a2735273a07391436372a37163715371437170313270) = box27686_25_gram1627_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a9839783a2738273527381732173a65376926352403192a03270a9409840974084a797a387a392a390a3a983a2735273a07391436372a37163715371437170313270 box27686_25_gram1627_run0_eq (box27686_25_gram1627_run32_eq)

def box27686_25_gram1627 : Tree 12 := .close 51 0x96b898b696718621762186b996b861a596a3987363529671a62186219740914061a590a3a9839783a2738273527381732173a65376926352403192a03270a9409840974084a797a387a392a390a3a983a2735273a07391436372a37163715371437170313270
private theorem box27686_25_gram1627_checked : box27686_25_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1627_run (by decide +kernel)

def box27686_25_gram1625 : Tree 12 := .split 27 0xa940984090a38493a983a940984090a38493a9408073a0515031984084a787a3a9835371a341984084a7a6758073507387a175a1a471 3 7 (25587726577939) box27686_25_gram1626 box27686_25_gram1627
private theorem box27686_25_gram1625_checked : box27686_25_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1623_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1625_run box27686_25_gram1625_left_eq box27686_25_gram1625_right_eq box27686_25_gram1626_checked box27686_25_gram1627_checked

def box27686_25_gram1623 : Tree 12 := .split 12 0x8493987197409741914087a340319143a471a37143717031 1 10 (129203739988456) box27686_25_gram1624 box27686_25_gram1625
private theorem box27686_25_gram1623_checked : box27686_25_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1617_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1623_run box27686_25_gram1623_left_eq box27686_25_gram1623_right_eq box27686_25_gram1624_checked box27686_25_gram1625_checked

def box27686_25_gram1617 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram1618 box27686_25_gram1623
private theorem box27686_25_gram1617_checked : box27686_25_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1616_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1617_run box27686_25_gram1617_left_eq box27686_25_gram1617_right_eq box27686_25_gram1618_checked box27686_25_gram1623_checked

private def box27686_25_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1616_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_25_gram1628_run0 : Option (Grid 12) := box27686_25_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1628_run0_eq : (box27686_25_gram1616_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_25_gram1628_run0 := by decide +kernel

private theorem box27686_25_gram1628_run : box27686_25_gram1616_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_25_gram1628_run0 :=
  box27686_25_gram1628_run0_eq

private def box27686_25_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1628_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1628_left : Option (Grid 12) := box27686_25_gram1628_leftRows.map Grid.ofRows
private theorem box27686_25_gram1628_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1628_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1628_left := by decide +kernel

private def box27686_25_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1628_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1628_right : Option (Grid 12) := box27686_25_gram1628_rightRows.map Grid.ofRows
private theorem box27686_25_gram1628_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1628_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1628_right := by decide +kernel

private def box27686_25_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1628_left.bind (run row27686Orientation.signs 25 0x84939840847184a78793984084a787938493807398719740914087a32173a341403132705073914375a1a471437197317031))).map Grid.toRows)
private def box27686_25_gram1629_run0 : Option (Grid 12) := box27686_25_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1629_run0_eq : (box27686_25_gram1628_left.bind (run row27686Orientation.signs 25 0x84939840847184a78793984084a787938493807398719740914087a32173a341403132705073914375a1a471437197317031)) = box27686_25_gram1629_run0 := by decide +kernel

private theorem box27686_25_gram1629_run : box27686_25_gram1628_left.bind (run row27686Orientation.signs 25 0x84939840847184a78793984084a787938493807398719740914087a32173a341403132705073914375a1a471437197317031) = box27686_25_gram1629_run0 :=
  box27686_25_gram1629_run0_eq

private def box27686_25_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1629_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1629_left : Option (Grid 12) := box27686_25_gram1629_leftRows.map Grid.ofRows
private theorem box27686_25_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1629_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1629_left := by decide +kernel

private def box27686_25_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1629_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1629_right : Option (Grid 12) := box27686_25_gram1629_rightRows.map Grid.ofRows
private theorem box27686_25_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1629_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1629_right := by decide +kernel

private def box27686_25_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1629_left.bind (run row27686Orientation.signs 18 0xa094a08490a38493a98398738073a0918471917497a387a3a983a341a940a983a073a471))).map Grid.toRows)
private def box27686_25_gram1630_run0 : Option (Grid 12) := box27686_25_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1630_run0_eq : (box27686_25_gram1629_left.bind (run row27686Orientation.signs 18 0xa094a08490a38493a98398738073a0918471917497a387a3a983a341a940a983a073a471)) = box27686_25_gram1630_run0 := by decide +kernel

private theorem box27686_25_gram1630_run : box27686_25_gram1629_left.bind (run row27686Orientation.signs 18 0xa094a08490a38493a98398738073a0918471917497a387a3a983a341a940a983a073a471) = box27686_25_gram1630_run0 :=
  box27686_25_gram1630_run0_eq

def box27686_25_gram1630 : Tree 12 := .close 18 0xa094a08490a38493a98398738073a0918471917497a387a3a983a341a940a983a073a471
private theorem box27686_25_gram1630_checked : box27686_25_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1629_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1630_run (by decide +kernel)

private def box27686_25_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1629_right.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781874192a0b398b198b794917498a3b19381939783a94097409140b39898a387a392a390a3a9839873a273527384715371a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1631_run0 : Option (Grid 12) := box27686_25_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1631_run0_eq : (box27686_25_gram1629_right.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781874192a0b398b198b794917498a3b19381939783a94097409140b39898a387a392a390a3a9839873a273527384715371a341a94087a3a07375a1a471a051a341)) = box27686_25_gram1631_run0 := by decide +kernel

private def box27686_25_gram1631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1631_run0.bind (run row27686Orientation.signs 19 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781))).map Grid.toRows)
private def box27686_25_gram1631_run32 : Option (Grid 12) := box27686_25_gram1631_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1631_run32_eq : (box27686_25_gram1631_run0.bind (run row27686Orientation.signs 19 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781)) = box27686_25_gram1631_run32 := by decide +kernel

private theorem box27686_25_gram1631_run : box27686_25_gram1629_right.bind (run row27686Orientation.signs 51 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781874192a0b398b198b794917498a3b19381939783a94097409140b39898a387a392a390a3a9839873a273527384715371a341a94087a3a07375a1a471a051a341) = box27686_25_gram1631_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781874192a0b398b198b794917498a3b19381939783a94097409140b39898a387a392a390a3a9839873a273527384715371a341a94087a3a07375a1a471a051a341 box27686_25_gram1631_run0_eq (box27686_25_gram1631_run32_eq)

def box27686_25_gram1631 : Tree 12 := .close 51 0x21b8b175b2658193b573b73252b6b1a5b265b573b792b7a852b6b265b2a3b5738273ba81b781874192a0b398b198b794917498a3b19381939783a94097409140b39898a387a392a390a3a9839873a273527384715371a341a94087a3a07375a1a471a051a341
private theorem box27686_25_gram1631_checked : box27686_25_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1629_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1631_run (by decide +kernel)

def box27686_25_gram1629 : Tree 12 := .split 25 0x84939840847184a78793984084a787938493807398719740914087a32173a341403132705073914375a1a471437197317031 1 10 (129203739988456) box27686_25_gram1630 box27686_25_gram1631
private theorem box27686_25_gram1629_checked : box27686_25_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1628_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1629_run box27686_25_gram1629_left_eq box27686_25_gram1629_right_eq box27686_25_gram1630_checked box27686_25_gram1631_checked

private def box27686_25_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1628_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031))).map Grid.toRows)
private def box27686_25_gram1632_run0 : Option (Grid 12) := box27686_25_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1632_run0_eq : (box27686_25_gram1628_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031)) = box27686_25_gram1632_run0 := by decide +kernel

private theorem box27686_25_gram1632_run : box27686_25_gram1628_right.bind (run row27686Orientation.signs 7 0x9740973140319143a37143717031) = box27686_25_gram1632_run0 :=
  box27686_25_gram1632_run0_eq

private def box27686_25_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1632_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1632_left : Option (Grid 12) := box27686_25_gram1632_leftRows.map Grid.ofRows
private theorem box27686_25_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1632_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1632_left := by decide +kernel

private def box27686_25_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1632_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1632_right : Option (Grid 12) := box27686_25_gram1632_rightRows.map Grid.ofRows
private theorem box27686_25_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1632_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1632_right := by decide +kernel

private def box27686_25_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1632_left.bind (run row27686Orientation.signs 27 0xb39898a38193a940914098a390a39783a05150415031a94087a38493a9839873a073987154715371a34187a387a175a1a471a371a341))).map Grid.toRows)
private def box27686_25_gram1633_run0 : Option (Grid 12) := box27686_25_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1633_run0_eq : (box27686_25_gram1632_left.bind (run row27686Orientation.signs 27 0xb39898a38193a940914098a390a39783a05150415031a94087a38493a9839873a073987154715371a34187a387a175a1a471a371a341)) = box27686_25_gram1633_run0 := by decide +kernel

private theorem box27686_25_gram1633_run : box27686_25_gram1632_left.bind (run row27686Orientation.signs 27 0xb39898a38193a940914098a390a39783a05150415031a94087a38493a9839873a073987154715371a34187a387a175a1a471a371a341) = box27686_25_gram1633_run0 :=
  box27686_25_gram1633_run0_eq

private def box27686_25_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1633_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1633_left : Option (Grid 12) := box27686_25_gram1633_leftRows.map Grid.ofRows
private theorem box27686_25_gram1633_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1633_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1633_left := by decide +kernel

private def box27686_25_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1633_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1633_right : Option (Grid 12) := box27686_25_gram1633_rightRows.map Grid.ofRows
private theorem box27686_25_gram1633_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1633_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1633_right := by decide +kernel

private def box27686_25_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1633_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b2a8b398b198b265b18498a3b573a2738273527381732173ba81b78184718741a3413270a940b398b198b794917498a387a38493b1939783a073914387a18471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1634_run0 : Option (Grid 12) := box27686_25_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1634_run0_eq : (box27686_25_gram1633_left.bind (run row27686Orientation.signs 32 0xb753b562b732b281b2a8b398b198b265b18498a3b573a2738273527381732173ba81b78184718741a3413270a940b398b198b794917498a387a38493b1939783a073914387a18471a371537143717031)) = box27686_25_gram1634_run0 := by decide +kernel

private def box27686_25_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1634_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b281b2a8b398b198b265))).map Grid.toRows)
private def box27686_25_gram1634_run32 : Option (Grid 12) := box27686_25_gram1634_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1634_run32_eq : (box27686_25_gram1634_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b281b2a8b398b198b265)) = box27686_25_gram1634_run32 := by decide +kernel

private theorem box27686_25_gram1634_run : box27686_25_gram1633_left.bind (run row27686Orientation.signs 40 0xb753b562b732b281b2a8b398b198b265b18498a3b573a2738273527381732173ba81b78184718741a3413270a940b398b198b794917498a387a38493b1939783a073914387a18471a371537143717031) = box27686_25_gram1634_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b562b732b281b2a8b398b198b265b18498a3b573a2738273527381732173ba81b78184718741a3413270a940b398b198b794917498a387a38493b1939783a073914387a18471a371537143717031 box27686_25_gram1634_run0_eq (box27686_25_gram1634_run32_eq)

def box27686_25_gram1634 : Tree 12 := .close 40 0xb753b562b732b281b2a8b398b198b265b18498a3b573a2738273527381732173ba81b78184718741a3413270a940b398b198b794917498a387a38493b1939783a073914387a18471a371537143717031
private theorem box27686_25_gram1634_checked : box27686_25_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1633_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1634_run (by decide +kernel)

private def box27686_25_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1633_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b19852b6b26598a3b2a38193b573a273827352739173ba81b78187413270a940b398b198b794b184917498a387a38493b1938193978391732173a07387a18471a371437170313270))).map Grid.toRows)
private def box27686_25_gram1635_run0 : Option (Grid 12) := box27686_25_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1635_run0_eq : (box27686_25_gram1633_right.bind (run row27686Orientation.signs 32 0xb753b562b732b781b281b19852b6b26598a3b2a38193b573a273827352739173ba81b78187413270a940b398b198b794b184917498a387a38493b1938193978391732173a07387a18471a371437170313270)) = box27686_25_gram1635_run0 := by decide +kernel

private def box27686_25_gram1635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1635_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b781b281b19852b6b26598a3))).map Grid.toRows)
private def box27686_25_gram1635_run32 : Option (Grid 12) := box27686_25_gram1635_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1635_run32_eq : (box27686_25_gram1635_run0.bind (run row27686Orientation.signs 9 0xb753b562b732b781b281b19852b6b26598a3)) = box27686_25_gram1635_run32 := by decide +kernel

private theorem box27686_25_gram1635_run : box27686_25_gram1633_right.bind (run row27686Orientation.signs 41 0xb753b562b732b781b281b19852b6b26598a3b2a38193b573a273827352739173ba81b78187413270a940b398b198b794b184917498a387a38493b1938193978391732173a07387a18471a371437170313270) = box27686_25_gram1635_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb753b562b732b781b281b19852b6b26598a3b2a38193b573a273827352739173ba81b78187413270a940b398b198b794b184917498a387a38493b1938193978391732173a07387a18471a371437170313270 box27686_25_gram1635_run0_eq (box27686_25_gram1635_run32_eq)

def box27686_25_gram1635 : Tree 12 := .close 41 0xb753b562b732b781b281b19852b6b26598a3b2a38193b573a273827352739173ba81b78187413270a940b398b198b794b184917498a387a38493b1938193978391732173a07387a18471a371437170313270
private theorem box27686_25_gram1635_checked : box27686_25_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1633_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1635_run (by decide +kernel)

def box27686_25_gram1633 : Tree 12 := .split 27 0xb39898a38193a940914098a390a39783a05150415031a94087a38493a9839873a073987154715371a34187a387a175a1a471a371a341 3 7 (37394360342500) box27686_25_gram1634 box27686_25_gram1635
private theorem box27686_25_gram1633_checked : box27686_25_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1632_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1633_run box27686_25_gram1633_left_eq box27686_25_gram1633_right_eq box27686_25_gram1634_checked box27686_25_gram1635_checked

private def box27686_25_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1632_right.bind (run row27686Orientation.signs 10 0x984080738471a34184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram1636_run0 : Option (Grid 12) := box27686_25_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1636_run0_eq : (box27686_25_gram1632_right.bind (run row27686Orientation.signs 10 0x984080738471a34184a787a387a175a1a471a341)) = box27686_25_gram1636_run0 := by decide +kernel

private theorem box27686_25_gram1636_run : box27686_25_gram1632_right.bind (run row27686Orientation.signs 10 0x984080738471a34184a787a387a175a1a471a341) = box27686_25_gram1636_run0 :=
  box27686_25_gram1636_run0_eq

private def box27686_25_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1636_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1636_left : Option (Grid 12) := box27686_25_gram1636_leftRows.map Grid.ofRows
private theorem box27686_25_gram1636_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1636_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1636_left := by decide +kernel

private def box27686_25_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1636_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1636_right : Option (Grid 12) := box27686_25_gram1636_rightRows.map Grid.ofRows
private theorem box27686_25_gram1636_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1636_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1636_right := by decide +kernel

private def box27686_25_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1636_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974096b861a590a381939783987382737692a621862192a0a9409740914061a587a392a390a3a983a273827381732173a6536352a34140313270a94087a35273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1637_run0 : Option (Grid 12) := box27686_25_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1637_run0_eq : (box27686_25_gram1636_left.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974096b861a590a381939783987382737692a621862192a0a9409740914061a587a392a390a3a983a273827381732173a6536352a34140313270a94087a35273a07391436372a3715371437170313270)) = box27686_25_gram1637_run0 := by decide +kernel

private def box27686_25_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1637_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974096b861a590a38193978398738273))).map Grid.toRows)
private def box27686_25_gram1637_run32 : Option (Grid 12) := box27686_25_gram1637_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1637_run32_eq : (box27686_25_gram1637_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974096b861a590a38193978398738273)) = box27686_25_gram1637_run32 := by decide +kernel

private theorem box27686_25_gram1637_run : box27686_25_gram1636_left.bind (run row27686Orientation.signs 47 0x86b996b898b69873967186217621974096b861a590a381939783987382737692a621862192a0a9409740914061a587a392a390a3a983a273827381732173a6536352a34140313270a94087a35273a07391436372a3715371437170313270) = box27686_25_gram1637_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b69873967186217621974096b861a590a381939783987382737692a621862192a0a9409740914061a587a392a390a3a983a273827381732173a6536352a34140313270a94087a35273a07391436372a3715371437170313270 box27686_25_gram1637_run0_eq (box27686_25_gram1637_run32_eq)

def box27686_25_gram1637 : Tree 12 := .close 47 0x86b996b898b69873967186217621974096b861a590a381939783987382737692a621862192a0a9409740914061a587a392a390a3a983a273827381732173a6536352a34140313270a94087a35273a07391436372a3715371437170313270
private theorem box27686_25_gram1637_checked : box27686_25_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1636_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1637_run (by decide +kernel)

private def box27686_25_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1636_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740914061a592a390a3819397839873a27382732173a65363528471403192a03270a9409740914087a38493a9835273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1638_run0 : Option (Grid 12) := box27686_25_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1638_run0_eq : (box27686_25_gram1636_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740914061a592a390a3819397839873a27382732173a65363528471403192a03270a9409740914087a38493a9835273a073914390436372a3715371437170313270)) = box27686_25_gram1638_run0 := by decide +kernel

private def box27686_25_gram1638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1638_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740))).map Grid.toRows)
private def box27686_25_gram1638_run32 : Option (Grid 12) := box27686_25_gram1638_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1638_run32_eq : (box27686_25_gram1638_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740)) = box27686_25_gram1638_run32 := by decide +kernel

private theorem box27686_25_gram1638_run : box27686_25_gram1636_right.bind (run row27686Orientation.signs 51 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740914061a592a390a3819397839873a27382732173a65363528471403192a03270a9409740914087a38493a9835273a073914390436372a3715371437170313270) = box27686_25_gram1638_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740914061a592a390a3819397839873a27382732173a65363528471403192a03270a9409740914087a38493a9835273a073914390436372a3715371437170313270 box27686_25_gram1638_run0_eq (box27686_25_gram1638_run32_eq)

def box27686_25_gram1638 : Tree 12 := .close 51 0x826186b996b898b661a59671a6218621762196b861a581939873827376928741a62186219740914061a592a390a3819397839873a27382732173a65363528471403192a03270a9409740914087a38493a9835273a073914390436372a3715371437170313270
private theorem box27686_25_gram1638_checked : box27686_25_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1636_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1638_run (by decide +kernel)

def box27686_25_gram1636 : Tree 12 := .split 10 0x984080738471a34184a787a387a175a1a471a341 3 7 (37394360342500) box27686_25_gram1637 box27686_25_gram1638
private theorem box27686_25_gram1636_checked : box27686_25_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1632_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1636_run box27686_25_gram1636_left_eq box27686_25_gram1636_right_eq box27686_25_gram1637_checked box27686_25_gram1638_checked

def box27686_25_gram1632 : Tree 12 := .split 7 0x9740973140319143a37143717031 1 10 (129203739988456) box27686_25_gram1633 box27686_25_gram1636
private theorem box27686_25_gram1632_checked : box27686_25_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1628_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1632_run box27686_25_gram1632_left_eq box27686_25_gram1632_right_eq box27686_25_gram1633_checked box27686_25_gram1636_checked

def box27686_25_gram1628 : Tree 12 := .split 2 0x91434371 1 7 (-83839848594067) box27686_25_gram1629 box27686_25_gram1632
private theorem box27686_25_gram1628_checked : box27686_25_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1616_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1628_run box27686_25_gram1628_left_eq box27686_25_gram1628_right_eq box27686_25_gram1629_checked box27686_25_gram1632_checked

def box27686_25_gram1616 : Tree 12 := .split 0 0x0 3 7 (31491043460220) box27686_25_gram1617 box27686_25_gram1628
theorem box27686_25_gram1616_checked : box27686_25_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1615_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1616_run box27686_25_gram1616_left_eq box27686_25_gram1616_right_eq box27686_25_gram1617_checked box27686_25_gram1628_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
