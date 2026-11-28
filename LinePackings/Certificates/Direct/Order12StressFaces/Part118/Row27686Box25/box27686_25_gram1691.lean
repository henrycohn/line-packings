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
private def box27686_25_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1690_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_25_gram1691_run0 : Option (Grid 12) := box27686_25_gram1691_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1691_run0_eq : (box27686_25_gram1690_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_25_gram1691_run0 := by decide +kernel

private theorem box27686_25_gram1691_run : box27686_25_gram1690_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_25_gram1691_run0 :=
  box27686_25_gram1691_run0_eq

private def box27686_25_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1691_run0 0 0 3 7 (55104310989342) false).map Grid.toRows)
private def box27686_25_gram1691_left : Option (Grid 12) := box27686_25_gram1691_leftRows.map Grid.ofRows
private theorem box27686_25_gram1691_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1691_run0 0 0 3 7 (55104310989342) false = box27686_25_gram1691_left := by decide +kernel

private def box27686_25_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1691_run0 0 0 3 7 (55104310989342) true).map Grid.toRows)
private def box27686_25_gram1691_right : Option (Grid 12) := box27686_25_gram1691_rightRows.map Grid.ofRows
private theorem box27686_25_gram1691_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1691_run0 0 0 3 7 (55104310989342) true = box27686_25_gram1691_right := by decide +kernel

private def box27686_25_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1691_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_25_gram1692_run0 : Option (Grid 12) := box27686_25_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1692_run0_eq : (box27686_25_gram1691_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_25_gram1692_run0 := by decide +kernel

private theorem box27686_25_gram1692_run : box27686_25_gram1691_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_25_gram1692_run0 :=
  box27686_25_gram1692_run0_eq

private def box27686_25_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1692_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1692_left : Option (Grid 12) := box27686_25_gram1692_leftRows.map Grid.ofRows
private theorem box27686_25_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1692_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1692_left := by decide +kernel

private def box27686_25_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1692_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1692_right : Option (Grid 12) := box27686_25_gram1692_rightRows.map Grid.ofRows
private theorem box27686_25_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1692_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1692_right := by decide +kernel

private def box27686_25_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1692_left.bind (run row27686Orientation.signs 21 0x849381939873984084a787938493807398719740914087a32173a341403132709143a471437197317031))).map Grid.toRows)
private def box27686_25_gram1693_run0 : Option (Grid 12) := box27686_25_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1693_run0_eq : (box27686_25_gram1692_left.bind (run row27686Orientation.signs 21 0x849381939873984084a787938493807398719740914087a32173a341403132709143a471437197317031)) = box27686_25_gram1693_run0 := by decide +kernel

private theorem box27686_25_gram1693_run : box27686_25_gram1692_left.bind (run row27686Orientation.signs 21 0x849381939873984084a787938493807398719740914087a32173a341403132709143a471437197317031) = box27686_25_gram1693_run0 :=
  box27686_25_gram1693_run0_eq

private def box27686_25_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1693_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1693_left : Option (Grid 12) := box27686_25_gram1693_leftRows.map Grid.ofRows
private theorem box27686_25_gram1693_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1693_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1693_left := by decide +kernel

private def box27686_25_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1693_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1693_right : Option (Grid 12) := box27686_25_gram1693_rightRows.map Grid.ofRows
private theorem box27686_25_gram1693_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1693_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1693_right := by decide +kernel

private def box27686_25_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1693_left.bind (run row27686Orientation.signs 18 0x71a8a19491748193a9839783917387a18741a341a94084a7917481939783987387a1a471))).map Grid.toRows)
private def box27686_25_gram1694_run0 : Option (Grid 12) := box27686_25_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1694_run0_eq : (box27686_25_gram1693_left.bind (run row27686Orientation.signs 18 0x71a8a19491748193a9839783917387a18741a341a94084a7917481939783987387a1a471)) = box27686_25_gram1694_run0 := by decide +kernel

private theorem box27686_25_gram1694_run : box27686_25_gram1693_left.bind (run row27686Orientation.signs 18 0x71a8a19491748193a9839783917387a18741a341a94084a7917481939783987387a1a471) = box27686_25_gram1694_run0 :=
  box27686_25_gram1694_run0_eq

def box27686_25_gram1694 : Tree 12 := .close 18 0x71a8a19491748193a9839783917387a18741a341a94084a7917481939783987387a1a471
private theorem box27686_25_gram1694_checked : box27686_25_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1693_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1694_run (by decide +kernel)

private def box27686_25_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1693_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b198917498a392a390a3b79381939783b18332a0a940b398917498a387a390a38193a98397839873a27382735273a07384715371a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1695_run0 : Option (Grid 12) := box27686_25_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1695_run0_eq : (box27686_25_gram1693_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b198917498a392a390a3b79381939783b18332a0a940b398917498a387a390a38193a98397839873a27382735273a07384715371a341a94087a3a07375a1a471a051a341)) = box27686_25_gram1695_run0 := by decide +kernel

private def box27686_25_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1695_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b1989174))).map Grid.toRows)
private def box27686_25_gram1695_run32 : Option (Grid 12) := box27686_25_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1695_run32_eq : (box27686_25_gram1695_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b1989174)) = box27686_25_gram1695_run32 := by decide +kernel

private def box27686_25_gram1695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1695_run32.bind (run row27686Orientation.signs 11 0xb265b573b273b753b562b732b281b39852b6b175b265))).map Grid.toRows)
private def box27686_25_gram1695_run64 : Option (Grid 12) := box27686_25_gram1695_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1695_run64_eq : (box27686_25_gram1695_run32.bind (run row27686Orientation.signs 11 0xb265b573b273b753b562b732b281b39852b6b175b265)) = box27686_25_gram1695_run64 := by decide +kernel

private theorem box27686_25_gram1695_run : box27686_25_gram1693_right.bind (run row27686Orientation.signs 75 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b198917498a392a390a3b79381939783b18332a0a940b398917498a387a390a38193a98397839873a27382735273a07384715371a341a94087a3a07375a1a471a051a341) = box27686_25_gram1695_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b198917498a392a390a3b79381939783b18332a0a940b398917498a387a390a38193a98397839873a27382735273a07384715371a341a94087a3a07375a1a471a051a341 box27686_25_gram1695_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b1989174 box27686_25_gram1695_run32_eq (box27686_25_gram1695_run64_eq))

def box27686_25_gram1695 : Tree 12 := .close 75 0xb265b573b273b753b562b732b281b39852b6b175b26598a3b573b792a940b7a852b6b265b2a390a3b573b792ba8182718741b398b198b265b18498a3b2a38193b5739173ba81b781874192a0a9409740b398b198917498a392a390a3b79381939783b18332a0a940b398917498a387a390a38193a98397839873a27382735273a07384715371a341a94087a3a07375a1a471a051a341
private theorem box27686_25_gram1695_checked : box27686_25_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1693_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1695_run (by decide +kernel)

def box27686_25_gram1693 : Tree 12 := .split 21 0x849381939873984084a787938493807398719740914087a32173a341403132709143a471437197317031 1 10 (129203739988456) box27686_25_gram1694 box27686_25_gram1695
private theorem box27686_25_gram1693_checked : box27686_25_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1692_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1693_run box27686_25_gram1693_left_eq box27686_25_gram1693_right_eq box27686_25_gram1694_checked box27686_25_gram1695_checked

private def box27686_25_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1692_right.bind (run row27686Orientation.signs 12 0x97409140217363729731403132709143a471637143717031))).map Grid.toRows)
private def box27686_25_gram1696_run0 : Option (Grid 12) := box27686_25_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1696_run0_eq : (box27686_25_gram1692_right.bind (run row27686Orientation.signs 12 0x97409140217363729731403132709143a471637143717031)) = box27686_25_gram1696_run0 := by decide +kernel

private theorem box27686_25_gram1696_run : box27686_25_gram1692_right.bind (run row27686Orientation.signs 12 0x97409140217363729731403132709143a471637143717031) = box27686_25_gram1696_run0 :=
  box27686_25_gram1696_run0_eq

private def box27686_25_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1696_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1696_left : Option (Grid 12) := box27686_25_gram1696_leftRows.map Grid.ofRows
private theorem box27686_25_gram1696_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1696_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1696_left := by decide +kernel

private def box27686_25_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1696_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1696_right : Option (Grid 12) := box27686_25_gram1696_rightRows.map Grid.ofRows
private theorem box27686_25_gram1696_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1696_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1696_right := by decide +kernel

private def box27686_25_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1696_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a184a1b398917481939783917387a1917498a38193978387a1a94098a384938193a98398735273a073987184715371a341a94084a787a375a1a471a371a051a341))).map Grid.toRows)
private def box27686_25_gram1697_run0 : Option (Grid 12) := box27686_25_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1697_run0_eq : (box27686_25_gram1696_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a184a1b398917481939783917387a1917498a38193978387a1a94098a384938193a98398735273a073987184715371a341a94084a787a375a1a471a371a051a341)) = box27686_25_gram1697_run0 := by decide +kernel

private def box27686_25_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1697_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a1))).map Grid.toRows)
private def box27686_25_gram1697_run32 : Option (Grid 12) := box27686_25_gram1697_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1697_run32_eq : (box27686_25_gram1697_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a1)) = box27686_25_gram1697_run32 := by decide +kernel

private def box27686_25_gram1697_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1697_run32.bind (run row27686Orientation.signs 18 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783))).map Grid.toRows)
private def box27686_25_gram1697_run64 : Option (Grid 12) := box27686_25_gram1697_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1697_run64_eq : (box27686_25_gram1697_run32.bind (run row27686Orientation.signs 18 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783)) = box27686_25_gram1697_run64 := by decide +kernel

private theorem box27686_25_gram1697_run : box27686_25_gram1696_left.bind (run row27686Orientation.signs 82 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a184a1b398917481939783917387a1917498a38193978387a1a94098a384938193a98398735273a073987184715371a341a94084a787a375a1a471a371a051a341) = box27686_25_gram1697_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a184a1b398917481939783917387a1917498a38193978387a1a94098a384938193a98398735273a073987184715371a341a94084a787a375a1a471a371a051a341 box27686_25_gram1697_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a1 box27686_25_gram1697_run32_eq (box27686_25_gram1697_run64_eq))

def box27686_25_gram1697 : Tree 12 := .close 82 0xb265b573b273b753b562b732b781b28187418490b2a8b398b198b265b184917481939783a27382739173807387a18091ba81b5719840b1989174819397839173807387a18091b7818471874190319840b198b794b1849174b193819397839173807387a184a1b398917481939783917387a1917498a38193978387a1a94098a384938193a98398735273a073987184715371a341a94084a787a375a1a471a371a051a341
private theorem box27686_25_gram1697_checked : box27686_25_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1696_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1697_run (by decide +kernel)

private def box27686_25_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1696_right.bind (run row27686Orientation.signs 9 0x8073847184a7a67587a3765375a1a471a341))).map Grid.toRows)
private def box27686_25_gram1698_run0 : Option (Grid 12) := box27686_25_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1698_run0_eq : (box27686_25_gram1696_right.bind (run row27686Orientation.signs 9 0x8073847184a7a67587a3765375a1a471a341)) = box27686_25_gram1698_run0 := by decide +kernel

private theorem box27686_25_gram1698_run : box27686_25_gram1696_right.bind (run row27686Orientation.signs 9 0x8073847184a7a67587a3765375a1a471a341) = box27686_25_gram1698_run0 :=
  box27686_25_gram1698_run0_eq

private def box27686_25_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1698_run0 0 0 3 7 (49200994107061) false).map Grid.toRows)
private def box27686_25_gram1698_left : Option (Grid 12) := box27686_25_gram1698_leftRows.map Grid.ofRows
private theorem box27686_25_gram1698_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1698_run0 0 0 3 7 (49200994107061) false = box27686_25_gram1698_left := by decide +kernel

private def box27686_25_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1698_run0 0 0 3 7 (49200994107061) true).map Grid.toRows)
private def box27686_25_gram1698_right : Option (Grid 12) := box27686_25_gram1698_rightRows.map Grid.ofRows
private theorem box27686_25_gram1698_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1698_run0 0 0 3 7 (49200994107061) true = box27686_25_gram1698_right := by decide +kernel

private def box27686_25_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1698_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740914061a587a392a38193a9839873a27352732173a073a653904363528471a34140313270a940974087a384935273a07391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_25_gram1699_run0 : Option (Grid 12) := box27686_25_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1699_run0_eq : (box27686_25_gram1698_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740914061a587a392a38193a9839873a27352732173a073a653904363528471a34140313270a940974087a384935273a07391436372a37153714371703132709840)) = box27686_25_gram1699_run0 := by decide +kernel

private def box27686_25_gram1699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1699_run0.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740))).map Grid.toRows)
private def box27686_25_gram1699_run32 : Option (Grid 12) := box27686_25_gram1699_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1699_run32_eq : (box27686_25_gram1699_run0.bind (run row27686Orientation.signs 28 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740)) = box27686_25_gram1699_run32 := by decide +kernel

private theorem box27686_25_gram1699_run : box27686_25_gram1698_left.bind (run row27686Orientation.signs 60 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740914061a587a392a38193a9839873a27352732173a073a653904363528471a34140313270a940974087a384935273a07391436372a37153714371703132709840) = box27686_25_gram1699_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740914061a587a392a38193a9839873a27352732173a073a653904363528471a34140313270a940974087a384935273a07391436372a37153714371703132709840 box27686_25_gram1699_run0_eq (box27686_25_gram1699_run32_eq)

def box27686_25_gram1699 : Tree 12 := .close 60 0x98b696718621762186b996b861a596a3827376928741a621862186b961a596a381939783987382739672635284718741a62192a0a9409740914061a587a392a38193a9839873a27352732173a073a653904363528471a34140313270a940974087a384935273a07391436372a37153714371703132709840
private theorem box27686_25_gram1699_checked : box27686_25_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1698_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1699_run (by decide +kernel)

private def box27686_25_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1698_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a62161a581939783987396728471a6219740914061a587a392a3a983a2732173a6536352a341403192a03270a94084935273a0739143637253714371703132709840))).map Grid.toRows)
private def box27686_25_gram1700_run0 : Option (Grid 12) := box27686_25_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1700_run0_eq : (box27686_25_gram1698_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a62161a581939783987396728471a6219740914061a587a392a3a983a2732173a6536352a341403192a03270a94084935273a0739143637253714371703132709840)) = box27686_25_gram1700_run0 := by decide +kernel

private def box27686_25_gram1700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1700_run0.bind (run row27686Orientation.signs 19 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a621))).map Grid.toRows)
private def box27686_25_gram1700_run32 : Option (Grid 12) := box27686_25_gram1700_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1700_run32_eq : (box27686_25_gram1700_run0.bind (run row27686Orientation.signs 19 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a621)) = box27686_25_gram1700_run32 := by decide +kernel

private theorem box27686_25_gram1700_run : box27686_25_gram1698_right.bind (run row27686Orientation.signs 51 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a62161a581939783987396728471a6219740914061a587a392a3a983a2732173a6536352a341403192a03270a94084935273a0739143637253714371703132709840) = box27686_25_gram1700_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a62161a581939783987396728471a6219740914061a587a392a3a983a2732173a6536352a341403192a03270a94084935273a0739143637253714371703132709840 box27686_25_gram1700_run0_eq (box27686_25_gram1700_run32_eq)

def box27686_25_gram1700 : Tree 12 := .close 51 0x60828072607276816081826186b996b861a580739671a6218621762161a5827376928741a62161a581939783987396728471a6219740914061a587a392a3a983a2732173a6536352a341403192a03270a94084935273a0739143637253714371703132709840
private theorem box27686_25_gram1700_checked : box27686_25_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1698_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1700_run (by decide +kernel)

def box27686_25_gram1698 : Tree 12 := .split 9 0x8073847184a7a67587a3765375a1a471a341 3 7 (49200994107061) box27686_25_gram1699 box27686_25_gram1700
private theorem box27686_25_gram1698_checked : box27686_25_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1696_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1698_run box27686_25_gram1698_left_eq box27686_25_gram1698_right_eq box27686_25_gram1699_checked box27686_25_gram1700_checked

def box27686_25_gram1696 : Tree 12 := .split 12 0x97409140217363729731403132709143a471637143717031 1 10 (129203739988456) box27686_25_gram1697 box27686_25_gram1698
private theorem box27686_25_gram1696_checked : box27686_25_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1692_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1696_run box27686_25_gram1696_left_eq box27686_25_gram1696_right_eq box27686_25_gram1697_checked box27686_25_gram1698_checked

def box27686_25_gram1692 : Tree 12 := .split 2 0x92303270 1 7 (-83839848594067) box27686_25_gram1693 box27686_25_gram1696
private theorem box27686_25_gram1692_checked : box27686_25_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1692_run box27686_25_gram1692_left_eq box27686_25_gram1692_right_eq box27686_25_gram1693_checked box27686_25_gram1696_checked

private def box27686_25_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1691_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_25_gram1701_run0 : Option (Grid 12) := box27686_25_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1701_run0_eq : (box27686_25_gram1691_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_25_gram1701_run0 := by decide +kernel

private theorem box27686_25_gram1701_run : box27686_25_gram1691_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_25_gram1701_run0 :=
  box27686_25_gram1701_run0_eq

private def box27686_25_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1701_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1701_left : Option (Grid 12) := box27686_25_gram1701_leftRows.map Grid.ofRows
private theorem box27686_25_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1701_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1701_left := by decide +kernel

private def box27686_25_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1701_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1701_right : Option (Grid 12) := box27686_25_gram1701_rightRows.map Grid.ofRows
private theorem box27686_25_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1701_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1701_right := by decide +kernel

private def box27686_25_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1701_left.bind (run row27686Orientation.signs 25 0x84a787938493984084a787939840849384a0984084938073a940974084a787a3a3414031a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_25_gram1702_run0 : Option (Grid 12) := box27686_25_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1702_run0_eq : (box27686_25_gram1701_left.bind (run row27686Orientation.signs 25 0x84a787938493984084a787939840849384a0984084938073a940974084a787a3a3414031a0739143a471a371437197317031)) = box27686_25_gram1702_run0 := by decide +kernel

private theorem box27686_25_gram1702_run : box27686_25_gram1701_left.bind (run row27686Orientation.signs 25 0x84a787938493984084a787939840849384a0984084938073a940974084a787a3a3414031a0739143a471a371437197317031) = box27686_25_gram1702_run0 :=
  box27686_25_gram1702_run0_eq

private def box27686_25_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1702_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1702_left : Option (Grid 12) := box27686_25_gram1702_leftRows.map Grid.ofRows
private theorem box27686_25_gram1702_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1702_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1702_left := by decide +kernel

private def box27686_25_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1702_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1702_right : Option (Grid 12) := box27686_25_gram1702_rightRows.map Grid.ofRows
private theorem box27686_25_gram1702_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1702_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1702_right := by decide +kernel

private def box27686_25_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1702_left.bind (run row27686Orientation.signs 21 0x9174978387a1913090a4a08484938193a983987391738073a341a49097a387a3a983a471a051a3419840))).map Grid.toRows)
private def box27686_25_gram1703_run0 : Option (Grid 12) := box27686_25_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1703_run0_eq : (box27686_25_gram1702_left.bind (run row27686Orientation.signs 21 0x9174978387a1913090a4a08484938193a983987391738073a341a49097a387a3a983a471a051a3419840)) = box27686_25_gram1703_run0 := by decide +kernel

private theorem box27686_25_gram1703_run : box27686_25_gram1702_left.bind (run row27686Orientation.signs 21 0x9174978387a1913090a4a08484938193a983987391738073a341a49097a387a3a983a471a051a3419840) = box27686_25_gram1703_run0 :=
  box27686_25_gram1703_run0_eq

def box27686_25_gram1703 : Tree 12 := .close 21 0x9174978387a1913090a4a08484938193a983987391738073a341a49097a387a3a983a471a051a3419840
private theorem box27686_25_gram1703_checked : box27686_25_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1702_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1703_run (by decide +kernel)

private def box27686_25_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1702_right.bind (run row27686Orientation.signs 23 0x90a3a940b39898a390a397839873a0515031a94087a390a3a9835371a341a940984084a7a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1704_run0 : Option (Grid 12) := box27686_25_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1704_run0_eq : (box27686_25_gram1702_right.bind (run row27686Orientation.signs 23 0x90a3a940b39898a390a397839873a0515031a94087a390a3a9835371a341a940984084a7a07375a1a471a051a341)) = box27686_25_gram1704_run0 := by decide +kernel

private theorem box27686_25_gram1704_run : box27686_25_gram1702_right.bind (run row27686Orientation.signs 23 0x90a3a940b39898a390a397839873a0515031a94087a390a3a9835371a341a940984084a7a07375a1a471a051a341) = box27686_25_gram1704_run0 :=
  box27686_25_gram1704_run0_eq

private def box27686_25_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1704_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1704_left : Option (Grid 12) := box27686_25_gram1704_leftRows.map Grid.ofRows
private theorem box27686_25_gram1704_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1704_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1704_left := by decide +kernel

private def box27686_25_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1704_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1704_right : Option (Grid 12) := box27686_25_gram1704_rightRows.map Grid.ofRows
private theorem box27686_25_gram1704_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1704_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1704_right := by decide +kernel

private def box27686_25_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1704_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873b573a27382739173b781874184a09740b398b198917498a387a3b7938193a9839783b183527391732173a3414031327087a38493819397838073914343717031))).map Grid.toRows)
private def box27686_25_gram1705_run0 : Option (Grid 12) := box27686_25_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1705_run0_eq : (box27686_25_gram1704_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873b573a27382739173b781874184a09740b398b198917498a387a3b7938193a9839783b183527391732173a3414031327087a38493819397838073914343717031)) = box27686_25_gram1705_run0 := by decide +kernel

private def box27686_25_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1705_run0.bind (run row27686Orientation.signs 20 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873))).map Grid.toRows)
private def box27686_25_gram1705_run32 : Option (Grid 12) := box27686_25_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1705_run32_eq : (box27686_25_gram1705_run0.bind (run row27686Orientation.signs 20 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873)) = box27686_25_gram1705_run32 := by decide +kernel

private theorem box27686_25_gram1705_run : box27686_25_gram1704_left.bind (run row27686Orientation.signs 52 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873b573a27382739173b781874184a09740b398b198917498a387a3b7938193a9839783b183527391732173a3414031327087a38493819397838073914343717031) = box27686_25_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873b573a27382739173b781874184a09740b398b198917498a387a3b7938193a9839783b183527391732173a3414031327087a38493819397838073914343717031 box27686_25_gram1705_run0_eq (box27686_25_gram1705_run32_eq)

def box27686_25_gram1705 : Tree 12 := .close 52 0xb265b573b273b753b562b732b781b28182718741b398b19852b6b265b1849174b2a3819397839873b573a27382739173b781874184a09740b398b198917498a387a3b7938193a9839783b183527391732173a3414031327087a38493819397838073914343717031
private theorem box27686_25_gram1705_checked : box27686_25_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1704_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1705_run (by decide +kernel)

private def box27686_25_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1704_right.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3b7938193a9839783b183a2738273527391732173a073807387a18741a341403184a03270a9408493819397839173a07380739143537143713271705175317031))).map Grid.toRows)
private def box27686_25_gram1706_run0 : Option (Grid 12) := box27686_25_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1706_run0_eq : (box27686_25_gram1704_right.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3b7938193a9839783b183a2738273527391732173a073807387a18741a341403184a03270a9408493819397839173a07380739143537143713271705175317031)) = box27686_25_gram1706_run0 := by decide +kernel

private def box27686_25_gram1706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1706_run0.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3))).map Grid.toRows)
private def box27686_25_gram1706_run32 : Option (Grid 12) := box27686_25_gram1706_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1706_run32_eq : (box27686_25_gram1706_run0.bind (run row27686Orientation.signs 32 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3)) = box27686_25_gram1706_run32 := by decide +kernel

private def box27686_25_gram1706_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1706_run32.bind (run row27686Orientation.signs 12 0x21b8b175b2658193b57382739173b792b56287a1b28192a0))).map Grid.toRows)
private def box27686_25_gram1706_run64 : Option (Grid 12) := box27686_25_gram1706_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1706_run64_eq : (box27686_25_gram1706_run32.bind (run row27686Orientation.signs 12 0x21b8b175b2658193b57382739173b792b56287a1b28192a0)) = box27686_25_gram1706_run64 := by decide +kernel

private theorem box27686_25_gram1706_run : box27686_25_gram1704_right.bind (run row27686Orientation.signs 76 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3b7938193a9839783b183a2738273527391732173a073807387a18741a341403184a03270a9408493819397839173a07380739143537143713271705175317031) = box27686_25_gram1706_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3b7938193a9839783b183a2738273527391732173a073807387a18741a341403184a03270a9408493819397839173a07380739143537143713271705175317031 box27686_25_gram1706_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3 box27686_25_gram1706_run32_eq (box27686_25_gram1706_run64_eq))

def box27686_25_gram1706 : Tree 12 := .close 76 0x21b8b175b2658193b57382739173b792b56287a1b28192a0a9409740b7a8b398b19852b6b265b18491748793819397839873b5738273917387a1ba81b781b2818741903184a082a09740b398b198b184917498a392a390a3b7938193a9839783b183a2738273527391732173a073807387a18741a341403184a03270a9408493819397839173a07380739143537143713271705175317031
private theorem box27686_25_gram1706_checked : box27686_25_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1704_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1706_run (by decide +kernel)

def box27686_25_gram1704 : Tree 12 := .split 23 0x90a3a940b39898a390a397839873a0515031a94087a390a3a9835371a341a940984084a7a07375a1a471a051a341 3 7 (61007627871623) box27686_25_gram1705 box27686_25_gram1706
private theorem box27686_25_gram1704_checked : box27686_25_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1702_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1704_run box27686_25_gram1704_left_eq box27686_25_gram1704_right_eq box27686_25_gram1705_checked box27686_25_gram1706_checked

def box27686_25_gram1702 : Tree 12 := .split 25 0x84a787938493984084a787939840849384a0984084938073a940974084a787a3a3414031a0739143a471a371437197317031 1 10 (129203739988456) box27686_25_gram1703 box27686_25_gram1704
private theorem box27686_25_gram1702_checked : box27686_25_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1701_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1702_run box27686_25_gram1702_left_eq box27686_25_gram1702_right_eq box27686_25_gram1703_checked box27686_25_gram1704_checked

private def box27686_25_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1701_right.bind (run row27686Orientation.signs 8 0x97409140403191436371437197317031))).map Grid.toRows)
private def box27686_25_gram1707_run0 : Option (Grid 12) := box27686_25_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1707_run0_eq : (box27686_25_gram1701_right.bind (run row27686Orientation.signs 8 0x97409140403191436371437197317031)) = box27686_25_gram1707_run0 := by decide +kernel

private theorem box27686_25_gram1707_run : box27686_25_gram1701_right.bind (run row27686Orientation.signs 8 0x97409140403191436371437197317031) = box27686_25_gram1707_run0 :=
  box27686_25_gram1707_run0_eq

private def box27686_25_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1707_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1707_left : Option (Grid 12) := box27686_25_gram1707_leftRows.map Grid.ofRows
private theorem box27686_25_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1707_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1707_left := by decide +kernel

private def box27686_25_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1707_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1707_right : Option (Grid 12) := box27686_25_gram1707_rightRows.map Grid.ofRows
private theorem box27686_25_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1707_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1707_right := by decide +kernel

private def box27686_25_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1707_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819397839873917387a197319174819397839873917387a1917481939783917387a18741917498a381939783917387a184938193a98397839873a940984084a787a3879380739871a34187a3a471a371))).map Grid.toRows)
private def box27686_25_gram1708_run0 : Option (Grid 12) := box27686_25_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1708_run0_eq : (box27686_25_gram1707_left.bind (run row27686Orientation.signs 32 0x91749783917387a1819397839873917387a197319174819397839873917387a1917481939783917387a18741917498a381939783917387a184938193a98397839873a940984084a787a3879380739871a34187a3a471a371)) = box27686_25_gram1708_run0 := by decide +kernel

private def box27686_25_gram1708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1708_run0.bind (run row27686Orientation.signs 12 0x91749783917387a1819397839873917387a1973191748193))).map Grid.toRows)
private def box27686_25_gram1708_run32 : Option (Grid 12) := box27686_25_gram1708_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1708_run32_eq : (box27686_25_gram1708_run0.bind (run row27686Orientation.signs 12 0x91749783917387a1819397839873917387a1973191748193)) = box27686_25_gram1708_run32 := by decide +kernel

private theorem box27686_25_gram1708_run : box27686_25_gram1707_left.bind (run row27686Orientation.signs 44 0x91749783917387a1819397839873917387a197319174819397839873917387a1917481939783917387a18741917498a381939783917387a184938193a98397839873a940984084a787a3879380739871a34187a3a471a371) = box27686_25_gram1708_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x91749783917387a1819397839873917387a197319174819397839873917387a1917481939783917387a18741917498a381939783917387a184938193a98397839873a940984084a787a3879380739871a34187a3a471a371 box27686_25_gram1708_run0_eq (box27686_25_gram1708_run32_eq)

def box27686_25_gram1708 : Tree 12 := .close 44 0x91749783917387a1819397839873917387a197319174819397839873917387a1917481939783917387a18741917498a381939783917387a184938193a98397839873a940984084a787a3879380739871a34187a3a471a371
private theorem box27686_25_gram1708_checked : box27686_25_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1707_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1708_run (by decide +kernel)

private def box27686_25_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1707_right.bind (run row27686Orientation.signs 9 0x8073847184a787a3a341a67575a1a471a051))).map Grid.toRows)
private def box27686_25_gram1709_run0 : Option (Grid 12) := box27686_25_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1709_run0_eq : (box27686_25_gram1707_right.bind (run row27686Orientation.signs 9 0x8073847184a787a3a341a67575a1a471a051)) = box27686_25_gram1709_run0 := by decide +kernel

private theorem box27686_25_gram1709_run : box27686_25_gram1707_right.bind (run row27686Orientation.signs 9 0x8073847184a787a3a341a67575a1a471a051) = box27686_25_gram1709_run0 :=
  box27686_25_gram1709_run0_eq

private def box27686_25_gram1709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1709_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1709_left : Option (Grid 12) := box27686_25_gram1709_leftRows.map Grid.ofRows
private theorem box27686_25_gram1709_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1709_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1709_left := by decide +kernel

private def box27686_25_gram1709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1709_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1709_right : Option (Grid 12) := box27686_25_gram1709_rightRows.map Grid.ofRows
private theorem box27686_25_gram1709_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1709_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1709_right := by decide +kernel

private def box27686_25_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1709_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a3819397839873a6536352847192a0a9409740914087a392a38193a9839873a2735273217390436372a051a341503140313270a94084937653914363725371437170319840))).map Grid.toRows)
private def box27686_25_gram1710_run0 : Option (Grid 12) := box27686_25_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1710_run0_eq : (box27686_25_gram1709_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a3819397839873a6536352847192a0a9409740914087a392a38193a9839873a2735273217390436372a051a341503140313270a94084937653914363725371437170319840)) = box27686_25_gram1710_run0 := by decide +kernel

private def box27686_25_gram1710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1710_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a381939783))).map Grid.toRows)
private def box27686_25_gram1710_run32 : Option (Grid 12) := box27686_25_gram1710_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1710_run32_eq : (box27686_25_gram1710_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a381939783)) = box27686_25_gram1710_run32 := by decide +kernel

private theorem box27686_25_gram1710_run : box27686_25_gram1709_left.bind (run row27686Orientation.signs 53 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a3819397839873a6536352847192a0a9409740914087a392a38193a9839873a2735273217390436372a051a341503140313270a94084937653914363725371437170319840) = box27686_25_gram1710_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a3819397839873a6536352847192a0a9409740914087a392a38193a9839873a2735273217390436372a051a341503140313270a94084937653914363725371437170319840 box27686_25_gram1710_run0_eq (box27686_25_gram1710_run32_eq)

def box27686_25_gram1710 : Tree 12 := .close 53 0x86b996b898b696718621762186b996b861a596a3a621862161a5827376928741a62161a596a3819397839873a6536352847192a0a9409740914087a392a38193a9839873a2735273217390436372a051a341503140313270a94084937653914363725371437170319840
private theorem box27686_25_gram1710_checked : box27686_25_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1709_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1710_run (by decide +kernel)

private def box27686_25_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1709_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a597839873a2738073a653635287a132a09740819398735273217390436372a0515031403132a03270974087a38493a073765391436372a37153714371703132709840))).map Grid.toRows)
private def box27686_25_gram1711_run0 : Option (Grid 12) := box27686_25_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1711_run0_eq : (box27686_25_gram1709_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a597839873a2738073a653635287a132a09740819398735273217390436372a0515031403132a03270974087a38493a073765391436372a37153714371703132709840)) = box27686_25_gram1711_run0 := by decide +kernel

private def box27686_25_gram1711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1711_run0.bind (run row27686Orientation.signs 28 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a59783))).map Grid.toRows)
private def box27686_25_gram1711_run32 : Option (Grid 12) := box27686_25_gram1711_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1711_run32_eq : (box27686_25_gram1711_run0.bind (run row27686Orientation.signs 28 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a59783)) = box27686_25_gram1711_run32 := by decide +kernel

private theorem box27686_25_gram1711_run : box27686_25_gram1709_right.bind (run row27686Orientation.signs 60 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a597839873a2738073a653635287a132a09740819398735273217390436372a0515031403132a03270974087a38493a073765391436372a37153714371703132709840) = box27686_25_gram1711_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a597839873a2738073a653635287a132a09740819398735273217390436372a0515031403132a03270974087a38493a073765391436372a37153714371703132709840 box27686_25_gram1711_run0_eq (box27686_25_gram1711_run32_eq)

def box27686_25_gram1711 : Tree 12 := .close 60 0x218661a582a3a273a3828261a62186b996b861a59671a6218621762161a576a2a62161a582738741a62184a061a5a62161a5a62161a597839873a2738073a653635287a132a09740819398735273217390436372a0515031403132a03270974087a38493a073765391436372a37153714371703132709840
private theorem box27686_25_gram1711_checked : box27686_25_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1709_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1711_run (by decide +kernel)

def box27686_25_gram1709 : Tree 12 := .split 9 0x8073847184a787a3a341a67575a1a471a051 3 7 (61007627871623) box27686_25_gram1710 box27686_25_gram1711
private theorem box27686_25_gram1709_checked : box27686_25_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1707_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1709_run box27686_25_gram1709_left_eq box27686_25_gram1709_right_eq box27686_25_gram1710_checked box27686_25_gram1711_checked

def box27686_25_gram1707 : Tree 12 := .split 8 0x97409140403191436371437197317031 1 10 (129203739988456) box27686_25_gram1708 box27686_25_gram1709
private theorem box27686_25_gram1707_checked : box27686_25_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1701_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1707_run box27686_25_gram1707_left_eq box27686_25_gram1707_right_eq box27686_25_gram1708_checked box27686_25_gram1709_checked

def box27686_25_gram1701 : Tree 12 := .split 2 0x92303270 1 7 (-83839848594067) box27686_25_gram1702 box27686_25_gram1707
private theorem box27686_25_gram1701_checked : box27686_25_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1691_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1701_run box27686_25_gram1701_left_eq box27686_25_gram1701_right_eq box27686_25_gram1702_checked box27686_25_gram1707_checked

def box27686_25_gram1691 : Tree 12 := .split 4 0xa051507375a1a941 3 7 (55104310989342) box27686_25_gram1692 box27686_25_gram1701
theorem box27686_25_gram1691_checked : box27686_25_gram1691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1690_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1691_run box27686_25_gram1691_left_eq box27686_25_gram1691_right_eq box27686_25_gram1692_checked box27686_25_gram1701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
