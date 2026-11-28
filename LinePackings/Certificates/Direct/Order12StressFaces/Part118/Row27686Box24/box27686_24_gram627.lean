module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram626_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_24_gram627_run0 : Option (Grid 12) := box27686_24_gram627_run0Rows.map Grid.ofRows
private theorem box27686_24_gram627_run0_eq : (box27686_24_gram626_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_24_gram627_run0 := by decide +kernel

private theorem box27686_24_gram627_run : box27686_24_gram626_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_24_gram627_run0 :=
  box27686_24_gram627_run0_eq

private def box27686_24_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram627_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram627_left : Option (Grid 12) := box27686_24_gram627_leftRows.map Grid.ofRows
private theorem box27686_24_gram627_left_eq : splitChild? row27686Orientation.signs box27686_24_gram627_run0 0 0 3 7 (7441374756564) false = box27686_24_gram627_left := by decide +kernel

private def box27686_24_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram627_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram627_right : Option (Grid 12) := box27686_24_gram627_rightRows.map Grid.ofRows
private theorem box27686_24_gram627_right_eq : splitChild? row27686Orientation.signs box27686_24_gram627_run0 0 0 3 7 (7441374756564) true = box27686_24_gram627_right := by decide +kernel

private def box27686_24_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram627_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_24_gram628_run0 : Option (Grid 12) := box27686_24_gram628_run0Rows.map Grid.ofRows
private theorem box27686_24_gram628_run0_eq : (box27686_24_gram627_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_24_gram628_run0 := by decide +kernel

private theorem box27686_24_gram628_run : box27686_24_gram627_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_24_gram628_run0 :=
  box27686_24_gram628_run0_eq

private def box27686_24_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram628_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram628_left : Option (Grid 12) := box27686_24_gram628_leftRows.map Grid.ofRows
private theorem box27686_24_gram628_left_eq : splitChild? row27686Orientation.signs box27686_24_gram628_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram628_left := by decide +kernel

private def box27686_24_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram628_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram628_right : Option (Grid 12) := box27686_24_gram628_rightRows.map Grid.ofRows
private theorem box27686_24_gram628_right_eq : splitChild? row27686Orientation.signs box27686_24_gram628_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram628_right := by decide +kernel

private def box27686_24_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram628_left.bind (run row27686Orientation.signs 22 0x879398409740847184a787938493217380738091987140313270974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_24_gram629_run0 : Option (Grid 12) := box27686_24_gram629_run0Rows.map Grid.ofRows
private theorem box27686_24_gram629_run0_eq : (box27686_24_gram628_left.bind (run row27686Orientation.signs 22 0x879398409740847184a787938493217380738091987140313270974087a391739143a471a371437197417031)) = box27686_24_gram629_run0 := by decide +kernel

private theorem box27686_24_gram629_run : box27686_24_gram628_left.bind (run row27686Orientation.signs 22 0x879398409740847184a787938493217380738091987140313270974087a391739143a471a371437197417031) = box27686_24_gram629_run0 :=
  box27686_24_gram629_run0_eq

private def box27686_24_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram629_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram629_left : Option (Grid 12) := box27686_24_gram629_leftRows.map Grid.ofRows
private theorem box27686_24_gram629_left_eq : splitChild? row27686Orientation.signs box27686_24_gram629_run0 0 0 1 10 (128860601135484) false = box27686_24_gram629_left := by decide +kernel

private def box27686_24_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram629_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram629_right : Option (Grid 12) := box27686_24_gram629_rightRows.map Grid.ofRows
private theorem box27686_24_gram629_right_eq : splitChild? row27686Orientation.signs box27686_24_gram629_run0 0 0 1 10 (128860601135484) true = box27686_24_gram629_right := by decide +kernel

private def box27686_24_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram629_left.bind (run row27686Orientation.signs 9 0x30a7a387a09487a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_24_gram630_run0 : Option (Grid 12) := box27686_24_gram630_run0Rows.map Grid.ofRows
private theorem box27686_24_gram630_run0_eq : (box27686_24_gram629_left.bind (run row27686Orientation.signs 9 0x30a7a387a09487a3a983a073a471a371a341)) = box27686_24_gram630_run0 := by decide +kernel

private theorem box27686_24_gram630_run : box27686_24_gram629_left.bind (run row27686Orientation.signs 9 0x30a7a387a09487a3a983a073a471a371a341) = box27686_24_gram630_run0 :=
  box27686_24_gram630_run0_eq

def box27686_24_gram630 : Tree 12 := .close 9 0x30a7a387a09487a3a983a073a471a371a341
private theorem box27686_24_gram630_checked : box27686_24_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram630_run (by decide +kernel)

private def box27686_24_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram629_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b78192a0a940b3a9b1988793b193987381739073a9409740b39898739073a0515031b794917497a387a392a3a9839873a273527350735371a341a940a07375a1a471))).map Grid.toRows)
private def box27686_24_gram631_run0 : Option (Grid 12) := box27686_24_gram631_run0Rows.map Grid.ofRows
private theorem box27686_24_gram631_run0_eq : (box27686_24_gram629_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b78192a0a940b3a9b1988793b193987381739073a9409740b39898739073a0515031b794917497a387a392a3a9839873a273527350735371a341a940a07375a1a471)) = box27686_24_gram631_run0 := by decide +kernel

private def box27686_24_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram631_run0.bind (run row27686Orientation.signs 20 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b781))).map Grid.toRows)
private def box27686_24_gram631_run32 : Option (Grid 12) := box27686_24_gram631_run32Rows.map Grid.ofRows
private theorem box27686_24_gram631_run32_eq : (box27686_24_gram631_run0.bind (run row27686Orientation.signs 20 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b781)) = box27686_24_gram631_run32 := by decide +kernel

private theorem box27686_24_gram631_run : box27686_24_gram629_right.bind (run row27686Orientation.signs 52 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b78192a0a940b3a9b1988793b193987381739073a9409740b39898739073a0515031b794917497a387a392a3a9839873a273527350735371a341a940a07375a1a471) = box27686_24_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b78192a0a940b3a9b1988793b193987381739073a9409740b39898739073a0515031b794917497a387a392a3a9839873a273527350735371a341a940a07375a1a471 box27686_24_gram631_run0_eq (box27686_24_gram631_run32_eq)

def box27686_24_gram631 : Tree 12 := .close 52 0xa152a25152b6b265b573b273b732b7a852b6b265b573b273b792ba32b3a9b7a8b265b573ba81b78192a0a940b3a9b1988793b193987381739073a9409740b39898739073a0515031b794917497a387a392a3a9839873a273527350735371a341a940a07375a1a471
private theorem box27686_24_gram631_checked : box27686_24_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram629_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram631_run (by decide +kernel)

def box27686_24_gram629 : Tree 12 := .split 22 0x879398409740847184a787938493217380738091987140313270974087a391739143a471a371437197417031 1 10 (128860601135484) box27686_24_gram630 box27686_24_gram631
private theorem box27686_24_gram629_checked : box27686_24_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram628_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram629_run box27686_24_gram629_left_eq box27686_24_gram629_right_eq box27686_24_gram630_checked box27686_24_gram631_checked

private def box27686_24_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram628_right.bind (run row27686Orientation.signs 6 0x973140319143a47143717031))).map Grid.toRows)
private def box27686_24_gram632_run0 : Option (Grid 12) := box27686_24_gram632_run0Rows.map Grid.ofRows
private theorem box27686_24_gram632_run0_eq : (box27686_24_gram628_right.bind (run row27686Orientation.signs 6 0x973140319143a47143717031)) = box27686_24_gram632_run0 := by decide +kernel

private theorem box27686_24_gram632_run : box27686_24_gram628_right.bind (run row27686Orientation.signs 6 0x973140319143a47143717031) = box27686_24_gram632_run0 :=
  box27686_24_gram632_run0_eq

private def box27686_24_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram632_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram632_left : Option (Grid 12) := box27686_24_gram632_leftRows.map Grid.ofRows
private theorem box27686_24_gram632_left_eq : splitChild? row27686Orientation.signs box27686_24_gram632_run0 0 0 1 10 (128860601135484) false = box27686_24_gram632_left := by decide +kernel

private def box27686_24_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram632_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram632_right : Option (Grid 12) := box27686_24_gram632_rightRows.map Grid.ofRows
private theorem box27686_24_gram632_right_eq : splitChild? row27686Orientation.signs box27686_24_gram632_run0 0 0 1 10 (128860601135484) true = box27686_24_gram632_right := by decide +kernel

private def box27686_24_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram632_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a390a3b193a983978381738073a341a490a940b398b794a09487a390a387938493a983978398735371a341a041a9409740981087a380a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_24_gram633_run0 : Option (Grid 12) := box27686_24_gram633_run0Rows.map Grid.ofRows
private theorem box27686_24_gram633_run0_eq : (box27686_24_gram632_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a390a3b193a983978381738073a341a490a940b398b794a09487a390a387938493a983978398735371a341a041a9409740981087a380a3a07375a1a471a371a341)) = box27686_24_gram633_run0 := by decide +kernel

private def box27686_24_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram633_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a3))).map Grid.toRows)
private def box27686_24_gram633_run32 : Option (Grid 12) := box27686_24_gram633_run32Rows.map Grid.ofRows
private theorem box27686_24_gram633_run32_eq : (box27686_24_gram633_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a3)) = box27686_24_gram633_run32 := by decide +kernel

private theorem box27686_24_gram633_run : box27686_24_gram632_left.bind (run row27686Orientation.signs 49 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a390a3b193a983978381738073a341a490a940b398b794a09487a390a387938493a983978398735371a341a041a9409740981087a380a3a07375a1a471a371a341) = box27686_24_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a390a3b193a983978381738073a341a490a940b398b794a09487a390a387938493a983978398735371a341a041a9409740981087a380a3a07375a1a471a371a341 box27686_24_gram633_run0_eq (box27686_24_gram633_run32_eq)

def box27686_24_gram633 : Tree 12 := .close 49 0x52b6b265b2a3b573a2735273ba81b7818741a34184a0a4903270b398b198917498a390a3b193a983978381738073a341a490a940b398b794a09487a390a387938493a983978398735371a341a041a9409740981087a380a3a07375a1a471a371a341
private theorem box27686_24_gram633_checked : box27686_24_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram633_run (by decide +kernel)

private def box27686_24_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram632_right.bind (run row27686Orientation.signs 18 0xa940984080738471a05184a787a3879384939871a3419740914087a3507375a1a471a341))).map Grid.toRows)
private def box27686_24_gram634_run0 : Option (Grid 12) := box27686_24_gram634_run0Rows.map Grid.ofRows
private theorem box27686_24_gram634_run0_eq : (box27686_24_gram632_right.bind (run row27686Orientation.signs 18 0xa940984080738471a05184a787a3879384939871a3419740914087a3507375a1a471a341)) = box27686_24_gram634_run0 := by decide +kernel

private theorem box27686_24_gram634_run : box27686_24_gram632_right.bind (run row27686Orientation.signs 18 0xa940984080738471a05184a787a3879384939871a3419740914087a3507375a1a471a341) = box27686_24_gram634_run0 :=
  box27686_24_gram634_run0_eq

private def box27686_24_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram634_run0 0 0 3 7 (1530655426605) false).map Grid.toRows)
private def box27686_24_gram634_left : Option (Grid 12) := box27686_24_gram634_leftRows.map Grid.ofRows
private theorem box27686_24_gram634_left_eq : splitChild? row27686Orientation.signs box27686_24_gram634_run0 0 0 3 7 (1530655426605) false = box27686_24_gram634_left := by decide +kernel

private def box27686_24_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram634_run0 0 0 3 7 (1530655426605) true).map Grid.toRows)
private def box27686_24_gram634_right : Option (Grid 12) := box27686_24_gram634_rightRows.map Grid.ofRows
private theorem box27686_24_gram634_right_eq : splitChild? row27686Orientation.signs box27686_24_gram634_run0 0 0 3 7 (1530655426605) true = box27686_24_gram634_right := by decide +kernel

private def box27686_24_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram634_left.bind (run row27686Orientation.signs 32 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a94097406320b398b79487a392a390a38793a983b78397839873a27352732173a0736052a341503140313270974087a390a38793a9835273a073a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram635_run0 : Option (Grid 12) := box27686_24_gram635_run0Rows.map Grid.ofRows
private theorem box27686_24_gram635_run0_eq : (box27686_24_gram634_left.bind (run row27686Orientation.signs 32 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a94097406320b398b79487a392a390a38793a983b78397839873a27352732173a0736052a341503140313270974087a390a38793a9835273a073a3715371437170313270)) = box27686_24_gram635_run0 := by decide +kernel

private def box27686_24_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram635_run0.bind (run row27686Orientation.signs 32 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a9409740))).map Grid.toRows)
private def box27686_24_gram635_run32 : Option (Grid 12) := box27686_24_gram635_run32Rows.map Grid.ofRows
private theorem box27686_24_gram635_run32_eq : (box27686_24_gram635_run0.bind (run row27686Orientation.signs 32 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a9409740)) = box27686_24_gram635_run32 := by decide +kernel

private def box27686_24_gram635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram635_run32.bind (run row27686Orientation.signs 20 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165))).map Grid.toRows)
private def box27686_24_gram635_run64 : Option (Grid 12) := box27686_24_gram635_run64Rows.map Grid.ofRows
private theorem box27686_24_gram635_run64_eq : (box27686_24_gram635_run32.bind (run row27686Orientation.signs 20 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165)) = box27686_24_gram635_run64 := by decide +kernel

private theorem box27686_24_gram635_run : box27686_24_gram634_left.bind (run row27686Orientation.signs 84 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a94097406320b398b79487a392a390a38793a983b78397839873a27352732173a0736052a341503140313270974087a390a38793a9835273a073a3715371437170313270) = box27686_24_gram635_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a94097406320b398b79487a392a390a38793a983b78397839873a27352732173a0736052a341503140313270974087a390a38793a9835273a073a3715371437170313270 box27686_24_gram635_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a9409740 box27686_24_gram635_run32_eq (box27686_24_gram635_run64_eq))

def box27686_24_gram635 : Tree 12 := .close 84 0xb281b2618261825186b985b961a9a9b8a6b896b895b821b8b5a885b6a6b586b561a5b175b265b165b7a3b2a3b573ba32b732b78196718571a6218621b398b19861a5b265b79491748793b19397839873b57395738573827391738173a6537692635292a0a94097406320b398b79487a392a390a38793a983b78397839873a27352732173a0736052a341503140313270974087a390a38793a9835273a073a3715371437170313270
private theorem box27686_24_gram635_checked : box27686_24_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram634_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram635_run (by decide +kernel)

private def box27686_24_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram634_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573ba81b781b398b198b79491748793b1939783987381739740b39898734031327087a3a2735273a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram636_run0 : Option (Grid 12) := box27686_24_gram636_run0Rows.map Grid.ofRows
private theorem box27686_24_gram636_run0_eq : (box27686_24_gram634_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573ba81b781b398b198b79491748793b1939783987381739740b39898734031327087a3a2735273a3715371437170313270)) = box27686_24_gram636_run0 := by decide +kernel

private theorem box27686_24_gram636_run : box27686_24_gram634_right.bind (run row27686Orientation.signs 28 0x52b6b265b2a3b573ba81b781b398b198b79491748793b1939783987381739740b39898734031327087a3a2735273a3715371437170313270) = box27686_24_gram636_run0 :=
  box27686_24_gram636_run0_eq

def box27686_24_gram636 : Tree 12 := .close 28 0x52b6b265b2a3b573ba81b781b398b198b79491748793b1939783987381739740b39898734031327087a3a2735273a3715371437170313270
private theorem box27686_24_gram636_checked : box27686_24_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram634_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram636_run (by decide +kernel)

def box27686_24_gram634 : Tree 12 := .split 18 0xa940984080738471a05184a787a3879384939871a3419740914087a3507375a1a471a341 3 7 (1530655426605) box27686_24_gram635 box27686_24_gram636
private theorem box27686_24_gram634_checked : box27686_24_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram634_run box27686_24_gram634_left_eq box27686_24_gram634_right_eq box27686_24_gram635_checked box27686_24_gram636_checked

def box27686_24_gram632 : Tree 12 := .split 6 0x973140319143a47143717031 1 10 (128860601135484) box27686_24_gram633 box27686_24_gram634
private theorem box27686_24_gram632_checked : box27686_24_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram628_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram632_run box27686_24_gram632_left_eq box27686_24_gram632_right_eq box27686_24_gram633_checked box27686_24_gram634_checked

def box27686_24_gram628 : Tree 12 := .split 3 0x403191434371 1 7 (-106133392324147) box27686_24_gram629 box27686_24_gram632
private theorem box27686_24_gram628_checked : box27686_24_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram627_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram628_run box27686_24_gram628_left_eq box27686_24_gram628_right_eq box27686_24_gram629_checked box27686_24_gram632_checked

private theorem box27686_24_gram637_run : box27686_24_gram627_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram627_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram627_right

private def box27686_24_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram627_right 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram637_left : Option (Grid 12) := box27686_24_gram637_leftRows.map Grid.ofRows
private theorem box27686_24_gram637_left_eq : splitChild? row27686Orientation.signs box27686_24_gram627_right 0 0 1 7 (-106133392324147) false = box27686_24_gram637_left := by decide +kernel

private def box27686_24_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram627_right 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram637_right : Option (Grid 12) := box27686_24_gram637_rightRows.map Grid.ofRows
private theorem box27686_24_gram637_right_eq : splitChild? row27686Orientation.signs box27686_24_gram627_right 0 0 1 7 (-106133392324147) true = box27686_24_gram637_right := by decide +kernel

private def box27686_24_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram637_left.bind (run row27686Orientation.signs 14 0x98109173907380739740403187a384935073a471a371437197417031))).map Grid.toRows)
private def box27686_24_gram638_run0 : Option (Grid 12) := box27686_24_gram638_run0Rows.map Grid.ofRows
private theorem box27686_24_gram638_run0_eq : (box27686_24_gram637_left.bind (run row27686Orientation.signs 14 0x98109173907380739740403187a384935073a471a371437197417031)) = box27686_24_gram638_run0 := by decide +kernel

private theorem box27686_24_gram638_run : box27686_24_gram637_left.bind (run row27686Orientation.signs 14 0x98109173907380739740403187a384935073a471a371437197417031) = box27686_24_gram638_run0 :=
  box27686_24_gram638_run0_eq

private def box27686_24_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram638_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram638_left : Option (Grid 12) := box27686_24_gram638_leftRows.map Grid.ofRows
private theorem box27686_24_gram638_left_eq : splitChild? row27686Orientation.signs box27686_24_gram638_run0 0 0 1 10 (128860601135484) false = box27686_24_gram638_left := by decide +kernel

private def box27686_24_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram638_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram638_right : Option (Grid 12) := box27686_24_gram638_rightRows.map Grid.ofRows
private theorem box27686_24_gram638_right_eq : splitChild? row27686Orientation.signs box27686_24_gram638_run0 0 0 1 10 (128860601135484) true = box27686_24_gram638_right := by decide +kernel

private def box27686_24_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram638_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_24_gram639_run0 : Option (Grid 12) := box27686_24_gram639_run0Rows.map Grid.ofRows
private theorem box27686_24_gram639_run0_eq : (box27686_24_gram638_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_24_gram639_run0 := by decide +kernel

private theorem box27686_24_gram639_run : box27686_24_gram638_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_24_gram639_run0 :=
  box27686_24_gram639_run0_eq

def box27686_24_gram639 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_24_gram639_checked : box27686_24_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram639_run (by decide +kernel)

private def box27686_24_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram638_right.bind (run row27686Orientation.signs 16 0xa094a9839873a073a341a490a940984084a787a380a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram640_run0 : Option (Grid 12) := box27686_24_gram640_run0Rows.map Grid.ofRows
private theorem box27686_24_gram640_run0_eq : (box27686_24_gram638_right.bind (run row27686Orientation.signs 16 0xa094a9839873a073a341a490a940984084a787a380a3a983a073a471a051a341)) = box27686_24_gram640_run0 := by decide +kernel

private theorem box27686_24_gram640_run : box27686_24_gram638_right.bind (run row27686Orientation.signs 16 0xa094a9839873a073a341a490a940984084a787a380a3a983a073a471a051a341) = box27686_24_gram640_run0 :=
  box27686_24_gram640_run0_eq

def box27686_24_gram640 : Tree 12 := .close 16 0xa094a9839873a073a341a490a940984084a787a380a3a983a073a471a051a341
private theorem box27686_24_gram640_checked : box27686_24_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram638_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram640_run (by decide +kernel)

def box27686_24_gram638 : Tree 12 := .split 14 0x98109173907380739740403187a384935073a471a371437197417031 1 10 (128860601135484) box27686_24_gram639 box27686_24_gram640
private theorem box27686_24_gram638_checked : box27686_24_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram638_run box27686_24_gram638_left_eq box27686_24_gram638_right_eq box27686_24_gram639_checked box27686_24_gram640_checked

private def box27686_24_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram637_right.bind (run row27686Orientation.signs 21 0x90739840847184a78793849380738091987197409140217397314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_24_gram641_run0 : Option (Grid 12) := box27686_24_gram641_run0Rows.map Grid.ofRows
private theorem box27686_24_gram641_run0_eq : (box27686_24_gram637_right.bind (run row27686Orientation.signs 21 0x90739840847184a78793849380738091987197409140217397314031327087a39143a471a37143717031)) = box27686_24_gram641_run0 := by decide +kernel

private theorem box27686_24_gram641_run : box27686_24_gram637_right.bind (run row27686Orientation.signs 21 0x90739840847184a78793849380738091987197409140217397314031327087a39143a471a37143717031) = box27686_24_gram641_run0 :=
  box27686_24_gram641_run0_eq

private def box27686_24_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram641_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram641_left : Option (Grid 12) := box27686_24_gram641_leftRows.map Grid.ofRows
private theorem box27686_24_gram641_left_eq : splitChild? row27686Orientation.signs box27686_24_gram641_run0 0 0 1 10 (128860601135484) false = box27686_24_gram641_left := by decide +kernel

private def box27686_24_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram641_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram641_right : Option (Grid 12) := box27686_24_gram641_rightRows.map Grid.ofRows
private theorem box27686_24_gram641_right_eq : splitChild? row27686Orientation.signs box27686_24_gram641_run0 0 0 1 10 (128860601135484) true = box27686_24_gram641_right := by decide +kernel

private def box27686_24_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram641_left.bind (run row27686Orientation.signs 11 0xa983a341a490a370a940a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_24_gram642_run0 : Option (Grid 12) := box27686_24_gram642_run0Rows.map Grid.ofRows
private theorem box27686_24_gram642_run0_eq : (box27686_24_gram641_left.bind (run row27686Orientation.signs 11 0xa983a341a490a370a940a094a983a073a471a371a341)) = box27686_24_gram642_run0 := by decide +kernel

private theorem box27686_24_gram642_run : box27686_24_gram641_left.bind (run row27686Orientation.signs 11 0xa983a341a490a370a940a094a983a073a471a371a341) = box27686_24_gram642_run0 :=
  box27686_24_gram642_run0_eq

def box27686_24_gram642 : Tree 12 := .close 11 0xa983a341a490a370a940a094a983a073a471a371a341
private theorem box27686_24_gram642_checked : box27686_24_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram641_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram642_run (by decide +kernel)

private def box27686_24_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram641_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0b26590a38793b573a9409740b39890a3b7839873a0515031b398b79497a387a392a38793a9839873a27352735371a3415041a940974087a3a07375a1a471a341))).map Grid.toRows)
private def box27686_24_gram643_run0 : Option (Grid 12) := box27686_24_gram643_run0Rows.map Grid.ofRows
private theorem box27686_24_gram643_run0_eq : (box27686_24_gram641_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0b26590a38793b573a9409740b39890a3b7839873a0515031b398b79497a387a392a38793a9839873a27352735371a3415041a940974087a3a07375a1a471a341)) = box27686_24_gram643_run0 := by decide +kernel

private def box27686_24_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram643_run0.bind (run row27686Orientation.signs 31 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0))).map Grid.toRows)
private def box27686_24_gram643_run32 : Option (Grid 12) := box27686_24_gram643_run32Rows.map Grid.ofRows
private theorem box27686_24_gram643_run32_eq : (box27686_24_gram643_run0.bind (run row27686Orientation.signs 31 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0)) = box27686_24_gram643_run32 := by decide +kernel

private theorem box27686_24_gram643_run : box27686_24_gram641_right.bind (run row27686Orientation.signs 63 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0b26590a38793b573a9409740b39890a3b7839873a0515031b398b79497a387a392a38793a9839873a27352735371a3415041a940974087a3a07375a1a471a341) = box27686_24_gram643_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0b26590a38793b573a9409740b39890a3b7839873a0515031b398b79497a387a392a38793a9839873a27352735371a3415041a940974087a3a07375a1a471a341 box27686_24_gram643_run0_eq (box27686_24_gram643_run32_eq)

def box27686_24_gram643 : Tree 12 := .close 63 0x52b6b573b732b781b281b198b1a5b175b265b5738273b732b7a8b1a5b265b5738173b792ba32b3a9b7a8b265b573b792ba32a940b3a9b265b573b79292a0b26590a38793b573a9409740b39890a3b7839873a0515031b398b79497a387a392a38793a9839873a27352735371a3415041a940974087a3a07375a1a471a341
private theorem box27686_24_gram643_checked : box27686_24_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram641_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram643_run (by decide +kernel)

def box27686_24_gram641 : Tree 12 := .split 21 0x90739840847184a78793849380738091987197409140217397314031327087a39143a471a37143717031 1 10 (128860601135484) box27686_24_gram642 box27686_24_gram643
private theorem box27686_24_gram641_checked : box27686_24_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram637_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram641_run box27686_24_gram641_left_eq box27686_24_gram641_right_eq box27686_24_gram642_checked box27686_24_gram643_checked

def box27686_24_gram637 : Tree 12 := .split 0 0x0 1 7 (-106133392324147) box27686_24_gram638 box27686_24_gram641
private theorem box27686_24_gram637_checked : box27686_24_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram627_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram637_run box27686_24_gram637_left_eq box27686_24_gram637_right_eq box27686_24_gram638_checked box27686_24_gram641_checked

def box27686_24_gram627 : Tree 12 := .split 1 0xa941 3 7 (7441374756564) box27686_24_gram628 box27686_24_gram637
theorem box27686_24_gram627_checked : box27686_24_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram626_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram627_run box27686_24_gram627_left_eq box27686_24_gram627_right_eq box27686_24_gram628_checked box27686_24_gram637_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
