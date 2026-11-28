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
private def box27686_25_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram672_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_25_gram673_run0 : Option (Grid 12) := box27686_25_gram673_run0Rows.map Grid.ofRows
private theorem box27686_25_gram673_run0_eq : (box27686_25_gram672_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_25_gram673_run0 := by decide +kernel

private theorem box27686_25_gram673_run : box27686_25_gram672_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_25_gram673_run0 :=
  box27686_25_gram673_run0_eq

private def box27686_25_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram673_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram673_left : Option (Grid 12) := box27686_25_gram673_leftRows.map Grid.ofRows
private theorem box27686_25_gram673_left_eq : splitChild? row27686Orientation.signs box27686_25_gram673_run0 0 0 3 7 (7877775931097) false = box27686_25_gram673_left := by decide +kernel

private def box27686_25_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram673_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram673_right : Option (Grid 12) := box27686_25_gram673_rightRows.map Grid.ofRows
private theorem box27686_25_gram673_right_eq : splitChild? row27686Orientation.signs box27686_25_gram673_run0 0 0 3 7 (7877775931097) true = box27686_25_gram673_right := by decide +kernel

private def box27686_25_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram673_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_25_gram674_run0 : Option (Grid 12) := box27686_25_gram674_run0Rows.map Grid.ofRows
private theorem box27686_25_gram674_run0_eq : (box27686_25_gram673_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_25_gram674_run0 := by decide +kernel

private theorem box27686_25_gram674_run : box27686_25_gram673_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_25_gram674_run0 :=
  box27686_25_gram674_run0_eq

private def box27686_25_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram674_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram674_left : Option (Grid 12) := box27686_25_gram674_leftRows.map Grid.ofRows
private theorem box27686_25_gram674_left_eq : splitChild? row27686Orientation.signs box27686_25_gram674_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram674_left := by decide +kernel

private def box27686_25_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram674_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram674_right : Option (Grid 12) := box27686_25_gram674_rightRows.map Grid.ofRows
private theorem box27686_25_gram674_right_eq : splitChild? row27686Orientation.signs box27686_25_gram674_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram674_right := by decide +kernel

private def box27686_25_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram674_left.bind (run row27686Orientation.signs 24 0x984084938471984084a78793849390738073809198719740914087a32173a341403132709143a471a371437197417031))).map Grid.toRows)
private def box27686_25_gram675_run0 : Option (Grid 12) := box27686_25_gram675_run0Rows.map Grid.ofRows
private theorem box27686_25_gram675_run0_eq : (box27686_25_gram674_left.bind (run row27686Orientation.signs 24 0x984084938471984084a78793849390738073809198719740914087a32173a341403132709143a471a371437197417031)) = box27686_25_gram675_run0 := by decide +kernel

private theorem box27686_25_gram675_run : box27686_25_gram674_left.bind (run row27686Orientation.signs 24 0x984084938471984084a78793849390738073809198719740914087a32173a341403132709143a471a371437197417031) = box27686_25_gram675_run0 :=
  box27686_25_gram675_run0_eq

private def box27686_25_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram675_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram675_left : Option (Grid 12) := box27686_25_gram675_leftRows.map Grid.ofRows
private theorem box27686_25_gram675_left_eq : splitChild? row27686Orientation.signs box27686_25_gram675_run0 0 0 1 10 (129175673960916) false = box27686_25_gram675_left := by decide +kernel

private def box27686_25_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram675_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram675_right : Option (Grid 12) := box27686_25_gram675_rightRows.map Grid.ofRows
private theorem box27686_25_gram675_right_eq : splitChild? row27686Orientation.signs box27686_25_gram675_run0 0 0 1 10 (129175673960916) true = box27686_25_gram675_right := by decide +kernel

private def box27686_25_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram675_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_25_gram676_run0 : Option (Grid 12) := box27686_25_gram676_run0Rows.map Grid.ofRows
private theorem box27686_25_gram676_run0_eq : (box27686_25_gram675_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341)) = box27686_25_gram676_run0 := by decide +kernel

private theorem box27686_25_gram676_run : box27686_25_gram675_left.bind (run row27686Orientation.signs 9 0x40a880a7a09480a3a983a073a471a371a341) = box27686_25_gram676_run0 :=
  box27686_25_gram676_run0_eq

def box27686_25_gram676 : Tree 12 := .close 9 0x40a880a7a09480a3a983a073a471a371a341
private theorem box27686_25_gram676_checked : box27686_25_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram676_run (by decide +kernel)

private def box27686_25_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram675_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9b1988793b1938173907392a0a9409740b398879398739073a05150319740b794917497a387a392a3a983a273527350735371a341a041a94075a1a471a051a041))).map Grid.toRows)
private def box27686_25_gram677_run0 : Option (Grid 12) := box27686_25_gram677_run0Rows.map Grid.ofRows
private theorem box27686_25_gram677_run0_eq : (box27686_25_gram675_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9b1988793b1938173907392a0a9409740b398879398739073a05150319740b794917497a387a392a3a983a273527350735371a341a041a94075a1a471a051a041)) = box27686_25_gram677_run0 := by decide +kernel

private def box27686_25_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram677_run0.bind (run row27686Orientation.signs 25 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9))).map Grid.toRows)
private def box27686_25_gram677_run32 : Option (Grid 12) := box27686_25_gram677_run32Rows.map Grid.ofRows
private theorem box27686_25_gram677_run32_eq : (box27686_25_gram677_run0.bind (run row27686Orientation.signs 25 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9)) = box27686_25_gram677_run32 := by decide +kernel

private theorem box27686_25_gram677_run : box27686_25_gram675_right.bind (run row27686Orientation.signs 57 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9b1988793b1938173907392a0a9409740b398879398739073a05150319740b794917497a387a392a3a983a273527350735371a341a041a94075a1a471a051a041) = box27686_25_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9b1988793b1938173907392a0a9409740b398879398739073a05150319740b794917497a387a392a3a983a273527350735371a341a041a94075a1a471a051a041 box27686_25_gram677_run0_eq (box27686_25_gram677_run32_eq)

def box27686_25_gram677 : Tree 12 := .close 57 0xa152a25152b6b265b573b273b732b3a9b7a852b6b265ba73b573b273b732a940b265b573b792b7a8b265b573ba81b781b3a9b1988793b1938173907392a0a9409740b398879398739073a05150319740b794917497a387a392a3a983a273527350735371a341a041a94075a1a471a051a041
private theorem box27686_25_gram677_checked : box27686_25_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram677_run (by decide +kernel)

def box27686_25_gram675 : Tree 12 := .split 24 0x984084938471984084a78793849390738073809198719740914087a32173a341403132709143a471a371437197417031 1 10 (129175673960916) box27686_25_gram676 box27686_25_gram677
private theorem box27686_25_gram675_checked : box27686_25_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram675_run box27686_25_gram675_left_eq box27686_25_gram675_right_eq box27686_25_gram676_checked box27686_25_gram677_checked

private def box27686_25_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram674_right.bind (run row27686Orientation.signs 6 0x973140319143a37143717031))).map Grid.toRows)
private def box27686_25_gram678_run0 : Option (Grid 12) := box27686_25_gram678_run0Rows.map Grid.ofRows
private theorem box27686_25_gram678_run0_eq : (box27686_25_gram674_right.bind (run row27686Orientation.signs 6 0x973140319143a37143717031)) = box27686_25_gram678_run0 := by decide +kernel

private theorem box27686_25_gram678_run : box27686_25_gram674_right.bind (run row27686Orientation.signs 6 0x973140319143a37143717031) = box27686_25_gram678_run0 :=
  box27686_25_gram678_run0_eq

private def box27686_25_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram678_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram678_left : Option (Grid 12) := box27686_25_gram678_leftRows.map Grid.ofRows
private theorem box27686_25_gram678_left_eq : splitChild? row27686Orientation.signs box27686_25_gram678_run0 0 0 1 10 (129175673960916) false = box27686_25_gram678_left := by decide +kernel

private def box27686_25_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram678_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram678_right : Option (Grid 12) := box27686_25_gram678_rightRows.map Grid.ofRows
private theorem box27686_25_gram678_right_eq : splitChild? row27686Orientation.signs box27686_25_gram678_run0 0 0 1 10 (129175673960916) true = box27686_25_gram678_right := by decide +kernel

private def box27686_25_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram678_left.bind (run row27686Orientation.signs 32 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a390a3b193a983978381737051a3415031a490a940b398b794a09487a390a387938493a98397839873507398715371a341a041a940974087a3a07375a1a471a371))).map Grid.toRows)
private def box27686_25_gram679_run0 : Option (Grid 12) := box27686_25_gram679_run0Rows.map Grid.ofRows
private theorem box27686_25_gram679_run0_eq : (box27686_25_gram678_left.bind (run row27686Orientation.signs 32 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a390a3b193a983978381737051a3415031a490a940b398b794a09487a390a387938493a98397839873507398715371a341a041a940974087a3a07375a1a471a371)) = box27686_25_gram679_run0 := by decide +kernel

private def box27686_25_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram679_run0.bind (run row27686Orientation.signs 30 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a3))).map Grid.toRows)
private def box27686_25_gram679_run32 : Option (Grid 12) := box27686_25_gram679_run32Rows.map Grid.ofRows
private theorem box27686_25_gram679_run32_eq : (box27686_25_gram679_run0.bind (run row27686Orientation.signs 30 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a3)) = box27686_25_gram679_run32 := by decide +kernel

private theorem box27686_25_gram679_run : box27686_25_gram678_left.bind (run row27686Orientation.signs 62 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a390a3b193a983978381737051a3415031a490a940b398b794a09487a390a387938493a98397839873507398715371a341a041a940974087a3a07375a1a471a371) = box27686_25_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a390a3b193a983978381737051a3415031a490a940b398b794a09487a390a387938493a98397839873507398715371a341a041a940974087a3a07375a1a471a371 box27686_25_gram679_run0_eq (box27686_25_gram679_run32_eq)

def box27686_25_gram679 : Tree 12 := .close 62 0xb562b532b28132a0b398b19852b6b1a5b265a09498a3b2a3a983b573a2738273527381732173ba81b7818741a341a4903270b398b198917498a387a390a3b193a983978381737051a3415031a490a940b398b794a09487a390a387938493a98397839873507398715371a341a041a940974087a3a07375a1a471a371
private theorem box27686_25_gram679_checked : box27686_25_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram679_run (by decide +kernel)

private def box27686_25_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram678_right.bind (run row27686Orientation.signs 20 0x984097408073847184a787a390a38493a9839871a341a041a940974087a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram680_run0 : Option (Grid 12) := box27686_25_gram680_run0Rows.map Grid.ofRows
private theorem box27686_25_gram680_run0_eq : (box27686_25_gram678_right.bind (run row27686Orientation.signs 20 0x984097408073847184a787a390a38493a9839871a341a041a940974087a3a07387a175a1a471a341)) = box27686_25_gram680_run0 := by decide +kernel

private theorem box27686_25_gram680_run : box27686_25_gram678_right.bind (run row27686Orientation.signs 20 0x984097408073847184a787a390a38493a9839871a341a041a940974087a3a07387a175a1a471a341) = box27686_25_gram680_run0 :=
  box27686_25_gram680_run0_eq

private def box27686_25_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram680_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram680_left : Option (Grid 12) := box27686_25_gram680_leftRows.map Grid.ofRows
private theorem box27686_25_gram680_left_eq : splitChild? row27686Orientation.signs box27686_25_gram680_run0 0 0 3 7 (1974459048816) false = box27686_25_gram680_left := by decide +kernel

private def box27686_25_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram680_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram680_right : Option (Grid 12) := box27686_25_gram680_rightRows.map Grid.ofRows
private theorem box27686_25_gram680_right_eq : splitChild? row27686Orientation.signs box27686_25_gram680_run0 0 0 3 7 (1974459048816) true = box27686_25_gram680_right := by decide +kernel

private def box27686_25_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram680_left.bind (run row27686Orientation.signs 32 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320b398b79497a387a392a38793a983b7839873a27352732173a0736052a3415031403132709740b39887a390a38793a98398735273a073a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram681_run0 : Option (Grid 12) := box27686_25_gram681_run0Rows.map Grid.ofRows
private theorem box27686_25_gram681_run0_eq : (box27686_25_gram680_left.bind (run row27686Orientation.signs 32 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320b398b79497a387a392a38793a983b7839873a27352732173a0736052a3415031403132709740b39887a390a38793a98398735273a073a3715371437170313270)) = box27686_25_gram681_run0 := by decide +kernel

private def box27686_25_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram681_run0.bind (run row27686Orientation.signs 32 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320))).map Grid.toRows)
private def box27686_25_gram681_run32 : Option (Grid 12) := box27686_25_gram681_run32Rows.map Grid.ofRows
private theorem box27686_25_gram681_run32_eq : (box27686_25_gram681_run0.bind (run row27686Orientation.signs 32 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320)) = box27686_25_gram681_run32 := by decide +kernel

private def box27686_25_gram681_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram681_run32.bind (run row27686Orientation.signs 8 0x529696b59673b5737653b562b7327632))).map Grid.toRows)
private def box27686_25_gram681_run64 : Option (Grid 12) := box27686_25_gram681_run64Rows.map Grid.ofRows
private theorem box27686_25_gram681_run64_eq : (box27686_25_gram681_run32.bind (run row27686Orientation.signs 8 0x529696b59673b5737653b562b7327632)) = box27686_25_gram681_run64 := by decide +kernel

private theorem box27686_25_gram681_run : box27686_25_gram680_left.bind (run row27686Orientation.signs 72 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320b398b79497a387a392a38793a983b7839873a27352732173a0736052a3415031403132709740b39887a390a38793a98398735273a073a3715371437170313270) = box27686_25_gram681_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320b398b79497a387a392a38793a983b7839873a27352732173a0736052a3415031403132709740b39887a390a38793a98398735273a073a3715371437170313270 box27686_25_gram681_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320 box27686_25_gram681_run32_eq (box27686_25_gram681_run64_eq))

def box27686_25_gram681 : Tree 12 := .close 72 0x529696b59673b5737653b562b732763263b996b895b8b7a8b2a885b6b375b265b5738273b792ba32967185718621b39861a5b26587939873b5739573827391738173a6537692635292a0a94097406320b398b79497a387a392a38793a983b7839873a27352732173a0736052a3415031403132709740b39887a390a38793a98398735273a073a3715371437170313270
private theorem box27686_25_gram681_checked : box27686_25_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram681_run (by decide +kernel)

private def box27686_25_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram680_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b26591748793b1939873b57381739740b398b794b78397839873a273527340313270974087a390a38793a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram682_run0 : Option (Grid 12) := box27686_25_gram682_run0Rows.map Grid.ofRows
private theorem box27686_25_gram682_run0_eq : (box27686_25_gram680_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b26591748793b1939873b57381739740b398b794b78397839873a273527340313270974087a390a38793a073a371537143717031)) = box27686_25_gram682_run0 := by decide +kernel

private def box27686_25_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram682_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3))).map Grid.toRows)
private def box27686_25_gram682_run32 : Option (Grid 12) := box27686_25_gram682_run32Rows.map Grid.ofRows
private theorem box27686_25_gram682_run32_eq : (box27686_25_gram682_run0.bind (run row27686Orientation.signs 2 0x52b6b2a3)) = box27686_25_gram682_run32 := by decide +kernel

private theorem box27686_25_gram682_run : box27686_25_gram680_right.bind (run row27686Orientation.signs 34 0x52b6b2a3b573ba32b732b781b398b198b26591748793b1939873b57381739740b398b794b78397839873a273527340313270974087a390a38793a073a371537143717031) = box27686_25_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b2a3b573ba32b732b781b398b198b26591748793b1939873b57381739740b398b794b78397839873a273527340313270974087a390a38793a073a371537143717031 box27686_25_gram682_run0_eq (box27686_25_gram682_run32_eq)

def box27686_25_gram682 : Tree 12 := .close 34 0x52b6b2a3b573ba32b732b781b398b198b26591748793b1939873b57381739740b398b794b78397839873a273527340313270974087a390a38793a073a371537143717031
private theorem box27686_25_gram682_checked : box27686_25_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram682_run (by decide +kernel)

def box27686_25_gram680 : Tree 12 := .split 20 0x984097408073847184a787a390a38493a9839871a341a041a940974087a3a07387a175a1a471a341 3 7 (1974459048816) box27686_25_gram681 box27686_25_gram682
private theorem box27686_25_gram680_checked : box27686_25_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram680_run box27686_25_gram680_left_eq box27686_25_gram680_right_eq box27686_25_gram681_checked box27686_25_gram682_checked

def box27686_25_gram678 : Tree 12 := .split 6 0x973140319143a37143717031 1 10 (129175673960916) box27686_25_gram679 box27686_25_gram680
private theorem box27686_25_gram678_checked : box27686_25_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram678_run box27686_25_gram678_left_eq box27686_25_gram678_right_eq box27686_25_gram679_checked box27686_25_gram680_checked

def box27686_25_gram674 : Tree 12 := .split 2 0x91434371 1 7 (-106521794291262) box27686_25_gram675 box27686_25_gram678
private theorem box27686_25_gram674_checked : box27686_25_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram674_run box27686_25_gram674_left_eq box27686_25_gram674_right_eq box27686_25_gram675_checked box27686_25_gram678_checked

private theorem box27686_25_gram683_run : box27686_25_gram673_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram673_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram673_right

private def box27686_25_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram673_right 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram683_left : Option (Grid 12) := box27686_25_gram683_leftRows.map Grid.ofRows
private theorem box27686_25_gram683_left_eq : splitChild? row27686Orientation.signs box27686_25_gram673_right 0 0 1 7 (-106521794291262) false = box27686_25_gram683_left := by decide +kernel

private def box27686_25_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram673_right 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram683_right : Option (Grid 12) := box27686_25_gram683_rightRows.map Grid.ofRows
private theorem box27686_25_gram683_right_eq : splitChild? row27686Orientation.signs box27686_25_gram673_right 0 0 1 7 (-106521794291262) true = box27686_25_gram683_right := by decide +kernel

private def box27686_25_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram683_left.bind (run row27686Orientation.signs 15 0x90739740907398719740914087a35073a34140319143a471437197417031))).map Grid.toRows)
private def box27686_25_gram684_run0 : Option (Grid 12) := box27686_25_gram684_run0Rows.map Grid.ofRows
private theorem box27686_25_gram684_run0_eq : (box27686_25_gram683_left.bind (run row27686Orientation.signs 15 0x90739740907398719740914087a35073a34140319143a471437197417031)) = box27686_25_gram684_run0 := by decide +kernel

private theorem box27686_25_gram684_run : box27686_25_gram683_left.bind (run row27686Orientation.signs 15 0x90739740907398719740914087a35073a34140319143a471437197417031) = box27686_25_gram684_run0 :=
  box27686_25_gram684_run0_eq

private def box27686_25_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram684_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram684_left : Option (Grid 12) := box27686_25_gram684_leftRows.map Grid.ofRows
private theorem box27686_25_gram684_left_eq : splitChild? row27686Orientation.signs box27686_25_gram684_run0 0 0 1 10 (129175673960916) false = box27686_25_gram684_left := by decide +kernel

private def box27686_25_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram684_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram684_right : Option (Grid 12) := box27686_25_gram684_rightRows.map Grid.ofRows
private theorem box27686_25_gram684_right_eq : splitChild? row27686Orientation.signs box27686_25_gram684_run0 0 0 1 10 (129175673960916) true = box27686_25_gram684_right := by decide +kernel

private def box27686_25_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram684_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_25_gram685_run0 : Option (Grid 12) := box27686_25_gram685_run0Rows.map Grid.ofRows
private theorem box27686_25_gram685_run0_eq : (box27686_25_gram684_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_25_gram685_run0 := by decide +kernel

private theorem box27686_25_gram685_run : box27686_25_gram684_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_25_gram685_run0 :=
  box27686_25_gram685_run0_eq

def box27686_25_gram685 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_25_gram685_checked : box27686_25_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram685_run (by decide +kernel)

private def box27686_25_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram684_right.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram686_run0 : Option (Grid 12) := box27686_25_gram686_run0Rows.map Grid.ofRows
private theorem box27686_25_gram686_run0_eq : (box27686_25_gram684_right.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a490a94087a3a983a073a471a051a341)) = box27686_25_gram686_run0 := by decide +kernel

private theorem box27686_25_gram686_run : box27686_25_gram684_right.bind (run row27686Orientation.signs 14 0xa09490a3a9839873a073a341a490a94087a3a983a073a471a051a341) = box27686_25_gram686_run0 :=
  box27686_25_gram686_run0_eq

def box27686_25_gram686 : Tree 12 := .close 14 0xa09490a3a9839873a073a341a490a94087a3a983a073a471a051a341
private theorem box27686_25_gram686_checked : box27686_25_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram686_run (by decide +kernel)

def box27686_25_gram684 : Tree 12 := .split 15 0x90739740907398719740914087a35073a34140319143a471437197417031 1 10 (129175673960916) box27686_25_gram685 box27686_25_gram686
private theorem box27686_25_gram684_checked : box27686_25_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram684_run box27686_25_gram684_left_eq box27686_25_gram684_right_eq box27686_25_gram685_checked box27686_25_gram686_checked

private def box27686_25_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram683_right.bind (run row27686Orientation.signs 24 0x984084938471984084a787938493807380919871a940974091402173a07397314031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram687_run0 : Option (Grid 12) := box27686_25_gram687_run0Rows.map Grid.ofRows
private theorem box27686_25_gram687_run0_eq : (box27686_25_gram683_right.bind (run row27686Orientation.signs 24 0x984084938471984084a787938493807380919871a940974091402173a07397314031327087a39143a471a37143717031)) = box27686_25_gram687_run0 := by decide +kernel

private theorem box27686_25_gram687_run : box27686_25_gram683_right.bind (run row27686Orientation.signs 24 0x984084938471984084a787938493807380919871a940974091402173a07397314031327087a39143a471a37143717031) = box27686_25_gram687_run0 :=
  box27686_25_gram687_run0_eq

private def box27686_25_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram687_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram687_left : Option (Grid 12) := box27686_25_gram687_leftRows.map Grid.ofRows
private theorem box27686_25_gram687_left_eq : splitChild? row27686Orientation.signs box27686_25_gram687_run0 0 0 1 10 (129175673960916) false = box27686_25_gram687_left := by decide +kernel

private def box27686_25_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram687_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram687_right : Option (Grid 12) := box27686_25_gram687_rightRows.map Grid.ofRows
private theorem box27686_25_gram687_right_eq : splitChild? row27686Orientation.signs box27686_25_gram687_run0 0 0 1 10 (129175673960916) true = box27686_25_gram687_right := by decide +kernel

private def box27686_25_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram687_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a490a37090a4a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_25_gram688_run0 : Option (Grid 12) := box27686_25_gram688_run0Rows.map Grid.ofRows
private theorem box27686_25_gram688_run0_eq : (box27686_25_gram687_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a490a37090a4a094a983a073a471a371a341)) = box27686_25_gram688_run0 := by decide +kernel

private theorem box27686_25_gram688_run : box27686_25_gram687_left.bind (run row27686Orientation.signs 14 0xa094a983a073a34198a0a490a37090a4a094a983a073a471a371a341) = box27686_25_gram688_run0 :=
  box27686_25_gram688_run0_eq

def box27686_25_gram688 : Tree 12 := .close 14 0xa094a983a073a34198a0a490a37090a4a094a983a073a471a371a341
private theorem box27686_25_gram688_checked : box27686_25_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram687_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram688_run (by decide +kernel)

private def box27686_25_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram687_right.bind (run row27686Orientation.signs 32 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573b3a990a38793b78392a0a9409740b39890a387939873a0515031a9409740b79497a387a392a390a3a9839873a2735273a0735371a341504187a375a1a471a341))).map Grid.toRows)
private def box27686_25_gram689_run0 : Option (Grid 12) := box27686_25_gram689_run0Rows.map Grid.ofRows
private theorem box27686_25_gram689_run0_eq : (box27686_25_gram687_right.bind (run row27686Orientation.signs 32 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573b3a990a38793b78392a0a9409740b39890a387939873a0515031a9409740b79497a387a392a390a3a9839873a2735273a0735371a341504187a375a1a471a341)) = box27686_25_gram689_run0 := by decide +kernel

private def box27686_25_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram689_run0.bind (run row27686Orientation.signs 32 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573))).map Grid.toRows)
private def box27686_25_gram689_run32 : Option (Grid 12) := box27686_25_gram689_run32Rows.map Grid.ofRows
private theorem box27686_25_gram689_run32_eq : (box27686_25_gram689_run0.bind (run row27686Orientation.signs 32 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573)) = box27686_25_gram689_run32 := by decide +kernel

private def box27686_25_gram689_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram689_run32.bind (run row27686Orientation.signs 23 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573))).map Grid.toRows)
private def box27686_25_gram689_run64 : Option (Grid 12) := box27686_25_gram689_run64Rows.map Grid.ofRows
private theorem box27686_25_gram689_run64_eq : (box27686_25_gram689_run32.bind (run row27686Orientation.signs 23 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573)) = box27686_25_gram689_run64 := by decide +kernel

private theorem box27686_25_gram689_run : box27686_25_gram687_right.bind (run row27686Orientation.signs 87 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573b3a990a38793b78392a0a9409740b39890a387939873a0515031a9409740b79497a387a392a390a3a9839873a2735273a0735371a341504187a375a1a471a341) = box27686_25_gram689_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573b3a990a38793b78392a0a9409740b39890a387939873a0515031a9409740b79497a387a392a390a3a9839873a2735273a0735371a341504187a375a1a471a341 box27686_25_gram689_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573 box27686_25_gram689_run32_eq (box27686_25_gram689_run64_eq))

private def box27686_25_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram689_run64 0 0 3 7 (13781092813378) false).map Grid.toRows)
private def box27686_25_gram689_left : Option (Grid 12) := box27686_25_gram689_leftRows.map Grid.ofRows
private theorem box27686_25_gram689_left_eq : splitChild? row27686Orientation.signs box27686_25_gram689_run64 0 0 3 7 (13781092813378) false = box27686_25_gram689_left := by decide +kernel

private def box27686_25_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram689_run64 0 0 3 7 (13781092813378) true).map Grid.toRows)
private def box27686_25_gram689_right : Option (Grid 12) := box27686_25_gram689_rightRows.map Grid.ofRows
private theorem box27686_25_gram689_right_eq : splitChild? row27686Orientation.signs box27686_25_gram689_run64 0 0 3 7 (13781092813378) true = box27686_25_gram689_right := by decide +kernel

private def box27686_25_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram689_left.bind (run row27686Orientation.signs 4 0xb753b562b7325371))).map Grid.toRows)
private def box27686_25_gram690_run0 : Option (Grid 12) := box27686_25_gram690_run0Rows.map Grid.ofRows
private theorem box27686_25_gram690_run0_eq : (box27686_25_gram689_left.bind (run row27686Orientation.signs 4 0xb753b562b7325371)) = box27686_25_gram690_run0 := by decide +kernel

private theorem box27686_25_gram690_run : box27686_25_gram689_left.bind (run row27686Orientation.signs 4 0xb753b562b7325371) = box27686_25_gram690_run0 :=
  box27686_25_gram690_run0_eq

def box27686_25_gram690 : Tree 12 := .close 4 0xb753b562b7325371
private theorem box27686_25_gram690_checked : box27686_25_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram690_run (by decide +kernel)

private def box27686_25_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram689_right.bind (run row27686Orientation.signs 4 0xb753b562b7323270))).map Grid.toRows)
private def box27686_25_gram691_run0 : Option (Grid 12) := box27686_25_gram691_run0Rows.map Grid.ofRows
private theorem box27686_25_gram691_run0_eq : (box27686_25_gram689_right.bind (run row27686Orientation.signs 4 0xb753b562b7323270)) = box27686_25_gram691_run0 := by decide +kernel

private theorem box27686_25_gram691_run : box27686_25_gram689_right.bind (run row27686Orientation.signs 4 0xb753b562b7323270) = box27686_25_gram691_run0 :=
  box27686_25_gram691_run0_eq

def box27686_25_gram691 : Tree 12 := .close 4 0xb753b562b7323270
private theorem box27686_25_gram691_checked : box27686_25_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram691_run (by decide +kernel)

def box27686_25_gram689 : Tree 12 := .split 87 0xb3a8b2a852b6b265ba93b573b73282b1b281b7a8b19852b6b1a5b375b175b265ba73b573b732b7a8b1a5b265b573b792ba32b3a9b7a8b265b573b792ba32a940b265b573b792b7a8b26590a387939873b573ba92b792ba3292a09740b3a9b265b57382738173b792a940b265b573b3a990a38793b78392a0a9409740b39890a387939873a0515031a9409740b79497a387a392a390a3a9839873a2735273a0735371a341504187a375a1a471a341 3 7 (13781092813378) box27686_25_gram690 box27686_25_gram691
private theorem box27686_25_gram689_checked : box27686_25_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram687_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram689_run box27686_25_gram689_left_eq box27686_25_gram689_right_eq box27686_25_gram690_checked box27686_25_gram691_checked

def box27686_25_gram687 : Tree 12 := .split 24 0x984084938471984084a787938493807380919871a940974091402173a07397314031327087a39143a471a37143717031 1 10 (129175673960916) box27686_25_gram688 box27686_25_gram689
private theorem box27686_25_gram687_checked : box27686_25_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram683_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram687_run box27686_25_gram687_left_eq box27686_25_gram687_right_eq box27686_25_gram688_checked box27686_25_gram689_checked

def box27686_25_gram683 : Tree 12 := .split 0 0x0 1 7 (-106521794291262) box27686_25_gram684 box27686_25_gram687
private theorem box27686_25_gram683_checked : box27686_25_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram683_run box27686_25_gram683_left_eq box27686_25_gram683_right_eq box27686_25_gram684_checked box27686_25_gram687_checked

def box27686_25_gram673 : Tree 12 := .split 1 0xa941 3 7 (7877775931097) box27686_25_gram674 box27686_25_gram683
theorem box27686_25_gram673_checked : box27686_25_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram673_run box27686_25_gram673_left_eq box27686_25_gram673_right_eq box27686_25_gram674_checked box27686_25_gram683_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
