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
private theorem box27686_30_gram700_run : box27686_30_gram678_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram678_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram678_right

private def box27686_30_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram678_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram700_left : Option (Grid 12) := box27686_30_gram700_leftRows.map Grid.ofRows
private theorem box27686_30_gram700_left_eq : splitChild? row27686Orientation.signs box27686_30_gram678_right 0 0 1 7 (-108467895340889) false = box27686_30_gram700_left := by decide +kernel

private def box27686_30_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram678_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram700_right : Option (Grid 12) := box27686_30_gram700_rightRows.map Grid.ofRows
private theorem box27686_30_gram700_right_eq : splitChild? row27686Orientation.signs box27686_30_gram678_right 0 0 1 7 (-108467895340889) true = box27686_30_gram700_right := by decide +kernel

private def box27686_30_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram700_left.bind (run row27686Orientation.signs 6 0x917397404031437197417031))).map Grid.toRows)
private def box27686_30_gram701_run0 : Option (Grid 12) := box27686_30_gram701_run0Rows.map Grid.ofRows
private theorem box27686_30_gram701_run0_eq : (box27686_30_gram700_left.bind (run row27686Orientation.signs 6 0x917397404031437197417031)) = box27686_30_gram701_run0 := by decide +kernel

private theorem box27686_30_gram701_run : box27686_30_gram700_left.bind (run row27686Orientation.signs 6 0x917397404031437197417031) = box27686_30_gram701_run0 :=
  box27686_30_gram701_run0_eq

private def box27686_30_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram701_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram701_left : Option (Grid 12) := box27686_30_gram701_leftRows.map Grid.ofRows
private theorem box27686_30_gram701_left_eq : splitChild? row27686Orientation.signs box27686_30_gram701_run0 0 0 1 10 (130499680364681) false = box27686_30_gram701_left := by decide +kernel

private def box27686_30_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram701_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram701_right : Option (Grid 12) := box27686_30_gram701_rightRows.map Grid.ofRows
private theorem box27686_30_gram701_right_eq : splitChild? row27686Orientation.signs box27686_30_gram701_run0 0 0 1 10 (130499680364681) true = box27686_30_gram701_right := by decide +kernel

private def box27686_30_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram701_left.bind (run row27686Orientation.signs 32 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a09490a3a983a341a490a940a094a983a341a490a09490a3a983a341a490a940a09490a387939740a09490a3a98398739871a341a041a94084a787a3a073a471a371))).map Grid.toRows)
private def box27686_30_gram702_run0 : Option (Grid 12) := box27686_30_gram702_run0Rows.map Grid.ofRows
private theorem box27686_30_gram702_run0_eq : (box27686_30_gram701_left.bind (run row27686Orientation.signs 32 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a09490a3a983a341a490a940a094a983a341a490a09490a3a983a341a490a940a09490a387939740a09490a3a98398739871a341a041a94084a787a3a073a471a371)) = box27686_30_gram702_run0 := by decide +kernel

private def box27686_30_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram702_run0.bind (run row27686Orientation.signs 32 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a094))).map Grid.toRows)
private def box27686_30_gram702_run32 : Option (Grid 12) := box27686_30_gram702_run32Rows.map Grid.ofRows
private theorem box27686_30_gram702_run32_eq : (box27686_30_gram702_run0.bind (run row27686Orientation.signs 32 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a094)) = box27686_30_gram702_run32 := by decide +kernel

private def box27686_30_gram702_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram702_run32.bind (run row27686Orientation.signs 7 0x91a4a09487a390a3a98391738173))).map Grid.toRows)
private def box27686_30_gram702_run64 : Option (Grid 12) := box27686_30_gram702_run64Rows.map Grid.ofRows
private theorem box27686_30_gram702_run64_eq : (box27686_30_gram702_run32.bind (run row27686Orientation.signs 7 0x91a4a09487a390a3a98391738173)) = box27686_30_gram702_run64 := by decide +kernel

private theorem box27686_30_gram702_run : box27686_30_gram701_left.bind (run row27686Orientation.signs 71 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a09490a3a983a341a490a940a094a983a341a490a09490a3a983a341a490a940a09490a387939740a09490a3a98398739871a341a041a94084a787a3a073a471a371) = box27686_30_gram702_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a09490a3a983a341a490a940a094a983a341a490a09490a3a983a341a490a940a09490a387939740a09490a3a98398739871a341a041a94084a787a3a073a471a371 box27686_30_gram702_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a094 box27686_30_gram702_run32_eq (box27686_30_gram702_run64_eq))

private def box27686_30_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram702_run64 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram702_left : Option (Grid 12) := box27686_30_gram702_leftRows.map Grid.ofRows
private theorem box27686_30_gram702_left_eq : splitChild? row27686Orientation.signs box27686_30_gram702_run64 0 0 3 7 (-7520441791939) false = box27686_30_gram702_left := by decide +kernel

private def box27686_30_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram702_run64 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram702_right : Option (Grid 12) := box27686_30_gram702_rightRows.map Grid.ofRows
private theorem box27686_30_gram702_right_eq : splitChild? row27686Orientation.signs box27686_30_gram702_run64 0 0 3 7 (-7520441791939) true = box27686_30_gram702_right := by decide +kernel

private def box27686_30_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram702_left.bind (run row27686Orientation.signs 12 0x93a8a9839873a341a490a940a09487a390a3a983a3714371))).map Grid.toRows)
private def box27686_30_gram703_run0 : Option (Grid 12) := box27686_30_gram703_run0Rows.map Grid.ofRows
private theorem box27686_30_gram703_run0_eq : (box27686_30_gram702_left.bind (run row27686Orientation.signs 12 0x93a8a9839873a341a490a940a09487a390a3a983a3714371)) = box27686_30_gram703_run0 := by decide +kernel

private theorem box27686_30_gram703_run : box27686_30_gram702_left.bind (run row27686Orientation.signs 12 0x93a8a9839873a341a490a940a09487a390a3a983a3714371) = box27686_30_gram703_run0 :=
  box27686_30_gram703_run0_eq

def box27686_30_gram703 : Tree 12 := .close 12 0x93a8a9839873a341a490a940a09487a390a3a983a3714371
private theorem box27686_30_gram703_checked : box27686_30_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram702_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram703_run (by decide +kernel)

private def box27686_30_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram702_right.bind (run row27686Orientation.signs 16 0x40a940a890a4a094a0848493a983807384a18091a3714371a3417031a490a940))).map Grid.toRows)
private def box27686_30_gram704_run0 : Option (Grid 12) := box27686_30_gram704_run0Rows.map Grid.ofRows
private theorem box27686_30_gram704_run0_eq : (box27686_30_gram702_right.bind (run row27686Orientation.signs 16 0x40a940a890a4a094a0848493a983807384a18091a3714371a3417031a490a940)) = box27686_30_gram704_run0 := by decide +kernel

private theorem box27686_30_gram704_run : box27686_30_gram702_right.bind (run row27686Orientation.signs 16 0x40a940a890a4a094a0848493a983807384a18091a3714371a3417031a490a940) = box27686_30_gram704_run0 :=
  box27686_30_gram704_run0_eq

def box27686_30_gram704 : Tree 12 := .close 16 0x40a940a890a4a094a0848493a983807384a18091a3714371a3417031a490a940
private theorem box27686_30_gram704_checked : box27686_30_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram702_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram704_run (by decide +kernel)

def box27686_30_gram702 : Tree 12 := .split 71 0x91a4a09487a390a3a98391738173a341a490a940a09497a387a390a3a983a341a490a940a09490a3a983a341a490a940a09490a3a9838471a341a490a940a09487a390a3a9838173a341a490a09490a3a983a341a490a940a094a983a341a490a09490a3a983a341a490a940a09490a387939740a09490a3a98398739871a341a041a94084a787a3a073a471a371 3 7 (-7520441791939) box27686_30_gram703 box27686_30_gram704
private theorem box27686_30_gram702_checked : box27686_30_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram702_run box27686_30_gram702_left_eq box27686_30_gram702_right_eq box27686_30_gram703_checked box27686_30_gram704_checked

private def box27686_30_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram701_right.bind (run row27686Orientation.signs 13 0xa94098408471a0518793849380735073987187a375a1a471a371))).map Grid.toRows)
private def box27686_30_gram705_run0 : Option (Grid 12) := box27686_30_gram705_run0Rows.map Grid.ofRows
private theorem box27686_30_gram705_run0_eq : (box27686_30_gram701_right.bind (run row27686Orientation.signs 13 0xa94098408471a0518793849380735073987187a375a1a471a371)) = box27686_30_gram705_run0 := by decide +kernel

private theorem box27686_30_gram705_run : box27686_30_gram701_right.bind (run row27686Orientation.signs 13 0xa94098408471a0518793849380735073987187a375a1a471a371) = box27686_30_gram705_run0 :=
  box27686_30_gram705_run0_eq

private def box27686_30_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram705_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram705_left : Option (Grid 12) := box27686_30_gram705_leftRows.map Grid.ofRows
private theorem box27686_30_gram705_left_eq : splitChild? row27686Orientation.signs box27686_30_gram705_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram705_left := by decide +kernel

private def box27686_30_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram705_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram705_right : Option (Grid 12) := box27686_30_gram705_rightRows.map Grid.ofRows
private theorem box27686_30_gram705_right_eq : splitChild? row27686Orientation.signs box27686_30_gram705_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram705_right := by decide +kernel

private def box27686_30_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram705_left.bind (run row27686Orientation.signs 5 0xb398b783987387a38793))).map Grid.toRows)
private def box27686_30_gram706_run0 : Option (Grid 12) := box27686_30_gram706_run0Rows.map Grid.ofRows
private theorem box27686_30_gram706_run0_eq : (box27686_30_gram705_left.bind (run row27686Orientation.signs 5 0xb398b783987387a38793)) = box27686_30_gram706_run0 := by decide +kernel

private theorem box27686_30_gram706_run : box27686_30_gram705_left.bind (run row27686Orientation.signs 5 0xb398b783987387a38793) = box27686_30_gram706_run0 :=
  box27686_30_gram706_run0_eq

private def box27686_30_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram706_run0 0 0 1 7 (-114081575582838) false).map Grid.toRows)
private def box27686_30_gram706_left : Option (Grid 12) := box27686_30_gram706_leftRows.map Grid.ofRows
private theorem box27686_30_gram706_left_eq : splitChild? row27686Orientation.signs box27686_30_gram706_run0 0 0 1 7 (-114081575582838) false = box27686_30_gram706_left := by decide +kernel

private def box27686_30_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram706_run0 0 0 1 7 (-114081575582838) true).map Grid.toRows)
private def box27686_30_gram706_right : Option (Grid 12) := box27686_30_gram706_rightRows.map Grid.ofRows
private theorem box27686_30_gram706_right_eq : splitChild? row27686Orientation.signs box27686_30_gram706_run0 0 0 1 7 (-114081575582838) true = box27686_30_gram706_right := by decide +kernel

private def box27686_30_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram706_left.bind (run row27686Orientation.signs 20 0xa083a0738091a341a490a370914040a8a094917497a390a380a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram707_run0 : Option (Grid 12) := box27686_30_gram707_run0Rows.map Grid.ofRows
private theorem box27686_30_gram707_run0_eq : (box27686_30_gram706_left.bind (run row27686Orientation.signs 20 0xa083a0738091a341a490a370914040a8a094917497a390a380a38493a983a073a471a37143717031)) = box27686_30_gram707_run0 := by decide +kernel

private theorem box27686_30_gram707_run : box27686_30_gram706_left.bind (run row27686Orientation.signs 20 0xa083a0738091a341a490a370914040a8a094917497a390a380a38493a983a073a471a37143717031) = box27686_30_gram707_run0 :=
  box27686_30_gram707_run0_eq

def box27686_30_gram707 : Tree 12 := .close 20 0xa083a0738091a341a490a370914040a8a094917497a390a380a38493a983a073a471a37143717031
private theorem box27686_30_gram707_checked : box27686_30_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram707_run (by decide +kernel)

private def box27686_30_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram706_right.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b573957385739571847154715371b794917497a387a38493a98375a1a471a3714371))).map Grid.toRows)
private def box27686_30_gram708_run0 : Option (Grid 12) := box27686_30_gram708_run0Rows.map Grid.ofRows
private theorem box27686_30_gram708_run0_eq : (box27686_30_gram706_right.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b573957385739571847154715371b794917497a387a38493a98375a1a471a3714371)) = box27686_30_gram708_run0 := by decide +kernel

private theorem box27686_30_gram708_run : box27686_30_gram706_right.bind (run row27686Orientation.signs 22 0x85b995b8b59885a49873b573957385739571847154715371b794917497a387a38493a98375a1a471a3714371) = box27686_30_gram708_run0 :=
  box27686_30_gram708_run0_eq

def box27686_30_gram708 : Tree 12 := .close 22 0x85b995b8b59885a49873b573957385739571847154715371b794917497a387a38493a98375a1a471a3714371
private theorem box27686_30_gram708_checked : box27686_30_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram708_run (by decide +kernel)

def box27686_30_gram706 : Tree 12 := .split 5 0xb398b783987387a38793 1 7 (-114081575582838) box27686_30_gram707 box27686_30_gram708
private theorem box27686_30_gram706_checked : box27686_30_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram705_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram706_run box27686_30_gram706_left_eq box27686_30_gram706_right_eq box27686_30_gram707_checked box27686_30_gram708_checked

private def box27686_30_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram705_right.bind (run row27686Orientation.signs 32 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573b7a8b783ba81b3a9b198b1938173a940b3988793987391739073974097a387a3a98398735273a0739073a34140313270974097a3a9839073a371537143717031))).map Grid.toRows)
private def box27686_30_gram709_run0 : Option (Grid 12) := box27686_30_gram709_run0Rows.map Grid.ofRows
private theorem box27686_30_gram709_run0_eq : (box27686_30_gram705_right.bind (run row27686Orientation.signs 32 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573b7a8b783ba81b3a9b198b1938173a940b3988793987391739073974097a387a3a98398735273a0739073a34140313270974097a3a9839073a371537143717031)) = box27686_30_gram709_run0 := by decide +kernel

private def box27686_30_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram709_run0.bind (run row27686Orientation.signs 31 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573))).map Grid.toRows)
private def box27686_30_gram709_run32 : Option (Grid 12) := box27686_30_gram709_run32Rows.map Grid.ofRows
private theorem box27686_30_gram709_run32_eq : (box27686_30_gram709_run0.bind (run row27686Orientation.signs 31 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573)) = box27686_30_gram709_run32 := by decide +kernel

private theorem box27686_30_gram709_run : box27686_30_gram705_right.bind (run row27686Orientation.signs 63 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573b7a8b783ba81b3a9b198b1938173a940b3988793987391739073974097a387a3a98398735273a0739073a34140313270974097a3a9839073a371537143717031) = box27686_30_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573b7a8b783ba81b3a9b198b1938173a940b3988793987391739073974097a387a3a98398735273a0739073a34140313270974097a3a9839073a371537143717031 box27686_30_gram709_run0_eq (box27686_30_gram709_run32_eq)

def box27686_30_gram709 : Tree 12 := .close 63 0x53b25372b562b3a852b6b265ba93b573b273b732a9b8b7a8b3a8ba9852b6b375b265ba93b793b573b273b732b7a852b6b375b265ba73b573b732b265b573b7a8b783ba81b3a9b198b1938173a940b3988793987391739073974097a387a3a98398735273a0739073a34140313270974097a3a9839073a371537143717031
private theorem box27686_30_gram709_checked : box27686_30_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram709_run (by decide +kernel)

def box27686_30_gram705 : Tree 12 := .split 13 0xa94098408471a0518793849380735073987187a375a1a471a371 3 7 (-7520441791939) box27686_30_gram706 box27686_30_gram709
private theorem box27686_30_gram705_checked : box27686_30_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram705_run box27686_30_gram705_left_eq box27686_30_gram705_right_eq box27686_30_gram706_checked box27686_30_gram709_checked

def box27686_30_gram701 : Tree 12 := .split 6 0x917397404031437197417031 1 10 (130499680364681) box27686_30_gram702 box27686_30_gram705
private theorem box27686_30_gram701_checked : box27686_30_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram701_run box27686_30_gram701_left_eq box27686_30_gram701_right_eq box27686_30_gram702_checked box27686_30_gram705_checked

private def box27686_30_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram700_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031))).map Grid.toRows)
private def box27686_30_gram710_run0 : Option (Grid 12) := box27686_30_gram710_run0Rows.map Grid.ofRows
private theorem box27686_30_gram710_run0_eq : (box27686_30_gram700_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031)) = box27686_30_gram710_run0 := by decide +kernel

private theorem box27686_30_gram710_run : box27686_30_gram700_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031) = box27686_30_gram710_run0 :=
  box27686_30_gram710_run0_eq

private def box27686_30_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram710_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram710_left : Option (Grid 12) := box27686_30_gram710_leftRows.map Grid.ofRows
private theorem box27686_30_gram710_left_eq : splitChild? row27686Orientation.signs box27686_30_gram710_run0 0 0 1 10 (130499680364681) false = box27686_30_gram710_left := by decide +kernel

private def box27686_30_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram710_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram710_right : Option (Grid 12) := box27686_30_gram710_rightRows.map Grid.ofRows
private theorem box27686_30_gram710_right_eq : splitChild? row27686Orientation.signs box27686_30_gram710_run0 0 0 1 10 (130499680364681) true = box27686_30_gram710_right := by decide +kernel

private def box27686_30_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram710_left.bind (run row27686Orientation.signs 24 0x87939873974097a390a3a98370515031a940984098108073507384715371a34184a787a387a175a1a471a371a341a041))).map Grid.toRows)
private def box27686_30_gram711_run0 : Option (Grid 12) := box27686_30_gram711_run0Rows.map Grid.ofRows
private theorem box27686_30_gram711_run0_eq : (box27686_30_gram710_left.bind (run row27686Orientation.signs 24 0x87939873974097a390a3a98370515031a940984098108073507384715371a34184a787a387a175a1a471a371a341a041)) = box27686_30_gram711_run0 := by decide +kernel

private theorem box27686_30_gram711_run : box27686_30_gram710_left.bind (run row27686Orientation.signs 24 0x87939873974097a390a3a98370515031a940984098108073507384715371a34184a787a387a175a1a471a371a341a041) = box27686_30_gram711_run0 :=
  box27686_30_gram711_run0_eq

private def box27686_30_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram711_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram711_left : Option (Grid 12) := box27686_30_gram711_leftRows.map Grid.ofRows
private theorem box27686_30_gram711_left_eq : splitChild? row27686Orientation.signs box27686_30_gram711_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram711_left := by decide +kernel

private def box27686_30_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram711_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram711_right : Option (Grid 12) := box27686_30_gram711_rightRows.map Grid.ofRows
private theorem box27686_30_gram711_right_eq : splitChild? row27686Orientation.signs box27686_30_gram711_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram711_right := by decide +kernel

private def box27686_30_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram711_left.bind (run row27686Orientation.signs 32 0xb562b281b175b265b5738273b732b7a8b1a5b265b573527381732173ba81b7813270b398b198b79491748793b19397839873917381739740b39897a387a39873a37153717031))).map Grid.toRows)
private def box27686_30_gram712_run0 : Option (Grid 12) := box27686_30_gram712_run0Rows.map Grid.ofRows
private theorem box27686_30_gram712_run0_eq : (box27686_30_gram711_left.bind (run row27686Orientation.signs 32 0xb562b281b175b265b5738273b732b7a8b1a5b265b573527381732173ba81b7813270b398b198b79491748793b19397839873917381739740b39897a387a39873a37153717031)) = box27686_30_gram712_run0 := by decide +kernel

private def box27686_30_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram712_run0.bind (run row27686Orientation.signs 3 0xb562b281b175))).map Grid.toRows)
private def box27686_30_gram712_run32 : Option (Grid 12) := box27686_30_gram712_run32Rows.map Grid.ofRows
private theorem box27686_30_gram712_run32_eq : (box27686_30_gram712_run0.bind (run row27686Orientation.signs 3 0xb562b281b175)) = box27686_30_gram712_run32 := by decide +kernel

private theorem box27686_30_gram712_run : box27686_30_gram711_left.bind (run row27686Orientation.signs 35 0xb562b281b175b265b5738273b732b7a8b1a5b265b573527381732173ba81b7813270b398b198b79491748793b19397839873917381739740b39897a387a39873a37153717031) = box27686_30_gram712_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb562b281b175b265b5738273b732b7a8b1a5b265b573527381732173ba81b7813270b398b198b79491748793b19397839873917381739740b39897a387a39873a37153717031 box27686_30_gram712_run0_eq (box27686_30_gram712_run32_eq)

def box27686_30_gram712 : Tree 12 := .close 35 0xb562b281b175b265b5738273b732b7a8b1a5b265b573527381732173ba81b7813270b398b198b79491748793b19397839873917381739740b39897a387a39873a37153717031
private theorem box27686_30_gram712_checked : box27686_30_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram712_run (by decide +kernel)

private def box27686_30_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram711_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740b398b198b794917498a387a3b193a98397839873527391738173217384718741a34140313270a940b398917497a387a390a38493a9838173a073a37143717031))).map Grid.toRows)
private def box27686_30_gram713_run0 : Option (Grid 12) := box27686_30_gram713_run0Rows.map Grid.ofRows
private theorem box27686_30_gram713_run0_eq : (box27686_30_gram711_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740b398b198b794917498a387a3b193a98397839873527391738173217384718741a34140313270a940b398917497a387a390a38493a9838173a073a37143717031)) = box27686_30_gram713_run0 := by decide +kernel

private def box27686_30_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram713_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740))).map Grid.toRows)
private def box27686_30_gram713_run32 : Option (Grid 12) := box27686_30_gram713_run32Rows.map Grid.ofRows
private theorem box27686_30_gram713_run32_eq : (box27686_30_gram713_run0.bind (run row27686Orientation.signs 24 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740)) = box27686_30_gram713_run32 := by decide +kernel

private theorem box27686_30_gram713_run : box27686_30_gram711_right.bind (run row27686Orientation.signs 56 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740b398b198b794917498a387a3b193a98397839873527391738173217384718741a34140313270a940b398917497a387a390a38493a9838173a073a37143717031) = box27686_30_gram713_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740b398b198b794917498a387a3b193a98397839873527391738173217384718741a34140313270a940b398917497a387a390a38493a9838173a073a37143717031 box27686_30_gram713_run0_eq (box27686_30_gram713_run32_eq)

def box27686_30_gram713 : Tree 12 := .close 56 0xb265b573b273b753b562b352b732b281b7a8b398b198b1a5b2659174879397839873b57382738173ba81b78187419740b398b198b794917498a387a3b193a98397839873527391738173217384718741a34140313270a940b398917497a387a390a38493a9838173a073a37143717031
private theorem box27686_30_gram713_checked : box27686_30_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram713_run (by decide +kernel)

def box27686_30_gram711 : Tree 12 := .split 24 0x87939873974097a390a3a98370515031a940984098108073507384715371a34184a787a387a175a1a471a371a341a041 3 7 (-7520441791939) box27686_30_gram712 box27686_30_gram713
private theorem box27686_30_gram711_checked : box27686_30_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram710_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram711_run box27686_30_gram711_left_eq box27686_30_gram711_right_eq box27686_30_gram712_checked box27686_30_gram713_checked

private def box27686_30_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram710_right.bind (run row27686Orientation.signs 12 0x503198a384715371a94084a787a387a175a1a471a371a041))).map Grid.toRows)
private def box27686_30_gram714_run0 : Option (Grid 12) := box27686_30_gram714_run0Rows.map Grid.ofRows
private theorem box27686_30_gram714_run0_eq : (box27686_30_gram710_right.bind (run row27686Orientation.signs 12 0x503198a384715371a94084a787a387a175a1a471a371a041)) = box27686_30_gram714_run0 := by decide +kernel

private theorem box27686_30_gram714_run : box27686_30_gram710_right.bind (run row27686Orientation.signs 12 0x503198a384715371a94084a787a387a175a1a471a371a041) = box27686_30_gram714_run0 :=
  box27686_30_gram714_run0_eq

private def box27686_30_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram714_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram714_left : Option (Grid 12) := box27686_30_gram714_leftRows.map Grid.ofRows
private theorem box27686_30_gram714_left_eq : splitChild? row27686Orientation.signs box27686_30_gram714_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram714_left := by decide +kernel

private def box27686_30_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram714_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram714_right : Option (Grid 12) := box27686_30_gram714_rightRows.map Grid.ofRows
private theorem box27686_30_gram714_right_eq : splitChild? row27686Orientation.signs box27686_30_gram714_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram714_right := by decide +kernel

private def box27686_30_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram714_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a94098408493a0738073537143717031))).map Grid.toRows)
private def box27686_30_gram715_run0 : Option (Grid 12) := box27686_30_gram715_run0Rows.map Grid.ofRows
private theorem box27686_30_gram715_run0_eq : (box27686_30_gram714_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a94098408493a0738073537143717031)) = box27686_30_gram715_run0 := by decide +kernel

private theorem box27686_30_gram715_run : box27686_30_gram714_left.bind (run row27686Orientation.signs 14 0x632060525273503140313270a94098408493a0738073537143717031) = box27686_30_gram715_run0 :=
  box27686_30_gram715_run0_eq

private def box27686_30_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram715_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram715_left : Option (Grid 12) := box27686_30_gram715_leftRows.map Grid.ofRows
private theorem box27686_30_gram715_left_eq : splitChild? row27686Orientation.signs box27686_30_gram715_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram715_left := by decide +kernel

private def box27686_30_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram715_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram715_right : Option (Grid 12) := box27686_30_gram715_rightRows.map Grid.ofRows
private theorem box27686_30_gram715_right_eq : splitChild? row27686Orientation.signs box27686_30_gram715_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram715_right := by decide +kernel

private def box27686_30_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram715_left.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a2738273527381732173a6536352957153718741403192a096703270a940974084a7a67597a387a390a38493a983a2735273a07376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram716_run0 : Option (Grid 12) := box27686_30_gram716_run0Rows.map Grid.ofRows
private theorem box27686_30_gram716_run0_eq : (box27686_30_gram715_left.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a2738273527381732173a6536352957153718741403192a096703270a940974084a7a67597a387a390a38493a983a2735273a07376539143635275a1a471a3716371537143717031)) = box27686_30_gram716_run0 := by decide +kernel

private def box27686_30_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram716_run0.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a273827352738173))).map Grid.toRows)
private def box27686_30_gram716_run32 : Option (Grid 12) := box27686_30_gram716_run32Rows.map Grid.ofRows
private theorem box27686_30_gram716_run32_eq : (box27686_30_gram716_run0.bind (run row27686Orientation.signs 32 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a273827352738173)) = box27686_30_gram716_run32 := by decide +kernel

private def box27686_30_gram716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram716_run32.bind (run row27686Orientation.signs 6 0x52b6b596b586b265b2a3ba83))).map Grid.toRows)
private def box27686_30_gram716_run64 : Option (Grid 12) := box27686_30_gram716_run64Rows.map Grid.ofRows
private theorem box27686_30_gram716_run64_eq : (box27686_30_gram716_run32.bind (run row27686Orientation.signs 6 0x52b6b596b586b265b2a3ba83)) = box27686_30_gram716_run64 := by decide +kernel

private theorem box27686_30_gram716_run : box27686_30_gram715_left.bind (run row27686Orientation.signs 70 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a2738273527381732173a6536352957153718741403192a096703270a940974084a7a67597a387a390a38493a983a2735273a07376539143635275a1a471a3716371537143717031) = box27686_30_gram716_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a2738273527381732173a6536352957153718741403192a096703270a940974084a7a67597a387a390a38493a983a2735273a07376539143635275a1a471a3716371537143717031 box27686_30_gram716_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a273827352738173 box27686_30_gram716_run32_eq (box27686_30_gram716_run64_eq))

def box27686_30_gram716 : Tree 12 := .close 70 0x52b6b596b586b265b2a3ba839683b5739573b7929562965263529571857196218621632192a0a940974086b9b3a9b398529696a561a5b79496a392a38793978398739573a2738273527381732173a6536352957153718741403192a096703270a940974084a7a67597a387a390a38493a983a2735273a07376539143635275a1a471a3716371537143717031
private theorem box27686_30_gram716_checked : box27686_30_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram716_run (by decide +kernel)

private def box27686_30_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram715_right.bind (run row27686Orientation.signs 32 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610b39861a592a387939873a27382735273917381732173a65363526052537187415031403132709740b79497a387a390a38493a983527375a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram717_run0 : Option (Grid 12) := box27686_30_gram717_run0Rows.map Grid.ofRows
private theorem box27686_30_gram717_run0_eq : (box27686_30_gram715_right.bind (run row27686Orientation.signs 32 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610b39861a592a387939873a27382735273917381732173a65363526052537187415031403132709740b79497a387a390a38493a983527375a1a371537143717031)) = box27686_30_gram717_run0 := by decide +kernel

private def box27686_30_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram717_run0.bind (run row27686Orientation.signs 18 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610))).map Grid.toRows)
private def box27686_30_gram717_run32 : Option (Grid 12) := box27686_30_gram717_run32Rows.map Grid.ofRows
private theorem box27686_30_gram717_run32_eq : (box27686_30_gram717_run0.bind (run row27686Orientation.signs 18 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610)) = box27686_30_gram717_run32 := by decide +kernel

private theorem box27686_30_gram717_run : box27686_30_gram715_right.bind (run row27686Orientation.signs 50 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610b39861a592a387939873a27382735273917381732173a65363526052537187415031403132709740b79497a387a390a38493a983527375a1a371537143717031) = box27686_30_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610b39861a592a387939873a27382735273917381732173a65363526052537187415031403132709740b79497a387a390a38493a983527375a1a371537143717031 box27686_30_gram717_run0_eq (box27686_30_gram717_run32_eq)

def box27686_30_gram717 : Tree 12 := .close 50 0x85b9b59898b695b698739673b57395738573b79276926352763285718621632197409610b39861a592a387939873a27382735273917381732173a65363526052537187415031403132709740b79497a387a390a38493a983527375a1a371537143717031
private theorem box27686_30_gram717_checked : box27686_30_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram717_run (by decide +kernel)

def box27686_30_gram715 : Tree 12 := .split 14 0x632060525273503140313270a94098408493a0738073537143717031 1 7 (-102854215098940) box27686_30_gram716 box27686_30_gram717
private theorem box27686_30_gram715_checked : box27686_30_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram715_run box27686_30_gram715_left_eq box27686_30_gram715_right_eq box27686_30_gram716_checked box27686_30_gram717_checked

private def box27686_30_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram714_right.bind (run row27686Orientation.signs 25 0xb7836320b398879398736052a940974097a387a390a35273a0737653a3414031327098408493a9838073a371537143717031))).map Grid.toRows)
private def box27686_30_gram718_run0 : Option (Grid 12) := box27686_30_gram718_run0Rows.map Grid.ofRows
private theorem box27686_30_gram718_run0_eq : (box27686_30_gram714_right.bind (run row27686Orientation.signs 25 0xb7836320b398879398736052a940974097a387a390a35273a0737653a3414031327098408493a9838073a371537143717031)) = box27686_30_gram718_run0 := by decide +kernel

private theorem box27686_30_gram718_run : box27686_30_gram714_right.bind (run row27686Orientation.signs 25 0xb7836320b398879398736052a940974097a387a390a35273a0737653a3414031327098408493a9838073a371537143717031) = box27686_30_gram718_run0 :=
  box27686_30_gram718_run0_eq

private def box27686_30_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram718_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram718_left : Option (Grid 12) := box27686_30_gram718_leftRows.map Grid.ofRows
private theorem box27686_30_gram718_left_eq : splitChild? row27686Orientation.signs box27686_30_gram718_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram718_left := by decide +kernel

private def box27686_30_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram718_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram718_right : Option (Grid 12) := box27686_30_gram718_rightRows.map Grid.ofRows
private theorem box27686_30_gram718_right_eq : splitChild? row27686Orientation.signs box27686_30_gram718_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram718_right := by decide +kernel

private def box27686_30_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram718_left.bind (run row27686Orientation.signs 32 0x85b995b8b59895b698739673b573857376926352957185715371874192a096703270a9409740b794917497a387a392a390a38493a983a27352738173a0737653607275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram719_run0 : Option (Grid 12) := box27686_30_gram719_run0Rows.map Grid.ofRows
private theorem box27686_30_gram719_run0_eq : (box27686_30_gram718_left.bind (run row27686Orientation.signs 32 0x85b995b8b59895b698739673b573857376926352957185715371874192a096703270a9409740b794917497a387a392a390a38493a983a27352738173a0737653607275a1a471a3716371537143717031)) = box27686_30_gram719_run0 := by decide +kernel

private def box27686_30_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram719_run0.bind (run row27686Orientation.signs 8 0x85b995b8b59895b698739673b5738573))).map Grid.toRows)
private def box27686_30_gram719_run32 : Option (Grid 12) := box27686_30_gram719_run32Rows.map Grid.ofRows
private theorem box27686_30_gram719_run32_eq : (box27686_30_gram719_run0.bind (run row27686Orientation.signs 8 0x85b995b8b59895b698739673b5738573)) = box27686_30_gram719_run32 := by decide +kernel

private theorem box27686_30_gram719_run : box27686_30_gram718_left.bind (run row27686Orientation.signs 40 0x85b995b8b59895b698739673b573857376926352957185715371874192a096703270a9409740b794917497a387a392a390a38493a983a27352738173a0737653607275a1a471a3716371537143717031) = box27686_30_gram719_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x85b995b8b59895b698739673b573857376926352957185715371874192a096703270a9409740b794917497a387a392a390a38493a983a27352738173a0737653607275a1a471a3716371537143717031 box27686_30_gram719_run0_eq (box27686_30_gram719_run32_eq)

def box27686_30_gram719 : Tree 12 := .close 40 0x85b995b8b59895b698739673b573857376926352957185715371874192a096703270a9409740b794917497a387a392a390a38493a983a27352738173a0737653607275a1a471a3716371537143717031
private theorem box27686_30_gram719_checked : box27686_30_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram719_run (by decide +kernel)

private def box27686_30_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram718_right.bind (run row27686Orientation.signs 32 0x98b686b598739673b5738573b79276928621632192a09670a9409740b39861a5b26592a39873b573a2738273527381732173a6536352605285715031403132709740b79497a387a3a983527375a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram720_run0 : Option (Grid 12) := box27686_30_gram720_run0Rows.map Grid.ofRows
private theorem box27686_30_gram720_run0_eq : (box27686_30_gram718_right.bind (run row27686Orientation.signs 32 0x98b686b598739673b5738573b79276928621632192a09670a9409740b39861a5b26592a39873b573a2738273527381732173a6536352605285715031403132709740b79497a387a3a983527375a1a371537143717031)) = box27686_30_gram720_run0 := by decide +kernel

private def box27686_30_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram720_run0.bind (run row27686Orientation.signs 11 0x98b686b598739673b5738573b79276928621632192a0))).map Grid.toRows)
private def box27686_30_gram720_run32 : Option (Grid 12) := box27686_30_gram720_run32Rows.map Grid.ofRows
private theorem box27686_30_gram720_run32_eq : (box27686_30_gram720_run0.bind (run row27686Orientation.signs 11 0x98b686b598739673b5738573b79276928621632192a0)) = box27686_30_gram720_run32 := by decide +kernel

private theorem box27686_30_gram720_run : box27686_30_gram718_right.bind (run row27686Orientation.signs 43 0x98b686b598739673b5738573b79276928621632192a09670a9409740b39861a5b26592a39873b573a2738273527381732173a6536352605285715031403132709740b79497a387a3a983527375a1a371537143717031) = box27686_30_gram720_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b686b598739673b5738573b79276928621632192a09670a9409740b39861a5b26592a39873b573a2738273527381732173a6536352605285715031403132709740b79497a387a3a983527375a1a371537143717031 box27686_30_gram720_run0_eq (box27686_30_gram720_run32_eq)

def box27686_30_gram720 : Tree 12 := .close 43 0x98b686b598739673b5738573b79276928621632192a09670a9409740b39861a5b26592a39873b573a2738273527381732173a6536352605285715031403132709740b79497a387a3a983527375a1a371537143717031
private theorem box27686_30_gram720_checked : box27686_30_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram720_run (by decide +kernel)

def box27686_30_gram718 : Tree 12 := .split 25 0xb7836320b398879398736052a940974097a387a390a35273a0737653a3414031327098408493a9838073a371537143717031 1 7 (-102854215098940) box27686_30_gram719 box27686_30_gram720
private theorem box27686_30_gram718_checked : box27686_30_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram718_run box27686_30_gram718_left_eq box27686_30_gram718_right_eq box27686_30_gram719_checked box27686_30_gram720_checked

def box27686_30_gram714 : Tree 12 := .split 12 0x503198a384715371a94084a787a387a175a1a471a371a041 3 7 (-7520441791939) box27686_30_gram715 box27686_30_gram718
private theorem box27686_30_gram714_checked : box27686_30_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram710_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram714_run box27686_30_gram714_left_eq box27686_30_gram714_right_eq box27686_30_gram715_checked box27686_30_gram718_checked

def box27686_30_gram710 : Tree 12 := .split 5 0x4031a073a47143717031 1 10 (130499680364681) box27686_30_gram711 box27686_30_gram714
private theorem box27686_30_gram710_checked : box27686_30_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram710_run box27686_30_gram710_left_eq box27686_30_gram710_right_eq box27686_30_gram711_checked box27686_30_gram714_checked

def box27686_30_gram700 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram701 box27686_30_gram710
theorem box27686_30_gram700_checked : box27686_30_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram700_run box27686_30_gram700_left_eq box27686_30_gram700_right_eq box27686_30_gram701_checked box27686_30_gram710_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
