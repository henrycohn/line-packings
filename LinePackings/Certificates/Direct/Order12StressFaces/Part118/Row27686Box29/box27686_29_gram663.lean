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
private theorem box27686_29_gram663_run : box27686_29_gram662_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram662_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram662_left

private def box27686_29_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram662_left 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram663_left : Option (Grid 12) := box27686_29_gram663_leftRows.map Grid.ofRows
private theorem box27686_29_gram663_left_eq : splitChild? row27686Orientation.signs box27686_29_gram662_left 0 0 1 7 (-108078129635757) false = box27686_29_gram663_left := by decide +kernel

private def box27686_29_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram662_left 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram663_right : Option (Grid 12) := box27686_29_gram663_rightRows.map Grid.ofRows
private theorem box27686_29_gram663_right_eq : splitChild? row27686Orientation.signs box27686_29_gram662_left 0 0 1 7 (-108078129635757) true = box27686_29_gram663_right := by decide +kernel

private def box27686_29_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram663_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_29_gram664_run0 : Option (Grid 12) := box27686_29_gram664_run0Rows.map Grid.ofRows
private theorem box27686_29_gram664_run0_eq : (box27686_29_gram663_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031)) = box27686_29_gram664_run0 := by decide +kernel

private theorem box27686_29_gram664_run : box27686_29_gram663_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031) = box27686_29_gram664_run0 :=
  box27686_29_gram664_run0_eq

private def box27686_29_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram664_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram664_left : Option (Grid 12) := box27686_29_gram664_leftRows.map Grid.ofRows
private theorem box27686_29_gram664_left_eq : splitChild? row27686Orientation.signs box27686_29_gram664_run0 0 0 1 10 (130234901195555) false = box27686_29_gram664_left := by decide +kernel

private def box27686_29_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram664_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram664_right : Option (Grid 12) := box27686_29_gram664_rightRows.map Grid.ofRows
private theorem box27686_29_gram664_right_eq : splitChild? row27686Orientation.signs box27686_29_gram664_run0 0 0 1 10 (130234901195555) true = box27686_29_gram664_right := by decide +kernel

private def box27686_29_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram664_left.bind (run row27686Orientation.signs 32 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270a9409740b198917497a387a390a3b193a9839873a341a041a490a940b39887a390a38793a98398735371a341a041a94098409740914087a380a375a1a471a371))).map Grid.toRows)
private def box27686_29_gram665_run0 : Option (Grid 12) := box27686_29_gram665_run0Rows.map Grid.ofRows
private theorem box27686_29_gram665_run0_eq : (box27686_29_gram664_left.bind (run row27686Orientation.signs 32 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270a9409740b198917497a387a390a3b193a9839873a341a041a490a940b39887a390a38793a98398735371a341a041a94098409740914087a380a375a1a471a371)) = box27686_29_gram665_run0 := by decide +kernel

private def box27686_29_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram665_run0.bind (run row27686Orientation.signs 32 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270))).map Grid.toRows)
private def box27686_29_gram665_run32 : Option (Grid 12) := box27686_29_gram665_run32Rows.map Grid.ofRows
private theorem box27686_29_gram665_run32_eq : (box27686_29_gram665_run0.bind (run row27686Orientation.signs 32 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270)) = box27686_29_gram665_run32 := by decide +kernel

private def box27686_29_gram665_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram665_run32.bind (run row27686Orientation.signs 9 0xb753b732b3a8ba98b375b265ba939873b573))).map Grid.toRows)
private def box27686_29_gram665_run64 : Option (Grid 12) := box27686_29_gram665_run64Rows.map Grid.ofRows
private theorem box27686_29_gram665_run64_eq : (box27686_29_gram665_run32.bind (run row27686Orientation.signs 9 0xb753b732b3a8ba98b375b265ba939873b573)) = box27686_29_gram665_run64 := by decide +kernel

private theorem box27686_29_gram665_run : box27686_29_gram664_left.bind (run row27686Orientation.signs 73 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270a9409740b198917497a387a390a3b193a9839873a341a041a490a940b39887a390a38793a98398735371a341a041a94098409740914087a380a375a1a471a371) = box27686_29_gram665_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270a9409740b198917497a387a390a3b193a9839873a341a041a490a940b39887a390a38793a98398735371a341a041a94098409740914087a380a375a1a471a371 box27686_29_gram665_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270 box27686_29_gram665_run32_eq (box27686_29_gram665_run64_eq))

def box27686_29_gram665 : Tree 12 := .close 73 0xb753b732b3a8ba98b375b265ba939873b573b732a341a490a940b375b26587a390a3a983b573b732a341a041a490b3a9b7a8b26590a3a983b573ba81b781b3a9b7a8b19852738173ba81a341a041a4903270a9409740b198917497a387a390a3b193a9839873a341a041a490a940b39887a390a38793a98398735371a341a041a94098409740914087a380a375a1a471a371
private theorem box27686_29_gram665_checked : box27686_29_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram665_run (by decide +kernel)

private def box27686_29_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram664_right.bind (run row27686Orientation.signs 14 0x974087a390a38793a983a341a041a940984080a375a1a471a341a041))).map Grid.toRows)
private def box27686_29_gram666_run0 : Option (Grid 12) := box27686_29_gram666_run0Rows.map Grid.ofRows
private theorem box27686_29_gram666_run0_eq : (box27686_29_gram664_right.bind (run row27686Orientation.signs 14 0x974087a390a38793a983a341a041a940984080a375a1a471a341a041)) = box27686_29_gram666_run0 := by decide +kernel

private theorem box27686_29_gram666_run : box27686_29_gram664_right.bind (run row27686Orientation.signs 14 0x974087a390a38793a983a341a041a940984080a375a1a471a341a041) = box27686_29_gram666_run0 :=
  box27686_29_gram666_run0_eq

private def box27686_29_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram666_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram666_left : Option (Grid 12) := box27686_29_gram666_leftRows.map Grid.ofRows
private theorem box27686_29_gram666_left_eq : splitChild? row27686Orientation.signs box27686_29_gram666_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram666_left := by decide +kernel

private def box27686_29_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram666_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram666_right : Option (Grid 12) := box27686_29_gram666_rightRows.map Grid.ofRows
private theorem box27686_29_gram666_right_eq : splitChild? row27686Orientation.signs box27686_29_gram666_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram666_right := by decide +kernel

private def box27686_29_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram666_left.bind (run row27686Orientation.signs 32 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b39898735273a051a04150314031327087a390a387935073a371537143717031))).map Grid.toRows)
private def box27686_29_gram667_run0 : Option (Grid 12) := box27686_29_gram667_run0Rows.map Grid.ofRows
private theorem box27686_29_gram667_run0_eq : (box27686_29_gram666_left.bind (run row27686Orientation.signs 32 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b39898735273a051a04150314031327087a390a387935073a371537143717031)) = box27686_29_gram667_run0 := by decide +kernel

private def box27686_29_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram667_run0.bind (run row27686Orientation.signs 24 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3))).map Grid.toRows)
private def box27686_29_gram667_run32 : Option (Grid 12) := box27686_29_gram667_run32Rows.map Grid.ofRows
private theorem box27686_29_gram667_run32_eq : (box27686_29_gram667_run0.bind (run row27686Orientation.signs 24 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3)) = box27686_29_gram667_run32 := by decide +kernel

private theorem box27686_29_gram667_run : box27686_29_gram666_left.bind (run row27686Orientation.signs 56 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b39898735273a051a04150314031327087a390a387935073a371537143717031) = box27686_29_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b39898735273a051a04150314031327087a390a387935073a371537143717031 box27686_29_gram667_run0_eq (box27686_29_gram667_run32_eq)

def box27686_29_gram667 : Tree 12 := .close 56 0xb3a8b37575b3b7a3ba93b793b3a9a9b8a3b8ba98b375ba93b793b573b732a940b375b265b5739073b732b7a8b26597a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b39898735273a051a04150314031327087a390a387935073a371537143717031
private theorem box27686_29_gram667_checked : box27686_29_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram667_run (by decide +kernel)

private def box27686_29_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram666_right.bind (run row27686Orientation.signs 32 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39892a387939873a2735273917390733270974097a387a3a9839873a0739073a37153717031))).map Grid.toRows)
private def box27686_29_gram668_run0 : Option (Grid 12) := box27686_29_gram668_run0Rows.map Grid.ofRows
private theorem box27686_29_gram668_run0_eq : (box27686_29_gram666_right.bind (run row27686Orientation.signs 32 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39892a387939873a2735273917390733270974097a387a3a9839873a0739073a37153717031)) = box27686_29_gram668_run0 := by decide +kernel

private def box27686_29_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram668_run0.bind (run row27686Orientation.signs 22 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792))).map Grid.toRows)
private def box27686_29_gram668_run32 : Option (Grid 12) := box27686_29_gram668_run32Rows.map Grid.ofRows
private theorem box27686_29_gram668_run32_eq : (box27686_29_gram668_run0.bind (run row27686Orientation.signs 22 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792)) = box27686_29_gram668_run32 := by decide +kernel

private theorem box27686_29_gram668_run : box27686_29_gram666_right.bind (run row27686Orientation.signs 54 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39892a387939873a2735273917390733270974097a387a3a9839873a0739073a37153717031) = box27686_29_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39892a387939873a2735273917390733270974097a387a3a9839873a0739073a37153717031 box27686_29_gram668_run0_eq (box27686_29_gram668_run32_eq)

def box27686_29_gram668 : Tree 12 := .close 54 0xba83ba73a3b9a3b8b3a8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b375b732b265b573b792b265b573b792b265b573b7a8ba81b781b198b193817392a0a940b39892a387939873a2735273917390733270974097a387a3a9839873a0739073a37153717031
private theorem box27686_29_gram668_checked : box27686_29_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram666_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram668_run (by decide +kernel)

def box27686_29_gram666 : Tree 12 := .split 14 0x974087a390a38793a983a341a041a940984080a375a1a471a341a041 3 7 (-19732024956193) box27686_29_gram667 box27686_29_gram668
private theorem box27686_29_gram666_checked : box27686_29_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram664_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram666_run box27686_29_gram666_left_eq box27686_29_gram666_right_eq box27686_29_gram667_checked box27686_29_gram668_checked

def box27686_29_gram664 : Tree 12 := .split 14 0x849380739871847184314031974087a3a073a471a371437197417031 1 10 (130234901195555) box27686_29_gram665 box27686_29_gram666
private theorem box27686_29_gram664_checked : box27686_29_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram664_run box27686_29_gram664_left_eq box27686_29_gram664_right_eq box27686_29_gram665_checked box27686_29_gram666_checked

private def box27686_29_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram663_right.bind (run row27686Orientation.signs 8 0x8091983140319143a072437197417031))).map Grid.toRows)
private def box27686_29_gram669_run0 : Option (Grid 12) := box27686_29_gram669_run0Rows.map Grid.ofRows
private theorem box27686_29_gram669_run0_eq : (box27686_29_gram663_right.bind (run row27686Orientation.signs 8 0x8091983140319143a072437197417031)) = box27686_29_gram669_run0 := by decide +kernel

private theorem box27686_29_gram669_run : box27686_29_gram663_right.bind (run row27686Orientation.signs 8 0x8091983140319143a072437197417031) = box27686_29_gram669_run0 :=
  box27686_29_gram669_run0_eq

private def box27686_29_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram669_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram669_left : Option (Grid 12) := box27686_29_gram669_leftRows.map Grid.ofRows
private theorem box27686_29_gram669_left_eq : splitChild? row27686Orientation.signs box27686_29_gram669_run0 0 0 1 10 (130234901195555) false = box27686_29_gram669_left := by decide +kernel

private def box27686_29_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram669_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram669_right : Option (Grid 12) := box27686_29_gram669_rightRows.map Grid.ofRows
private theorem box27686_29_gram669_right_eq : splitChild? row27686Orientation.signs box27686_29_gram669_run0 0 0 1 10 (130234901195555) true = box27686_29_gram669_right := by decide +kernel

private def box27686_29_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram669_left.bind (run row27686Orientation.signs 23 0x974097a38793a9837051504150319840974090a380a3847154715371a041a94087a38493a98375a1a471a371a041))).map Grid.toRows)
private def box27686_29_gram670_run0 : Option (Grid 12) := box27686_29_gram670_run0Rows.map Grid.ofRows
private theorem box27686_29_gram670_run0_eq : (box27686_29_gram669_left.bind (run row27686Orientation.signs 23 0x974097a38793a9837051504150319840974090a380a3847154715371a041a94087a38493a98375a1a471a371a041)) = box27686_29_gram670_run0 := by decide +kernel

private theorem box27686_29_gram670_run : box27686_29_gram669_left.bind (run row27686Orientation.signs 23 0x974097a38793a9837051504150319840974090a380a3847154715371a041a94087a38493a98375a1a471a371a041) = box27686_29_gram670_run0 :=
  box27686_29_gram670_run0_eq

private def box27686_29_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram670_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram670_left : Option (Grid 12) := box27686_29_gram670_leftRows.map Grid.ofRows
private theorem box27686_29_gram670_left_eq : splitChild? row27686Orientation.signs box27686_29_gram670_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram670_left := by decide +kernel

private def box27686_29_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram670_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram670_right : Option (Grid 12) := box27686_29_gram670_rightRows.map Grid.ofRows
private theorem box27686_29_gram670_right_eq : splitChild? row27686Orientation.signs box27686_29_gram670_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram670_right := by decide +kernel

private def box27686_29_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram670_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b2658793b1939873b573827391738173a653635297406320b398b794b78397839873527321736052857140313270b39887a3879398735273a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram671_run0 : Option (Grid 12) := box27686_29_gram671_run0Rows.map Grid.ofRows
private theorem box27686_29_gram671_run0_eq : (box27686_29_gram670_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b2658793b1939873b573827391738173a653635297406320b398b794b78397839873527321736052857140313270b39887a3879398735273a3715371437170313270)) = box27686_29_gram671_run0 := by decide +kernel

private def box27686_29_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram671_run0.bind (run row27686Orientation.signs 24 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b265))).map Grid.toRows)
private def box27686_29_gram671_run32 : Option (Grid 12) := box27686_29_gram671_run32Rows.map Grid.ofRows
private theorem box27686_29_gram671_run32_eq : (box27686_29_gram671_run0.bind (run row27686Orientation.signs 24 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b265)) = box27686_29_gram671_run32 := by decide +kernel

private theorem box27686_29_gram671_run : box27686_29_gram670_left.bind (run row27686Orientation.signs 56 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b2658793b1939873b573827391738173a653635297406320b398b794b78397839873527321736052857140313270b39887a3879398735273a3715371437170313270) = box27686_29_gram671_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b2658793b1939873b573827391738173a653635297406320b398b794b78397839873527321736052857140313270b39887a3879398735273a3715371437170313270 box27686_29_gram671_run0_eq (box27686_29_gram671_run32_eq)

def box27686_29_gram671 : Tree 12 := .close 56 0x52b6b265b573b76352637632b781b28163b8b19886b5b1a5b375b57385738173b732ba81b7818621b398b19861a5b2658793b1939873b573827391738173a653635297406320b398b794b78397839873527321736052857140313270b39887a3879398735273a3715371437170313270
private theorem box27686_29_gram671_checked : box27686_29_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram671_run (by decide +kernel)

private def box27686_29_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram670_right.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281b1a5b265b5738273b732ba81b781b198b265b193b57352739173817321733270b398b794b78397839873b39887a387939873a3717031))).map Grid.toRows)
private def box27686_29_gram672_run0 : Option (Grid 12) := box27686_29_gram672_run0Rows.map Grid.ofRows
private theorem box27686_29_gram672_run0_eq : (box27686_29_gram670_right.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281b1a5b265b5738273b732ba81b781b198b265b193b57352739173817321733270b398b794b78397839873b39887a387939873a3717031)) = box27686_29_gram672_run0 := by decide +kernel

private theorem box27686_29_gram672_run : box27686_29_gram670_right.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281b1a5b265b5738273b732ba81b781b198b265b193b57352739173817321733270b398b794b78397839873b39887a387939873a3717031) = box27686_29_gram672_run0 :=
  box27686_29_gram672_run0_eq

def box27686_29_gram672 : Tree 12 := .close 32 0xb253b382b56282b1b281b1a5b265b5738273b732ba81b781b198b265b193b57352739173817321733270b398b794b78397839873b39887a387939873a3717031
private theorem box27686_29_gram672_checked : box27686_29_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram672_run (by decide +kernel)

def box27686_29_gram670 : Tree 12 := .split 23 0x974097a38793a9837051504150319840974090a380a3847154715371a041a94087a38493a98375a1a471a371a041 3 7 (-19732024956193) box27686_29_gram671 box27686_29_gram672
private theorem box27686_29_gram670_checked : box27686_29_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram669_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram670_run box27686_29_gram670_left_eq box27686_29_gram670_right_eq box27686_29_gram671_checked box27686_29_gram672_checked

private def box27686_29_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram669_right.bind (run row27686Orientation.signs 12 0x5031a940984080a384715371a04187a3849375a1a471a371))).map Grid.toRows)
private def box27686_29_gram673_run0 : Option (Grid 12) := box27686_29_gram673_run0Rows.map Grid.ofRows
private theorem box27686_29_gram673_run0_eq : (box27686_29_gram669_right.bind (run row27686Orientation.signs 12 0x5031a940984080a384715371a04187a3849375a1a471a371)) = box27686_29_gram673_run0 := by decide +kernel

private theorem box27686_29_gram673_run : box27686_29_gram669_right.bind (run row27686Orientation.signs 12 0x5031a940984080a384715371a04187a3849375a1a471a371) = box27686_29_gram673_run0 :=
  box27686_29_gram673_run0_eq

private def box27686_29_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram673_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram673_left : Option (Grid 12) := box27686_29_gram673_leftRows.map Grid.ofRows
private theorem box27686_29_gram673_left_eq : splitChild? row27686Orientation.signs box27686_29_gram673_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram673_left := by decide +kernel

private def box27686_29_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram673_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram673_right : Option (Grid 12) := box27686_29_gram673_rightRows.map Grid.ofRows
private theorem box27686_29_gram673_right_eq : splitChild? row27686Orientation.signs box27686_29_gram673_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram673_right := by decide +kernel

private def box27686_29_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram673_left.bind (run row27686Orientation.signs 17 0xb7836320b3988793987352736052973132709740914087a35273a371973170313270))).map Grid.toRows)
private def box27686_29_gram674_run0 : Option (Grid 12) := box27686_29_gram674_run0Rows.map Grid.ofRows
private theorem box27686_29_gram674_run0_eq : (box27686_29_gram673_left.bind (run row27686Orientation.signs 17 0xb7836320b3988793987352736052973132709740914087a35273a371973170313270)) = box27686_29_gram674_run0 := by decide +kernel

private theorem box27686_29_gram674_run : box27686_29_gram673_left.bind (run row27686Orientation.signs 17 0xb7836320b3988793987352736052973132709740914087a35273a371973170313270) = box27686_29_gram674_run0 :=
  box27686_29_gram674_run0_eq

private def box27686_29_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram674_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram674_left : Option (Grid 12) := box27686_29_gram674_leftRows.map Grid.ofRows
private theorem box27686_29_gram674_left_eq : splitChild? row27686Orientation.signs box27686_29_gram674_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram674_left := by decide +kernel

private def box27686_29_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram674_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram674_right : Option (Grid 12) := box27686_29_gram674_rightRows.map Grid.ofRows
private theorem box27686_29_gram674_right_eq : splitChild? row27686Orientation.signs box27686_29_gram674_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram674_right := by decide +kernel

private def box27686_29_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram674_left.bind (run row27686Orientation.signs 32 0x9265927352739753965295b652969673b57395737692635296a1537192a03270a9409740a62061a5b79497a392a390a3a983a2735273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram675_run0 : Option (Grid 12) := box27686_29_gram675_run0Rows.map Grid.ofRows
private theorem box27686_29_gram675_run0_eq : (box27686_29_gram674_left.bind (run row27686Orientation.signs 32 0x9265927352739753965295b652969673b57395737692635296a1537192a03270a9409740a62061a5b79497a392a390a3a983a2735273a073a6539143635275a1a471a3716371537143717031)) = box27686_29_gram675_run0 := by decide +kernel

private def box27686_29_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram675_run0.bind (run row27686Orientation.signs 6 0x9265927352739753965295b6))).map Grid.toRows)
private def box27686_29_gram675_run32 : Option (Grid 12) := box27686_29_gram675_run32Rows.map Grid.ofRows
private theorem box27686_29_gram675_run32_eq : (box27686_29_gram675_run0.bind (run row27686Orientation.signs 6 0x9265927352739753965295b6)) = box27686_29_gram675_run32 := by decide +kernel

private theorem box27686_29_gram675_run : box27686_29_gram674_left.bind (run row27686Orientation.signs 38 0x9265927352739753965295b652969673b57395737692635296a1537192a03270a9409740a62061a5b79497a392a390a3a983a2735273a073a6539143635275a1a471a3716371537143717031) = box27686_29_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9265927352739753965295b652969673b57395737692635296a1537192a03270a9409740a62061a5b79497a392a390a3a983a2735273a073a6539143635275a1a471a3716371537143717031 box27686_29_gram675_run0_eq (box27686_29_gram675_run32_eq)

def box27686_29_gram675 : Tree 12 := .close 38 0x9265927352739753965295b652969673b57395737692635296a1537192a03270a9409740a62061a5b79497a392a390a3a983a2735273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_29_gram675_checked : box27686_29_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram675_run (by decide +kernel)

private def box27686_29_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram674_right.bind (run row27686Orientation.signs 32 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a392a390a387939873b573a273527391732173a653635260525371a041503140313270a9409740b79497a387a375a390a3a983a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram676_run0 : Option (Grid 12) := box27686_29_gram676_run0Rows.map Grid.ofRows
private theorem box27686_29_gram676_run0_eq : (box27686_29_gram674_right.bind (run row27686Orientation.signs 32 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a392a390a387939873b573a273527391732173a653635260525371a041503140313270a9409740b79497a387a375a390a3a983a07375a1a471a371537143717031)) = box27686_29_gram676_run0 := by decide +kernel

private def box27686_29_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram676_run0.bind (run row27686Orientation.signs 27 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a3))).map Grid.toRows)
private def box27686_29_gram676_run32 : Option (Grid 12) := box27686_29_gram676_run32Rows.map Grid.ofRows
private theorem box27686_29_gram676_run32_eq : (box27686_29_gram676_run0.bind (run row27686Orientation.signs 27 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a3)) = box27686_29_gram676_run32 := by decide +kernel

private theorem box27686_29_gram676_run : box27686_29_gram674_right.bind (run row27686Orientation.signs 59 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a392a390a387939873b573a273527391732173a653635260525371a041503140313270a9409740b79497a387a375a390a3a983a07375a1a471a371537143717031) = box27686_29_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a392a390a387939873b573a273527391732173a653635260525371a041503140313270a9409740b79497a387a375a390a3a983a07375a1a471a371537143717031 box27686_29_gram676_run0_eq (box27686_29_gram676_run32_eq)

def box27686_29_gram676 : Tree 12 := .close 59 0x8532825185b995b6529692a398739673b573957382738173b792769263527632857153716321a94097409610b39861a5b265b79475a392a390a387939873b573a273527391732173a653635260525371a041503140313270a9409740b79497a387a375a390a3a983a07375a1a471a371537143717031
private theorem box27686_29_gram676_checked : box27686_29_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram676_run (by decide +kernel)

def box27686_29_gram674 : Tree 12 := .split 17 0xb7836320b3988793987352736052973132709740914087a35273a371973170313270 1 7 (-102453057852049) box27686_29_gram675 box27686_29_gram676
private theorem box27686_29_gram674_checked : box27686_29_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram674_run box27686_29_gram674_left_eq box27686_29_gram674_right_eq box27686_29_gram675_checked box27686_29_gram676_checked

private def box27686_29_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram673_right.bind (run row27686Orientation.signs 12 0x63208793527360523270974090a3a9835273a37170313270))).map Grid.toRows)
private def box27686_29_gram677_run0 : Option (Grid 12) := box27686_29_gram677_run0Rows.map Grid.ofRows
private theorem box27686_29_gram677_run0_eq : (box27686_29_gram673_right.bind (run row27686Orientation.signs 12 0x63208793527360523270974090a3a9835273a37170313270)) = box27686_29_gram677_run0 := by decide +kernel

private theorem box27686_29_gram677_run : box27686_29_gram673_right.bind (run row27686Orientation.signs 12 0x63208793527360523270974090a3a9835273a37170313270) = box27686_29_gram677_run0 :=
  box27686_29_gram677_run0_eq

private def box27686_29_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram677_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram677_left : Option (Grid 12) := box27686_29_gram677_leftRows.map Grid.ofRows
private theorem box27686_29_gram677_left_eq : splitChild? row27686Orientation.signs box27686_29_gram677_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram677_left := by decide +kernel

private def box27686_29_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram677_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram677_right : Option (Grid 12) := box27686_29_gram677_rightRows.map Grid.ofRows
private theorem box27686_29_gram677_right_eq : splitChild? row27686Orientation.signs box27686_29_gram677_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram677_right := by decide +kernel

private def box27686_29_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram677_left.bind (run row27686Orientation.signs 32 0x926595749753956296527532529692a396739573a27352737692635296a154715371632192a03270a9409740a62061a592a390a3a983a27352732173a073a6539143635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram678_run0 : Option (Grid 12) := box27686_29_gram678_run0Rows.map Grid.ofRows
private theorem box27686_29_gram678_run0_eq : (box27686_29_gram677_left.bind (run row27686Orientation.signs 32 0x926595749753956296527532529692a396739573a27352737692635296a154715371632192a03270a9409740a62061a592a390a3a983a27352732173a073a6539143635275a1a471a371537143717031)) = box27686_29_gram678_run0 := by decide +kernel

private def box27686_29_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram678_run0.bind (run row27686Orientation.signs 8 0x926595749753956296527532529692a3))).map Grid.toRows)
private def box27686_29_gram678_run32 : Option (Grid 12) := box27686_29_gram678_run32Rows.map Grid.ofRows
private theorem box27686_29_gram678_run32_eq : (box27686_29_gram678_run0.bind (run row27686Orientation.signs 8 0x926595749753956296527532529692a3)) = box27686_29_gram678_run32 := by decide +kernel

private theorem box27686_29_gram678_run : box27686_29_gram677_left.bind (run row27686Orientation.signs 40 0x926595749753956296527532529692a396739573a27352737692635296a154715371632192a03270a9409740a62061a592a390a3a983a27352732173a073a6539143635275a1a471a371537143717031) = box27686_29_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x926595749753956296527532529692a396739573a27352737692635296a154715371632192a03270a9409740a62061a592a390a3a983a27352732173a073a6539143635275a1a471a371537143717031 box27686_29_gram678_run0_eq (box27686_29_gram678_run32_eq)

def box27686_29_gram678 : Tree 12 := .close 40 0x926595749753956296527532529692a396739573a27352737692635296a154715371632192a03270a9409740a62061a592a390a3a983a27352732173a073a6539143635275a1a471a371537143717031
private theorem box27686_29_gram678_checked : box27686_29_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram678_run (by decide +kernel)

private def box27686_29_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram677_right.bind (run row27686Orientation.signs 32 0x54939562965296b852969873967395737692956263529621862163219740961061a592a3a27382735273917381732173a65363526052547153715031403192a03270a94087a390a3a983a2735273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram679_run0 : Option (Grid 12) := box27686_29_gram679_run0Rows.map Grid.ofRows
private theorem box27686_29_gram679_run0_eq : (box27686_29_gram677_right.bind (run row27686Orientation.signs 32 0x54939562965296b852969873967395737692956263529621862163219740961061a592a3a27382735273917381732173a65363526052547153715031403192a03270a94087a390a3a983a2735273a07375a1a471a371537143717031)) = box27686_29_gram679_run0 := by decide +kernel

private def box27686_29_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram679_run0.bind (run row27686Orientation.signs 14 0x54939562965296b85296987396739573769295626352962186216321))).map Grid.toRows)
private def box27686_29_gram679_run32 : Option (Grid 12) := box27686_29_gram679_run32Rows.map Grid.ofRows
private theorem box27686_29_gram679_run32_eq : (box27686_29_gram679_run0.bind (run row27686Orientation.signs 14 0x54939562965296b85296987396739573769295626352962186216321)) = box27686_29_gram679_run32 := by decide +kernel

private theorem box27686_29_gram679_run : box27686_29_gram677_right.bind (run row27686Orientation.signs 46 0x54939562965296b852969873967395737692956263529621862163219740961061a592a3a27382735273917381732173a65363526052547153715031403192a03270a94087a390a3a983a2735273a07375a1a471a371537143717031) = box27686_29_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x54939562965296b852969873967395737692956263529621862163219740961061a592a3a27382735273917381732173a65363526052547153715031403192a03270a94087a390a3a983a2735273a07375a1a471a371537143717031 box27686_29_gram679_run0_eq (box27686_29_gram679_run32_eq)

def box27686_29_gram679 : Tree 12 := .close 46 0x54939562965296b852969873967395737692956263529621862163219740961061a592a3a27382735273917381732173a65363526052547153715031403192a03270a94087a390a3a983a2735273a07375a1a471a371537143717031
private theorem box27686_29_gram679_checked : box27686_29_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram679_run (by decide +kernel)

def box27686_29_gram677 : Tree 12 := .split 12 0x63208793527360523270974090a3a9835273a37170313270 1 7 (-102453057852049) box27686_29_gram678 box27686_29_gram679
private theorem box27686_29_gram677_checked : box27686_29_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram677_run box27686_29_gram677_left_eq box27686_29_gram677_right_eq box27686_29_gram678_checked box27686_29_gram679_checked

def box27686_29_gram673 : Tree 12 := .split 12 0x5031a940984080a384715371a04187a3849375a1a471a371 3 7 (-19732024956193) box27686_29_gram674 box27686_29_gram677
private theorem box27686_29_gram673_checked : box27686_29_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram673_run box27686_29_gram673_left_eq box27686_29_gram673_right_eq box27686_29_gram674_checked box27686_29_gram677_checked

def box27686_29_gram669 : Tree 12 := .split 8 0x8091983140319143a072437197417031 1 10 (130234901195555) box27686_29_gram670 box27686_29_gram673
private theorem box27686_29_gram669_checked : box27686_29_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram669_run box27686_29_gram669_left_eq box27686_29_gram669_right_eq box27686_29_gram670_checked box27686_29_gram673_checked

def box27686_29_gram663 : Tree 12 := .split 0 0x0 1 7 (-108078129635757) box27686_29_gram664 box27686_29_gram669
theorem box27686_29_gram663_checked : box27686_29_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram663_run box27686_29_gram663_left_eq box27686_29_gram663_right_eq box27686_29_gram664_checked box27686_29_gram669_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
