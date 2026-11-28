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
private theorem box27686_29_gram680_run : box27686_29_gram662_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram662_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram662_right

private def box27686_29_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram662_right 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram680_left : Option (Grid 12) := box27686_29_gram680_leftRows.map Grid.ofRows
private theorem box27686_29_gram680_left_eq : splitChild? row27686Orientation.signs box27686_29_gram662_right 0 0 1 7 (-108078129635757) false = box27686_29_gram680_left := by decide +kernel

private def box27686_29_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram662_right 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram680_right : Option (Grid 12) := box27686_29_gram680_rightRows.map Grid.ofRows
private theorem box27686_29_gram680_right_eq : splitChild? row27686Orientation.signs box27686_29_gram662_right 0 0 1 7 (-108078129635757) true = box27686_29_gram680_right := by decide +kernel

private def box27686_29_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram680_left.bind (run row27686Orientation.signs 13 0x9871974091739073974091404031327087a3a371437197417031))).map Grid.toRows)
private def box27686_29_gram681_run0 : Option (Grid 12) := box27686_29_gram681_run0Rows.map Grid.ofRows
private theorem box27686_29_gram681_run0_eq : (box27686_29_gram680_left.bind (run row27686Orientation.signs 13 0x9871974091739073974091404031327087a3a371437197417031)) = box27686_29_gram681_run0 := by decide +kernel

private theorem box27686_29_gram681_run : box27686_29_gram680_left.bind (run row27686Orientation.signs 13 0x9871974091739073974091404031327087a3a371437197417031) = box27686_29_gram681_run0 :=
  box27686_29_gram681_run0_eq

private def box27686_29_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram681_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram681_left : Option (Grid 12) := box27686_29_gram681_leftRows.map Grid.ofRows
private theorem box27686_29_gram681_left_eq : splitChild? row27686Orientation.signs box27686_29_gram681_run0 0 0 1 10 (130234901195555) false = box27686_29_gram681_left := by decide +kernel

private def box27686_29_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram681_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram681_right : Option (Grid 12) := box27686_29_gram681_rightRows.map Grid.ofRows
private theorem box27686_29_gram681_right_eq : splitChild? row27686Orientation.signs box27686_29_gram681_run0 0 0 1 10 (130234901195555) true = box27686_29_gram681_right := by decide +kernel

private def box27686_29_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram681_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940b19891a4a09487a390a38793b193a983a341a490a9409740b398a09490a3a983987352735371a341a041a940984084a787a380a387938493a07375a1a471a371))).map Grid.toRows)
private def box27686_29_gram682_run0 : Option (Grid 12) := box27686_29_gram682_run0Rows.map Grid.ofRows
private theorem box27686_29_gram682_run0_eq : (box27686_29_gram681_left.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940b19891a4a09487a390a38793b193a983a341a490a9409740b398a09490a3a983987352735371a341a041a940984084a787a380a387938493a07375a1a471a371)) = box27686_29_gram682_run0 := by decide +kernel

private def box27686_29_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram682_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940))).map Grid.toRows)
private def box27686_29_gram682_run32 : Option (Grid 12) := box27686_29_gram682_run32Rows.map Grid.ofRows
private theorem box27686_29_gram682_run32_eq : (box27686_29_gram682_run0.bind (run row27686Orientation.signs 32 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940)) = box27686_29_gram682_run32 := by decide +kernel

private def box27686_29_gram682_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram682_run32.bind (run row27686Orientation.signs 30 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8))).map Grid.toRows)
private def box27686_29_gram682_run64 : Option (Grid 12) := box27686_29_gram682_run64Rows.map Grid.ofRows
private theorem box27686_29_gram682_run64_eq : (box27686_29_gram682_run32.bind (run row27686Orientation.signs 30 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8)) = box27686_29_gram682_run64 := by decide +kernel

private theorem box27686_29_gram682_run : box27686_29_gram681_left.bind (run row27686Orientation.signs 94 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940b19891a4a09487a390a38793b193a983a341a490a9409740b398a09490a3a983987352735371a341a041a940984084a787a380a387938493a07375a1a471a371) = box27686_29_gram682_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940b19891a4a09487a390a38793b193a983a341a490a9409740b398a09490a3a983987352735371a341a041a940984084a787a380a387938493a07375a1a471a371 box27686_29_gram682_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940 box27686_29_gram682_run32_eq (box27686_29_gram682_run64_eq))

def box27686_29_gram682 : Tree 12 := .close 94 0xb25353b2b562b352b28132a0b3a8ba98b19852b6b1a5b265a09498a3a983b573b273a2738273527381732173b732ba81a34132a0a490a940b3a9b7a8b398b198b26591a4a09498a387a390a3a983b573a2738173ba81b781a341a490a940b3a9b7a8b19891a4a09498a387a390a3a98398738173ba81a341a490a940b19891a4a09487a390a38793b193a983a341a490a9409740b398a09490a3a983987352735371a341a041a940984084a787a380a387938493a07375a1a471a371
private theorem box27686_29_gram682_checked : box27686_29_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram682_run (by decide +kernel)

private def box27686_29_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram681_right.bind (run row27686Orientation.signs 9 0x9840847187a387938493807375a1a471a371))).map Grid.toRows)
private def box27686_29_gram683_run0 : Option (Grid 12) := box27686_29_gram683_run0Rows.map Grid.ofRows
private theorem box27686_29_gram683_run0_eq : (box27686_29_gram681_right.bind (run row27686Orientation.signs 9 0x9840847187a387938493807375a1a471a371)) = box27686_29_gram683_run0 := by decide +kernel

private theorem box27686_29_gram683_run : box27686_29_gram681_right.bind (run row27686Orientation.signs 9 0x9840847187a387938493807375a1a471a371) = box27686_29_gram683_run0 :=
  box27686_29_gram683_run0_eq

private def box27686_29_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram683_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram683_left : Option (Grid 12) := box27686_29_gram683_leftRows.map Grid.ofRows
private theorem box27686_29_gram683_left_eq : splitChild? row27686Orientation.signs box27686_29_gram683_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram683_left := by decide +kernel

private def box27686_29_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram683_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram683_right : Option (Grid 12) := box27686_29_gram683_rightRows.map Grid.ofRows
private theorem box27686_29_gram683_right_eq : splitChild? row27686Orientation.signs box27686_29_gram683_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram683_right := by decide +kernel

private def box27686_29_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram683_left.bind (run row27686Orientation.signs 7 0xa940b398987387a38793a073a371))).map Grid.toRows)
private def box27686_29_gram684_run0 : Option (Grid 12) := box27686_29_gram684_run0Rows.map Grid.ofRows
private theorem box27686_29_gram684_run0_eq : (box27686_29_gram683_left.bind (run row27686Orientation.signs 7 0xa940b398987387a38793a073a371)) = box27686_29_gram684_run0 := by decide +kernel

private theorem box27686_29_gram684_run : box27686_29_gram683_left.bind (run row27686Orientation.signs 7 0xa940b398987387a38793a073a371) = box27686_29_gram684_run0 :=
  box27686_29_gram684_run0_eq

private def box27686_29_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram684_run0 0 0 1 7 (-113703201419465) false).map Grid.toRows)
private def box27686_29_gram684_left : Option (Grid 12) := box27686_29_gram684_leftRows.map Grid.ofRows
private theorem box27686_29_gram684_left_eq : splitChild? row27686Orientation.signs box27686_29_gram684_run0 0 0 1 7 (-113703201419465) false = box27686_29_gram684_left := by decide +kernel

private def box27686_29_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram684_run0 0 0 1 7 (-113703201419465) true).map Grid.toRows)
private def box27686_29_gram684_right : Option (Grid 12) := box27686_29_gram684_rightRows.map Grid.ofRows
private theorem box27686_29_gram684_right_eq : splitChild? row27686Orientation.signs box27686_29_gram684_run0 0 0 1 7 (-113703201419465) true = box27686_29_gram684_right := by decide +kernel

private def box27686_29_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram684_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram685_run0 : Option (Grid 12) := box27686_29_gram685_run0Rows.map Grid.ofRows
private theorem box27686_29_gram685_run0_eq : (box27686_29_gram684_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031)) = box27686_29_gram685_run0 := by decide +kernel

private theorem box27686_29_gram685_run : box27686_29_gram684_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031) = box27686_29_gram685_run0 :=
  box27686_29_gram685_run0_eq

def box27686_29_gram685 : Tree 12 := .close 10 0x40a8a09480a38493a983a073a471a37143717031
private theorem box27686_29_gram685_checked : box27686_29_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram685_run (by decide +kernel)

private def box27686_29_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram684_right.bind (run row27686Orientation.signs 28 0x95b8b59885a49873b57395738573b7819571857184719740b794917497a387a390a38493b193a983817375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram686_run0 : Option (Grid 12) := box27686_29_gram686_run0Rows.map Grid.ofRows
private theorem box27686_29_gram686_run0_eq : (box27686_29_gram684_right.bind (run row27686Orientation.signs 28 0x95b8b59885a49873b57395738573b7819571857184719740b794917497a387a390a38493b193a983817375a1a4715471a371537143717031)) = box27686_29_gram686_run0 := by decide +kernel

private theorem box27686_29_gram686_run : box27686_29_gram684_right.bind (run row27686Orientation.signs 28 0x95b8b59885a49873b57395738573b7819571857184719740b794917497a387a390a38493b193a983817375a1a4715471a371537143717031) = box27686_29_gram686_run0 :=
  box27686_29_gram686_run0_eq

def box27686_29_gram686 : Tree 12 := .close 28 0x95b8b59885a49873b57395738573b7819571857184719740b794917497a387a390a38493b193a983817375a1a4715471a371537143717031
private theorem box27686_29_gram686_checked : box27686_29_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram686_run (by decide +kernel)

def box27686_29_gram684 : Tree 12 := .split 7 0xa940b398987387a38793a073a371 1 7 (-113703201419465) box27686_29_gram685 box27686_29_gram686
private theorem box27686_29_gram684_checked : box27686_29_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram684_run box27686_29_gram684_left_eq box27686_29_gram684_right_eq box27686_29_gram685_checked box27686_29_gram686_checked

private def box27686_29_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram683_right.bind (run row27686Orientation.signs 32 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573ba81b3a9b198b193b783a940b3a9b39887939873917381739073a9409740b79497a387a38793a9835273a0739073a34140313270a940a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram687_run0 : Option (Grid 12) := box27686_29_gram687_run0Rows.map Grid.ofRows
private theorem box27686_29_gram687_run0_eq : (box27686_29_gram683_right.bind (run row27686Orientation.signs 32 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573ba81b3a9b198b193b783a940b3a9b39887939873917381739073a9409740b79497a387a38793a9835273a0739073a34140313270a940a073a371537143717031)) = box27686_29_gram687_run0 := by decide +kernel

private def box27686_29_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram687_run0.bind (run row27686Orientation.signs 19 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573))).map Grid.toRows)
private def box27686_29_gram687_run32 : Option (Grid 12) := box27686_29_gram687_run32Rows.map Grid.ofRows
private theorem box27686_29_gram687_run32_eq : (box27686_29_gram687_run0.bind (run row27686Orientation.signs 19 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573)) = box27686_29_gram687_run32 := by decide +kernel

private theorem box27686_29_gram687_run : box27686_29_gram683_right.bind (run row27686Orientation.signs 51 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573ba81b3a9b198b193b783a940b3a9b39887939873917381739073a9409740b79497a387a38793a9835273a0739073a34140313270a940a073a371537143717031) = box27686_29_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573ba81b3a9b198b193b783a940b3a9b39887939873917381739073a9409740b79497a387a38793a9835273a0739073a34140313270a940a073a371537143717031 box27686_29_gram687_run0_eq (box27686_29_gram687_run32_eq)

def box27686_29_gram687 : Tree 12 := .close 51 0x735252b6b265b573b273b732b3a9a9b8b7a8b265ba73b573b732b265b573b732b7a8b265b573ba81b3a9b198b193b783a940b3a9b39887939873917381739073a9409740b79497a387a38793a9835273a0739073a34140313270a940a073a371537143717031
private theorem box27686_29_gram687_checked : box27686_29_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram683_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram687_run (by decide +kernel)

def box27686_29_gram683 : Tree 12 := .split 9 0x9840847187a387938493807375a1a471a371 3 7 (-7985284099849) box27686_29_gram684 box27686_29_gram687
private theorem box27686_29_gram683_checked : box27686_29_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram681_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram683_run box27686_29_gram683_left_eq box27686_29_gram683_right_eq box27686_29_gram684_checked box27686_29_gram687_checked

def box27686_29_gram681 : Tree 12 := .split 13 0x9871974091739073974091404031327087a3a371437197417031 1 10 (130234901195555) box27686_29_gram682 box27686_29_gram683
private theorem box27686_29_gram681_checked : box27686_29_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram681_run box27686_29_gram681_left_eq box27686_29_gram681_right_eq box27686_29_gram682_checked box27686_29_gram683_checked

private def box27686_29_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram680_right.bind (run row27686Orientation.signs 4 0x4031a07343717031))).map Grid.toRows)
private def box27686_29_gram688_run0 : Option (Grid 12) := box27686_29_gram688_run0Rows.map Grid.ofRows
private theorem box27686_29_gram688_run0_eq : (box27686_29_gram680_right.bind (run row27686Orientation.signs 4 0x4031a07343717031)) = box27686_29_gram688_run0 := by decide +kernel

private theorem box27686_29_gram688_run : box27686_29_gram680_right.bind (run row27686Orientation.signs 4 0x4031a07343717031) = box27686_29_gram688_run0 :=
  box27686_29_gram688_run0_eq

private def box27686_29_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram688_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram688_left : Option (Grid 12) := box27686_29_gram688_leftRows.map Grid.ofRows
private theorem box27686_29_gram688_left_eq : splitChild? row27686Orientation.signs box27686_29_gram688_run0 0 0 1 10 (130234901195555) false = box27686_29_gram688_left := by decide +kernel

private def box27686_29_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram688_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram688_right : Option (Grid 12) := box27686_29_gram688_rightRows.map Grid.ofRows
private theorem box27686_29_gram688_right_eq : splitChild? row27686Orientation.signs box27686_29_gram688_run0 0 0 1 10 (130234901195555) true = box27686_29_gram688_right := by decide +kernel

private def box27686_29_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram688_left.bind (run row27686Orientation.signs 22 0x974087937051503198409740981097a387a38073507384715371a341a94084a787a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram689_run0 : Option (Grid 12) := box27686_29_gram689_run0Rows.map Grid.ofRows
private theorem box27686_29_gram689_run0_eq : (box27686_29_gram688_left.bind (run row27686Orientation.signs 22 0x974087937051503198409740981097a387a38073507384715371a341a94084a787a3a07387a175a1a471a371)) = box27686_29_gram689_run0 := by decide +kernel

private theorem box27686_29_gram689_run : box27686_29_gram688_left.bind (run row27686Orientation.signs 22 0x974087937051503198409740981097a387a38073507384715371a341a94084a787a3a07387a175a1a471a371) = box27686_29_gram689_run0 :=
  box27686_29_gram689_run0_eq

private def box27686_29_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram689_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram689_left : Option (Grid 12) := box27686_29_gram689_leftRows.map Grid.ofRows
private theorem box27686_29_gram689_left_eq : splitChild? row27686Orientation.signs box27686_29_gram689_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram689_left := by decide +kernel

private def box27686_29_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram689_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram689_right : Option (Grid 12) := box27686_29_gram689_rightRows.map Grid.ofRows
private theorem box27686_29_gram689_right_eq : splitChild? row27686Orientation.signs box27686_29_gram689_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram689_right := by decide +kernel

private def box27686_29_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram689_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b781b281b1a5b265b57382738173ba81b7818741b398b198b7949174b193978398735273917381732173847132709740b39887a390a387938493a9839873a371537143717031))).map Grid.toRows)
private def box27686_29_gram690_run0 : Option (Grid 12) := box27686_29_gram690_run0Rows.map Grid.ofRows
private theorem box27686_29_gram690_run0_eq : (box27686_29_gram689_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b732b781b281b1a5b265b57382738173ba81b7818741b398b198b7949174b193978398735273917381732173847132709740b39887a390a387938493a9839873a371537143717031)) = box27686_29_gram690_run0 := by decide +kernel

private def box27686_29_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram690_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b732b781b281b1a5))).map Grid.toRows)
private def box27686_29_gram690_run32 : Option (Grid 12) := box27686_29_gram690_run32Rows.map Grid.ofRows
private theorem box27686_29_gram690_run32_eq : (box27686_29_gram690_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b732b781b281b1a5)) = box27686_29_gram690_run32 := by decide +kernel

private theorem box27686_29_gram690_run : box27686_29_gram689_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b732b781b281b1a5b265b57382738173ba81b7818741b398b198b7949174b193978398735273917381732173847132709740b39887a390a387938493a9839873a371537143717031) = box27686_29_gram690_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b732b781b281b1a5b265b57382738173ba81b7818741b398b198b7949174b193978398735273917381732173847132709740b39887a390a387938493a9839873a371537143717031 box27686_29_gram690_run0_eq (box27686_29_gram690_run32_eq)

def box27686_29_gram690 : Tree 12 := .close 39 0x52b6b265b573b732b781b281b1a5b265b57382738173ba81b7818741b398b198b7949174b193978398735273917381732173847132709740b39887a390a387938493a9839873a371537143717031
private theorem box27686_29_gram690_checked : box27686_29_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram689_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram690_run (by decide +kernel)

private def box27686_29_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram689_right.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b78187419740b398b198b794917498a387a3b1939783987352739173817384718741a34140313270a940b39887a390a38493a983987381732173a073a371437170313270))).map Grid.toRows)
private def box27686_29_gram691_run0 : Option (Grid 12) := box27686_29_gram691_run0Rows.map Grid.ofRows
private theorem box27686_29_gram691_run0_eq : (box27686_29_gram689_right.bind (run row27686Orientation.signs 32 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b78187419740b398b198b794917498a387a3b1939783987352739173817384718741a34140313270a940b39887a390a38493a983987381732173a073a371437170313270)) = box27686_29_gram691_run0 := by decide +kernel

private def box27686_29_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram691_run0.bind (run row27686Orientation.signs 16 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b7818741))).map Grid.toRows)
private def box27686_29_gram691_run32 : Option (Grid 12) := box27686_29_gram691_run32Rows.map Grid.ofRows
private theorem box27686_29_gram691_run32_eq : (box27686_29_gram691_run0.bind (run row27686Orientation.signs 16 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b7818741)) = box27686_29_gram691_run32 := by decide +kernel

private theorem box27686_29_gram691_run : box27686_29_gram689_right.bind (run row27686Orientation.signs 48 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b78187419740b398b198b794917498a387a3b1939783987352739173817384718741a34140313270a940b39887a390a38493a983987381732173a073a371437170313270) = box27686_29_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b78187419740b398b198b794917498a387a3b1939783987352739173817384718741a34140313270a940b39887a390a38493a983987381732173a073a371437170313270 box27686_29_gram691_run0_eq (box27686_29_gram691_run32_eq)

def box27686_29_gram691 : Tree 12 := .close 48 0xb253b382b562b35282b1b281b198b1a5b2659873b57382738173ba81b78187419740b398b198b794917498a387a3b1939783987352739173817384718741a34140313270a940b39887a390a38493a983987381732173a073a371437170313270
private theorem box27686_29_gram691_checked : box27686_29_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram689_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram691_run (by decide +kernel)

def box27686_29_gram689 : Tree 12 := .split 22 0x974087937051503198409740981097a387a38073507384715371a341a94084a787a3a07387a175a1a471a371 3 7 (-7985284099849) box27686_29_gram690 box27686_29_gram691
private theorem box27686_29_gram689_checked : box27686_29_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram689_run box27686_29_gram689_left_eq box27686_29_gram689_right_eq box27686_29_gram690_checked box27686_29_gram691_checked

private def box27686_29_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram688_right.bind (run row27686Orientation.signs 14 0x849398a387a38471a341a94084a787a380a387a175a1a471a371a041))).map Grid.toRows)
private def box27686_29_gram692_run0 : Option (Grid 12) := box27686_29_gram692_run0Rows.map Grid.ofRows
private theorem box27686_29_gram692_run0_eq : (box27686_29_gram688_right.bind (run row27686Orientation.signs 14 0x849398a387a38471a341a94084a787a380a387a175a1a471a371a041)) = box27686_29_gram692_run0 := by decide +kernel

private theorem box27686_29_gram692_run : box27686_29_gram688_right.bind (run row27686Orientation.signs 14 0x849398a387a38471a341a94084a787a380a387a175a1a471a371a041) = box27686_29_gram692_run0 :=
  box27686_29_gram692_run0_eq

private def box27686_29_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram692_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram692_left : Option (Grid 12) := box27686_29_gram692_leftRows.map Grid.ofRows
private theorem box27686_29_gram692_left_eq : splitChild? row27686Orientation.signs box27686_29_gram692_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram692_left := by decide +kernel

private def box27686_29_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram692_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram692_right : Option (Grid 12) := box27686_29_gram692_rightRows.map Grid.ofRows
private theorem box27686_29_gram692_right_eq : splitChild? row27686Orientation.signs box27686_29_gram692_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram692_right := by decide +kernel

private def box27686_29_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram692_left.bind (run row27686Orientation.signs 25 0x632098736052974090a38793a98352735031403132709840974097a387a390a38493a983a0738073a3715371437170319840))).map Grid.toRows)
private def box27686_29_gram693_run0 : Option (Grid 12) := box27686_29_gram693_run0Rows.map Grid.ofRows
private theorem box27686_29_gram693_run0_eq : (box27686_29_gram692_left.bind (run row27686Orientation.signs 25 0x632098736052974090a38793a98352735031403132709840974097a387a390a38493a983a0738073a3715371437170319840)) = box27686_29_gram693_run0 := by decide +kernel

private theorem box27686_29_gram693_run : box27686_29_gram692_left.bind (run row27686Orientation.signs 25 0x632098736052974090a38793a98352735031403132709840974097a387a390a38493a983a0738073a3715371437170319840) = box27686_29_gram693_run0 :=
  box27686_29_gram693_run0_eq

private def box27686_29_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram693_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram693_left : Option (Grid 12) := box27686_29_gram693_leftRows.map Grid.ofRows
private theorem box27686_29_gram693_left_eq : splitChild? row27686Orientation.signs box27686_29_gram693_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram693_left := by decide +kernel

private def box27686_29_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram693_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram693_right : Option (Grid 12) := box27686_29_gram693_rightRows.map Grid.ofRows
private theorem box27686_29_gram693_right_eq : splitChild? row27686Orientation.signs box27686_29_gram693_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram693_right := by decide +kernel

private def box27686_29_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram693_left.bind (run row27686Orientation.signs 32 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a65376926352763296a195715371874192a03270a940974061a5a675917497a387a392a390a38493a983a27352738173a073a653635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram694_run0 : Option (Grid 12) := box27686_29_gram694_run0Rows.map Grid.ofRows
private theorem box27686_29_gram694_run0_eq : (box27686_29_gram693_left.bind (run row27686Orientation.signs 32 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a65376926352763296a195715371874192a03270a940974061a5a675917497a387a392a390a38493a983a27352738173a073a653635275a1a471a3716371537143717031)) = box27686_29_gram694_run0 := by decide +kernel

private def box27686_29_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram694_run0.bind (run row27686Orientation.signs 21 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a6537692))).map Grid.toRows)
private def box27686_29_gram694_run32 : Option (Grid 12) := box27686_29_gram694_run32Rows.map Grid.ofRows
private theorem box27686_29_gram694_run32_eq : (box27686_29_gram694_run0.bind (run row27686Orientation.signs 21 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a6537692)) = box27686_29_gram694_run32 := by decide +kernel

private theorem box27686_29_gram694_run : box27686_29_gram693_left.bind (run row27686Orientation.signs 53 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a65376926352763296a195715371874192a03270a940974061a5a675917497a387a392a390a38493a983a27352738173a073a653635275a1a471a3716371537143717031) = box27686_29_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a65376926352763296a195715371874192a03270a940974061a5a675917497a387a392a390a38493a983a27352738173a073a653635275a1a471a3716371537143717031 box27686_29_gram694_run0_eq (box27686_29_gram694_run32_eq)

def box27686_29_gram694 : Tree 12 := .close 53 0xa165a693a382618296526352826186b9529661a592a3987396739573a2738273527381732173a65376926352763296a195715371874192a03270a940974061a5a675917497a387a392a390a38493a983a27352738173a073a653635275a1a471a3716371537143717031
private theorem box27686_29_gram694_checked : box27686_29_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram693_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram694_run (by decide +kernel)

private def box27686_29_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram693_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b57395738621974086b9b39861a596a3b7839873827381732173a653635296a185715371874140313270a9409740a62061a5b79487a38493a983a2735273a073a6539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram695_run0 : Option (Grid 12) := box27686_29_gram695_run0Rows.map Grid.ofRows
private theorem box27686_29_gram695_run0_eq : (box27686_29_gram693_right.bind (run row27686Orientation.signs 32 0x95b6b5869683b57395738621974086b9b39861a596a3b7839873827381732173a653635296a185715371874140313270a9409740a62061a5b79487a38493a983a2735273a073a6539143635275a1a3716371537143717031)) = box27686_29_gram695_run0 := by decide +kernel

private def box27686_29_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram695_run0.bind (run row27686Orientation.signs 12 0x95b6b5869683b57395738621974086b9b39861a596a3b783))).map Grid.toRows)
private def box27686_29_gram695_run32 : Option (Grid 12) := box27686_29_gram695_run32Rows.map Grid.ofRows
private theorem box27686_29_gram695_run32_eq : (box27686_29_gram695_run0.bind (run row27686Orientation.signs 12 0x95b6b5869683b57395738621974086b9b39861a596a3b783)) = box27686_29_gram695_run32 := by decide +kernel

private theorem box27686_29_gram695_run : box27686_29_gram693_right.bind (run row27686Orientation.signs 44 0x95b6b5869683b57395738621974086b9b39861a596a3b7839873827381732173a653635296a185715371874140313270a9409740a62061a5b79487a38493a983a2735273a073a6539143635275a1a3716371537143717031) = box27686_29_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x95b6b5869683b57395738621974086b9b39861a596a3b7839873827381732173a653635296a185715371874140313270a9409740a62061a5b79487a38493a983a2735273a073a6539143635275a1a3716371537143717031 box27686_29_gram695_run0_eq (box27686_29_gram695_run32_eq)

def box27686_29_gram695 : Tree 12 := .close 44 0x95b6b5869683b57395738621974086b9b39861a596a3b7839873827381732173a653635296a185715371874140313270a9409740a62061a5b79487a38493a983a2735273a073a6539143635275a1a3716371537143717031
private theorem box27686_29_gram695_checked : box27686_29_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram693_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram695_run (by decide +kernel)

def box27686_29_gram693 : Tree 12 := .split 25 0x632098736052974090a38793a98352735031403132709840974097a387a390a38493a983a0738073a3715371437170319840 1 7 (-102453057852049) box27686_29_gram694 box27686_29_gram695
private theorem box27686_29_gram693_checked : box27686_29_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram693_run box27686_29_gram693_left_eq box27686_29_gram693_right_eq box27686_29_gram694_checked box27686_29_gram695_checked

private def box27686_29_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram692_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974097a387a390a3a9835273403132709840a07380735073a371537143717031))).map Grid.toRows)
private def box27686_29_gram696_run0 : Option (Grid 12) := box27686_29_gram696_run0Rows.map Grid.ofRows
private theorem box27686_29_gram696_run0_eq : (box27686_29_gram692_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974097a387a390a3a9835273403132709840a07380735073a371537143717031)) = box27686_29_gram696_run0 := by decide +kernel

private theorem box27686_29_gram696_run : box27686_29_gram692_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974097a387a390a3a9835273403132709840a07380735073a371537143717031) = box27686_29_gram696_run0 :=
  box27686_29_gram696_run0_eq

private def box27686_29_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram696_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram696_left : Option (Grid 12) := box27686_29_gram696_leftRows.map Grid.ofRows
private theorem box27686_29_gram696_left_eq : splitChild? row27686Orientation.signs box27686_29_gram696_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram696_left := by decide +kernel

private def box27686_29_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram696_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram696_right : Option (Grid 12) := box27686_29_gram696_rightRows.map Grid.ofRows
private theorem box27686_29_gram696_right_eq : splitChild? row27686Orientation.signs box27686_29_gram696_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram696_right := by decide +kernel

private def box27686_29_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram696_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b573957385739571857153719740b794917497a387a3a98375a1a3717031))).map Grid.toRows)
private def box27686_29_gram697_run0 : Option (Grid 12) := box27686_29_gram697_run0Rows.map Grid.ofRows
private theorem box27686_29_gram697_run0_eq : (box27686_29_gram696_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b573957385739571857153719740b794917497a387a3a98375a1a3717031)) = box27686_29_gram697_run0 := by decide +kernel

private theorem box27686_29_gram697_run : box27686_29_gram696_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b573957385739571857153719740b794917497a387a3a98375a1a3717031) = box27686_29_gram697_run0 :=
  box27686_29_gram697_run0_eq

def box27686_29_gram697 : Tree 12 := .close 19 0x85b995b8b5989873b573957385739571857153719740b794917497a387a3a98375a1a3717031
private theorem box27686_29_gram697_checked : box27686_29_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram696_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram697_run (by decide +kernel)

private def box27686_29_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram696_right.bind (run row27686Orientation.signs 32 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a27382735273917381732173a653635260528471537187415031403192a03270a940974097a387a390a38493b193a983a27352738173914375a1a371537143717031))).map Grid.toRows)
private def box27686_29_gram698_run0 : Option (Grid 12) := box27686_29_gram698_run0Rows.map Grid.ofRows
private theorem box27686_29_gram698_run0_eq : (box27686_29_gram696_right.bind (run row27686Orientation.signs 32 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a27382735273917381732173a653635260528471537187415031403192a03270a940974097a387a390a38493b193a983a27352738173914375a1a371537143717031)) = box27686_29_gram698_run0 := by decide +kernel

private def box27686_29_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram698_run0.bind (run row27686Orientation.signs 22 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a273))).map Grid.toRows)
private def box27686_29_gram698_run32 : Option (Grid 12) := box27686_29_gram698_run32Rows.map Grid.ofRows
private theorem box27686_29_gram698_run32_eq : (box27686_29_gram698_run0.bind (run row27686Orientation.signs 22 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a273)) = box27686_29_gram698_run32 := by decide +kernel

private theorem box27686_29_gram698_run : box27686_29_gram696_right.bind (run row27686Orientation.signs 54 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a27382735273917381732173a653635260528471537187415031403192a03270a940974097a387a390a38493b193a983a27352738173914375a1a371537143717031) = box27686_29_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a27382735273917381732173a653635260528471537187415031403192a03270a940974097a387a390a38493b193a983a27352738173914375a1a371537143717031 box27686_29_gram698_run0_eq (box27686_29_gram698_run32_eq)

def box27686_29_gram698 : Tree 12 := .close 54 0xb58686b5b5738573b763769263527632b78187418621632197409610b398b19861a5b79492a397839873a27382735273917381732173a653635260528471537187415031403192a03270a940974097a387a390a38493b193a983a27352738173914375a1a371537143717031
private theorem box27686_29_gram698_checked : box27686_29_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram696_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram698_run (by decide +kernel)

def box27686_29_gram696 : Tree 12 := .split 22 0xb7836320b398879398736052974097a387a390a3a9835273403132709840a07380735073a371537143717031 1 7 (-102453057852049) box27686_29_gram697 box27686_29_gram698
private theorem box27686_29_gram696_checked : box27686_29_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram696_run box27686_29_gram696_left_eq box27686_29_gram696_right_eq box27686_29_gram697_checked box27686_29_gram698_checked

def box27686_29_gram692 : Tree 12 := .split 14 0x849398a387a38471a341a94084a787a380a387a175a1a471a371a041 3 7 (-7985284099849) box27686_29_gram693 box27686_29_gram696
private theorem box27686_29_gram692_checked : box27686_29_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram692_run box27686_29_gram692_left_eq box27686_29_gram692_right_eq box27686_29_gram693_checked box27686_29_gram696_checked

def box27686_29_gram688 : Tree 12 := .split 4 0x4031a07343717031 1 10 (130234901195555) box27686_29_gram689 box27686_29_gram692
private theorem box27686_29_gram688_checked : box27686_29_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram688_run box27686_29_gram688_left_eq box27686_29_gram688_right_eq box27686_29_gram689_checked box27686_29_gram692_checked

def box27686_29_gram680 : Tree 12 := .split 0 0x0 1 7 (-108078129635757) box27686_29_gram681 box27686_29_gram688
theorem box27686_29_gram680_checked : box27686_29_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram680_run box27686_29_gram680_left_eq box27686_29_gram680_right_eq box27686_29_gram681_checked box27686_29_gram688_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
