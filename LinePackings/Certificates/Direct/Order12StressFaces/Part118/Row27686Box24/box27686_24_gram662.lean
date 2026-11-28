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
private def box27686_24_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram644_right.bind (run row27686Orientation.signs 2 0x43717031))).map Grid.toRows)
private def box27686_24_gram662_run0 : Option (Grid 12) := box27686_24_gram662_run0Rows.map Grid.ofRows
private theorem box27686_24_gram662_run0_eq : (box27686_24_gram644_right.bind (run row27686Orientation.signs 2 0x43717031)) = box27686_24_gram662_run0 := by decide +kernel

private theorem box27686_24_gram662_run : box27686_24_gram644_right.bind (run row27686Orientation.signs 2 0x43717031) = box27686_24_gram662_run0 :=
  box27686_24_gram662_run0_eq

private def box27686_24_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram662_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram662_left : Option (Grid 12) := box27686_24_gram662_leftRows.map Grid.ofRows
private theorem box27686_24_gram662_left_eq : splitChild? row27686Orientation.signs box27686_24_gram662_run0 0 0 1 10 (151587809946824) false = box27686_24_gram662_left := by decide +kernel

private def box27686_24_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram662_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram662_right : Option (Grid 12) := box27686_24_gram662_rightRows.map Grid.ofRows
private theorem box27686_24_gram662_right_eq : splitChild? row27686Orientation.signs box27686_24_gram662_run0 0 0 1 10 (151587809946824) true = box27686_24_gram662_right := by decide +kernel

private def box27686_24_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram662_left.bind (run row27686Orientation.signs 7 0x97a387a3a341a940a073a471a341))).map Grid.toRows)
private def box27686_24_gram663_run0 : Option (Grid 12) := box27686_24_gram663_run0Rows.map Grid.ofRows
private theorem box27686_24_gram663_run0_eq : (box27686_24_gram662_left.bind (run row27686Orientation.signs 7 0x97a387a3a341a940a073a471a341)) = box27686_24_gram663_run0 := by decide +kernel

private theorem box27686_24_gram663_run : box27686_24_gram662_left.bind (run row27686Orientation.signs 7 0x97a387a3a341a940a073a471a341) = box27686_24_gram663_run0 :=
  box27686_24_gram663_run0_eq

private def box27686_24_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram663_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram663_left : Option (Grid 12) := box27686_24_gram663_leftRows.map Grid.ofRows
private theorem box27686_24_gram663_left_eq : splitChild? row27686Orientation.signs box27686_24_gram663_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram663_left := by decide +kernel

private def box27686_24_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram663_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram663_right : Option (Grid 12) := box27686_24_gram663_rightRows.map Grid.ofRows
private theorem box27686_24_gram663_right_eq : splitChild? row27686Orientation.signs box27686_24_gram663_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram663_right := by decide +kernel

private def box27686_24_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram663_left.bind (run row27686Orientation.signs 28 0x974097a390a3a983a0515031a940984087a390a38493a98384715371a051a3414031a940981084a7a07380735073914375a1a47143717031))).map Grid.toRows)
private def box27686_24_gram664_run0 : Option (Grid 12) := box27686_24_gram664_run0Rows.map Grid.ofRows
private theorem box27686_24_gram664_run0_eq : (box27686_24_gram663_left.bind (run row27686Orientation.signs 28 0x974097a390a3a983a0515031a940984087a390a38493a98384715371a051a3414031a940981084a7a07380735073914375a1a47143717031)) = box27686_24_gram664_run0 := by decide +kernel

private theorem box27686_24_gram664_run : box27686_24_gram663_left.bind (run row27686Orientation.signs 28 0x974097a390a3a983a0515031a940984087a390a38493a98384715371a051a3414031a940981084a7a07380735073914375a1a47143717031) = box27686_24_gram664_run0 :=
  box27686_24_gram664_run0_eq

private def box27686_24_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram664_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram664_left : Option (Grid 12) := box27686_24_gram664_leftRows.map Grid.ofRows
private theorem box27686_24_gram664_left_eq : splitChild? row27686Orientation.signs box27686_24_gram664_run0 0 0 3 7 (13352094086523) false = box27686_24_gram664_left := by decide +kernel

private def box27686_24_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram664_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram664_right : Option (Grid 12) := box27686_24_gram664_rightRows.map Grid.ofRows
private theorem box27686_24_gram664_right_eq : splitChild? row27686Orientation.signs box27686_24_gram664_run0 0 0 3 7 (13352094086523) true = box27686_24_gram664_right := by decide +kernel

private def box27686_24_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram664_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a2735273917381732173a3413270a9409740b39887a387939873a073907343717031))).map Grid.toRows)
private def box27686_24_gram665_run0 : Option (Grid 12) := box27686_24_gram665_run0Rows.map Grid.ofRows
private theorem box27686_24_gram665_run0_eq : (box27686_24_gram664_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a2735273917381732173a3413270a9409740b39887a387939873a073907343717031)) = box27686_24_gram665_run0 := by decide +kernel

private theorem box27686_24_gram665_run : box27686_24_gram664_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a2735273917381732173a3413270a9409740b39887a387939873a073907343717031) = box27686_24_gram665_run0 :=
  box27686_24_gram665_run0_eq

def box27686_24_gram665 : Tree 12 := .close 32 0xa152a25152b6b2a3b573ba81b781b3a9b198b79497a38793b193a9839873a2735273917381732173a3413270a9409740b39887a387939873a073907343717031
private theorem box27686_24_gram665_checked : box27686_24_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram665_run (by decide +kernel)

private def box27686_24_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram664_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba73b573a2735273b3a9b79497a3a983b783a3413270a940b39887939873a073907343717031))).map Grid.toRows)
private def box27686_24_gram666_run0 : Option (Grid 12) := box27686_24_gram666_run0Rows.map Grid.ofRows
private theorem box27686_24_gram666_run0_eq : (box27686_24_gram664_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba73b573a2735273b3a9b79497a3a983b783a3413270a940b39887939873a073907343717031)) = box27686_24_gram666_run0 := by decide +kernel

private theorem box27686_24_gram666_run : box27686_24_gram664_right.bind (run row27686Orientation.signs 22 0x52b6b265b2a3ba73b573a2735273b3a9b79497a3a983b783a3413270a940b39887939873a073907343717031) = box27686_24_gram666_run0 :=
  box27686_24_gram666_run0_eq

def box27686_24_gram666 : Tree 12 := .close 22 0x52b6b265b2a3ba73b573a2735273b3a9b79497a3a983b783a3413270a940b39887939873a073907343717031
private theorem box27686_24_gram666_checked : box27686_24_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram666_run (by decide +kernel)

def box27686_24_gram664 : Tree 12 := .split 28 0x974097a390a3a983a0515031a940984087a390a38493a98384715371a051a3414031a940981084a7a07380735073914375a1a47143717031 3 7 (13352094086523) box27686_24_gram665 box27686_24_gram666
private theorem box27686_24_gram664_checked : box27686_24_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram664_run box27686_24_gram664_left_eq box27686_24_gram664_right_eq box27686_24_gram665_checked box27686_24_gram666_checked

private def box27686_24_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram663_right.bind (run row27686Orientation.signs 12 0x984084938471981084a78073914387a175a1a47143717031))).map Grid.toRows)
private def box27686_24_gram667_run0 : Option (Grid 12) := box27686_24_gram667_run0Rows.map Grid.ofRows
private theorem box27686_24_gram667_run0_eq : (box27686_24_gram663_right.bind (run row27686Orientation.signs 12 0x984084938471981084a78073914387a175a1a47143717031)) = box27686_24_gram667_run0 := by decide +kernel

private theorem box27686_24_gram667_run : box27686_24_gram663_right.bind (run row27686Orientation.signs 12 0x984084938471981084a78073914387a175a1a47143717031) = box27686_24_gram667_run0 :=
  box27686_24_gram667_run0_eq

private def box27686_24_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram667_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram667_left : Option (Grid 12) := box27686_24_gram667_leftRows.map Grid.ofRows
private theorem box27686_24_gram667_left_eq : splitChild? row27686Orientation.signs box27686_24_gram667_run0 0 0 3 7 (13352094086523) false = box27686_24_gram667_left := by decide +kernel

private def box27686_24_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram667_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram667_right : Option (Grid 12) := box27686_24_gram667_rightRows.map Grid.ofRows
private theorem box27686_24_gram667_right_eq : splitChild? row27686Orientation.signs box27686_24_gram667_run0 0 0 3 7 (13352094086523) true = box27686_24_gram667_right := by decide +kernel

private def box27686_24_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram667_left.bind (run row27686Orientation.signs 13 0xa940b39898738793974087a3a0736372a3414031327043717031))).map Grid.toRows)
private def box27686_24_gram668_run0 : Option (Grid 12) := box27686_24_gram668_run0Rows.map Grid.ofRows
private theorem box27686_24_gram668_run0_eq : (box27686_24_gram667_left.bind (run row27686Orientation.signs 13 0xa940b39898738793974087a3a0736372a3414031327043717031)) = box27686_24_gram668_run0 := by decide +kernel

private theorem box27686_24_gram668_run : box27686_24_gram667_left.bind (run row27686Orientation.signs 13 0xa940b39898738793974087a3a0736372a3414031327043717031) = box27686_24_gram668_run0 :=
  box27686_24_gram668_run0_eq

private def box27686_24_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram668_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram668_left : Option (Grid 12) := box27686_24_gram668_leftRows.map Grid.ofRows
private theorem box27686_24_gram668_left_eq : splitChild? row27686Orientation.signs box27686_24_gram668_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram668_left := by decide +kernel

private def box27686_24_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram668_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram668_right : Option (Grid 12) := box27686_24_gram668_rightRows.map Grid.ofRows
private theorem box27686_24_gram668_right_eq : splitChild? row27686Orientation.signs box27686_24_gram668_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram668_right := by decide +kernel

private def box27686_24_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram668_left.bind (run row27686Orientation.signs 32 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b18497a3a9839873b5732173a653b79263525371a34192a03270a9409740b79497a387a392a390a38493b193a983a2735273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram669_run0 : Option (Grid 12) := box27686_24_gram669_run0Rows.map Grid.ofRows
private theorem box27686_24_gram669_run0_eq : (box27686_24_gram668_left.bind (run row27686Orientation.signs 32 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b18497a3a9839873b5732173a653b79263525371a34192a03270a9409740b79497a387a392a390a38493b193a983a2735273a073914375a1a471a371537143717031)) = box27686_24_gram669_run0 := by decide +kernel

private def box27686_24_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram669_run0.bind (run row27686Orientation.signs 14 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b184))).map Grid.toRows)
private def box27686_24_gram669_run32 : Option (Grid 12) := box27686_24_gram669_run32Rows.map Grid.ofRows
private theorem box27686_24_gram669_run32_eq : (box27686_24_gram669_run0.bind (run row27686Orientation.signs 14 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b184)) = box27686_24_gram669_run32 := by decide +kernel

private theorem box27686_24_gram669_run : box27686_24_gram668_left.bind (run row27686Orientation.signs 46 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b18497a3a9839873b5732173a653b79263525371a34192a03270a9409740b79497a387a392a390a38493b193a983a2735273a073914375a1a471a371537143717031) = box27686_24_gram669_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b18497a3a9839873b5732173a653b79263525371a34192a03270a9409740b79497a387a392a390a38493b193a983a2735273a073914375a1a471a371537143717031 box27686_24_gram669_run0_eq (box27686_24_gram669_run32_eq)

def box27686_24_gram669 : Tree 12 := .close 46 0xba73b753b3a2ba32b732b532b261b3a9b398b19861a5b265b794b18497a3a9839873b5732173a653b79263525371a34192a03270a9409740b79497a387a392a390a38493b193a983a2735273a073914375a1a471a371537143717031
private theorem box27686_24_gram669_checked : box27686_24_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram669_run (by decide +kernel)

private def box27686_24_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram668_right.bind (run row27686Orientation.signs 32 0x529696a59671a62192a061a597a392a3a9839573a27352732173a073a653769263525371a34192a03270a9409740a2735273a073904375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram670_run0 : Option (Grid 12) := box27686_24_gram670_run0Rows.map Grid.ofRows
private theorem box27686_24_gram670_run0_eq : (box27686_24_gram668_right.bind (run row27686Orientation.signs 32 0x529696a59671a62192a061a597a392a3a9839573a27352732173a073a653769263525371a34192a03270a9409740a2735273a073904375a1a471a371537143717031)) = box27686_24_gram670_run0 := by decide +kernel

private def box27686_24_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram670_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_24_gram670_run32 : Option (Grid 12) := box27686_24_gram670_run32Rows.map Grid.ofRows
private theorem box27686_24_gram670_run32_eq : (box27686_24_gram670_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_24_gram670_run32 := by decide +kernel

private theorem box27686_24_gram670_run : box27686_24_gram668_right.bind (run row27686Orientation.signs 33 0x529696a59671a62192a061a597a392a3a9839573a27352732173a073a653769263525371a34192a03270a9409740a2735273a073904375a1a471a371537143717031) = box27686_24_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a59671a62192a061a597a392a3a9839573a27352732173a073a653769263525371a34192a03270a9409740a2735273a073904375a1a471a371537143717031 box27686_24_gram670_run0_eq (box27686_24_gram670_run32_eq)

def box27686_24_gram670 : Tree 12 := .close 33 0x529696a59671a62192a061a597a392a3a9839573a27352732173a073a653769263525371a34192a03270a9409740a2735273a073904375a1a471a371537143717031
private theorem box27686_24_gram670_checked : box27686_24_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram670_run (by decide +kernel)

def box27686_24_gram668 : Tree 12 := .split 13 0xa940b39898738793974087a3a0736372a3414031327043717031 1 7 (-100451590121312) box27686_24_gram669 box27686_24_gram670
private theorem box27686_24_gram668_checked : box27686_24_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram668_run box27686_24_gram668_left_eq box27686_24_gram668_right_eq box27686_24_gram669_checked box27686_24_gram670_checked

private def box27686_24_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram667_right.bind (run row27686Orientation.signs 21 0xb783b398b79487939873a94097409073974087a390a3a983a0736372a34140313270a940a07343717031))).map Grid.toRows)
private def box27686_24_gram671_run0 : Option (Grid 12) := box27686_24_gram671_run0Rows.map Grid.ofRows
private theorem box27686_24_gram671_run0_eq : (box27686_24_gram667_right.bind (run row27686Orientation.signs 21 0xb783b398b79487939873a94097409073974087a390a3a983a0736372a34140313270a940a07343717031)) = box27686_24_gram671_run0 := by decide +kernel

private theorem box27686_24_gram671_run : box27686_24_gram667_right.bind (run row27686Orientation.signs 21 0xb783b398b79487939873a94097409073974087a390a3a983a0736372a34140313270a940a07343717031) = box27686_24_gram671_run0 :=
  box27686_24_gram671_run0_eq

private def box27686_24_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram671_run0 0 0 1 7 (-100451590121312) false).map Grid.toRows)
private def box27686_24_gram671_left : Option (Grid 12) := box27686_24_gram671_leftRows.map Grid.ofRows
private theorem box27686_24_gram671_left_eq : splitChild? row27686Orientation.signs box27686_24_gram671_run0 0 0 1 7 (-100451590121312) false = box27686_24_gram671_left := by decide +kernel

private def box27686_24_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram671_run0 0 0 1 7 (-100451590121312) true).map Grid.toRows)
private def box27686_24_gram671_right : Option (Grid 12) := box27686_24_gram671_rightRows.map Grid.ofRows
private theorem box27686_24_gram671_right_eq : splitChild? row27686Orientation.signs box27686_24_gram671_run0 0 0 1 7 (-100451590121312) true = box27686_24_gram671_right := by decide +kernel

private def box27686_24_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram671_left.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b57395738573957154715371974084a797a387a38493a983914375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram672_run0 : Option (Grid 12) := box27686_24_gram672_run0Rows.map Grid.ofRows
private theorem box27686_24_gram672_run0_eq : (box27686_24_gram671_left.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b57395738573957154715371974084a797a387a38493a983914375a1a471a37143717031)) = box27686_24_gram672_run0 := by decide +kernel

private theorem box27686_24_gram672_run : box27686_24_gram671_left.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b57395738573957154715371974084a797a387a38493a983914375a1a471a37143717031) = box27686_24_gram672_run0 :=
  box27686_24_gram672_run0_eq

def box27686_24_gram672 : Tree 12 := .close 23 0x85b995b8b59885a49873b57395738573957154715371974084a797a387a38493a983914375a1a471a37143717031
private theorem box27686_24_gram672_checked : box27686_24_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram672_run (by decide +kernel)

private def box27686_24_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram671_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a9839873a273827352732173a073a653ba926352a34192a03270a940b26587a392a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram673_run0 : Option (Grid 12) := box27686_24_gram673_run0Rows.map Grid.ofRows
private theorem box27686_24_gram673_run0_eq : (box27686_24_gram671_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a9839873a273827352732173a073a653ba926352a34192a03270a940b26587a392a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031)) = box27686_24_gram673_run0 := by decide +kernel

private def box27686_24_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram673_run0.bind (run row27686Orientation.signs 15 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a983))).map Grid.toRows)
private def box27686_24_gram673_run32 : Option (Grid 12) := box27686_24_gram673_run32Rows.map Grid.ofRows
private theorem box27686_24_gram673_run32_eq : (box27686_24_gram673_run0.bind (run row27686Orientation.signs 15 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a983)) = box27686_24_gram673_run32 := by decide +kernel

private theorem box27686_24_gram673_run : box27686_24_gram671_right.bind (run row27686Orientation.signs 47 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a9839873a273827352732173a073a653ba926352a34192a03270a940b26587a392a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031) = box27686_24_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a9839873a273827352732173a073a653ba926352a34192a03270a940b26587a392a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031 box27686_24_gram673_run0_eq (box27686_24_gram673_run32_eq)

def box27686_24_gram673 : Tree 12 := .close 47 0xb253b3a2b562ba32b532b26132a0b3a9b2a8b398b19861a5b265b184a9839873a273827352732173a073a653ba926352a34192a03270a940b26587a392a390a38493b193a983b573a27352738173a073914375a1a471a371537143717031
private theorem box27686_24_gram673_checked : box27686_24_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram671_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram673_run (by decide +kernel)

def box27686_24_gram671 : Tree 12 := .split 21 0xb783b398b79487939873a94097409073974087a390a3a983a0736372a34140313270a940a07343717031 1 7 (-100451590121312) box27686_24_gram672 box27686_24_gram673
private theorem box27686_24_gram671_checked : box27686_24_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram667_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram671_run box27686_24_gram671_left_eq box27686_24_gram671_right_eq box27686_24_gram672_checked box27686_24_gram673_checked

def box27686_24_gram667 : Tree 12 := .split 12 0x984084938471981084a78073914387a175a1a47143717031 3 7 (13352094086523) box27686_24_gram668 box27686_24_gram671
private theorem box27686_24_gram667_checked : box27686_24_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram663_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram667_run box27686_24_gram667_left_eq box27686_24_gram667_right_eq box27686_24_gram668_checked box27686_24_gram671_checked

def box27686_24_gram663 : Tree 12 := .split 7 0x97a387a3a341a940a073a471a341 1 7 (-106133392324147) box27686_24_gram664 box27686_24_gram667
private theorem box27686_24_gram663_checked : box27686_24_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram663_run box27686_24_gram663_left_eq box27686_24_gram663_right_eq box27686_24_gram664_checked box27686_24_gram667_checked

private def box27686_24_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram662_right.bind (run row27686Orientation.signs 10 0x98a397a3a341a94084a787a3a07387a1a471a341))).map Grid.toRows)
private def box27686_24_gram674_run0 : Option (Grid 12) := box27686_24_gram674_run0Rows.map Grid.ofRows
private theorem box27686_24_gram674_run0_eq : (box27686_24_gram662_right.bind (run row27686Orientation.signs 10 0x98a397a3a341a94084a787a3a07387a1a471a341)) = box27686_24_gram674_run0 := by decide +kernel

private theorem box27686_24_gram674_run : box27686_24_gram662_right.bind (run row27686Orientation.signs 10 0x98a397a3a341a94084a787a3a07387a1a471a341) = box27686_24_gram674_run0 :=
  box27686_24_gram674_run0_eq

private def box27686_24_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram674_run0 0 0 1 7 (-106133392324147) false).map Grid.toRows)
private def box27686_24_gram674_left : Option (Grid 12) := box27686_24_gram674_leftRows.map Grid.ofRows
private theorem box27686_24_gram674_left_eq : splitChild? row27686Orientation.signs box27686_24_gram674_run0 0 0 1 7 (-106133392324147) false = box27686_24_gram674_left := by decide +kernel

private def box27686_24_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram674_run0 0 0 1 7 (-106133392324147) true).map Grid.toRows)
private def box27686_24_gram674_right : Option (Grid 12) := box27686_24_gram674_rightRows.map Grid.ofRows
private theorem box27686_24_gram674_right_eq : splitChild? row27686Orientation.signs box27686_24_gram674_run0 0 0 1 7 (-106133392324147) true = box27686_24_gram674_right := by decide +kernel

private def box27686_24_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram674_left.bind (run row27686Orientation.signs 18 0x974087a390a3a983a051a3414031a94098408493a0738073507375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram675_run0 : Option (Grid 12) := box27686_24_gram675_run0Rows.map Grid.ofRows
private theorem box27686_24_gram675_run0_eq : (box27686_24_gram674_left.bind (run row27686Orientation.signs 18 0x974087a390a3a983a051a3414031a94098408493a0738073507375a1a471847143717031)) = box27686_24_gram675_run0 := by decide +kernel

private theorem box27686_24_gram675_run : box27686_24_gram674_left.bind (run row27686Orientation.signs 18 0x974087a390a3a983a051a3414031a94098408493a0738073507375a1a471847143717031) = box27686_24_gram675_run0 :=
  box27686_24_gram675_run0_eq

private def box27686_24_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram675_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram675_left : Option (Grid 12) := box27686_24_gram675_leftRows.map Grid.ofRows
private theorem box27686_24_gram675_left_eq : splitChild? row27686Orientation.signs box27686_24_gram675_run0 0 0 3 7 (13352094086523) false = box27686_24_gram675_left := by decide +kernel

private def box27686_24_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram675_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram675_right : Option (Grid 12) := box27686_24_gram675_rightRows.map Grid.ofRows
private theorem box27686_24_gram675_right_eq : splitChild? row27686Orientation.signs box27686_24_gram675_run0 0 0 3 7 (13352094086523) true = box27686_24_gram675_right := by decide +kernel

private def box27686_24_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram675_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba839873a273527391738173a073a34132709740b39887a387939873907343717031))).map Grid.toRows)
private def box27686_24_gram676_run0 : Option (Grid 12) := box27686_24_gram676_run0Rows.map Grid.ofRows
private theorem box27686_24_gram676_run0_eq : (box27686_24_gram675_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba839873a273527391738173a073a34132709740b39887a387939873907343717031)) = box27686_24_gram676_run0 := by decide +kernel

private def box27686_24_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram676_run0.bind (run row27686Orientation.signs 5 0xb753b562b732b3a9a9b8))).map Grid.toRows)
private def box27686_24_gram676_run32 : Option (Grid 12) := box27686_24_gram676_run32Rows.map Grid.ofRows
private theorem box27686_24_gram676_run32_eq : (box27686_24_gram676_run0.bind (run row27686Orientation.signs 5 0xb753b562b732b3a9a9b8)) = box27686_24_gram676_run32 := by decide +kernel

private theorem box27686_24_gram676_run : box27686_24_gram675_left.bind (run row27686Orientation.signs 37 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba839873a273527391738173a073a34132709740b39887a387939873907343717031) = box27686_24_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba839873a273527391738173a073a34132709740b39887a387939873907343717031 box27686_24_gram676_run0_eq (box27686_24_gram676_run32_eq)

def box27686_24_gram676 : Tree 12 := .close 37 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba839873a273527391738173a073a34132709740b39887a387939873907343717031
private theorem box27686_24_gram676_checked : box27686_24_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram676_run (by decide +kernel)

private def box27686_24_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram675_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193ba839873b573a27352739173907332a097409140b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b39887a3879398739073537143717031))).map Grid.toRows)
private def box27686_24_gram677_run0 : Option (Grid 12) := box27686_24_gram677_run0Rows.map Grid.ofRows
private theorem box27686_24_gram677_run0_eq : (box27686_24_gram675_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193ba839873b573a27352739173907332a097409140b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b39887a3879398739073537143717031)) = box27686_24_gram677_run0 := by decide +kernel

private def box27686_24_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram677_run0.bind (run row27686Orientation.signs 22 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193))).map Grid.toRows)
private def box27686_24_gram677_run32 : Option (Grid 12) := box27686_24_gram677_run32Rows.map Grid.ofRows
private theorem box27686_24_gram677_run32_eq : (box27686_24_gram677_run0.bind (run row27686Orientation.signs 22 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193)) = box27686_24_gram677_run32 := by decide +kernel

private theorem box27686_24_gram677_run : box27686_24_gram675_right.bind (run row27686Orientation.signs 54 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193ba839873b573a27352739173907332a097409140b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b39887a3879398739073537143717031) = box27686_24_gram677_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193ba839873b573a27352739173907332a097409140b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b39887a3879398739073537143717031 box27686_24_gram677_run0_eq (box27686_24_gram677_run32_eq)

def box27686_24_gram677 : Tree 12 := .close 54 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273b732ba81b781a940b7a8b398b198b1a5b26587938193ba839873b573a27352739173907332a097409140b7a8b39887a375a38793ba83b7839873a0739073a341403132709740b39887a3879398739073537143717031
private theorem box27686_24_gram677_checked : box27686_24_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram677_run (by decide +kernel)

def box27686_24_gram675 : Tree 12 := .split 18 0x974087a390a3a983a051a3414031a94098408493a0738073507375a1a471847143717031 3 7 (13352094086523) box27686_24_gram676 box27686_24_gram677
private theorem box27686_24_gram675_checked : box27686_24_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram675_run box27686_24_gram675_left_eq box27686_24_gram675_right_eq box27686_24_gram676_checked box27686_24_gram677_checked

private def box27686_24_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram674_right.bind (run row27686Orientation.signs 12 0xa3414031a94098408493a073807375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram678_run0 : Option (Grid 12) := box27686_24_gram678_run0Rows.map Grid.ofRows
private theorem box27686_24_gram678_run0_eq : (box27686_24_gram674_right.bind (run row27686Orientation.signs 12 0xa3414031a94098408493a073807375a1a471847143717031)) = box27686_24_gram678_run0 := by decide +kernel

private theorem box27686_24_gram678_run : box27686_24_gram674_right.bind (run row27686Orientation.signs 12 0xa3414031a94098408493a073807375a1a471847143717031) = box27686_24_gram678_run0 :=
  box27686_24_gram678_run0_eq

private def box27686_24_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram678_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram678_left : Option (Grid 12) := box27686_24_gram678_leftRows.map Grid.ofRows
private theorem box27686_24_gram678_left_eq : splitChild? row27686Orientation.signs box27686_24_gram678_run0 0 0 3 7 (13352094086523) false = box27686_24_gram678_left := by decide +kernel

private def box27686_24_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram678_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram678_right : Option (Grid 12) := box27686_24_gram678_rightRows.map Grid.ofRows
private theorem box27686_24_gram678_right_eq : splitChild? row27686Orientation.signs box27686_24_gram678_run0 0 0 3 7 (13352094086523) true = box27686_24_gram678_right := by decide +kernel

private def box27686_24_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram678_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b26575a392a390a3ba83b57352735371a940b7a8b3988793ba83b78398739740b39890a387939873a273a34140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_24_gram679_run0 : Option (Grid 12) := box27686_24_gram679_run0Rows.map Grid.ofRows
private theorem box27686_24_gram679_run0_eq : (box27686_24_gram678_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b26575a392a390a3ba83b57352735371a940b7a8b3988793ba83b78398739740b39890a387939873a273a34140313270a940974087a375a390a3a073537143717031)) = box27686_24_gram679_run0 := by decide +kernel

private def box27686_24_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram679_run0.bind (run row27686Orientation.signs 26 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b265))).map Grid.toRows)
private def box27686_24_gram679_run32 : Option (Grid 12) := box27686_24_gram679_run32Rows.map Grid.ofRows
private theorem box27686_24_gram679_run32_eq : (box27686_24_gram679_run0.bind (run row27686Orientation.signs 26 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b265)) = box27686_24_gram679_run32 := by decide +kernel

private theorem box27686_24_gram679_run : box27686_24_gram678_left.bind (run row27686Orientation.signs 58 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b26575a392a390a3ba83b57352735371a940b7a8b3988793ba83b78398739740b39890a387939873a273a34140313270a940974087a375a390a3a073537143717031) = box27686_24_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b26575a392a390a3ba83b57352735371a940b7a8b3988793ba83b78398739740b39890a387939873a273a34140313270a940974087a375a390a3a073537143717031 box27686_24_gram679_run0_eq (box27686_24_gram679_run32_eq)

def box27686_24_gram679 : Tree 12 := .close 58 0x52b6b573b562b732b7a8b2a8b398b375b265ba939873b5738273b792ba32b375b2658793b573b792537192a0a9409740b7a8b26575a392a390a3ba83b57352735371a940b7a8b3988793ba83b78398739740b39890a387939873a273a34140313270a940974087a375a390a3a073537143717031
private theorem box27686_24_gram679_checked : box27686_24_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram678_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram679_run (by decide +kernel)

private def box27686_24_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram678_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83b573a9409740b7a8b39892a390a3ba83b7839873a9409740b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031))).map Grid.toRows)
private def box27686_24_gram680_run0 : Option (Grid 12) := box27686_24_gram680_run0Rows.map Grid.ofRows
private theorem box27686_24_gram680_run0_eq : (box27686_24_gram678_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83b573a9409740b7a8b39892a390a3ba83b7839873a9409740b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031)) = box27686_24_gram680_run0 := by decide +kernel

private def box27686_24_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram680_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83))).map Grid.toRows)
private def box27686_24_gram680_run32 : Option (Grid 12) := box27686_24_gram680_run32Rows.map Grid.ofRows
private theorem box27686_24_gram680_run32_eq : (box27686_24_gram680_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83)) = box27686_24_gram680_run32 := by decide +kernel

private def box27686_24_gram680_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram680_run32.bind (run row27686Orientation.signs 4 0xb753b562b732b2a8))).map Grid.toRows)
private def box27686_24_gram680_run64 : Option (Grid 12) := box27686_24_gram680_run64Rows.map Grid.ofRows
private theorem box27686_24_gram680_run64_eq : (box27686_24_gram680_run32.bind (run row27686Orientation.signs 4 0xb753b562b732b2a8)) = box27686_24_gram680_run64 := by decide +kernel

private theorem box27686_24_gram680_run : box27686_24_gram678_right.bind (run row27686Orientation.signs 68 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83b573a9409740b7a8b39892a390a3ba83b7839873a9409740b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031) = box27686_24_gram680_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83b573a9409740b7a8b39892a390a3ba83b7839873a9409740b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031 box27686_24_gram680_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83 box27686_24_gram680_run32_eq (box27686_24_gram680_run64_eq))

def box27686_24_gram680 : Tree 12 := .close 68 0xb753b562b732b2a852b6b265ba93b573b732a9b8b7a8b2a852b6b375b265b573ba92b792a9409740b7a8b2a8b398b2659873b5738273ba92b792ba3292a0b7a8b26590a38793ba83b573a9409740b7a8b39892a390a3ba83b7839873a9409740b39890a3879398735273a940974087a375a390a3a273a073a34140313270a940a073537143717031
private theorem box27686_24_gram680_checked : box27686_24_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram678_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram680_run (by decide +kernel)

def box27686_24_gram678 : Tree 12 := .split 12 0xa3414031a94098408493a073807375a1a471847143717031 3 7 (13352094086523) box27686_24_gram679 box27686_24_gram680
private theorem box27686_24_gram678_checked : box27686_24_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram678_run box27686_24_gram678_left_eq box27686_24_gram678_right_eq box27686_24_gram679_checked box27686_24_gram680_checked

def box27686_24_gram674 : Tree 12 := .split 10 0x98a397a3a341a94084a787a3a07387a1a471a341 1 7 (-106133392324147) box27686_24_gram675 box27686_24_gram678
private theorem box27686_24_gram674_checked : box27686_24_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram674_run box27686_24_gram674_left_eq box27686_24_gram674_right_eq box27686_24_gram675_checked box27686_24_gram678_checked

def box27686_24_gram662 : Tree 12 := .split 2 0x43717031 1 10 (151587809946824) box27686_24_gram663 box27686_24_gram674
theorem box27686_24_gram662_checked : box27686_24_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram644_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram662_run box27686_24_gram662_left_eq box27686_24_gram662_right_eq box27686_24_gram663_checked box27686_24_gram674_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
