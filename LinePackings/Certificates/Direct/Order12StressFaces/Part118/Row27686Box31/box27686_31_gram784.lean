module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram783_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram784_run0 : Option (Grid 12) := box27686_31_gram784_run0Rows.map Grid.ofRows
private theorem box27686_31_gram784_run0_eq : (box27686_31_gram783_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031)) = box27686_31_gram784_run0 := by decide +kernel

private theorem box27686_31_gram784_run : box27686_31_gram783_left.bind (run row27686Orientation.signs 14 0x984084938073987184714031974084a787a3a471a371437197417031) = box27686_31_gram784_run0 :=
  box27686_31_gram784_run0_eq

private def box27686_31_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram784_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram784_left : Option (Grid 12) := box27686_31_gram784_leftRows.map Grid.ofRows
private theorem box27686_31_gram784_left_eq : splitChild? row27686Orientation.signs box27686_31_gram784_run0 0 0 1 10 (152168384766561) false = box27686_31_gram784_left := by decide +kernel

private def box27686_31_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram784_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram784_right : Option (Grid 12) := box27686_31_gram784_rightRows.map Grid.ofRows
private theorem box27686_31_gram784_right_eq : splitChild? row27686Orientation.signs box27686_31_gram784_run0 0 0 1 10 (152168384766561) true = box27686_31_gram784_right := by decide +kernel

private def box27686_31_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram784_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_31_gram785_run0 : Option (Grid 12) := box27686_31_gram785_run0Rows.map Grid.ofRows
private theorem box27686_31_gram785_run0_eq : (box27686_31_gram784_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram785_run0 := by decide +kernel

private theorem box27686_31_gram785_run : box27686_31_gram784_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram785_run0 :=
  box27686_31_gram785_run0_eq

private def box27686_31_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram785_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram785_left : Option (Grid 12) := box27686_31_gram785_leftRows.map Grid.ofRows
private theorem box27686_31_gram785_left_eq : splitChild? row27686Orientation.signs box27686_31_gram785_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram785_left := by decide +kernel

private def box27686_31_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram785_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram785_right : Option (Grid 12) := box27686_31_gram785_rightRows.map Grid.ofRows
private theorem box27686_31_gram785_right_eq : splitChild? row27686Orientation.signs box27686_31_gram785_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram785_right := by decide +kernel

private def box27686_31_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram785_left.bind (run row27686Orientation.signs 14 0xb39887939873974091409073974087a3a34140313270907343717031))).map Grid.toRows)
private def box27686_31_gram786_run0 : Option (Grid 12) := box27686_31_gram786_run0Rows.map Grid.ofRows
private theorem box27686_31_gram786_run0_eq : (box27686_31_gram785_left.bind (run row27686Orientation.signs 14 0xb39887939873974091409073974087a3a34140313270907343717031)) = box27686_31_gram786_run0 := by decide +kernel

private theorem box27686_31_gram786_run : box27686_31_gram785_left.bind (run row27686Orientation.signs 14 0xb39887939873974091409073974087a3a34140313270907343717031) = box27686_31_gram786_run0 :=
  box27686_31_gram786_run0_eq

private def box27686_31_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram786_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram786_left : Option (Grid 12) := box27686_31_gram786_leftRows.map Grid.ofRows
private theorem box27686_31_gram786_left_eq : splitChild? row27686Orientation.signs box27686_31_gram786_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram786_left := by decide +kernel

private def box27686_31_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram786_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram786_right : Option (Grid 12) := box27686_31_gram786_rightRows.map Grid.ofRows
private theorem box27686_31_gram786_right_eq : splitChild? row27686Orientation.signs box27686_31_gram786_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram786_right := by decide +kernel

private def box27686_31_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram786_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b3a9a9b8b7a89873b573ba81b781a9409740b398b1988793b193987391738173a0515031403132709740a07390735073a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram787_run0 : Option (Grid 12) := box27686_31_gram787_run0Rows.map Grid.ofRows
private theorem box27686_31_gram787_run0_eq : (box27686_31_gram786_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b3a9a9b8b7a89873b573ba81b781a9409740b398b1988793b193987391738173a0515031403132709740a07390735073a471a371537143717031)) = box27686_31_gram787_run0 := by decide +kernel

private def box27686_31_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram787_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_31_gram787_run32 : Option (Grid 12) := box27686_31_gram787_run32Rows.map Grid.ofRows
private theorem box27686_31_gram787_run32_eq : (box27686_31_gram787_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_31_gram787_run32 := by decide +kernel

private theorem box27686_31_gram787_run : box27686_31_gram786_left.bind (run row27686Orientation.signs 34 0xb265b573b2735273b753b3a9a9b8b7a89873b573ba81b781a9409740b398b1988793b193987391738173a0515031403132709740a07390735073a471a371537143717031) = box27686_31_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b2735273b753b3a9a9b8b7a89873b573ba81b781a9409740b398b1988793b193987391738173a0515031403132709740a07390735073a471a371537143717031 box27686_31_gram787_run0_eq (box27686_31_gram787_run32_eq)

def box27686_31_gram787 : Tree 12 := .close 34 0xb265b573b2735273b753b3a9a9b8b7a89873b573ba81b781a9409740b398b1988793b193987391738173a0515031403132709740a07390735073a471a371537143717031
private theorem box27686_31_gram787_checked : box27686_31_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram787_run (by decide +kernel)

private def box27686_31_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram786_right.bind (run row27686Orientation.signs 32 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573a273827352739173817390736052ba81b78153715031403132a032709740b7a8b19887a375a3b193ba83a27352738173a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram788_run0 : Option (Grid 12) := box27686_31_gram788_run0Rows.map Grid.ofRows
private theorem box27686_31_gram788_run0_eq : (box27686_31_gram786_right.bind (run row27686Orientation.signs 32 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573a273827352739173817390736052ba81b78153715031403132a032709740b7a8b19887a375a3b193ba83a27352738173a073914375a1a471a371537143717031)) = box27686_31_gram788_run0 := by decide +kernel

private def box27686_31_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram788_run0.bind (run row27686Orientation.signs 32 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573))).map Grid.toRows)
private def box27686_31_gram788_run32 : Option (Grid 12) := box27686_31_gram788_run32Rows.map Grid.ofRows
private theorem box27686_31_gram788_run32_eq : (box27686_31_gram788_run0.bind (run row27686Orientation.signs 32 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573)) = box27686_31_gram788_run32 := by decide +kernel

private def box27686_31_gram788_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram788_run32.bind (run row27686Orientation.signs 6 0xb15353b2b562b162b3526152))).map Grid.toRows)
private def box27686_31_gram788_run64 : Option (Grid 12) := box27686_31_gram788_run64Rows.map Grid.ofRows
private theorem box27686_31_gram788_run64_eq : (box27686_31_gram788_run32.bind (run row27686Orientation.signs 6 0xb15353b2b562b162b3526152)) = box27686_31_gram788_run64 := by decide +kernel

private theorem box27686_31_gram788_run : box27686_31_gram786_right.bind (run row27686Orientation.signs 70 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573a273827352739173817390736052ba81b78153715031403132a032709740b7a8b19887a375a3b193ba83a27352738173a073914375a1a471a371537143717031) = box27686_31_gram788_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573a273827352739173817390736052ba81b78153715031403132a032709740b7a8b19887a375a3b193ba83a27352738173a073914375a1a471a371537143717031 box27686_31_gram788_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573 box27686_31_gram788_run32_eq (box27686_31_gram788_run64_eq))

def box27686_31_gram788 : Tree 12 := .close 70 0xb15353b2b562b162b3526152b532b132b261b3a9a9b8b2a8b19852b6b1a561a59873b5738273917381732173a6536352b732ba81b781a94097406320b7a8b2a8b398b198b26587939873b573a273827352739173817390736052ba81b78153715031403132a032709740b7a8b19887a375a3b193ba83a27352738173a073914375a1a471a371537143717031
private theorem box27686_31_gram788_checked : box27686_31_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram788_run (by decide +kernel)

def box27686_31_gram786 : Tree 12 := .split 14 0xb39887939873974091409073974087a3a34140313270907343717031 1 7 (-114460207341170) box27686_31_gram787 box27686_31_gram788
private theorem box27686_31_gram786_checked : box27686_31_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram785_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram786_run box27686_31_gram786_left_eq box27686_31_gram786_right_eq box27686_31_gram787_checked box27686_31_gram788_checked

private def box27686_31_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram785_right.bind (run row27686Orientation.signs 9 0xb3989873974087a38793a341403143717031))).map Grid.toRows)
private def box27686_31_gram789_run0 : Option (Grid 12) := box27686_31_gram789_run0Rows.map Grid.ofRows
private theorem box27686_31_gram789_run0_eq : (box27686_31_gram785_right.bind (run row27686Orientation.signs 9 0xb3989873974087a38793a341403143717031)) = box27686_31_gram789_run0 := by decide +kernel

private theorem box27686_31_gram789_run : box27686_31_gram785_right.bind (run row27686Orientation.signs 9 0xb3989873974087a38793a341403143717031) = box27686_31_gram789_run0 :=
  box27686_31_gram789_run0_eq

private def box27686_31_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram789_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram789_left : Option (Grid 12) := box27686_31_gram789_leftRows.map Grid.ofRows
private theorem box27686_31_gram789_left_eq : splitChild? row27686Orientation.signs box27686_31_gram789_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram789_left := by decide +kernel

private def box27686_31_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram789_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram789_right : Option (Grid 12) := box27686_31_gram789_rightRows.map Grid.ofRows
private theorem box27686_31_gram789_right_eq : splitChild? row27686Orientation.signs box27686_31_gram789_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram789_right := by decide +kernel

private def box27686_31_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram789_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b1938173a07390739143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram790_run0 : Option (Grid 12) := box27686_31_gram790_run0Rows.map Grid.ofRows
private theorem box27686_31_gram790_run0_eq : (box27686_31_gram789_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b1938173a07390739143a471a37143717031)) = box27686_31_gram790_run0 := by decide +kernel

private theorem box27686_31_gram790_run : box27686_31_gram789_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b1938173a07390739143a471a37143717031) = box27686_31_gram790_run0 :=
  box27686_31_gram790_run0_eq

def box27686_31_gram790 : Tree 12 := .close 24 0x52b6b265b573b273b781b3a9a9b8b7a887935273ba813270a9409740b198b1938173a07390739143a471a37143717031
private theorem box27686_31_gram790_checked : box27686_31_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram790_run (by decide +kernel)

private def box27686_31_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram789_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b781b3a9a9b8b7a8b39887939873ba813270a9409740b19887a3b1938173a0739073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram791_run0 : Option (Grid 12) := box27686_31_gram791_run0Rows.map Grid.ofRows
private theorem box27686_31_gram791_run0_eq : (box27686_31_gram789_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b781b3a9a9b8b7a8b39887939873ba813270a9409740b19887a3b1938173a0739073914375a1a471a371537143717031)) = box27686_31_gram791_run0 := by decide +kernel

private theorem box27686_31_gram791_run : box27686_31_gram789_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b781b3a9a9b8b7a8b39887939873ba813270a9409740b19887a3b1938173a0739073914375a1a471a371537143717031) = box27686_31_gram791_run0 :=
  box27686_31_gram791_run0_eq

def box27686_31_gram791 : Tree 12 := .close 29 0x52b6b265b573b2735273b781b3a9a9b8b7a8b39887939873ba813270a9409740b19887a3b1938173a0739073914375a1a471a371537143717031
private theorem box27686_31_gram791_checked : box27686_31_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram791_run (by decide +kernel)

def box27686_31_gram789 : Tree 12 := .split 9 0xb3989873974087a38793a341403143717031 1 7 (-114460207341170) box27686_31_gram790 box27686_31_gram791
private theorem box27686_31_gram789_checked : box27686_31_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram785_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram789_run box27686_31_gram789_left_eq box27686_31_gram789_right_eq box27686_31_gram790_checked box27686_31_gram791_checked

def box27686_31_gram785 : Tree 12 := .split 2 0x75a1a471 3 7 (-7054349415458) box27686_31_gram786 box27686_31_gram789
private theorem box27686_31_gram785_checked : box27686_31_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram784_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram785_run box27686_31_gram785_left_eq box27686_31_gram785_right_eq box27686_31_gram786_checked box27686_31_gram789_checked

private def box27686_31_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram784_right.bind (run row27686Orientation.signs 10 0xa983a341a031a940507375a1a471a371a041a031))).map Grid.toRows)
private def box27686_31_gram792_run0 : Option (Grid 12) := box27686_31_gram792_run0Rows.map Grid.ofRows
private theorem box27686_31_gram792_run0_eq : (box27686_31_gram784_right.bind (run row27686Orientation.signs 10 0xa983a341a031a940507375a1a471a371a041a031)) = box27686_31_gram792_run0 := by decide +kernel

private theorem box27686_31_gram792_run : box27686_31_gram784_right.bind (run row27686Orientation.signs 10 0xa983a341a031a940507375a1a471a371a041a031) = box27686_31_gram792_run0 :=
  box27686_31_gram792_run0_eq

private def box27686_31_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram792_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram792_left : Option (Grid 12) := box27686_31_gram792_leftRows.map Grid.ofRows
private theorem box27686_31_gram792_left_eq : splitChild? row27686Orientation.signs box27686_31_gram792_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram792_left := by decide +kernel

private def box27686_31_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram792_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram792_right : Option (Grid 12) := box27686_31_gram792_rightRows.map Grid.ofRows
private theorem box27686_31_gram792_right_eq : splitChild? row27686Orientation.signs box27686_31_gram792_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram792_right := by decide +kernel

private def box27686_31_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram792_left.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873a273827391738173503132a0a9409740b3a8b39887a390a38793a9839873a27354715371a34140313270a940974087a375a390a38493a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram793_run0 : Option (Grid 12) := box27686_31_gram793_run0Rows.map Grid.ofRows
private theorem box27686_31_gram793_run0_eq : (box27686_31_gram792_left.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873a273827391738173503132a0a9409740b3a8b39887a390a38793a9839873a27354715371a34140313270a940974087a375a390a38493a073a371537143717031)) = box27686_31_gram793_run0 := by decide +kernel

private def box27686_31_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram793_run0.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873))).map Grid.toRows)
private def box27686_31_gram793_run32 : Option (Grid 12) := box27686_31_gram793_run32Rows.map Grid.ofRows
private theorem box27686_31_gram793_run32_eq : (box27686_31_gram793_run0.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873)) = box27686_31_gram793_run32 := by decide +kernel

private def box27686_31_gram793_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram793_run32.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052))).map Grid.toRows)
private def box27686_31_gram793_run64 : Option (Grid 12) := box27686_31_gram793_run64Rows.map Grid.ofRows
private theorem box27686_31_gram793_run64_eq : (box27686_31_gram793_run32.bind (run row27686Orientation.signs 32 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052)) = box27686_31_gram793_run64 := by decide +kernel

private def box27686_31_gram793_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram793_run64.bind (run row27686Orientation.signs 2 0x98b698b5))).map Grid.toRows)
private def box27686_31_gram793_run96 : Option (Grid 12) := box27686_31_gram793_run96Rows.map Grid.ofRows
private theorem box27686_31_gram793_run96_eq : (box27686_31_gram793_run64.bind (run row27686Orientation.signs 2 0x98b698b5)) = box27686_31_gram793_run96 := by decide +kernel

private theorem box27686_31_gram793_run : box27686_31_gram792_left.bind (run row27686Orientation.signs 98 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873a273827391738173503132a0a9409740b3a8b39887a390a38793a9839873a27354715371a34140313270a940974087a375a390a38493a073a371537143717031) = box27686_31_gram793_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873a273827391738173503132a0a9409740b3a8b39887a390a38793a9839873a27354715371a34140313270a940974087a375a390a38493a073a371537143717031 box27686_31_gram793_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873 box27686_31_gram793_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052 box27686_31_gram793_run64_eq (box27686_31_gram793_run96_eq)))

def box27686_31_gram793 : Tree 12 := .close 98 0x98b698b596b586b585b4b57395738573b56295629652b352b73275329621862192a0b490a940961052b661a5b26590a3b493b5739573b073a653b792b062b35263526052632052b6b26597a392a3b573217360a2b792847192a0a9b8b7a8b2a8b265b083b573a273527385a182a1ba81b78132a0b7a8b398b1988793b193ba8397839873a273827391738173503132a0a9409740b3a8b39887a390a38793a9839873a27354715371a34140313270a940974087a375a390a38493a073a371537143717031
private theorem box27686_31_gram793_checked : box27686_31_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram793_run (by decide +kernel)

private def box27686_31_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram792_right.bind (run row27686Orientation.signs 32 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793b193ba839873a27382735273917332a0a9409740b3a8b39887a381a390a39873a2735371a051a341503140313270a940974087a375a390a3a073537143717031))).map Grid.toRows)
private def box27686_31_gram794_run0 : Option (Grid 12) := box27686_31_gram794_run0Rows.map Grid.ofRows
private theorem box27686_31_gram794_run0_eq : (box27686_31_gram792_right.bind (run row27686Orientation.signs 32 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793b193ba839873a27382735273917332a0a9409740b3a8b39887a381a390a39873a2735371a051a341503140313270a940974087a375a390a3a073537143717031)) = box27686_31_gram794_run0 := by decide +kernel

private def box27686_31_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram794_run0.bind (run row27686Orientation.signs 28 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793))).map Grid.toRows)
private def box27686_31_gram794_run32 : Option (Grid 12) := box27686_31_gram794_run32Rows.map Grid.ofRows
private theorem box27686_31_gram794_run32_eq : (box27686_31_gram794_run0.bind (run row27686Orientation.signs 28 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793)) = box27686_31_gram794_run32 := by decide +kernel

private theorem box27686_31_gram794_run : box27686_31_gram792_right.bind (run row27686Orientation.signs 60 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793b193ba839873a27382735273917332a0a9409740b3a8b39887a381a390a39873a2735371a051a341503140313270a940974087a375a390a3a073537143717031) = box27686_31_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793b193ba839873a27382735273917332a0a9409740b3a8b39887a381a390a39873a2735371a051a341503140313270a940974087a375a390a3a073537143717031 box27686_31_gram794_run0_eq (box27686_31_gram794_run32_eq)

def box27686_31_gram794 : Tree 12 := .close 60 0xa152a25152b621a5b573b792b562b39752b6b26597a392a3b5732173b732a9b8b7a8b2a8b265b57382a1ba81b78192a0b7a8b398b1988793b193ba839873a27382735273917332a0a9409740b3a8b39887a381a390a39873a2735371a051a341503140313270a940974087a375a390a3a073537143717031
private theorem box27686_31_gram794_checked : box27686_31_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram794_run (by decide +kernel)

def box27686_31_gram792 : Tree 12 := .split 10 0xa983a341a031a940507375a1a471a371a041a031 3 7 (-7054349415458) box27686_31_gram793 box27686_31_gram794
private theorem box27686_31_gram792_checked : box27686_31_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram784_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram792_run box27686_31_gram792_left_eq box27686_31_gram792_right_eq box27686_31_gram793_checked box27686_31_gram794_checked

def box27686_31_gram784 : Tree 12 := .split 14 0x984084938073987184714031974084a787a3a471a371437197417031 1 10 (152168384766561) box27686_31_gram785 box27686_31_gram792
theorem box27686_31_gram784_checked : box27686_31_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram783_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram784_run box27686_31_gram784_left_eq box27686_31_gram784_right_eq box27686_31_gram785_checked box27686_31_gram792_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
