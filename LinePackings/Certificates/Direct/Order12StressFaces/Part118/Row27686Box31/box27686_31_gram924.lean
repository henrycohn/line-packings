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
private def box27686_31_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram923_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram924_run0 : Option (Grid 12) := box27686_31_gram924_run0Rows.map Grid.ofRows
private theorem box27686_31_gram924_run0_eq : (box27686_31_gram923_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031)) = box27686_31_gram924_run0 := by decide +kernel

private theorem box27686_31_gram924_run : box27686_31_gram923_left.bind (run row27686Orientation.signs 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031) = box27686_31_gram924_run0 :=
  box27686_31_gram924_run0_eq

private def box27686_31_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram924_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram924_left : Option (Grid 12) := box27686_31_gram924_leftRows.map Grid.ofRows
private theorem box27686_31_gram924_left_eq : splitChild? row27686Orientation.signs box27686_31_gram924_run0 0 0 1 10 (152168384766561) false = box27686_31_gram924_left := by decide +kernel

private def box27686_31_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram924_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram924_right : Option (Grid 12) := box27686_31_gram924_rightRows.map Grid.ofRows
private theorem box27686_31_gram924_right_eq : splitChild? row27686Orientation.signs box27686_31_gram924_run0 0 0 1 10 (152168384766561) true = box27686_31_gram924_right := by decide +kernel

private def box27686_31_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram924_left.bind (run row27686Orientation.signs 5 0xa0515371507375a1a471))).map Grid.toRows)
private def box27686_31_gram925_run0 : Option (Grid 12) := box27686_31_gram925_run0Rows.map Grid.ofRows
private theorem box27686_31_gram925_run0_eq : (box27686_31_gram924_left.bind (run row27686Orientation.signs 5 0xa0515371507375a1a471)) = box27686_31_gram925_run0 := by decide +kernel

private theorem box27686_31_gram925_run : box27686_31_gram924_left.bind (run row27686Orientation.signs 5 0xa0515371507375a1a471) = box27686_31_gram925_run0 :=
  box27686_31_gram925_run0_eq

private def box27686_31_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram925_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram925_left : Option (Grid 12) := box27686_31_gram925_leftRows.map Grid.ofRows
private theorem box27686_31_gram925_left_eq : splitChild? row27686Orientation.signs box27686_31_gram925_run0 0 0 3 7 (4662040155617) false = box27686_31_gram925_left := by decide +kernel

private def box27686_31_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram925_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram925_right : Option (Grid 12) := box27686_31_gram925_rightRows.map Grid.ofRows
private theorem box27686_31_gram925_right_eq : splitChild? row27686Orientation.signs box27686_31_gram925_run0 0 0 3 7 (4662040155617) true = box27686_31_gram925_right := by decide +kernel

private def box27686_31_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram925_left.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781a9b8b198b397b7a881739073ba81b1988793b193987391738173a94097409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_31_gram926_run0 : Option (Grid 12) := box27686_31_gram926_run0Rows.map Grid.ofRows
private theorem box27686_31_gram926_run0_eq : (box27686_31_gram925_left.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781a9b8b198b397b7a881739073ba81b1988793b193987391738173a94097409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031)) = box27686_31_gram926_run0 := by decide +kernel

private def box27686_31_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram926_run0.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781))).map Grid.toRows)
private def box27686_31_gram926_run32 : Option (Grid 12) := box27686_31_gram926_run32Rows.map Grid.ofRows
private theorem box27686_31_gram926_run32_eq : (box27686_31_gram926_run0.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781)) = box27686_31_gram926_run32 := by decide +kernel

private def box27686_31_gram926_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram926_run32.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198))).map Grid.toRows)
private def box27686_31_gram926_run64 : Option (Grid 12) := box27686_31_gram926_run64Rows.map Grid.ofRows
private theorem box27686_31_gram926_run64_eq : (box27686_31_gram926_run32.bind (run row27686Orientation.signs 32 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198)) = box27686_31_gram926_run64 := by decide +kernel

private def box27686_31_gram926_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram926_run64.bind (run row27686Orientation.signs 16 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198))).map Grid.toRows)
private def box27686_31_gram926_run96 : Option (Grid 12) := box27686_31_gram926_run96Rows.map Grid.ofRows
private theorem box27686_31_gram926_run96_eq : (box27686_31_gram926_run64.bind (run row27686Orientation.signs 16 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198)) = box27686_31_gram926_run96 := by decide +kernel

private theorem box27686_31_gram926_run : box27686_31_gram925_left.bind (run row27686Orientation.signs 112 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781a9b8b198b397b7a881739073ba81b1988793b193987391738173a94097409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031) = box27686_31_gram926_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781a9b8b198b397b7a881739073ba81b1988793b193987391738173a94097409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031 box27686_31_gram926_run0_eq (run_from_eq row27686Orientation.signs 32 48 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781 box27686_31_gram926_run32_eq (run_from_eq row27686Orientation.signs 32 16 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198 box27686_31_gram926_run64_eq (box27686_31_gram926_run96_eq)))

private def box27686_31_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram926_run96 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram926_left : Option (Grid 12) := box27686_31_gram926_leftRows.map Grid.ofRows
private theorem box27686_31_gram926_left_eq : splitChild? row27686Orientation.signs box27686_31_gram926_run96 0 0 1 7 (-114460207341170) false = box27686_31_gram926_left := by decide +kernel

private def box27686_31_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram926_run96 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram926_right : Option (Grid 12) := box27686_31_gram926_rightRows.map Grid.ofRows
private theorem box27686_31_gram926_right_eq : splitChild? row27686Orientation.signs box27686_31_gram926_run96 0 0 1 7 (-114460207341170) true = box27686_31_gram926_right := by decide +kernel

private def box27686_31_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram926_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265ba739873b573b273a27382735273b7325371a3413270a9409740b7a8b397b375b26587a38793b5735273a0739073b73275a1a471a3715371437170319740))).map Grid.toRows)
private def box27686_31_gram927_run0 : Option (Grid 12) := box27686_31_gram927_run0Rows.map Grid.ofRows
private theorem box27686_31_gram927_run0_eq : (box27686_31_gram926_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b2a852b6b265ba739873b573b273a27382735273b7325371a3413270a9409740b7a8b397b375b26587a38793b5735273a0739073b73275a1a471a3715371437170319740)) = box27686_31_gram927_run0 := by decide +kernel

private def box27686_31_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram927_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b3a9a9b8b2a852b6))).map Grid.toRows)
private def box27686_31_gram927_run32 : Option (Grid 12) := box27686_31_gram927_run32Rows.map Grid.ofRows
private theorem box27686_31_gram927_run32_eq : (box27686_31_gram927_run0.bind (run row27686Orientation.signs 7 0xb753b562b732b3a9a9b8b2a852b6)) = box27686_31_gram927_run32 := by decide +kernel

private theorem box27686_31_gram927_run : box27686_31_gram926_left.bind (run row27686Orientation.signs 39 0xb753b562b732b3a9a9b8b2a852b6b265ba739873b573b273a27382735273b7325371a3413270a9409740b7a8b397b375b26587a38793b5735273a0739073b73275a1a471a3715371437170319740) = box27686_31_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b732b3a9a9b8b2a852b6b265ba739873b573b273a27382735273b7325371a3413270a9409740b7a8b397b375b26587a38793b5735273a0739073b73275a1a471a3715371437170319740 box27686_31_gram927_run0_eq (box27686_31_gram927_run32_eq)

def box27686_31_gram927 : Tree 12 := .close 39 0xb753b562b732b3a9a9b8b2a852b6b265ba739873b573b273a27382735273b7325371a3413270a9409740b7a8b397b375b26587a38793b5735273a0739073b73275a1a471a3715371437170319740
private theorem box27686_31_gram927_checked : box27686_31_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram926_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram927_run (by decide +kernel)

private def box27686_31_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram926_right.bind (run row27686Orientation.signs 17 0x7352753252b6b573b273b7323270b7a8b26587a3b5735273b73275a1a37153717031))).map Grid.toRows)
private def box27686_31_gram928_run0 : Option (Grid 12) := box27686_31_gram928_run0Rows.map Grid.ofRows
private theorem box27686_31_gram928_run0_eq : (box27686_31_gram926_right.bind (run row27686Orientation.signs 17 0x7352753252b6b573b273b7323270b7a8b26587a3b5735273b73275a1a37153717031)) = box27686_31_gram928_run0 := by decide +kernel

private theorem box27686_31_gram928_run : box27686_31_gram926_right.bind (run row27686Orientation.signs 17 0x7352753252b6b573b273b7323270b7a8b26587a3b5735273b73275a1a37153717031) = box27686_31_gram928_run0 :=
  box27686_31_gram928_run0_eq

def box27686_31_gram928 : Tree 12 := .close 17 0x7352753252b6b573b273b7323270b7a8b26587a3b5735273b73275a1a37153717031
private theorem box27686_31_gram928_checked : box27686_31_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram926_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram928_run (by decide +kernel)

def box27686_31_gram926 : Tree 12 := .split 112 0xb7a8b265b5739073b732b397b26597a38793b573b732ba819740a9b8b7a8b198b397b26587939873b573917381739073b792ba8192a0a9409740a9b8b7a8b198b397b26597a392a387939873b57381739073b792ba8192a09740a9b8b7a8b198b397b26597a392a387939873b57391739073b792ba8192a0a9409740b198b397b265b57391739073b79292a0a9409740a9b8b7a8b26597a392a3b573ba81b781a9b8b198b397b7a881739073ba81b1988793b193987391738173a94097409140b39887a387939873a2735273a0739073a34140313270974087a3907343717031 1 7 (-114460207341170) box27686_31_gram927 box27686_31_gram928
private theorem box27686_31_gram926_checked : box27686_31_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram925_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram926_run box27686_31_gram926_left_eq box27686_31_gram926_right_eq box27686_31_gram927_checked box27686_31_gram928_checked

private def box27686_31_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram925_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a27352732173a0739073a3414031327097409073537143717031))).map Grid.toRows)
private def box27686_31_gram929_run0 : Option (Grid 12) := box27686_31_gram929_run0Rows.map Grid.ofRows
private theorem box27686_31_gram929_run0_eq : (box27686_31_gram925_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a27352732173a0739073a3414031327097409073537143717031)) = box27686_31_gram929_run0 := by decide +kernel

private def box27686_31_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram929_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073))).map Grid.toRows)
private def box27686_31_gram929_run32 : Option (Grid 12) := box27686_31_gram929_run32Rows.map Grid.ofRows
private theorem box27686_31_gram929_run32_eq : (box27686_31_gram929_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073)) = box27686_31_gram929_run32 := by decide +kernel

private def box27686_31_gram929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram929_run32.bind (run row27686Orientation.signs 1 0xa152))).map Grid.toRows)
private def box27686_31_gram929_run64 : Option (Grid 12) := box27686_31_gram929_run64Rows.map Grid.ofRows
private theorem box27686_31_gram929_run64_eq : (box27686_31_gram929_run32.bind (run row27686Orientation.signs 1 0xa152)) = box27686_31_gram929_run64 := by decide +kernel

private theorem box27686_31_gram929_run : box27686_31_gram925_right.bind (run row27686Orientation.signs 65 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a27352732173a0739073a3414031327097409073537143717031) = box27686_31_gram929_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a27352732173a0739073a3414031327097409073537143717031 box27686_31_gram929_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073 box27686_31_gram929_run32_eq (box27686_31_gram929_run64_eq))

def box27686_31_gram929 : Tree 12 := .close 65 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b375b2658793ba739873b573b273b732a9409740b3a9b265b5739073b732a940b3a9b397b26597a3b5739073a9b8b7a8ba81b781b398b1988793b193987391738173a9409740b398879398739073974087a3a27352732173a0739073a3414031327097409073537143717031
private theorem box27686_31_gram929_checked : box27686_31_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram929_run (by decide +kernel)

def box27686_31_gram925 : Tree 12 := .split 5 0xa0515371507375a1a471 3 7 (4662040155617) box27686_31_gram926 box27686_31_gram929
private theorem box27686_31_gram925_checked : box27686_31_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram924_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram925_run box27686_31_gram925_left_eq box27686_31_gram925_right_eq box27686_31_gram926_checked box27686_31_gram929_checked

private def box27686_31_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram924_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471))).map Grid.toRows)
private def box27686_31_gram930_run0 : Option (Grid 12) := box27686_31_gram930_run0Rows.map Grid.ofRows
private theorem box27686_31_gram930_run0_eq : (box27686_31_gram924_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471)) = box27686_31_gram930_run0 := by decide +kernel

private theorem box27686_31_gram930_run : box27686_31_gram924_right.bind (run row27686Orientation.signs 4 0x5371a34175a1a471) = box27686_31_gram930_run0 :=
  box27686_31_gram930_run0_eq

private def box27686_31_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram930_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram930_left : Option (Grid 12) := box27686_31_gram930_leftRows.map Grid.ofRows
private theorem box27686_31_gram930_left_eq : splitChild? row27686Orientation.signs box27686_31_gram930_run0 0 0 3 7 (4662040155617) false = box27686_31_gram930_left := by decide +kernel

private def box27686_31_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram930_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram930_right : Option (Grid 12) := box27686_31_gram930_rightRows.map Grid.ofRows
private theorem box27686_31_gram930_right_eq : splitChild? row27686Orientation.signs box27686_31_gram930_run0 0 0 3 7 (4662040155617) true = box27686_31_gram930_right := by decide +kernel

private def box27686_31_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram930_left.bind (run row27686Orientation.signs 32 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573a2735273907382a1ba81b78132a09740b7a8b1988793b193ba83827391738173b39897839873a273a341403132a03270974087a375a38793a073907343717031))).map Grid.toRows)
private def box27686_31_gram931_run0 : Option (Grid 12) := box27686_31_gram931_run0Rows.map Grid.ofRows
private theorem box27686_31_gram931_run0_eq : (box27686_31_gram930_left.bind (run row27686Orientation.signs 32 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573a2735273907382a1ba81b78132a09740b7a8b1988793b193ba83827391738173b39897839873a273a341403132a03270974087a375a38793a073907343717031)) = box27686_31_gram931_run0 := by decide +kernel

private def box27686_31_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram931_run0.bind (run row27686Orientation.signs 24 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573))).map Grid.toRows)
private def box27686_31_gram931_run32 : Option (Grid 12) := box27686_31_gram931_run32Rows.map Grid.ofRows
private theorem box27686_31_gram931_run32_eq : (box27686_31_gram931_run0.bind (run row27686Orientation.signs 24 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573)) = box27686_31_gram931_run32 := by decide +kernel

private theorem box27686_31_gram931_run : box27686_31_gram930_left.bind (run row27686Orientation.signs 56 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573a2735273907382a1ba81b78132a09740b7a8b1988793b193ba83827391738173b39897839873a273a341403132a03270974087a375a38793a073907343717031) = box27686_31_gram931_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573a2735273907382a1ba81b78132a09740b7a8b1988793b193ba83827391738173b39897839873a273a341403132a03270974087a375a38793a073907343717031 box27686_31_gram931_run0_eq (box27686_31_gram931_run32_eq)

def box27686_31_gram931 : Tree 12 := .close 56 0xa25152b621a5b265b573b273b562b732b7a8b39752b6b2658793b5732173b7329740b7a8b2a8b398b26587939873b573a2735273907382a1ba81b78132a09740b7a8b1988793b193ba83827391738173b39897839873a273a341403132a03270974087a375a38793a073907343717031
private theorem box27686_31_gram931_checked : box27686_31_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram930_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram931_run (by decide +kernel)

private def box27686_31_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram930_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b397b265b5739740b7a8ba81b781b398b1988793b19398735273917390739740b3a8b39887a375a381a39873a341403132709740537143717031))).map Grid.toRows)
private def box27686_31_gram932_run0 : Option (Grid 12) := box27686_31_gram932_run0Rows.map Grid.ofRows
private theorem box27686_31_gram932_run0_eq : (box27686_31_gram930_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b397b265b5739740b7a8ba81b781b398b1988793b19398735273917390739740b3a8b39887a375a381a39873a341403132709740537143717031)) = box27686_31_gram932_run0 := by decide +kernel

private def box27686_31_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram932_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_31_gram932_run32 : Option (Grid 12) := box27686_31_gram932_run32Rows.map Grid.ofRows
private theorem box27686_31_gram932_run32_eq : (box27686_31_gram932_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_31_gram932_run32 := by decide +kernel

private theorem box27686_31_gram932_run : box27686_31_gram930_right.bind (run row27686Orientation.signs 33 0x52b6b573b273b732b397b265b5739740b7a8ba81b781b398b1988793b19398735273917390739740b3a8b39887a375a381a39873a341403132709740537143717031) = box27686_31_gram932_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b732b397b265b5739740b7a8ba81b781b398b1988793b19398735273917390739740b3a8b39887a375a381a39873a341403132709740537143717031 box27686_31_gram932_run0_eq (box27686_31_gram932_run32_eq)

def box27686_31_gram932 : Tree 12 := .close 33 0x52b6b573b273b732b397b265b5739740b7a8ba81b781b398b1988793b19398735273917390739740b3a8b39887a375a381a39873a341403132709740537143717031
private theorem box27686_31_gram932_checked : box27686_31_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram930_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram932_run (by decide +kernel)

def box27686_31_gram930 : Tree 12 := .split 4 0x5371a34175a1a471 3 7 (4662040155617) box27686_31_gram931 box27686_31_gram932
private theorem box27686_31_gram930_checked : box27686_31_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram930_run box27686_31_gram930_left_eq box27686_31_gram930_right_eq box27686_31_gram931_checked box27686_31_gram932_checked

def box27686_31_gram924 : Tree 12 := .split 16 0x9840849398718471974084a787a38073a341403187a3a471a371437197417031 1 10 (152168384766561) box27686_31_gram925 box27686_31_gram930
theorem box27686_31_gram924_checked : box27686_31_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram924_run box27686_31_gram924_left_eq box27686_31_gram924_right_eq box27686_31_gram925_checked box27686_31_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
