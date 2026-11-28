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
private theorem box27686_31_gram895_run : box27686_31_gram894_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram894_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram894_left

private def box27686_31_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_left 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram895_left : Option (Grid 12) := box27686_31_gram895_leftRows.map Grid.ofRows
private theorem box27686_31_gram895_left_eq : splitChild? row27686Orientation.signs box27686_31_gram894_left 0 0 3 7 (10520234941155) false = box27686_31_gram895_left := by decide +kernel

private def box27686_31_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram894_left 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram895_right : Option (Grid 12) := box27686_31_gram895_rightRows.map Grid.ofRows
private theorem box27686_31_gram895_right_eq : splitChild? row27686Orientation.signs box27686_31_gram894_left 0 0 3 7 (10520234941155) true = box27686_31_gram895_right := by decide +kernel

private def box27686_31_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram895_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_31_gram896_run0 : Option (Grid 12) := box27686_31_gram896_run0Rows.map Grid.ofRows
private theorem box27686_31_gram896_run0_eq : (box27686_31_gram895_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram896_run0 := by decide +kernel

private theorem box27686_31_gram896_run : box27686_31_gram895_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram896_run0 :=
  box27686_31_gram896_run0_eq

private def box27686_31_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram896_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram896_left : Option (Grid 12) := box27686_31_gram896_leftRows.map Grid.ofRows
private theorem box27686_31_gram896_left_eq : splitChild? row27686Orientation.signs box27686_31_gram896_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram896_left := by decide +kernel

private def box27686_31_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram896_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram896_right : Option (Grid 12) := box27686_31_gram896_rightRows.map Grid.ofRows
private theorem box27686_31_gram896_right_eq : splitChild? row27686Orientation.signs box27686_31_gram896_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram896_right := by decide +kernel

private def box27686_31_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram896_left.bind (run row27686Orientation.signs 18 0x84939840847184a787938493907380739871974087a3a34140319143a471437197417031))).map Grid.toRows)
private def box27686_31_gram897_run0 : Option (Grid 12) := box27686_31_gram897_run0Rows.map Grid.ofRows
private theorem box27686_31_gram897_run0_eq : (box27686_31_gram896_left.bind (run row27686Orientation.signs 18 0x84939840847184a787938493907380739871974087a3a34140319143a471437197417031)) = box27686_31_gram897_run0 := by decide +kernel

private theorem box27686_31_gram897_run : box27686_31_gram896_left.bind (run row27686Orientation.signs 18 0x84939840847184a787938493907380739871974087a3a34140319143a471437197417031) = box27686_31_gram897_run0 :=
  box27686_31_gram897_run0_eq

private def box27686_31_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram897_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram897_left : Option (Grid 12) := box27686_31_gram897_leftRows.map Grid.ofRows
private theorem box27686_31_gram897_left_eq : splitChild? row27686Orientation.signs box27686_31_gram897_run0 0 0 1 10 (130764448847996) false = box27686_31_gram897_left := by decide +kernel

private def box27686_31_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram897_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram897_right : Option (Grid 12) := box27686_31_gram897_rightRows.map Grid.ofRows
private theorem box27686_31_gram897_right_eq : splitChild? row27686Orientation.signs box27686_31_gram897_run0 0 0 1 10 (130764448847996) true = box27686_31_gram897_right := by decide +kernel

private def box27686_31_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram897_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9839873a0738073a341a94087a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_31_gram898_run0 : Option (Grid 12) := box27686_31_gram898_run0Rows.map Grid.ofRows
private theorem box27686_31_gram898_run0_eq : (box27686_31_gram897_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9839873a0738073a341a94087a3a983a073a471a371a341)) = box27686_31_gram898_run0 := by decide +kernel

private theorem box27686_31_gram898_run : box27686_31_gram897_left.bind (run row27686Orientation.signs 16 0x40a880a4a09490a3a9839873a0738073a341a94087a3a983a073a471a371a341) = box27686_31_gram898_run0 :=
  box27686_31_gram898_run0_eq

def box27686_31_gram898 : Tree 12 := .close 16 0x40a880a4a09490a3a9839873a0738073a341a94087a3a983a073a471a371a341
private theorem box27686_31_gram898_checked : box27686_31_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram897_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram898_run (by decide +kernel)

private def box27686_31_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram897_right.bind (run row27686Orientation.signs 8 0xa940974087a3a983a341a07375a1a471))).map Grid.toRows)
private def box27686_31_gram899_run0 : Option (Grid 12) := box27686_31_gram899_run0Rows.map Grid.ofRows
private theorem box27686_31_gram899_run0_eq : (box27686_31_gram897_right.bind (run row27686Orientation.signs 8 0xa940974087a3a983a341a07375a1a471)) = box27686_31_gram899_run0 := by decide +kernel

private theorem box27686_31_gram899_run : box27686_31_gram897_right.bind (run row27686Orientation.signs 8 0xa940974087a3a983a341a07375a1a471) = box27686_31_gram899_run0 :=
  box27686_31_gram899_run0_eq

private def box27686_31_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram899_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram899_left : Option (Grid 12) := box27686_31_gram899_leftRows.map Grid.ofRows
private theorem box27686_31_gram899_left_eq : splitChild? row27686Orientation.signs box27686_31_gram899_run0 0 0 3 7 (4662040155617) false = box27686_31_gram899_left := by decide +kernel

private def box27686_31_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram899_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram899_right : Option (Grid 12) := box27686_31_gram899_rightRows.map Grid.ofRows
private theorem box27686_31_gram899_right_eq : splitChild? row27686Orientation.signs box27686_31_gram899_run0 0 0 3 7 (4662040155617) true = box27686_31_gram899_right := by decide +kernel

private def box27686_31_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram899_left.bind (run row27686Orientation.signs 32 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba739873917381739073a9409740b3a9b398b79497a387a38793a983b78398735273a0739073a34140313270a9409740b39897a387939873a0739073537143717031))).map Grid.toRows)
private def box27686_31_gram900_run0 : Option (Grid 12) := box27686_31_gram900_run0Rows.map Grid.ofRows
private theorem box27686_31_gram900_run0_eq : (box27686_31_gram899_left.bind (run row27686Orientation.signs 32 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba739873917381739073a9409740b3a9b398b79497a387a38793a983b78398735273a0739073a34140313270a9409740b39897a387939873a0739073537143717031)) = box27686_31_gram900_run0 := by decide +kernel

private def box27686_31_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram900_run0.bind (run row27686Orientation.signs 31 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba73))).map Grid.toRows)
private def box27686_31_gram900_run32 : Option (Grid 12) := box27686_31_gram900_run32Rows.map Grid.ofRows
private theorem box27686_31_gram900_run32_eq : (box27686_31_gram900_run0.bind (run row27686Orientation.signs 31 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba73)) = box27686_31_gram900_run32 := by decide +kernel

private theorem box27686_31_gram900_run : box27686_31_gram899_left.bind (run row27686Orientation.signs 63 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba739873917381739073a9409740b3a9b398b79497a387a38793a983b78398735273a0739073a34140313270a9409740b39897a387939873a0739073537143717031) = box27686_31_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba739873917381739073a9409740b3a9b398b79497a387a38793a983b78398735273a0739073a34140313270a9409740b39897a387939873a0739073537143717031 box27686_31_gram900_run0_eq (box27686_31_gram900_run32_eq)

def box27686_31_gram900 : Tree 12 := .close 63 0xb2535372b562b3a8ba9852b6b265ba73b573b273b732b7a852b6b265ba73b573b273b732b3a9b7a8b265b573ba81a940b3a9b7a8b1988793b193b783ba739873917381739073a9409740b3a9b398b79497a387a38793a983b78398735273a0739073a34140313270a9409740b39897a387939873a0739073537143717031
private theorem box27686_31_gram900_checked : box27686_31_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram900_run (by decide +kernel)

private def box27686_31_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram899_right.bind (run row27686Orientation.signs 32 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a9839783ba739873b573917381739073a341a4909740b3a9b79497a387a3a983b78352732173a0739073a34140313270a9409740b39897a387939873a07343717031))).map Grid.toRows)
private def box27686_31_gram901_run0 : Option (Grid 12) := box27686_31_gram901_run0Rows.map Grid.ofRows
private theorem box27686_31_gram901_run0_eq : (box27686_31_gram899_right.bind (run row27686Orientation.signs 32 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a9839783ba739873b573917381739073a341a4909740b3a9b79497a387a3a983b78352732173a0739073a34140313270a9409740b39897a387939873a07343717031)) = box27686_31_gram901_run0 := by decide +kernel

private def box27686_31_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram901_run0.bind (run row27686Orientation.signs 31 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a983))).map Grid.toRows)
private def box27686_31_gram901_run32 : Option (Grid 12) := box27686_31_gram901_run32Rows.map Grid.ofRows
private theorem box27686_31_gram901_run32_eq : (box27686_31_gram901_run0.bind (run row27686Orientation.signs 31 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a983)) = box27686_31_gram901_run32 := by decide +kernel

private theorem box27686_31_gram901_run : box27686_31_gram899_right.bind (run row27686Orientation.signs 63 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a9839783ba739873b573917381739073a341a4909740b3a9b79497a387a3a983b78352732173a0739073a34140313270a9409740b39897a387939873a07343717031) = box27686_31_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a9839783ba739873b573917381739073a341a4909740b3a9b79497a387a3a983b78352732173a0739073a34140313270a9409740b39897a387939873a07343717031 box27686_31_gram901_run0_eq (box27686_31_gram901_run32_eq)

def box27686_31_gram901 : Tree 12 := .close 63 0x825185b995b8b5a8ba9852b6b265b2a39873b5738573a27382738173ba81b78195718571a341a490a940974095b8b7a8b398b198917487a38793b193a9839783ba739873b573917381739073a341a4909740b3a9b79497a387a3a983b78352732173a0739073a34140313270a9409740b39897a387939873a07343717031
private theorem box27686_31_gram901_checked : box27686_31_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram901_run (by decide +kernel)

def box27686_31_gram899 : Tree 12 := .split 8 0xa940974087a3a983a341a07375a1a471 3 7 (4662040155617) box27686_31_gram900 box27686_31_gram901
private theorem box27686_31_gram899_checked : box27686_31_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram897_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram899_run box27686_31_gram899_left_eq box27686_31_gram899_right_eq box27686_31_gram900_checked box27686_31_gram901_checked

def box27686_31_gram897 : Tree 12 := .split 18 0x84939840847184a787938493907380739871974087a3a34140319143a471437197417031 1 10 (130764448847996) box27686_31_gram898 box27686_31_gram899
private theorem box27686_31_gram897_checked : box27686_31_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram896_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram897_run box27686_31_gram897_left_eq box27686_31_gram897_right_eq box27686_31_gram898_checked box27686_31_gram899_checked

private def box27686_31_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram896_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram902_run0 : Option (Grid 12) := box27686_31_gram902_run0Rows.map Grid.ofRows
private theorem box27686_31_gram902_run0_eq : (box27686_31_gram896_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031)) = box27686_31_gram902_run0 := by decide +kernel

private theorem box27686_31_gram902_run : box27686_31_gram896_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031) = box27686_31_gram902_run0 :=
  box27686_31_gram902_run0_eq

private def box27686_31_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram902_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram902_left : Option (Grid 12) := box27686_31_gram902_leftRows.map Grid.ofRows
private theorem box27686_31_gram902_left_eq : splitChild? row27686Orientation.signs box27686_31_gram902_run0 0 0 1 10 (130764448847996) false = box27686_31_gram902_left := by decide +kernel

private def box27686_31_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram902_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram902_right : Option (Grid 12) := box27686_31_gram902_rightRows.map Grid.ofRows
private theorem box27686_31_gram902_right_eq : splitChild? row27686Orientation.signs box27686_31_gram902_run0 0 0 1 10 (130764448847996) true = box27686_31_gram902_right := by decide +kernel

private def box27686_31_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram902_left.bind (run row27686Orientation.signs 15 0xb1939783a940b3988793a9839873a0739871974087a375a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram903_run0 : Option (Grid 12) := box27686_31_gram903_run0Rows.map Grid.ofRows
private theorem box27686_31_gram903_run0_eq : (box27686_31_gram902_left.bind (run row27686Orientation.signs 15 0xb1939783a940b3988793a9839873a0739871974087a375a1a471a371a341)) = box27686_31_gram903_run0 := by decide +kernel

private theorem box27686_31_gram903_run : box27686_31_gram902_left.bind (run row27686Orientation.signs 15 0xb1939783a940b3988793a9839873a0739871974087a375a1a471a371a341) = box27686_31_gram903_run0 :=
  box27686_31_gram903_run0_eq

private def box27686_31_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram903_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram903_left : Option (Grid 12) := box27686_31_gram903_leftRows.map Grid.ofRows
private theorem box27686_31_gram903_left_eq : splitChild? row27686Orientation.signs box27686_31_gram903_run0 0 0 3 7 (4662040155617) false = box27686_31_gram903_left := by decide +kernel

private def box27686_31_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram903_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram903_right : Option (Grid 12) := box27686_31_gram903_rightRows.map Grid.ofRows
private theorem box27686_31_gram903_right_eq : splitChild? row27686Orientation.signs box27686_31_gram903_run0 0 0 3 7 (4662040155617) true = box27686_31_gram903_right := by decide +kernel

private def box27686_31_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram903_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b398b198b26587939873b5735273ba81b78132709740b7a8b398b198917498a397a387a390a38793a98391738173a37153717031))).map Grid.toRows)
private def box27686_31_gram904_run0 : Option (Grid 12) := box27686_31_gram904_run0Rows.map Grid.ofRows
private theorem box27686_31_gram904_run0_eq : (box27686_31_gram903_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b398b198b26587939873b5735273ba81b78132709740b7a8b398b198917498a397a387a390a38793a98391738173a37153717031)) = box27686_31_gram904_run0 := by decide +kernel

private def box27686_31_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram904_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_31_gram904_run32 : Option (Grid 12) := box27686_31_gram904_run32Rows.map Grid.ofRows
private theorem box27686_31_gram904_run32_eq : (box27686_31_gram904_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_31_gram904_run32 := by decide +kernel

private theorem box27686_31_gram904_run : box27686_31_gram903_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b732b781b7a8b398b198b26587939873b5735273ba81b78132709740b7a8b398b198917498a397a387a390a38793a98391738173a37153717031) = box27686_31_gram904_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b732b781b7a8b398b198b26587939873b5735273ba81b78132709740b7a8b398b198917498a397a387a390a38793a98391738173a37153717031 box27686_31_gram904_run0_eq (box27686_31_gram904_run32_eq)

def box27686_31_gram904 : Tree 12 := .close 33 0x52b6b265b573b273b732b781b7a8b398b198b26587939873b5735273ba81b78132709740b7a8b398b198917498a397a387a390a38793a98391738173a37153717031
private theorem box27686_31_gram904_checked : box27686_31_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram904_run (by decide +kernel)

private def box27686_31_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram903_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b2a8b398b198b26598a3b573a27382735273ba81b7818741a341a4903270a940b7a8b398b198917498a397a387a390a387938493a9838173a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram905_run0 : Option (Grid 12) := box27686_31_gram905_run0Rows.map Grid.ofRows
private theorem box27686_31_gram905_run0_eq : (box27686_31_gram903_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b781b7a8b2a8b398b198b26598a3b573a27382735273ba81b7818741a341a4903270a940b7a8b398b198917498a397a387a390a387938493a9838173a073a371537143717031)) = box27686_31_gram905_run0 := by decide +kernel

private def box27686_31_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram905_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b732b781b7a8b2a8))).map Grid.toRows)
private def box27686_31_gram905_run32 : Option (Grid 12) := box27686_31_gram905_run32Rows.map Grid.ofRows
private theorem box27686_31_gram905_run32_eq : (box27686_31_gram905_run0.bind (run row27686Orientation.signs 8 0x52b6b265b573b273b732b781b7a8b2a8)) = box27686_31_gram905_run32 := by decide +kernel

private theorem box27686_31_gram905_run : box27686_31_gram903_right.bind (run row27686Orientation.signs 40 0x52b6b265b573b273b732b781b7a8b2a8b398b198b26598a3b573a27382735273ba81b7818741a341a4903270a940b7a8b398b198917498a397a387a390a387938493a9838173a073a371537143717031) = box27686_31_gram905_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b573b273b732b781b7a8b2a8b398b198b26598a3b573a27382735273ba81b7818741a341a4903270a940b7a8b398b198917498a397a387a390a387938493a9838173a073a371537143717031 box27686_31_gram905_run0_eq (box27686_31_gram905_run32_eq)

def box27686_31_gram905 : Tree 12 := .close 40 0x52b6b265b573b273b732b781b7a8b2a8b398b198b26598a3b573a27382735273ba81b7818741a341a4903270a940b7a8b398b198917498a397a387a390a387938493a9838173a073a371537143717031
private theorem box27686_31_gram905_checked : box27686_31_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram905_run (by decide +kernel)

def box27686_31_gram903 : Tree 12 := .split 15 0xb1939783a940b3988793a9839873a0739871974087a375a1a471a371a341 3 7 (4662040155617) box27686_31_gram904 box27686_31_gram905
private theorem box27686_31_gram903_checked : box27686_31_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram903_run box27686_31_gram903_left_eq box27686_31_gram903_right_eq box27686_31_gram904_checked box27686_31_gram905_checked

private def box27686_31_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram902_right.bind (run row27686Orientation.signs 11 0x98408493847198408493807384a787a387a1a471a341))).map Grid.toRows)
private def box27686_31_gram906_run0 : Option (Grid 12) := box27686_31_gram906_run0Rows.map Grid.ofRows
private theorem box27686_31_gram906_run0_eq : (box27686_31_gram902_right.bind (run row27686Orientation.signs 11 0x98408493847198408493807384a787a387a1a471a341)) = box27686_31_gram906_run0 := by decide +kernel

private theorem box27686_31_gram906_run : box27686_31_gram902_right.bind (run row27686Orientation.signs 11 0x98408493847198408493807384a787a387a1a471a341) = box27686_31_gram906_run0 :=
  box27686_31_gram906_run0_eq

private def box27686_31_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram906_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram906_left : Option (Grid 12) := box27686_31_gram906_leftRows.map Grid.ofRows
private theorem box27686_31_gram906_left_eq : splitChild? row27686Orientation.signs box27686_31_gram906_run0 0 0 3 7 (4662040155617) false = box27686_31_gram906_left := by decide +kernel

private def box27686_31_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram906_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram906_right : Option (Grid 12) := box27686_31_gram906_rightRows.map Grid.ofRows
private theorem box27686_31_gram906_right_eq : splitChild? row27686Orientation.signs box27686_31_gram906_run0 0 0 3 7 (4662040155617) true = box27686_31_gram906_right := by decide +kernel

private def box27686_31_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram906_left.bind (run row27686Orientation.signs 13 0xb398b7839873a94087a38793a983a34132709740a073a3717031))).map Grid.toRows)
private def box27686_31_gram907_run0 : Option (Grid 12) := box27686_31_gram907_run0Rows.map Grid.ofRows
private theorem box27686_31_gram907_run0_eq : (box27686_31_gram906_left.bind (run row27686Orientation.signs 13 0xb398b7839873a94087a38793a983a34132709740a073a3717031)) = box27686_31_gram907_run0 := by decide +kernel

private theorem box27686_31_gram907_run : box27686_31_gram906_left.bind (run row27686Orientation.signs 13 0xb398b7839873a94087a38793a983a34132709740a073a3717031) = box27686_31_gram907_run0 :=
  box27686_31_gram907_run0_eq

private def box27686_31_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram907_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram907_left : Option (Grid 12) := box27686_31_gram907_leftRows.map Grid.ofRows
private theorem box27686_31_gram907_left_eq : splitChild? row27686Orientation.signs box27686_31_gram907_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram907_left := by decide +kernel

private def box27686_31_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram907_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram907_right : Option (Grid 12) := box27686_31_gram907_rightRows.map Grid.ofRows
private theorem box27686_31_gram907_right_eq : splitChild? row27686Orientation.signs box27686_31_gram907_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram907_right := by decide +kernel

private def box27686_31_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram907_left.bind (run row27686Orientation.signs 26 0x85b995b8b59885a49873b5739573857384715471537187419740b794957497a387a390a38493a983817375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram908_run0 : Option (Grid 12) := box27686_31_gram908_run0Rows.map Grid.ofRows
private theorem box27686_31_gram908_run0_eq : (box27686_31_gram907_left.bind (run row27686Orientation.signs 26 0x85b995b8b59885a49873b5739573857384715471537187419740b794957497a387a390a38493a983817375a1a471a37143717031)) = box27686_31_gram908_run0 := by decide +kernel

private theorem box27686_31_gram908_run : box27686_31_gram907_left.bind (run row27686Orientation.signs 26 0x85b995b8b59885a49873b5739573857384715471537187419740b794957497a387a390a38493a983817375a1a471a37143717031) = box27686_31_gram908_run0 :=
  box27686_31_gram908_run0_eq

def box27686_31_gram908 : Tree 12 := .close 26 0x85b995b8b59885a49873b5739573857384715471537187419740b794957497a387a390a38493a983817375a1a471a37143717031
private theorem box27686_31_gram908_checked : box27686_31_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram907_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram908_run (by decide +kernel)

private def box27686_31_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram907_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a273527381732173a073769263726072605284715371a341403192a03270a940974097a387a390a38493b193a983a2735273a07350737653914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram909_run0 : Option (Grid 12) := box27686_31_gram909_run0Rows.map Grid.ofRows
private theorem box27686_31_gram909_run0_eq : (box27686_31_gram907_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a273527381732173a073769263726072605284715371a341403192a03270a940974097a387a390a38493b193a983a2735273a07350737653914375a1a471a371537143717031)) = box27686_31_gram909_run0 := by decide +kernel

private def box27686_31_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram909_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a27352738173))).map Grid.toRows)
private def box27686_31_gram909_run32 : Option (Grid 12) := box27686_31_gram909_run32Rows.map Grid.ofRows
private theorem box27686_31_gram909_run32_eq : (box27686_31_gram909_run0.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a27352738173)) = box27686_31_gram909_run32 := by decide +kernel

private def box27686_31_gram909_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram909_run32.bind (run row27686Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27686_31_gram909_run64 : Option (Grid 12) := box27686_31_gram909_run64Rows.map Grid.ofRows
private theorem box27686_31_gram909_run64_eq : (box27686_31_gram909_run32.bind (run row27686Orientation.signs 1 0x21b6)) = box27686_31_gram909_run64 := by decide +kernel

private theorem box27686_31_gram909_run : box27686_31_gram907_right.bind (run row27686Orientation.signs 65 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a273527381732173a073769263726072605284715371a341403192a03270a940974097a387a390a38493b193a983a2735273a07350737653914375a1a471a371537143717031) = box27686_31_gram909_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a273527381732173a073769263726072605284715371a341403192a03270a940974097a387a390a38493b193a983a2735273a07350737653914375a1a471a371537143717031 box27686_31_gram909_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a27352738173 box27686_31_gram909_run32_eq (box27686_31_gram909_run64_eq))

def box27686_31_gram909 : Tree 12 := .close 65 0x21b6b1a561a5b2a3ba73b573b173b763a65376926352b7a1ba81b7818741632192a09670a9409740b398b198b794b18498a392a390a3a98397839873a273527381732173a073769263726072605284715371a341403192a03270a940974097a387a390a38493b193a983a2735273a07350737653914375a1a471a371537143717031
private theorem box27686_31_gram909_checked : box27686_31_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram907_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram909_run (by decide +kernel)

def box27686_31_gram907 : Tree 12 := .split 13 0xb398b7839873a94087a38793a983a34132709740a073a3717031 1 7 (-103255660246080) box27686_31_gram908 box27686_31_gram909
private theorem box27686_31_gram907_checked : box27686_31_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram906_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram907_run box27686_31_gram907_left_eq box27686_31_gram907_right_eq box27686_31_gram908_checked box27686_31_gram909_checked

private def box27686_31_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram906_right.bind (run row27686Orientation.signs 13 0xb783b3988793987397404031a94087a3a983a073a37143717031))).map Grid.toRows)
private def box27686_31_gram910_run0 : Option (Grid 12) := box27686_31_gram910_run0Rows.map Grid.ofRows
private theorem box27686_31_gram910_run0_eq : (box27686_31_gram906_right.bind (run row27686Orientation.signs 13 0xb783b3988793987397404031a94087a3a983a073a37143717031)) = box27686_31_gram910_run0 := by decide +kernel

private theorem box27686_31_gram910_run : box27686_31_gram906_right.bind (run row27686Orientation.signs 13 0xb783b3988793987397404031a94087a3a983a073a37143717031) = box27686_31_gram910_run0 :=
  box27686_31_gram910_run0_eq

private def box27686_31_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram910_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram910_left : Option (Grid 12) := box27686_31_gram910_leftRows.map Grid.ofRows
private theorem box27686_31_gram910_left_eq : splitChild? row27686Orientation.signs box27686_31_gram910_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram910_left := by decide +kernel

private def box27686_31_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram910_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram910_right : Option (Grid 12) := box27686_31_gram910_rightRows.map Grid.ofRows
private theorem box27686_31_gram910_right_eq : splitChild? row27686Orientation.signs box27686_31_gram910_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram910_right := by decide +kernel

private def box27686_31_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram910_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031))).map Grid.toRows)
private def box27686_31_gram911_run0 : Option (Grid 12) := box27686_31_gram911_run0Rows.map Grid.ofRows
private theorem box27686_31_gram911_run0_eq : (box27686_31_gram910_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031)) = box27686_31_gram911_run0 := by decide +kernel

private theorem box27686_31_gram911_run : box27686_31_gram910_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031) = box27686_31_gram911_run0 :=
  box27686_31_gram911_run0_eq

def box27686_31_gram911 : Tree 12 := .close 11 0x93a89873a940974087a390a3a983a073a471a3717031
private theorem box27686_31_gram911_checked : box27686_31_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram911_run (by decide +kernel)

private def box27686_31_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram910_right.bind (run row27686Orientation.signs 32 0x859454819571857184518741974085b995b8b59898a3a9839873b5739573857381739571857154715371a3414031a94097409140b79497a387a395a390a38493a983a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram912_run0 : Option (Grid 12) := box27686_31_gram912_run0Rows.map Grid.ofRows
private theorem box27686_31_gram912_run0_eq : (box27686_31_gram910_right.bind (run row27686Orientation.signs 32 0x859454819571857184518741974085b995b8b59898a3a9839873b5739573857381739571857154715371a3414031a94097409140b79497a387a395a390a38493a983a073914375a1a471a37143717031)) = box27686_31_gram912_run0 := by decide +kernel

private def box27686_31_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram912_run0.bind (run row27686Orientation.signs 8 0x859454819571857184518741974085b9))).map Grid.toRows)
private def box27686_31_gram912_run32 : Option (Grid 12) := box27686_31_gram912_run32Rows.map Grid.ofRows
private theorem box27686_31_gram912_run32_eq : (box27686_31_gram912_run0.bind (run row27686Orientation.signs 8 0x859454819571857184518741974085b9)) = box27686_31_gram912_run32 := by decide +kernel

private theorem box27686_31_gram912_run : box27686_31_gram910_right.bind (run row27686Orientation.signs 40 0x859454819571857184518741974085b995b8b59898a3a9839873b5739573857381739571857154715371a3414031a94097409140b79497a387a395a390a38493a983a073914375a1a471a37143717031) = box27686_31_gram912_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x859454819571857184518741974085b995b8b59898a3a9839873b5739573857381739571857154715371a3414031a94097409140b79497a387a395a390a38493a983a073914375a1a471a37143717031 box27686_31_gram912_run0_eq (box27686_31_gram912_run32_eq)

def box27686_31_gram912 : Tree 12 := .close 40 0x859454819571857184518741974085b995b8b59898a3a9839873b5739573857381739571857154715371a3414031a94097409140b79497a387a395a390a38493a983a073914375a1a471a37143717031
private theorem box27686_31_gram912_checked : box27686_31_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram912_run (by decide +kernel)

def box27686_31_gram910 : Tree 12 := .split 13 0xb783b3988793987397404031a94087a3a983a073a37143717031 1 7 (-103255660246080) box27686_31_gram911 box27686_31_gram912
private theorem box27686_31_gram910_checked : box27686_31_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram910_run box27686_31_gram910_left_eq box27686_31_gram910_right_eq box27686_31_gram911_checked box27686_31_gram912_checked

def box27686_31_gram906 : Tree 12 := .split 11 0x98408493847198408493807384a787a387a1a471a341 3 7 (4662040155617) box27686_31_gram907 box27686_31_gram910
private theorem box27686_31_gram906_checked : box27686_31_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram906_run box27686_31_gram906_left_eq box27686_31_gram906_right_eq box27686_31_gram907_checked box27686_31_gram910_checked

def box27686_31_gram902 : Tree 12 := .split 10 0x927398319731403132709143a471a37143717031 1 10 (130764448847996) box27686_31_gram903 box27686_31_gram906
private theorem box27686_31_gram902_checked : box27686_31_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram896_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram902_run box27686_31_gram902_left_eq box27686_31_gram902_right_eq box27686_31_gram903_checked box27686_31_gram906_checked

def box27686_31_gram896 : Tree 12 := .split 1 0x9173 1 7 (-108857933793625) box27686_31_gram897 box27686_31_gram902
private theorem box27686_31_gram896_checked : box27686_31_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram895_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram896_run box27686_31_gram896_left_eq box27686_31_gram896_right_eq box27686_31_gram897_checked box27686_31_gram902_checked

private def box27686_31_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram895_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_31_gram913_run0 : Option (Grid 12) := box27686_31_gram913_run0Rows.map Grid.ofRows
private theorem box27686_31_gram913_run0_eq : (box27686_31_gram895_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_31_gram913_run0 := by decide +kernel

private theorem box27686_31_gram913_run : box27686_31_gram895_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_31_gram913_run0 :=
  box27686_31_gram913_run0_eq

private def box27686_31_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram913_run0 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram913_left : Option (Grid 12) := box27686_31_gram913_leftRows.map Grid.ofRows
private theorem box27686_31_gram913_left_eq : splitChild? row27686Orientation.signs box27686_31_gram913_run0 0 0 1 7 (-108857933793625) false = box27686_31_gram913_left := by decide +kernel

private def box27686_31_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram913_run0 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram913_right : Option (Grid 12) := box27686_31_gram913_rightRows.map Grid.ofRows
private theorem box27686_31_gram913_right_eq : splitChild? row27686Orientation.signs box27686_31_gram913_run0 0 0 1 7 (-108857933793625) true = box27686_31_gram913_right := by decide +kernel

private def box27686_31_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram913_left.bind (run row27686Orientation.signs 16 0x984084a78793849380739871974087a3a341403150739143a471437197417031))).map Grid.toRows)
private def box27686_31_gram914_run0 : Option (Grid 12) := box27686_31_gram914_run0Rows.map Grid.ofRows
private theorem box27686_31_gram914_run0_eq : (box27686_31_gram913_left.bind (run row27686Orientation.signs 16 0x984084a78793849380739871974087a3a341403150739143a471437197417031)) = box27686_31_gram914_run0 := by decide +kernel

private theorem box27686_31_gram914_run : box27686_31_gram913_left.bind (run row27686Orientation.signs 16 0x984084a78793849380739871974087a3a341403150739143a471437197417031) = box27686_31_gram914_run0 :=
  box27686_31_gram914_run0_eq

private def box27686_31_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram914_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram914_left : Option (Grid 12) := box27686_31_gram914_leftRows.map Grid.ofRows
private theorem box27686_31_gram914_left_eq : splitChild? row27686Orientation.signs box27686_31_gram914_run0 0 0 1 10 (130764448847996) false = box27686_31_gram914_left := by decide +kernel

private def box27686_31_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram914_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram914_right : Option (Grid 12) := box27686_31_gram914_rightRows.map Grid.ofRows
private theorem box27686_31_gram914_right_eq : splitChild? row27686Orientation.signs box27686_31_gram914_run0 0 0 1 10 (130764448847996) true = box27686_31_gram914_right := by decide +kernel

private def box27686_31_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram914_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_31_gram915_run0 : Option (Grid 12) := box27686_31_gram915_run0Rows.map Grid.ofRows
private theorem box27686_31_gram915_run0_eq : (box27686_31_gram914_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_31_gram915_run0 := by decide +kernel

private theorem box27686_31_gram915_run : box27686_31_gram914_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_31_gram915_run0 :=
  box27686_31_gram915_run0_eq

def box27686_31_gram915 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_31_gram915_checked : box27686_31_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram915_run (by decide +kernel)

private def box27686_31_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram914_right.bind (run row27686Orientation.signs 14 0x93a898a3a341a490a940a9839873a0739073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram916_run0 : Option (Grid 12) := box27686_31_gram916_run0Rows.map Grid.ofRows
private theorem box27686_31_gram916_run0_eq : (box27686_31_gram914_right.bind (run row27686Orientation.signs 14 0x93a898a3a341a490a940a9839873a0739073a34187a3a471a051a341)) = box27686_31_gram916_run0 := by decide +kernel

private theorem box27686_31_gram916_run : box27686_31_gram914_right.bind (run row27686Orientation.signs 14 0x93a898a3a341a490a940a9839873a0739073a34187a3a471a051a341) = box27686_31_gram916_run0 :=
  box27686_31_gram916_run0_eq

def box27686_31_gram916 : Tree 12 := .close 14 0x93a898a3a341a490a940a9839873a0739073a34187a3a471a051a341
private theorem box27686_31_gram916_checked : box27686_31_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram916_run (by decide +kernel)

def box27686_31_gram914 : Tree 12 := .split 16 0x984084a78793849380739871974087a3a341403150739143a471437197417031 1 10 (130764448847996) box27686_31_gram915 box27686_31_gram916
private theorem box27686_31_gram914_checked : box27686_31_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram914_run box27686_31_gram914_left_eq box27686_31_gram914_right_eq box27686_31_gram915_checked box27686_31_gram916_checked

private def box27686_31_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram913_right.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a7879384939273907380739871974087a3a341403132709143a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram917_run0 : Option (Grid 12) := box27686_31_gram917_run0Rows.map Grid.ofRows
private theorem box27686_31_gram917_run0_eq : (box27686_31_gram913_right.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a7879384939273907380739871974087a3a341403132709143a471a371437197417031)) = box27686_31_gram917_run0 := by decide +kernel

private theorem box27686_31_gram917_run : box27686_31_gram913_right.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a7879384939273907380739871974087a3a341403132709143a471a371437197417031) = box27686_31_gram917_run0 :=
  box27686_31_gram917_run0_eq

private def box27686_31_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram917_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram917_left : Option (Grid 12) := box27686_31_gram917_leftRows.map Grid.ofRows
private theorem box27686_31_gram917_left_eq : splitChild? row27686Orientation.signs box27686_31_gram917_run0 0 0 1 10 (130764448847996) false = box27686_31_gram917_left := by decide +kernel

private def box27686_31_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram917_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram917_right : Option (Grid 12) := box27686_31_gram917_rightRows.map Grid.ofRows
private theorem box27686_31_gram917_right_eq : splitChild? row27686Orientation.signs box27686_31_gram917_run0 0 0 1 10 (130764448847996) true = box27686_31_gram917_right := by decide +kernel

private def box27686_31_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram917_left.bind (run row27686Orientation.signs 23 0x93a898a3a983a341a490a94090a3a073a341a041a49090a3a9839873a341a940984084a787a3a983a073a471a371))).map Grid.toRows)
private def box27686_31_gram918_run0 : Option (Grid 12) := box27686_31_gram918_run0Rows.map Grid.ofRows
private theorem box27686_31_gram918_run0_eq : (box27686_31_gram917_left.bind (run row27686Orientation.signs 23 0x93a898a3a983a341a490a94090a3a073a341a041a49090a3a9839873a341a940984084a787a3a983a073a471a371)) = box27686_31_gram918_run0 := by decide +kernel

private theorem box27686_31_gram918_run : box27686_31_gram917_left.bind (run row27686Orientation.signs 23 0x93a898a3a983a341a490a94090a3a073a341a041a49090a3a9839873a341a940984084a787a3a983a073a471a371) = box27686_31_gram918_run0 :=
  box27686_31_gram918_run0_eq

def box27686_31_gram918 : Tree 12 := .close 23 0x93a898a3a983a341a490a94090a3a073a341a041a49090a3a9839873a341a940984084a787a3a983a073a471a371
private theorem box27686_31_gram918_checked : box27686_31_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram918_run (by decide +kernel)

private def box27686_31_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram917_right.bind (run row27686Orientation.signs 7 0xa983a341a940a983a07375a1a471))).map Grid.toRows)
private def box27686_31_gram919_run0 : Option (Grid 12) := box27686_31_gram919_run0Rows.map Grid.ofRows
private theorem box27686_31_gram919_run0_eq : (box27686_31_gram917_right.bind (run row27686Orientation.signs 7 0xa983a341a940a983a07375a1a471)) = box27686_31_gram919_run0 := by decide +kernel

private theorem box27686_31_gram919_run : box27686_31_gram917_right.bind (run row27686Orientation.signs 7 0xa983a341a940a983a07375a1a471) = box27686_31_gram919_run0 :=
  box27686_31_gram919_run0_eq

private def box27686_31_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram919_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram919_left : Option (Grid 12) := box27686_31_gram919_leftRows.map Grid.ofRows
private theorem box27686_31_gram919_left_eq : splitChild? row27686Orientation.signs box27686_31_gram919_run0 0 0 3 7 (16378429726693) false = box27686_31_gram919_left := by decide +kernel

private def box27686_31_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram919_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram919_right : Option (Grid 12) := box27686_31_gram919_rightRows.map Grid.ofRows
private theorem box27686_31_gram919_right_eq : splitChild? row27686Orientation.signs box27686_31_gram919_run0 0 0 3 7 (16378429726693) true = box27686_31_gram919_right := by decide +kernel

private def box27686_31_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram919_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793b19398739740b398b794b18497a387a392a3a9839873a2735273917381732173a0739073a34140313270a940974097a387a390a387938493a073537143717031))).map Grid.toRows)
private def box27686_31_gram920_run0 : Option (Grid 12) := box27686_31_gram920_run0Rows.map Grid.ofRows
private theorem box27686_31_gram920_run0_eq : (box27686_31_gram919_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793b19398739740b398b794b18497a387a392a3a9839873a2735273917381732173a0739073a34140313270a940974097a387a390a387938493a073537143717031)) = box27686_31_gram920_run0 := by decide +kernel

private def box27686_31_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram920_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793))).map Grid.toRows)
private def box27686_31_gram920_run32 : Option (Grid 12) := box27686_31_gram920_run32Rows.map Grid.ofRows
private theorem box27686_31_gram920_run32_eq : (box27686_31_gram920_run0.bind (run row27686Orientation.signs 32 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793)) = box27686_31_gram920_run32 := by decide +kernel

private def box27686_31_gram920_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram920_run32.bind (run row27686Orientation.signs 19 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265))).map Grid.toRows)
private def box27686_31_gram920_run64 : Option (Grid 12) := box27686_31_gram920_run64Rows.map Grid.ofRows
private theorem box27686_31_gram920_run64_eq : (box27686_31_gram920_run32.bind (run row27686Orientation.signs 19 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265)) = box27686_31_gram920_run64 := by decide +kernel

private theorem box27686_31_gram920_run : box27686_31_gram919_left.bind (run row27686Orientation.signs 83 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793b19398739740b398b794b18497a387a392a3a9839873a2735273917381732173a0739073a34140313270a940974097a387a390a387938493a073537143717031) = box27686_31_gram920_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793b19398739740b398b794b18497a387a392a3a9839873a2735273917381732173a0739073a34140313270a940974097a387a390a387938493a073537143717031 box27686_31_gram920_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793 box27686_31_gram920_run32_eq (box27686_31_gram920_run64_eq))

def box27686_31_gram920 : Tree 12 := .close 83 0x52b6b573b562b732b7a8b2a852b6b375b265ba73b573b273b73282b1b7a8b198b375b175b265ba73b57382739173b732b7a8b398b26587939873b573b792ba819740b7a8b398b198b2659873b573917381739073ba81b78192a0a9409740b398b19890a38793b19398739740b398b794b18497a387a392a3a9839873a2735273917381732173a0739073a34140313270a940974097a387a390a387938493a073537143717031
private theorem box27686_31_gram920_checked : box27686_31_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram919_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram920_run (by decide +kernel)

private def box27686_31_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram919_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b7948793b193819397839873b39887a3987352739173a34140313270974097a387a38793a983a371537143717031))).map Grid.toRows)
private def box27686_31_gram921_run0 : Option (Grid 12) := box27686_31_gram921_run0Rows.map Grid.ofRows
private theorem box27686_31_gram921_run0_eq : (box27686_31_gram919_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b7948793b193819397839873b39887a3987352739173a34140313270974097a387a38793a983a371537143717031)) = box27686_31_gram921_run0 := by decide +kernel

private def box27686_31_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram921_run0.bind (run row27686Orientation.signs 7 0x52b6b573b273b732b781b7a8b398))).map Grid.toRows)
private def box27686_31_gram921_run32 : Option (Grid 12) := box27686_31_gram921_run32Rows.map Grid.ofRows
private theorem box27686_31_gram921_run32_eq : (box27686_31_gram921_run0.bind (run row27686Orientation.signs 7 0x52b6b573b273b732b781b7a8b398)) = box27686_31_gram921_run32 := by decide +kernel

private theorem box27686_31_gram921_run : box27686_31_gram919_right.bind (run row27686Orientation.signs 39 0x52b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b7948793b193819397839873b39887a3987352739173a34140313270974097a387a38793a983a371537143717031) = box27686_31_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b7948793b193819397839873b39887a3987352739173a34140313270974097a387a38793a983a371537143717031 box27686_31_gram921_run0_eq (box27686_31_gram921_run32_eq)

def box27686_31_gram921 : Tree 12 := .close 39 0x52b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b7948793b193819397839873b39887a3987352739173a34140313270974097a387a38793a983a371537143717031
private theorem box27686_31_gram921_checked : box27686_31_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram919_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram921_run (by decide +kernel)

def box27686_31_gram919 : Tree 12 := .split 7 0xa983a341a940a983a07375a1a471 3 7 (16378429726693) box27686_31_gram920 box27686_31_gram921
private theorem box27686_31_gram919_checked : box27686_31_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram917_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram919_run box27686_31_gram919_left_eq box27686_31_gram919_right_eq box27686_31_gram920_checked box27686_31_gram921_checked

def box27686_31_gram917 : Tree 12 := .split 24 0x984084a7879384939840974084a7879384939273907380739871974087a3a341403132709143a471a371437197417031 1 10 (130764448847996) box27686_31_gram918 box27686_31_gram919
private theorem box27686_31_gram917_checked : box27686_31_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram917_run box27686_31_gram917_left_eq box27686_31_gram917_right_eq box27686_31_gram918_checked box27686_31_gram919_checked

def box27686_31_gram913 : Tree 12 := .split 1 0x9173 1 7 (-108857933793625) box27686_31_gram914 box27686_31_gram917
private theorem box27686_31_gram913_checked : box27686_31_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram895_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram913_run box27686_31_gram913_left_eq box27686_31_gram913_right_eq box27686_31_gram914_checked box27686_31_gram917_checked

def box27686_31_gram895 : Tree 12 := .split 0 0x0 3 7 (10520234941155) box27686_31_gram896 box27686_31_gram913
theorem box27686_31_gram895_checked : box27686_31_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram894_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram895_run box27686_31_gram895_left_eq box27686_31_gram895_right_eq box27686_31_gram896_checked box27686_31_gram913_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
