module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1980_left.bind (run row27686Orientation.signs 6 0x403150734371703192403210))).map Grid.toRows)
private def box27686_28_gram1981_run0 : Option (Grid 12) := box27686_28_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1981_run0_eq : (box27686_28_gram1980_left.bind (run row27686Orientation.signs 6 0x403150734371703192403210)) = box27686_28_gram1981_run0 := by decide +kernel

private theorem box27686_28_gram1981_run : box27686_28_gram1980_left.bind (run row27686Orientation.signs 6 0x403150734371703192403210) = box27686_28_gram1981_run0 :=
  box27686_28_gram1981_run0_eq

private def box27686_28_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1981_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram1981_left : Option (Grid 12) := box27686_28_gram1981_leftRows.map Grid.ofRows
private theorem box27686_28_gram1981_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1981_run0 0 0 1 10 (152780222060810) false = box27686_28_gram1981_left := by decide +kernel

private def box27686_28_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1981_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram1981_right : Option (Grid 12) := box27686_28_gram1981_rightRows.map Grid.ofRows
private theorem box27686_28_gram1981_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1981_run0 0 0 1 10 (152780222060810) true = box27686_28_gram1981_right := by decide +kernel

private def box27686_28_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1981_left.bind (run row27686Orientation.signs 5 0x84a787a3a341a471a051))).map Grid.toRows)
private def box27686_28_gram1982_run0 : Option (Grid 12) := box27686_28_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1982_run0_eq : (box27686_28_gram1981_left.bind (run row27686Orientation.signs 5 0x84a787a3a341a471a051)) = box27686_28_gram1982_run0 := by decide +kernel

private theorem box27686_28_gram1982_run : box27686_28_gram1981_left.bind (run row27686Orientation.signs 5 0x84a787a3a341a471a051) = box27686_28_gram1982_run0 :=
  box27686_28_gram1982_run0_eq

private def box27686_28_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1982_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram1982_left : Option (Grid 12) := box27686_28_gram1982_leftRows.map Grid.ofRows
private theorem box27686_28_gram1982_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1982_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram1982_left := by decide +kernel

private def box27686_28_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1982_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram1982_right : Option (Grid 12) := box27686_28_gram1982_rightRows.map Grid.ofRows
private theorem box27686_28_gram1982_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1982_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram1982_right := by decide +kernel

private def box27686_28_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1982_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a2739173a073a34132a0a490a9409740b3a9b39890a38793a9839873a273a9409840974087a380a3a07390735371a34140313270974075a1a4718471437132717031))).map Grid.toRows)
private def box27686_28_gram1983_run0 : Option (Grid 12) := box27686_28_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1983_run0_eq : (box27686_28_gram1982_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a2739173a073a34132a0a490a9409740b3a9b39890a38793a9839873a273a9409840974087a380a3a07390735371a34140313270974075a1a4718471437132717031)) = box27686_28_gram1983_run0 := by decide +kernel

private def box27686_28_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1983_run0.bind (run row27686Orientation.signs 27 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a273))).map Grid.toRows)
private def box27686_28_gram1983_run32 : Option (Grid 12) := box27686_28_gram1983_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1983_run32_eq : (box27686_28_gram1983_run0.bind (run row27686Orientation.signs 27 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a273)) = box27686_28_gram1983_run32 := by decide +kernel

private theorem box27686_28_gram1983_run : box27686_28_gram1982_left.bind (run row27686Orientation.signs 59 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a2739173a073a34132a0a490a9409740b3a9b39890a38793a9839873a273a9409840974087a380a3a07390735371a34140313270974075a1a4718471437132717031) = box27686_28_gram1983_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a2739173a073a34132a0a490a9409740b3a9b39890a38793a9839873a273a9409840974087a380a3a07390735371a34140313270974075a1a4718471437132717031 box27686_28_gram1983_run0_eq (box27686_28_gram1983_run32_eq)

def box27686_28_gram1983 : Tree 12 := .close 59 0xa152a25152b6b573b273a2732173b732b78132a0b198b1a5b265b7a3b2a3b573a273527332a0b3a9b7a887938193ba83a983b783a2739173a073a34132a0a490a9409740b3a9b39890a38793a9839873a273a9409840974087a380a3a07390735371a34140313270974075a1a4718471437132717031
private theorem box27686_28_gram1983_checked : box27686_28_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1982_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1983_run (by decide +kernel)

private def box27686_28_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1982_right.bind (run row27686Orientation.signs 7 0x9840849398408073a47184715371))).map Grid.toRows)
private def box27686_28_gram1984_run0 : Option (Grid 12) := box27686_28_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1984_run0_eq : (box27686_28_gram1982_right.bind (run row27686Orientation.signs 7 0x9840849398408073a47184715371)) = box27686_28_gram1984_run0 := by decide +kernel

private theorem box27686_28_gram1984_run : box27686_28_gram1982_right.bind (run row27686Orientation.signs 7 0x9840849398408073a47184715371) = box27686_28_gram1984_run0 :=
  box27686_28_gram1984_run0_eq

private def box27686_28_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1984_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram1984_left : Option (Grid 12) := box27686_28_gram1984_leftRows.map Grid.ofRows
private theorem box27686_28_gram1984_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1984_run0 0 0 3 7 (26836568162469) false = box27686_28_gram1984_left := by decide +kernel

private def box27686_28_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1984_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram1984_right : Option (Grid 12) := box27686_28_gram1984_rightRows.map Grid.ofRows
private theorem box27686_28_gram1984_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1984_run0 0 0 3 7 (26836568162469) true = box27686_28_gram1984_right := by decide +kernel

private def box27686_28_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1984_left.bind (run row27686Orientation.signs 22 0xb783a940b3988793987397409073974090739740907397402173907340313270974087a38493a07343717031))).map Grid.toRows)
private def box27686_28_gram1985_run0 : Option (Grid 12) := box27686_28_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1985_run0_eq : (box27686_28_gram1984_left.bind (run row27686Orientation.signs 22 0xb783a940b3988793987397409073974090739740907397402173907340313270974087a38493a07343717031)) = box27686_28_gram1985_run0 := by decide +kernel

private theorem box27686_28_gram1985_run : box27686_28_gram1984_left.bind (run row27686Orientation.signs 22 0xb783a940b3988793987397409073974090739740907397402173907340313270974087a38493a07343717031) = box27686_28_gram1985_run0 :=
  box27686_28_gram1985_run0_eq

private def box27686_28_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1985_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram1985_left : Option (Grid 12) := box27686_28_gram1985_leftRows.map Grid.ofRows
private theorem box27686_28_gram1985_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1985_run0 0 0 1 10 (147143773887987) false = box27686_28_gram1985_left := by decide +kernel

private def box27686_28_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1985_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram1985_right : Option (Grid 12) := box27686_28_gram1985_rightRows.map Grid.ofRows
private theorem box27686_28_gram1985_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1985_run0 0 0 1 10 (147143773887987) true = box27686_28_gram1985_right := by decide +kernel

private def box27686_28_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1985_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b79498a397a3a9839873a341a94087a3527375a1a471a341))).map Grid.toRows)
private def box27686_28_gram1986_run0 : Option (Grid 12) := box27686_28_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1986_run0_eq : (box27686_28_gram1985_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b79498a397a3a9839873a341a94087a3527375a1a471a341)) = box27686_28_gram1986_run0 := by decide +kernel

private theorem box27686_28_gram1986_run : box27686_28_gram1985_left.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a273b398b79498a397a3a9839873a341a94087a3527375a1a471a341) = box27686_28_gram1986_run0 :=
  box27686_28_gram1986_run0_eq

def box27686_28_gram1986 : Tree 12 := .close 17 0x52b6b2a3b573a273b398b79498a397a3a9839873a341a94087a3527375a1a471a341
private theorem box27686_28_gram1986_checked : box27686_28_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1985_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1986_run (by decide +kernel)

private def box27686_28_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1985_right.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a27352732173a62132a0a9409740b398b79497a387a390a3a9839873a2732173a07361525371a34132a0a940974087a390a3a9835273a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram1987_run0 : Option (Grid 12) := box27686_28_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1987_run0_eq : (box27686_28_gram1985_right.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a27352732173a62132a0a9409740b398b79497a387a390a3a9839873a2732173a07361525371a34132a0a940974087a390a3a9835273a07375a154a1a471a051a341)) = box27686_28_gram1987_run0 := by decide +kernel

private def box27686_28_gram1987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1987_run0.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a273))).map Grid.toRows)
private def box27686_28_gram1987_run32 : Option (Grid 12) := box27686_28_gram1987_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1987_run32_eq : (box27686_28_gram1987_run0.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a273)) = box27686_28_gram1987_run32 := by decide +kernel

private def box27686_28_gram1987_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1987_run32.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0))).map Grid.toRows)
private def box27686_28_gram1987_run64 : Option (Grid 12) := box27686_28_gram1987_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1987_run64_eq : (box27686_28_gram1987_run32.bind (run row27686Orientation.signs 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0)) = box27686_28_gram1987_run64 := by decide +kernel

private theorem box27686_28_gram1987_run : box27686_28_gram1985_right.bind (run row27686Orientation.signs 96 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a27352732173a62132a0a9409740b398b79497a387a390a3a9839873a2732173a07361525371a34132a0a940974087a390a3a9835273a07375a154a1a471a051a341) = box27686_28_gram1987_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a27352732173a62132a0a9409740b398b79497a387a390a3a9839873a2732173a07361525371a34132a0a940974087a390a3a9835273a07375a154a1a471a051a341 box27686_28_gram1987_run0_eq (run_from_eq row27686Orientation.signs 32 32 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a273 box27686_28_gram1987_run32_eq (box27686_28_gram1987_run64_eq))

def box27686_28_gram1987 : Tree 12 := .close 96 0xb18686b5b1a561a585b4ba93b493b193b573b3a2b562ba32b732b261a6218621b7a8b2a8b19884a785b6b1a561a5b375b175b5738273ba92b792a621862192a0a940b7a8b39861a5b265b18490a3879381939873b57382739173ba92b7928571a62192a0a94097409140b7a8b39861a5b26592a390a38793ba839873b573a27352732173a62132a0a9409740b398b79497a387a390a3a9839873a2732173a07361525371a34132a0a940974087a390a3a9835273a07375a154a1a471a051a341
private theorem box27686_28_gram1987_checked : box27686_28_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1985_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1987_run (by decide +kernel)

def box27686_28_gram1985 : Tree 12 := .split 22 0xb783a940b3988793987397409073974090739740907397402173907340313270974087a38493a07343717031 1 10 (147143773887987) box27686_28_gram1986 box27686_28_gram1987
private theorem box27686_28_gram1985_checked : box27686_28_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1984_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1985_run box27686_28_gram1985_left_eq box27686_28_gram1985_right_eq box27686_28_gram1986_checked box27686_28_gram1987_checked

private def box27686_28_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1984_right.bind (run row27686Orientation.signs 19 0xb783a940b39890a387939873a940974087a390a3a983a073a34140313270a940a07343717031))).map Grid.toRows)
private def box27686_28_gram1988_run0 : Option (Grid 12) := box27686_28_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1988_run0_eq : (box27686_28_gram1984_right.bind (run row27686Orientation.signs 19 0xb783a940b39890a387939873a940974087a390a3a983a073a34140313270a940a07343717031)) = box27686_28_gram1988_run0 := by decide +kernel

private theorem box27686_28_gram1988_run : box27686_28_gram1984_right.bind (run row27686Orientation.signs 19 0xb783a940b39890a387939873a940974087a390a3a983a073a34140313270a940a07343717031) = box27686_28_gram1988_run0 :=
  box27686_28_gram1988_run0_eq

private def box27686_28_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1988_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram1988_left : Option (Grid 12) := box27686_28_gram1988_leftRows.map Grid.ofRows
private theorem box27686_28_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1988_run0 0 0 1 10 (147143773887987) false = box27686_28_gram1988_left := by decide +kernel

private def box27686_28_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1988_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram1988_right : Option (Grid 12) := box27686_28_gram1988_rightRows.map Grid.ofRows
private theorem box27686_28_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1988_run0 0 0 1 10 (147143773887987) true = box27686_28_gram1988_right := by decide +kernel

private def box27686_28_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1988_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1ba81b398b19852b6b265917498a397a3b2a3b1938193ba83a9839873b573a2735273917321735371a34132a0a940b3a9b794917497a387a390a3a98375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram1989_run0 : Option (Grid 12) := box27686_28_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1989_run0_eq : (box27686_28_gram1988_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a1ba81b398b19852b6b265917498a397a3b2a3b1938193ba83a9839873b573a2735273917321735371a34132a0a940b3a9b794917497a387a390a3a98375a1a471a051a341)) = box27686_28_gram1989_run0 := by decide +kernel

private def box27686_28_gram1989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1989_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b2a1ba81b398))).map Grid.toRows)
private def box27686_28_gram1989_run32 : Option (Grid 12) := box27686_28_gram1989_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1989_run32_eq : (box27686_28_gram1989_run0.bind (run row27686Orientation.signs 6 0xb753b562b732b2a1ba81b398)) = box27686_28_gram1989_run32 := by decide +kernel

private theorem box27686_28_gram1989_run : box27686_28_gram1988_left.bind (run row27686Orientation.signs 38 0xb753b562b732b2a1ba81b398b19852b6b265917498a397a3b2a3b1938193ba83a9839873b573a2735273917321735371a34132a0a940b3a9b794917497a387a390a3a98375a1a471a051a341) = box27686_28_gram1989_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb753b562b732b2a1ba81b398b19852b6b265917498a397a3b2a3b1938193ba83a9839873b573a2735273917321735371a34132a0a940b3a9b794917497a387a390a3a98375a1a471a051a341 box27686_28_gram1989_run0_eq (box27686_28_gram1989_run32_eq)

def box27686_28_gram1989 : Tree 12 := .close 38 0xb753b562b732b2a1ba81b398b19852b6b265917498a397a3b2a3b1938193ba83a9839873b573a2735273917321735371a34132a0a940b3a9b794917497a387a390a3a98375a1a471a051a341
private theorem box27686_28_gram1989_checked : box27686_28_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1988_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1989_run (by decide +kernel)

private def box27686_28_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1988_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b7a8b398b2659873b573a273a940b79497a387a390a3ba83a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram1990_run0 : Option (Grid 12) := box27686_28_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1990_run0_eq : (box27686_28_gram1988_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b7a8b398b2659873b573a273a940b79497a387a390a3ba83a9835273a07375a1a471a051a341)) = box27686_28_gram1990_run0 := by decide +kernel

private theorem box27686_28_gram1990_run : box27686_28_gram1988_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573b79292a0b3a9b7a8b398b2659873b573a273a940b79497a387a390a3ba83a9835273a07375a1a471a051a341) = box27686_28_gram1990_run0 :=
  box27686_28_gram1990_run0_eq

def box27686_28_gram1990 : Tree 12 := .close 26 0x52b6b2a3ba83b573b79292a0b3a9b7a8b398b2659873b573a273a940b79497a387a390a3ba83a9835273a07375a1a471a051a341
private theorem box27686_28_gram1990_checked : box27686_28_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1988_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1990_run (by decide +kernel)

def box27686_28_gram1988 : Tree 12 := .split 19 0xb783a940b39890a387939873a940974087a390a3a983a073a34140313270a940a07343717031 1 10 (147143773887987) box27686_28_gram1989 box27686_28_gram1990
private theorem box27686_28_gram1988_checked : box27686_28_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1984_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1988_run box27686_28_gram1988_left_eq box27686_28_gram1988_right_eq box27686_28_gram1989_checked box27686_28_gram1990_checked

def box27686_28_gram1984 : Tree 12 := .split 7 0x9840849398408073a47184715371 3 7 (26836568162469) box27686_28_gram1985 box27686_28_gram1988
private theorem box27686_28_gram1984_checked : box27686_28_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1982_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1984_run box27686_28_gram1984_left_eq box27686_28_gram1984_right_eq box27686_28_gram1985_checked box27686_28_gram1988_checked

def box27686_28_gram1982 : Tree 12 := .split 5 0x84a787a3a341a471a051 1 7 (-106539228433173) box27686_28_gram1983 box27686_28_gram1984
private theorem box27686_28_gram1982_checked : box27686_28_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1981_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1982_run box27686_28_gram1982_left_eq box27686_28_gram1982_right_eq box27686_28_gram1983_checked box27686_28_gram1984_checked

private def box27686_28_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1981_right.bind (run row27686Orientation.signs 13 0x984084938471984084a787a380a3a07382a180a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram1991_run0 : Option (Grid 12) := box27686_28_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1991_run0_eq : (box27686_28_gram1981_right.bind (run row27686Orientation.signs 13 0x984084938471984084a787a380a3a07382a180a1a471a051a341)) = box27686_28_gram1991_run0 := by decide +kernel

private theorem box27686_28_gram1991_run : box27686_28_gram1981_right.bind (run row27686Orientation.signs 13 0x984084938471984084a787a380a3a07382a180a1a471a051a341) = box27686_28_gram1991_run0 :=
  box27686_28_gram1991_run0_eq

private def box27686_28_gram1991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1991_run0 0 0 1 7 (-106539228433173) false).map Grid.toRows)
private def box27686_28_gram1991_left : Option (Grid 12) := box27686_28_gram1991_leftRows.map Grid.ofRows
private theorem box27686_28_gram1991_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1991_run0 0 0 1 7 (-106539228433173) false = box27686_28_gram1991_left := by decide +kernel

private def box27686_28_gram1991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1991_run0 0 0 1 7 (-106539228433173) true).map Grid.toRows)
private def box27686_28_gram1991_right : Option (Grid 12) := box27686_28_gram1991_rightRows.map Grid.ofRows
private theorem box27686_28_gram1991_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1991_run0 0 0 1 7 (-106539228433173) true = box27686_28_gram1991_right := by decide +kernel

private def box27686_28_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1991_left.bind (run row27686Orientation.signs 28 0xa27332a0a27332a0a27332a0a27332a09740b3a887a390a3a273a341403132a0a94061a5a67575a3a273a073a47153714371327175317031))).map Grid.toRows)
private def box27686_28_gram1992_run0 : Option (Grid 12) := box27686_28_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1992_run0_eq : (box27686_28_gram1991_left.bind (run row27686Orientation.signs 28 0xa27332a0a27332a0a27332a0a27332a09740b3a887a390a3a273a341403132a0a94061a5a67575a3a273a073a47153714371327175317031)) = box27686_28_gram1992_run0 := by decide +kernel

private theorem box27686_28_gram1992_run : box27686_28_gram1991_left.bind (run row27686Orientation.signs 28 0xa27332a0a27332a0a27332a0a27332a09740b3a887a390a3a273a341403132a0a94061a5a67575a3a273a073a47153714371327175317031) = box27686_28_gram1992_run0 :=
  box27686_28_gram1992_run0_eq

private def box27686_28_gram1992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1992_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram1992_left : Option (Grid 12) := box27686_28_gram1992_leftRows.map Grid.ofRows
private theorem box27686_28_gram1992_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1992_run0 0 0 3 7 (26836568162469) false = box27686_28_gram1992_left := by decide +kernel

private def box27686_28_gram1992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1992_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram1992_right : Option (Grid 12) := box27686_28_gram1992_rightRows.map Grid.ofRows
private theorem box27686_28_gram1992_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1992_run0 0 0 3 7 (26836568162469) true = box27686_28_gram1992_right := by decide +kernel

private def box27686_28_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1992_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b78132a0b3a9a9b8b7a8b1989173ba81a940b398b1988793b193819398735273403197409140b39887a375a39873a273907391434371703132a0))).map Grid.toRows)
private def box27686_28_gram1993_run0 : Option (Grid 12) := box27686_28_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1993_run0_eq : (box27686_28_gram1992_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b78132a0b3a9a9b8b7a8b1989173ba81a940b398b1988793b193819398735273403197409140b39887a375a39873a273907391434371703132a0)) = box27686_28_gram1993_run0 := by decide +kernel

private def box27686_28_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1993_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram1993_run32 : Option (Grid 12) := box27686_28_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1993_run32_eq : (box27686_28_gram1993_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram1993_run32 := by decide +kernel

private theorem box27686_28_gram1993_run : box27686_28_gram1992_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b78132a0b3a9a9b8b7a8b1989173ba81a940b398b1988793b193819398735273403197409140b39887a375a39873a273907391434371703132a0) = box27686_28_gram1993_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b78132a0b3a9a9b8b7a8b1989173ba81a940b398b1988793b193819398735273403197409140b39887a375a39873a273907391434371703132a0 box27686_28_gram1993_run0_eq (box27686_28_gram1993_run32_eq)

def box27686_28_gram1993 : Tree 12 := .close 33 0x52b6b265b573b273b78132a0b3a9a9b8b7a8b1989173ba81a940b398b1988793b193819398735273403197409140b39887a375a39873a273907391434371703132a0
private theorem box27686_28_gram1993_checked : box27686_28_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1992_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1993_run (by decide +kernel)

private def box27686_28_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1992_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a375a38793b1938193ba839873a27391732173a07390735371a3414031a62132a09740b39887a375a384939873a2732173a07390735371437132717531703132a0))).map Grid.toRows)
private def box27686_28_gram1994_run0 : Option (Grid 12) := box27686_28_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1994_run0_eq : (box27686_28_gram1992_right.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a375a38793b1938193ba839873a27391732173a07390735371a3414031a62132a09740b39887a375a384939873a2732173a07390735371437132717531703132a0)) = box27686_28_gram1994_run0 := by decide +kernel

private def box27686_28_gram1994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1994_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a3))).map Grid.toRows)
private def box27686_28_gram1994_run32 : Option (Grid 12) := box27686_28_gram1994_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1994_run32_eq : (box27686_28_gram1994_run0.bind (run row27686Orientation.signs 32 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a3)) = box27686_28_gram1994_run32 := by decide +kernel

private def box27686_28_gram1994_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1994_run32.bind (run row27686Orientation.signs 6 0xb253b3a2b562ba32b26132a0))).map Grid.toRows)
private def box27686_28_gram1994_run64 : Option (Grid 12) := box27686_28_gram1994_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1994_run64_eq : (box27686_28_gram1994_run32.bind (run row27686Orientation.signs 6 0xb253b3a2b562ba32b26132a0)) = box27686_28_gram1994_run64 := by decide +kernel

private theorem box27686_28_gram1994_run : box27686_28_gram1992_right.bind (run row27686Orientation.signs 70 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a375a38793b1938193ba839873a27391732173a07390735371a3414031a62132a09740b39887a375a384939873a2732173a07390735371437132717531703132a0) = box27686_28_gram1994_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a375a38793b1938193ba839873a27391732173a07390735371a3414031a62132a09740b39887a375a384939873a2732173a07390735371437132717531703132a0 box27686_28_gram1994_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a3 box27686_28_gram1994_run32_eq (box27686_28_gram1994_run64_eq))

def box27686_28_gram1994 : Tree 12 := .close 70 0xb253b3a2b562ba32b26132a0b3a9a9b8b2a8b19861a5b175b265b184b7a381939873b573a2738273527391732173ba81b78153718271a62132a0a94097409140b7a8b398b19861a5a67587a375a38793b1938193ba839873a27391732173a07390735371a3414031a62132a09740b39887a375a384939873a2732173a07390735371437132717531703132a0
private theorem box27686_28_gram1994_checked : box27686_28_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1992_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1994_run (by decide +kernel)

def box27686_28_gram1992 : Tree 12 := .split 28 0xa27332a0a27332a0a27332a0a27332a09740b3a887a390a3a273a341403132a0a94061a5a67575a3a273a073a47153714371327175317031 3 7 (26836568162469) box27686_28_gram1993 box27686_28_gram1994
private theorem box27686_28_gram1992_checked : box27686_28_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1991_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1992_run box27686_28_gram1992_left_eq box27686_28_gram1992_right_eq box27686_28_gram1993_checked box27686_28_gram1994_checked

private def box27686_28_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1991_right.bind (run row27686Orientation.signs 12 0x90a35371a94075a390a3a940b3a8a073a3414031a4714371))).map Grid.toRows)
private def box27686_28_gram1995_run0 : Option (Grid 12) := box27686_28_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1995_run0_eq : (box27686_28_gram1991_right.bind (run row27686Orientation.signs 12 0x90a35371a94075a390a3a940b3a8a073a3414031a4714371)) = box27686_28_gram1995_run0 := by decide +kernel

private theorem box27686_28_gram1995_run : box27686_28_gram1991_right.bind (run row27686Orientation.signs 12 0x90a35371a94075a390a3a940b3a8a073a3414031a4714371) = box27686_28_gram1995_run0 :=
  box27686_28_gram1995_run0_eq

private def box27686_28_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1995_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram1995_left : Option (Grid 12) := box27686_28_gram1995_leftRows.map Grid.ofRows
private theorem box27686_28_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1995_run0 0 0 3 7 (26836568162469) false = box27686_28_gram1995_left := by decide +kernel

private def box27686_28_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1995_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram1995_right : Option (Grid 12) := box27686_28_gram1995_rightRows.map Grid.ofRows
private theorem box27686_28_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1995_run0 0 0 3 7 (26836568162469) true = box27686_28_gram1995_right := by decide +kernel

private def box27686_28_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1995_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173ba81b78192a0a9409740b7a8b19892a390a38793b1938193ba8391739140b3989873a27382735273403132a03270a940974087a375a32173a073437170313270))).map Grid.toRows)
private def box27686_28_gram1996_run0 : Option (Grid 12) := box27686_28_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1996_run0_eq : (box27686_28_gram1995_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173ba81b78192a0a9409740b7a8b19892a390a38793b1938193ba8391739140b3989873a27382735273403132a03270a940974087a375a32173a073437170313270)) = box27686_28_gram1996_run0 := by decide +kernel

private def box27686_28_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1996_run0.bind (run row27686Orientation.signs 24 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173))).map Grid.toRows)
private def box27686_28_gram1996_run32 : Option (Grid 12) := box27686_28_gram1996_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1996_run32_eq : (box27686_28_gram1996_run0.bind (run row27686Orientation.signs 24 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173)) = box27686_28_gram1996_run32 := by decide +kernel

private theorem box27686_28_gram1996_run : box27686_28_gram1995_left.bind (run row27686Orientation.signs 56 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173ba81b78192a0a9409740b7a8b19892a390a38793b1938193ba8391739140b3989873a27382735273403132a03270a940974087a375a32173a073437170313270) = box27686_28_gram1996_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173ba81b78192a0a9409740b7a8b19892a390a38793b1938193ba8391739140b3989873a27382735273403132a03270a940974087a375a32173a073437170313270 box27686_28_gram1996_run0_eq (box27686_28_gram1996_run32_eq)

def box27686_28_gram1996 : Tree 12 := .close 56 0xa15252b6b573b792b5629740b2a852b6b26592a390a3b573b792ba81a9b8b7a8b2a8b398b198b26581939873b5739173ba81b78192a0a9409740b7a8b19892a390a38793b1938193ba8391739140b3989873a27382735273403132a03270a940974087a375a32173a073437170313270
private theorem box27686_28_gram1996_checked : box27686_28_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1995_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1996_run (by decide +kernel)

private def box27686_28_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1995_right.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793b1938193ba839873a27382739173537132a0a94097409140b3a8b39887a375a390a39873a07354715371a34140313270a940974087a375a38493a07343717031))).map Grid.toRows)
private def box27686_28_gram1997_run0 : Option (Grid 12) := box27686_28_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1997_run0_eq : (box27686_28_gram1995_right.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793b1938193ba839873a27382739173537132a0a94097409140b3a8b39887a375a390a39873a07354715371a34140313270a940974087a375a38493a07343717031)) = box27686_28_gram1997_run0 := by decide +kernel

private def box27686_28_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1997_run0.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793))).map Grid.toRows)
private def box27686_28_gram1997_run32 : Option (Grid 12) := box27686_28_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1997_run32_eq : (box27686_28_gram1997_run0.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793)) = box27686_28_gram1997_run32 := by decide +kernel

private def box27686_28_gram1997_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1997_run32.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873))).map Grid.toRows)
private def box27686_28_gram1997_run64 : Option (Grid 12) := box27686_28_gram1997_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1997_run64_eq : (box27686_28_gram1997_run32.bind (run row27686Orientation.signs 32 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873)) = box27686_28_gram1997_run64 := by decide +kernel

private def box27686_28_gram1997_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1997_run64.bind (run row27686Orientation.signs 2 0xb574b754))).map Grid.toRows)
private def box27686_28_gram1997_run96 : Option (Grid 12) := box27686_28_gram1997_run96Rows.map Grid.ofRows
private theorem box27686_28_gram1997_run96_eq : (box27686_28_gram1997_run64.bind (run row27686Orientation.signs 2 0xb574b754)) = box27686_28_gram1997_run96 := by decide +kernel

private theorem box27686_28_gram1997_run : box27686_28_gram1995_right.bind (run row27686Orientation.signs 98 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793b1938193ba839873a27382739173537132a0a94097409140b3a8b39887a375a390a39873a07354715371a34140313270a940974087a375a38493a07343717031) = box27686_28_gram1997_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793b1938193ba839873a27382739173537132a0a94097409140b3a8b39887a375a390a39873a07354715371a34140313270a940974087a375a38493a07343717031 box27686_28_gram1997_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793 box27686_28_gram1997_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873 box27686_28_gram1997_run64_eq (box27686_28_gram1997_run96_eq)))

def box27686_28_gram1997 : Tree 12 := .close 98 0xb574b754b7535372b5627532b490b39752b6b375b26590a3b573b073b792b562b0626052b481a9409740a9b8b7a8b2a8b198b39752b6b375b265b18492a390a387939873b573b792ba819740a9b8b7a8b2a8b398b198b26590a38193b0839873b57352739173ba81b7818471503192a0a94097409140b7a8b398b19875a392a390a38793b1938193ba839873a27382739173537132a0a94097409140b3a8b39887a375a390a39873a07354715371a34140313270a940974087a375a38493a07343717031
private theorem box27686_28_gram1997_checked : box27686_28_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1995_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1997_run (by decide +kernel)

def box27686_28_gram1995 : Tree 12 := .split 12 0x90a35371a94075a390a3a940b3a8a073a3414031a4714371 3 7 (26836568162469) box27686_28_gram1996 box27686_28_gram1997
private theorem box27686_28_gram1995_checked : box27686_28_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1991_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1995_run box27686_28_gram1995_left_eq box27686_28_gram1995_right_eq box27686_28_gram1996_checked box27686_28_gram1997_checked

def box27686_28_gram1991 : Tree 12 := .split 13 0x984084938471984084a787a380a3a07382a180a1a471a051a341 1 7 (-106539228433173) box27686_28_gram1992 box27686_28_gram1995
private theorem box27686_28_gram1991_checked : box27686_28_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1981_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1991_run box27686_28_gram1991_left_eq box27686_28_gram1991_right_eq box27686_28_gram1992_checked box27686_28_gram1995_checked

def box27686_28_gram1981 : Tree 12 := .split 6 0x403150734371703192403210 1 10 (152780222060810) box27686_28_gram1982 box27686_28_gram1991
theorem box27686_28_gram1981_checked : box27686_28_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1980_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1981_run box27686_28_gram1981_left_eq box27686_28_gram1981_right_eq box27686_28_gram1982_checked box27686_28_gram1991_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
