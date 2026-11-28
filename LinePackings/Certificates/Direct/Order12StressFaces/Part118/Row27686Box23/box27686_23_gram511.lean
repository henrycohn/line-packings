module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram501_right.bind (run row27686Orientation.signs 2 0xa0737031))).map Grid.toRows)
private def box27686_23_gram511_run0 : Option (Grid 12) := box27686_23_gram511_run0Rows.map Grid.ofRows
private theorem box27686_23_gram511_run0_eq : (box27686_23_gram501_right.bind (run row27686Orientation.signs 2 0xa0737031)) = box27686_23_gram511_run0 := by decide +kernel

private theorem box27686_23_gram511_run : box27686_23_gram501_right.bind (run row27686Orientation.signs 2 0xa0737031) = box27686_23_gram511_run0 :=
  box27686_23_gram511_run0_eq

private def box27686_23_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram511_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram511_left : Option (Grid 12) := box27686_23_gram511_leftRows.map Grid.ofRows
private theorem box27686_23_gram511_left_eq : splitChild? row27686Orientation.signs box27686_23_gram511_run0 0 0 1 10 (151290085734442) false = box27686_23_gram511_left := by decide +kernel

private def box27686_23_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram511_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram511_right : Option (Grid 12) := box27686_23_gram511_rightRows.map Grid.ofRows
private theorem box27686_23_gram511_right_eq : splitChild? row27686Orientation.signs box27686_23_gram511_run0 0 0 1 10 (151290085734442) true = box27686_23_gram511_right := by decide +kernel

private def box27686_23_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram511_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471))).map Grid.toRows)
private def box27686_23_gram512_run0 : Option (Grid 12) := box27686_23_gram512_run0Rows.map Grid.ofRows
private theorem box27686_23_gram512_run0_eq : (box27686_23_gram511_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471)) = box27686_23_gram512_run0 := by decide +kernel

private theorem box27686_23_gram512_run : box27686_23_gram511_left.bind (run row27686Orientation.signs 5 0x84a787a3a34187a1a471) = box27686_23_gram512_run0 :=
  box27686_23_gram512_run0_eq

private def box27686_23_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram512_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram512_left : Option (Grid 12) := box27686_23_gram512_leftRows.map Grid.ofRows
private theorem box27686_23_gram512_left_eq : splitChild? row27686Orientation.signs box27686_23_gram512_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram512_left := by decide +kernel

private def box27686_23_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram512_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram512_right : Option (Grid 12) := box27686_23_gram512_rightRows.map Grid.ofRows
private theorem box27686_23_gram512_right_eq : splitChild? row27686Orientation.signs box27686_23_gram512_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram512_right := by decide +kernel

private def box27686_23_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram512_left.bind (run row27686Orientation.signs 11 0x9840849398108073914375a1a4718471437197417031))).map Grid.toRows)
private def box27686_23_gram513_run0 : Option (Grid 12) := box27686_23_gram513_run0Rows.map Grid.ofRows
private theorem box27686_23_gram513_run0_eq : (box27686_23_gram512_left.bind (run row27686Orientation.signs 11 0x9840849398108073914375a1a4718471437197417031)) = box27686_23_gram513_run0 := by decide +kernel

private theorem box27686_23_gram513_run : box27686_23_gram512_left.bind (run row27686Orientation.signs 11 0x9840849398108073914375a1a4718471437197417031) = box27686_23_gram513_run0 :=
  box27686_23_gram513_run0_eq

private def box27686_23_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram513_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram513_left : Option (Grid 12) := box27686_23_gram513_leftRows.map Grid.ofRows
private theorem box27686_23_gram513_left_eq : splitChild? row27686Orientation.signs box27686_23_gram513_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram513_left := by decide +kernel

private def box27686_23_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram513_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram513_right : Option (Grid 12) := box27686_23_gram513_rightRows.map Grid.ofRows
private theorem box27686_23_gram513_right_eq : splitChild? row27686Orientation.signs box27686_23_gram513_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram513_right := by decide +kernel

private def box27686_23_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram513_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b193908398739173817380739740b3988793987352739073a04140313270974087a3a073a371537143717031))).map Grid.toRows)
private def box27686_23_gram514_run0 : Option (Grid 12) := box27686_23_gram514_run0Rows.map Grid.ofRows
private theorem box27686_23_gram514_run0_eq : (box27686_23_gram513_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b193908398739173817380739740b3988793987352739073a04140313270974087a3a073a371537143717031)) = box27686_23_gram514_run0 := by decide +kernel

private def box27686_23_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram514_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_23_gram514_run32 : Option (Grid 12) := box27686_23_gram514_run32Rows.map Grid.ofRows
private theorem box27686_23_gram514_run32_eq : (box27686_23_gram514_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_23_gram514_run32 := by decide +kernel

private theorem box27686_23_gram514_run : box27686_23_gram513_left.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b193908398739173817380739740b3988793987352739073a04140313270974087a3a073a371537143717031) = box27686_23_gram514_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b193908398739173817380739740b3988793987352739073a04140313270974087a3a073a371537143717031 box27686_23_gram514_run0_eq (box27686_23_gram514_run32_eq)

def box27686_23_gram514 : Tree 12 := .close 34 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b198b193908398739173817380739740b3988793987352739073a04140313270974087a3a073a371537143717031
private theorem box27686_23_gram514_checked : box27686_23_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram513_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram514_run (by decide +kernel)

private def box27686_23_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram513_right.bind (run row27686Orientation.signs 23 0xb7a8ba81b193b7838173a9409140b398879398739273917397409073a04140313270974087a3a371537143717031))).map Grid.toRows)
private def box27686_23_gram515_run0 : Option (Grid 12) := box27686_23_gram515_run0Rows.map Grid.ofRows
private theorem box27686_23_gram515_run0_eq : (box27686_23_gram513_right.bind (run row27686Orientation.signs 23 0xb7a8ba81b193b7838173a9409140b398879398739273917397409073a04140313270974087a3a371537143717031)) = box27686_23_gram515_run0 := by decide +kernel

private theorem box27686_23_gram515_run : box27686_23_gram513_right.bind (run row27686Orientation.signs 23 0xb7a8ba81b193b7838173a9409140b398879398739273917397409073a04140313270974087a3a371537143717031) = box27686_23_gram515_run0 :=
  box27686_23_gram515_run0_eq

private def box27686_23_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram515_run0 0 0 1 10 (145596982905715) false).map Grid.toRows)
private def box27686_23_gram515_left : Option (Grid 12) := box27686_23_gram515_leftRows.map Grid.ofRows
private theorem box27686_23_gram515_left_eq : splitChild? row27686Orientation.signs box27686_23_gram515_run0 0 0 1 10 (145596982905715) false = box27686_23_gram515_left := by decide +kernel

private def box27686_23_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram515_run0 0 0 1 10 (145596982905715) true).map Grid.toRows)
private def box27686_23_gram515_right : Option (Grid 12) := box27686_23_gram515_rightRows.map Grid.ofRows
private theorem box27686_23_gram515_right_eq : splitChild? row27686Orientation.signs box27686_23_gram515_run0 0 0 1 10 (145596982905715) true = box27686_23_gram515_right := by decide +kernel

private def box27686_23_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram515_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9b7a8b2a8b375b265b573a27382735273b792ba815371a34192a0a940b198b265b794917497a387a392a390a3a983b573a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_23_gram516_run0 : Option (Grid 12) := box27686_23_gram516_run0Rows.map Grid.ofRows
private theorem box27686_23_gram516_run0_eq : (box27686_23_gram515_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9b7a8b2a8b375b265b573a27382735273b792ba815371a34192a0a940b198b265b794917497a387a392a390a3a983b573a2735273a07375a1a471a371a341)) = box27686_23_gram516_run0 := by decide +kernel

private def box27686_23_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram516_run0.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_23_gram516_run32 : Option (Grid 12) := box27686_23_gram516_run32Rows.map Grid.ofRows
private theorem box27686_23_gram516_run32_eq : (box27686_23_gram516_run0.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_23_gram516_run32 := by decide +kernel

private theorem box27686_23_gram516_run : box27686_23_gram515_left.bind (run row27686Orientation.signs 35 0xb753b562b732b3a9b7a8b2a8b375b265b573a27382735273b792ba815371a34192a0a940b198b265b794917497a387a392a390a3a983b573a2735273a07375a1a471a371a341) = box27686_23_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b3a9b7a8b2a8b375b265b573a27382735273b792ba815371a34192a0a940b198b265b794917497a387a392a390a3a983b573a2735273a07375a1a471a371a341 box27686_23_gram516_run0_eq (box27686_23_gram516_run32_eq)

def box27686_23_gram516 : Tree 12 := .close 35 0xb753b562b732b3a9b7a8b2a8b375b265b573a27382735273b792ba815371a34192a0a940b198b265b794917497a387a392a390a3a983b573a2735273a07375a1a471a371a341
private theorem box27686_23_gram516_checked : box27686_23_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram516_run (by decide +kernel)

private def box27686_23_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram515_right.bind (run row27686Orientation.signs 30 0xb253b562b3a9a9b8b2a8b375b265b5738273ba32b732b781a940b398b198b26587a39873b573a27352735371a341b7a887a375a1ba81a471a341a041))).map Grid.toRows)
private def box27686_23_gram517_run0 : Option (Grid 12) := box27686_23_gram517_run0Rows.map Grid.ofRows
private theorem box27686_23_gram517_run0_eq : (box27686_23_gram515_right.bind (run row27686Orientation.signs 30 0xb253b562b3a9a9b8b2a8b375b265b5738273ba32b732b781a940b398b198b26587a39873b573a27352735371a341b7a887a375a1ba81a471a341a041)) = box27686_23_gram517_run0 := by decide +kernel

private theorem box27686_23_gram517_run : box27686_23_gram515_right.bind (run row27686Orientation.signs 30 0xb253b562b3a9a9b8b2a8b375b265b5738273ba32b732b781a940b398b198b26587a39873b573a27352735371a341b7a887a375a1ba81a471a341a041) = box27686_23_gram517_run0 :=
  box27686_23_gram517_run0_eq

def box27686_23_gram517 : Tree 12 := .close 30 0xb253b562b3a9a9b8b2a8b375b265b5738273ba32b732b781a940b398b198b26587a39873b573a27352735371a341b7a887a375a1ba81a471a341a041
private theorem box27686_23_gram517_checked : box27686_23_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram517_run (by decide +kernel)

def box27686_23_gram515 : Tree 12 := .split 23 0xb7a8ba81b193b7838173a9409140b398879398739273917397409073a04140313270974087a3a371537143717031 1 10 (145596982905715) box27686_23_gram516 box27686_23_gram517
private theorem box27686_23_gram515_checked : box27686_23_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram513_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram515_run box27686_23_gram515_left_eq box27686_23_gram515_right_eq box27686_23_gram516_checked box27686_23_gram517_checked

def box27686_23_gram513 : Tree 12 := .split 11 0x9840849398108073914375a1a4718471437197417031 3 7 (-10748148303349) box27686_23_gram514 box27686_23_gram515
private theorem box27686_23_gram513_checked : box27686_23_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram512_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram513_run box27686_23_gram513_left_eq box27686_23_gram513_right_eq box27686_23_gram514_checked box27686_23_gram515_checked

private def box27686_23_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram512_right.bind (run row27686Orientation.signs 24 0x60525031984080a38493527384715371a0414031327087a380739853954375a154a18571a471a3715371437197417031))).map Grid.toRows)
private def box27686_23_gram518_run0 : Option (Grid 12) := box27686_23_gram518_run0Rows.map Grid.ofRows
private theorem box27686_23_gram518_run0_eq : (box27686_23_gram512_right.bind (run row27686Orientation.signs 24 0x60525031984080a38493527384715371a0414031327087a380739853954375a154a18571a471a3715371437197417031)) = box27686_23_gram518_run0 := by decide +kernel

private theorem box27686_23_gram518_run : box27686_23_gram512_right.bind (run row27686Orientation.signs 24 0x60525031984080a38493527384715371a0414031327087a380739853954375a154a18571a471a3715371437197417031) = box27686_23_gram518_run0 :=
  box27686_23_gram518_run0_eq

private def box27686_23_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram518_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram518_left : Option (Grid 12) := box27686_23_gram518_leftRows.map Grid.ofRows
private theorem box27686_23_gram518_left_eq : splitChild? row27686Orientation.signs box27686_23_gram518_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram518_left := by decide +kernel

private def box27686_23_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram518_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram518_right : Option (Grid 12) := box27686_23_gram518_rightRows.map Grid.ofRows
private theorem box27686_23_gram518_right_eq : splitChild? row27686Orientation.signs box27686_23_gram518_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram518_right := by decide +kernel

private def box27686_23_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram518_left.bind (run row27686Orientation.signs 25 0xb7947632a9409740b398b7839283908398738073635260525031879352735371403132709740632087a375a3a37143717031))).map Grid.toRows)
private def box27686_23_gram519_run0 : Option (Grid 12) := box27686_23_gram519_run0Rows.map Grid.ofRows
private theorem box27686_23_gram519_run0_eq : (box27686_23_gram518_left.bind (run row27686Orientation.signs 25 0xb7947632a9409740b398b7839283908398738073635260525031879352735371403132709740632087a375a3a37143717031)) = box27686_23_gram519_run0 := by decide +kernel

private theorem box27686_23_gram519_run : box27686_23_gram518_left.bind (run row27686Orientation.signs 25 0xb7947632a9409740b398b7839283908398738073635260525031879352735371403132709740632087a375a3a37143717031) = box27686_23_gram519_run0 :=
  box27686_23_gram519_run0_eq

private def box27686_23_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram519_run0 0 0 1 7 (-100052160275907) false).map Grid.toRows)
private def box27686_23_gram519_left : Option (Grid 12) := box27686_23_gram519_leftRows.map Grid.ofRows
private theorem box27686_23_gram519_left_eq : splitChild? row27686Orientation.signs box27686_23_gram519_run0 0 0 1 7 (-100052160275907) false = box27686_23_gram519_left := by decide +kernel

private def box27686_23_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram519_run0 0 0 1 7 (-100052160275907) true).map Grid.toRows)
private def box27686_23_gram519_right : Option (Grid 12) := box27686_23_gram519_rightRows.map Grid.ofRows
private theorem box27686_23_gram519_right_eq : splitChild? row27686Orientation.signs box27686_23_gram519_run0 0 0 1 7 (-100052160275907) true = box27686_23_gram519_right := by decide +kernel

private def box27686_23_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram519_left.bind (run row27686Orientation.signs 32 0xa152a251529696739573a2735273217376929562635276325371962192a03270a94097409140961061a575a392a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram520_run0 : Option (Grid 12) := box27686_23_gram520_run0Rows.map Grid.ofRows
private theorem box27686_23_gram520_run0_eq : (box27686_23_gram519_left.bind (run row27686Orientation.signs 32 0xa152a251529696739573a2735273217376929562635276325371962192a03270a94097409140961061a575a392a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031)) = box27686_23_gram520_run0 := by decide +kernel

private def box27686_23_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram520_run0.bind (run row27686Orientation.signs 7 0xa152a251529696739573a2735273))).map Grid.toRows)
private def box27686_23_gram520_run32 : Option (Grid 12) := box27686_23_gram520_run32Rows.map Grid.ofRows
private theorem box27686_23_gram520_run32_eq : (box27686_23_gram520_run0.bind (run row27686Orientation.signs 7 0xa152a251529696739573a2735273)) = box27686_23_gram520_run32 := by decide +kernel

private theorem box27686_23_gram520_run : box27686_23_gram519_left.bind (run row27686Orientation.signs 39 0xa152a251529696739573a2735273217376929562635276325371962192a03270a94097409140961061a575a392a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031) = box27686_23_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa152a251529696739573a2735273217376929562635276325371962192a03270a94097409140961061a575a392a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031 box27686_23_gram520_run0_eq (box27686_23_gram520_run32_eq)

def box27686_23_gram520 : Tree 12 := .close 39 0xa152a251529696739573a2735273217376929562635276325371962192a03270a94097409140961061a575a392a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_23_gram520_checked : box27686_23_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram520_run (by decide +kernel)

private def box27686_23_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram519_right.bind (run row27686Orientation.signs 32 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a273527391732173b7926352403192a03270a9409740961061a5b26587a375a392a3a9839083b573a2735273a0738073a65376539143635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram521_run0 : Option (Grid 12) := box27686_23_gram521_run0Rows.map Grid.ofRows
private theorem box27686_23_gram521_run0_eq : (box27686_23_gram519_right.bind (run row27686Orientation.signs 32 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a273527391732173b7926352403192a03270a9409740961061a5b26587a375a392a3a9839083b573a2735273a0738073a65376539143635275a1a471a371537143717031)) = box27686_23_gram521_run0 := by decide +kernel

private def box27686_23_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram521_run0.bind (run row27686Orientation.signs 27 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a2735273))).map Grid.toRows)
private def box27686_23_gram521_run32 : Option (Grid 12) := box27686_23_gram521_run32Rows.map Grid.ofRows
private theorem box27686_23_gram521_run32_eq : (box27686_23_gram521_run0.bind (run row27686Orientation.signs 27 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a2735273)) = box27686_23_gram521_run32 := by decide +kernel

private theorem box27686_23_gram521_run : box27686_23_gram519_right.bind (run row27686Orientation.signs 59 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a273527391732173b7926352403192a03270a9409740961061a5b26587a375a392a3a9839083b573a2735273a0738073a65376539143635275a1a471a371537143717031) = box27686_23_gram521_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a273527391732173b7926352403192a03270a9409740961061a5b26587a375a392a3a9839083b573a2735273a0738073a65376539143635275a1a471a371537143717031 box27686_23_gram521_run0_eq (box27686_23_gram521_run32_eq)

def box27686_23_gram521 : Tree 12 := .close 59 0x926592a3967395735273975395629652635276325371962192a0a9409740961063b9b39895b6b375b79492a39873b5739573a273527391732173b7926352403192a03270a9409740961061a5b26587a375a392a3a9839083b573a2735273a0738073a65376539143635275a1a471a371537143717031
private theorem box27686_23_gram521_checked : box27686_23_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram521_run (by decide +kernel)

def box27686_23_gram519 : Tree 12 := .split 25 0xb7947632a9409740b398b7839283908398738073635260525031879352735371403132709740632087a375a3a37143717031 1 7 (-100052160275907) box27686_23_gram520 box27686_23_gram521
private theorem box27686_23_gram519_checked : box27686_23_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram519_run box27686_23_gram519_left_eq box27686_23_gram519_right_eq box27686_23_gram520_checked box27686_23_gram521_checked

private def box27686_23_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram518_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a587939873a621a940974061a582739173a62161a5879390737653635260525031a621974061a59283a27352732173a653635253713270632087a375a35273a371637153717031))).map Grid.toRows)
private def box27686_23_gram522_run0 : Option (Grid 12) := box27686_23_gram522_run0Rows.map Grid.ofRows
private theorem box27686_23_gram522_run0_eq : (box27686_23_gram518_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a587939873a621a940974061a582739173a62161a5879390737653635260525031a621974061a59283a27352732173a653635253713270632087a375a35273a371637153717031)) = box27686_23_gram522_run0 := by decide +kernel

private def box27686_23_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram522_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a5a62161a587939873a621))).map Grid.toRows)
private def box27686_23_gram522_run32 : Option (Grid 12) := box27686_23_gram522_run32Rows.map Grid.ofRows
private theorem box27686_23_gram522_run32_eq : (box27686_23_gram522_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a5a62161a587939873a621)) = box27686_23_gram522_run32 := by decide +kernel

private theorem box27686_23_gram522_run : box27686_23_gram518_right.bind (run row27686Orientation.signs 42 0x61a5a62161a5a62161a5a62161a587939873a621a940974061a582739173a62161a5879390737653635260525031a621974061a59283a27352732173a653635253713270632087a375a35273a371637153717031) = box27686_23_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a62161a5a62161a5a62161a587939873a621a940974061a582739173a62161a5879390737653635260525031a621974061a59283a27352732173a653635253713270632087a375a35273a371637153717031 box27686_23_gram522_run0_eq (box27686_23_gram522_run32_eq)

private def box27686_23_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram522_run32 0 0 1 7 (-100052160275907) false).map Grid.toRows)
private def box27686_23_gram522_left : Option (Grid 12) := box27686_23_gram522_leftRows.map Grid.ofRows
private theorem box27686_23_gram522_left_eq : splitChild? row27686Orientation.signs box27686_23_gram522_run32 0 0 1 7 (-100052160275907) false = box27686_23_gram522_left := by decide +kernel

private def box27686_23_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram522_run32 0 0 1 7 (-100052160275907) true).map Grid.toRows)
private def box27686_23_gram522_right : Option (Grid 12) := box27686_23_gram522_rightRows.map Grid.ofRows
private theorem box27686_23_gram522_right_eq : splitChild? row27686Orientation.signs box27686_23_gram522_run32 0 0 1 7 (-100052160275907) true = box27686_23_gram522_right := by decide +kernel

private def box27686_23_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram522_left.bind (run row27686Orientation.signs 32 0x529692a396739573a273527376929562635253719621632192a03270a94097409140961061a575a392a390a3a983a27352732173a073914375a1a471a371537143717031a621))).map Grid.toRows)
private def box27686_23_gram523_run0 : Option (Grid 12) := box27686_23_gram523_run0Rows.map Grid.ofRows
private theorem box27686_23_gram523_run0_eq : (box27686_23_gram522_left.bind (run row27686Orientation.signs 32 0x529692a396739573a273527376929562635253719621632192a03270a94097409140961061a575a392a390a3a983a27352732173a073914375a1a471a371537143717031a621)) = box27686_23_gram523_run0 := by decide +kernel

private def box27686_23_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram523_run0.bind (run row27686Orientation.signs 3 0x529692a39673))).map Grid.toRows)
private def box27686_23_gram523_run32 : Option (Grid 12) := box27686_23_gram523_run32Rows.map Grid.ofRows
private theorem box27686_23_gram523_run32_eq : (box27686_23_gram523_run0.bind (run row27686Orientation.signs 3 0x529692a39673)) = box27686_23_gram523_run32 := by decide +kernel

private theorem box27686_23_gram523_run : box27686_23_gram522_left.bind (run row27686Orientation.signs 35 0x529692a396739573a273527376929562635253719621632192a03270a94097409140961061a575a392a390a3a983a27352732173a073914375a1a471a371537143717031a621) = box27686_23_gram523_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529692a396739573a273527376929562635253719621632192a03270a94097409140961061a575a392a390a3a983a27352732173a073914375a1a471a371537143717031a621 box27686_23_gram523_run0_eq (box27686_23_gram523_run32_eq)

def box27686_23_gram523 : Tree 12 := .close 35 0x529692a396739573a273527376929562635253719621632192a03270a94097409140961061a575a392a390a3a983a27352732173a073914375a1a471a371537143717031a621
private theorem box27686_23_gram523_checked : box27686_23_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram523_run (by decide +kernel)

private def box27686_23_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram522_right.bind (run row27686Orientation.signs 32 0x769396739753769295626352769196715371762163219740914096b861a592a39873a27352732173765363524031a621862192a03270974086b961a587a375a390a3a983a273527381732173a073914375a19671a371537143717031a621))).map Grid.toRows)
private def box27686_23_gram524_run0 : Option (Grid 12) := box27686_23_gram524_run0Rows.map Grid.ofRows
private theorem box27686_23_gram524_run0_eq : (box27686_23_gram522_right.bind (run row27686Orientation.signs 32 0x769396739753769295626352769196715371762163219740914096b861a592a39873a27352732173765363524031a621862192a03270974086b961a587a375a390a3a983a273527381732173a073914375a19671a371537143717031a621)) = box27686_23_gram524_run0 := by decide +kernel

private def box27686_23_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram524_run0.bind (run row27686Orientation.signs 15 0x769396739753769295626352769196715371762163219740914096b861a5))).map Grid.toRows)
private def box27686_23_gram524_run32 : Option (Grid 12) := box27686_23_gram524_run32Rows.map Grid.ofRows
private theorem box27686_23_gram524_run32_eq : (box27686_23_gram524_run0.bind (run row27686Orientation.signs 15 0x769396739753769295626352769196715371762163219740914096b861a5)) = box27686_23_gram524_run32 := by decide +kernel

private theorem box27686_23_gram524_run : box27686_23_gram522_right.bind (run row27686Orientation.signs 47 0x769396739753769295626352769196715371762163219740914096b861a592a39873a27352732173765363524031a621862192a03270974086b961a587a375a390a3a983a273527381732173a073914375a19671a371537143717031a621) = box27686_23_gram524_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x769396739753769295626352769196715371762163219740914096b861a592a39873a27352732173765363524031a621862192a03270974086b961a587a375a390a3a983a273527381732173a073914375a19671a371537143717031a621 box27686_23_gram524_run0_eq (box27686_23_gram524_run32_eq)

def box27686_23_gram524 : Tree 12 := .close 47 0x769396739753769295626352769196715371762163219740914096b861a592a39873a27352732173765363524031a621862192a03270974086b961a587a375a390a3a983a273527381732173a073914375a19671a371537143717031a621
private theorem box27686_23_gram524_checked : box27686_23_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram524_run (by decide +kernel)

def box27686_23_gram522 : Tree 12 := .split 42 0x61a5a62161a5a62161a5a62161a587939873a621a940974061a582739173a62161a5879390737653635260525031a621974061a59283a27352732173a653635253713270632087a375a35273a371637153717031 1 7 (-100052160275907) box27686_23_gram523 box27686_23_gram524
private theorem box27686_23_gram522_checked : box27686_23_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram518_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram522_run box27686_23_gram522_left_eq box27686_23_gram522_right_eq box27686_23_gram523_checked box27686_23_gram524_checked

def box27686_23_gram518 : Tree 12 := .split 24 0x60525031984080a38493527384715371a0414031327087a380739853954375a154a18571a471a3715371437197417031 3 7 (-10748148303349) box27686_23_gram519 box27686_23_gram522
private theorem box27686_23_gram518_checked : box27686_23_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram512_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram518_run box27686_23_gram518_left_eq box27686_23_gram518_right_eq box27686_23_gram519_checked box27686_23_gram522_checked

def box27686_23_gram512 : Tree 12 := .split 5 0x84a787a3a34187a1a471 1 7 (-105745263104633) box27686_23_gram513 box27686_23_gram518
private theorem box27686_23_gram512_checked : box27686_23_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram512_run box27686_23_gram512_left_eq box27686_23_gram512_right_eq box27686_23_gram513_checked box27686_23_gram518_checked

private def box27686_23_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram511_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a341a031))).map Grid.toRows)
private def box27686_23_gram525_run0 : Option (Grid 12) := box27686_23_gram525_run0Rows.map Grid.ofRows
private theorem box27686_23_gram525_run0_eq : (box27686_23_gram511_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a341a031)) = box27686_23_gram525_run0 := by decide +kernel

private theorem box27686_23_gram525_run : box27686_23_gram511_right.bind (run row27686Orientation.signs 10 0x98a387a3a341a94084a787a387a1a471a341a031) = box27686_23_gram525_run0 :=
  box27686_23_gram525_run0_eq

private def box27686_23_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram525_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram525_left : Option (Grid 12) := box27686_23_gram525_leftRows.map Grid.ofRows
private theorem box27686_23_gram525_left_eq : splitChild? row27686Orientation.signs box27686_23_gram525_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram525_left := by decide +kernel

private def box27686_23_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram525_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram525_right : Option (Grid 12) := box27686_23_gram525_rightRows.map Grid.ofRows
private theorem box27686_23_gram525_right_eq : splitChild? row27686Orientation.signs box27686_23_gram525_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram525_right := by decide +kernel

private def box27686_23_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram525_left.bind (run row27686Orientation.signs 14 0xa94097404031984087a38493807375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_23_gram526_run0 : Option (Grid 12) := box27686_23_gram526_run0Rows.map Grid.ofRows
private theorem box27686_23_gram526_run0_eq : (box27686_23_gram525_left.bind (run row27686Orientation.signs 14 0xa94097404031984087a38493807375a1a4718471a371437197417031)) = box27686_23_gram526_run0 := by decide +kernel

private theorem box27686_23_gram526_run : box27686_23_gram525_left.bind (run row27686Orientation.signs 14 0xa94097404031984087a38493807375a1a4718471a371437197417031) = box27686_23_gram526_run0 :=
  box27686_23_gram526_run0_eq

private def box27686_23_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram526_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram526_left : Option (Grid 12) := box27686_23_gram526_leftRows.map Grid.ofRows
private theorem box27686_23_gram526_left_eq : splitChild? row27686Orientation.signs box27686_23_gram526_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram526_left := by decide +kernel

private def box27686_23_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram526_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram526_right : Option (Grid 12) := box27686_23_gram526_rightRows.map Grid.ofRows
private theorem box27686_23_gram526_right_eq : splitChild? row27686Orientation.signs box27686_23_gram526_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram526_right := by decide +kernel

private def box27686_23_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram526_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b19890a38793b193ba839873a2735273917381735371a0413270a9409740b39887a375a387939873a073a37153717031))).map Grid.toRows)
private def box27686_23_gram527_run0 : Option (Grid 12) := box27686_23_gram527_run0Rows.map Grid.ofRows
private theorem box27686_23_gram527_run0_eq : (box27686_23_gram526_left.bind (run row27686Orientation.signs 32 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b19890a38793b193ba839873a2735273917381735371a0413270a9409740b39887a375a387939873a073a37153717031)) = box27686_23_gram527_run0 := by decide +kernel

private def box27686_23_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram527_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265))).map Grid.toRows)
private def box27686_23_gram527_run32 : Option (Grid 12) := box27686_23_gram527_run32Rows.map Grid.ofRows
private theorem box27686_23_gram527_run32_eq : (box27686_23_gram527_run0.bind (run row27686Orientation.signs 9 0xb253b562b352b532b3a9a9b8b2a852b6b265)) = box27686_23_gram527_run32 := by decide +kernel

private theorem box27686_23_gram527_run : box27686_23_gram526_left.bind (run row27686Orientation.signs 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b19890a38793b193ba839873a2735273917381735371a0413270a9409740b39887a375a387939873a073a37153717031) = box27686_23_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b19890a38793b193ba839873a2735273917381735371a0413270a9409740b39887a375a387939873a073a37153717031 box27686_23_gram527_run0_eq (box27686_23_gram527_run32_eq)

def box27686_23_gram527 : Tree 12 := .close 41 0xb253b562b352b532b3a9a9b8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b19890a38793b193ba839873a2735273917381735371a0413270a9409740b39887a375a387939873a073a37153717031
private theorem box27686_23_gram527_checked : box27686_23_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram527_run (by decide +kernel)

private def box27686_23_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram526_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81b7819740b7a8b398b19887a38793b193ba839873a27352739173817390735371a341403132709740b39887a375a390a38793a9839873a073a371537143717031))).map Grid.toRows)
private def box27686_23_gram528_run0 : Option (Grid 12) := box27686_23_gram528_run0Rows.map Grid.ofRows
private theorem box27686_23_gram528_run0_eq : (box27686_23_gram526_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81b7819740b7a8b398b19887a38793b193ba839873a27352739173817390735371a341403132709740b39887a375a390a38793a9839873a073a371537143717031)) = box27686_23_gram528_run0 := by decide +kernel

private def box27686_23_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram528_run0.bind (run row27686Orientation.signs 16 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81))).map Grid.toRows)
private def box27686_23_gram528_run32 : Option (Grid 12) := box27686_23_gram528_run32Rows.map Grid.ofRows
private theorem box27686_23_gram528_run32_eq : (box27686_23_gram528_run0.bind (run row27686Orientation.signs 16 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81)) = box27686_23_gram528_run32 := by decide +kernel

private theorem box27686_23_gram528_run : box27686_23_gram526_right.bind (run row27686Orientation.signs 48 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81b7819740b7a8b398b19887a38793b193ba839873a27352739173817390735371a341403132709740b39887a375a390a38793a9839873a073a371537143717031) = box27686_23_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81b7819740b7a8b398b19887a38793b193ba839873a27352739173817390735371a341403132709740b39887a375a390a38793a9839873a073a371537143717031 box27686_23_gram528_run0_eq (box27686_23_gram528_run32_eq)

def box27686_23_gram528 : Tree 12 := .close 48 0xb265b573b273b753b562b732b7a8b2a8b398b375b26587939873b5738273ba81b7819740b7a8b398b19887a38793b193ba839873a27352739173817390735371a341403132709740b39887a375a390a38793a9839873a073a371537143717031
private theorem box27686_23_gram528_checked : box27686_23_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram528_run (by decide +kernel)

def box27686_23_gram526 : Tree 12 := .split 14 0xa94097404031984087a38493807375a1a4718471a371437197417031 3 7 (-10748148303349) box27686_23_gram527 box27686_23_gram528
private theorem box27686_23_gram526_checked : box27686_23_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram526_run box27686_23_gram526_left_eq box27686_23_gram526_right_eq box27686_23_gram527_checked box27686_23_gram528_checked

private def box27686_23_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram525_right.bind (run row27686Orientation.signs 25 0xa9406320605287a187a3928382735273a341a03150314031327098408493a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_23_gram529_run0 : Option (Grid 12) := box27686_23_gram529_run0Rows.map Grid.ofRows
private theorem box27686_23_gram529_run0_eq : (box27686_23_gram525_right.bind (run row27686Orientation.signs 25 0xa9406320605287a187a3928382735273a341a03150314031327098408493a073807375a1a4718471a3715371437197417031)) = box27686_23_gram529_run0 := by decide +kernel

private theorem box27686_23_gram529_run : box27686_23_gram525_right.bind (run row27686Orientation.signs 25 0xa9406320605287a187a3928382735273a341a03150314031327098408493a073807375a1a4718471a3715371437197417031) = box27686_23_gram529_run0 :=
  box27686_23_gram529_run0_eq

private def box27686_23_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram529_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram529_left : Option (Grid 12) := box27686_23_gram529_leftRows.map Grid.ofRows
private theorem box27686_23_gram529_left_eq : splitChild? row27686Orientation.signs box27686_23_gram529_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram529_left := by decide +kernel

private def box27686_23_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram529_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram529_right : Option (Grid 12) := box27686_23_gram529_rightRows.map Grid.ofRows
private theorem box27686_23_gram529_right_eq : splitChild? row27686Orientation.signs box27686_23_gram529_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram529_right := by decide +kernel

private def box27686_23_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram529_left.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a398739573a27352739173217360525031a6218621632132a0a940974061a5a2738273527381732173a653635232a0a67587a3a2735273a073a371537170313270))).map Grid.toRows)
private def box27686_23_gram530_run0 : Option (Grid 12) := box27686_23_gram530_run0Rows.map Grid.ofRows
private theorem box27686_23_gram530_run0_eq : (box27686_23_gram529_left.bind (run row27686Orientation.signs 32 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a398739573a27352739173217360525031a6218621632132a0a940974061a5a2738273527381732173a653635232a0a67587a3a2735273a073a371537170313270)) = box27686_23_gram530_run0 := by decide +kernel

private def box27686_23_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram530_run0.bind (run row27686Orientation.signs 18 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a3))).map Grid.toRows)
private def box27686_23_gram530_run32 : Option (Grid 12) := box27686_23_gram530_run32Rows.map Grid.ofRows
private theorem box27686_23_gram530_run32_eq : (box27686_23_gram530_run0.bind (run row27686Orientation.signs 18 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a3)) = box27686_23_gram530_run32 := by decide +kernel

private theorem box27686_23_gram530_run : box27686_23_gram529_left.bind (run row27686Orientation.signs 50 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a398739573a27352739173217360525031a6218621632132a0a940974061a5a2738273527381732173a653635232a0a67587a3a2735273a073a371537170313270) = box27686_23_gram530_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a398739573a27352739173217360525031a6218621632132a0a940974061a5a2738273527381732173a653635232a0a67587a3a2735273a073a371537170313270 box27686_23_gram530_run0_eq (box27686_23_gram530_run32_eq)

def box27686_23_gram530 : Tree 12 := .close 50 0x9265967397537692956263527691962192a032a0a94097409140961096b861a592a390a398739573a27352739173217360525031a6218621632132a0a940974061a5a2738273527381732173a653635232a0a67587a3a2735273a073a371537170313270
private theorem box27686_23_gram530_checked : box27686_23_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram529_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram530_run (by decide +kernel)

private def box27686_23_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram529_right.bind (run row27686Orientation.signs 32 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b79492a390a3b7839873a27382739173817321735073a6537653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a3716371537170313270))).map Grid.toRows)
private def box27686_23_gram531_run0 : Option (Grid 12) := box27686_23_gram531_run0Rows.map Grid.ofRows
private theorem box27686_23_gram531_run0_eq : (box27686_23_gram529_right.bind (run row27686Orientation.signs 32 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b79492a390a3b7839873a27382739173817321735073a6537653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a3716371537170313270)) = box27686_23_gram531_run0 := by decide +kernel

private def box27686_23_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram531_run0.bind (run row27686Orientation.signs 32 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b794))).map Grid.toRows)
private def box27686_23_gram531_run32 : Option (Grid 12) := box27686_23_gram531_run32Rows.map Grid.ofRows
private theorem box27686_23_gram531_run32_eq : (box27686_23_gram531_run0.bind (run row27686Orientation.signs 32 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b794)) = box27686_23_gram531_run32 := by decide +kernel

private def box27686_23_gram531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram531_run32.bind (run row27686Orientation.signs 18 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b792))).map Grid.toRows)
private def box27686_23_gram531_run64 : Option (Grid 12) := box27686_23_gram531_run64Rows.map Grid.ofRows
private theorem box27686_23_gram531_run64_eq : (box27686_23_gram531_run32.bind (run row27686Orientation.signs 18 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b792)) = box27686_23_gram531_run64 := by decide +kernel

private theorem box27686_23_gram531_run : box27686_23_gram529_right.bind (run row27686Orientation.signs 82 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b79492a390a3b7839873a27382739173817321735073a6537653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a3716371537170313270) = box27686_23_gram531_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b79492a390a3b7839873a27382739173817321735073a6537653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a3716371537170313270 box27686_23_gram531_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b794 box27686_23_gram531_run32_eq (box27686_23_gram531_run64_eq))

def box27686_23_gram531 : Tree 12 := .close 82 0x7693967397536372956276327691967132a09740914063b996b861a5b37590a3a273b79276929671a621862132a0a94086b996b861a5b26592a390a3b573a2738273527381732173769287a19671a051a621862192a032a0a94097409140b39861a5b79492a390a3b7839873a27382739173817321735073a6537653635287a15371a0513270a9409740a67587a375a390a352738173a0735073a3716371537170313270
private theorem box27686_23_gram531_checked : box27686_23_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram529_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram531_run (by decide +kernel)

def box27686_23_gram529 : Tree 12 := .split 25 0xa9406320605287a187a3928382735273a341a03150314031327098408493a073807375a1a4718471a3715371437197417031 3 7 (-10748148303349) box27686_23_gram530 box27686_23_gram531
private theorem box27686_23_gram529_checked : box27686_23_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram525_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram529_run box27686_23_gram529_left_eq box27686_23_gram529_right_eq box27686_23_gram530_checked box27686_23_gram531_checked

def box27686_23_gram525 : Tree 12 := .split 10 0x98a387a3a341a94084a787a387a1a471a341a031 1 7 (-105745263104633) box27686_23_gram526 box27686_23_gram529
private theorem box27686_23_gram525_checked : box27686_23_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram525_run box27686_23_gram525_left_eq box27686_23_gram525_right_eq box27686_23_gram526_checked box27686_23_gram529_checked

def box27686_23_gram511 : Tree 12 := .split 2 0xa0737031 1 10 (151290085734442) box27686_23_gram512 box27686_23_gram525
theorem box27686_23_gram511_checked : box27686_23_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram501_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram511_run box27686_23_gram511_left_eq box27686_23_gram511_right_eq box27686_23_gram512_checked box27686_23_gram525_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
