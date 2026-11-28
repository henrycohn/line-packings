module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram474_left.bind (run row27686Orientation.signs 9 0x4031843080a3a0734371a931a03175a371a3))).map Grid.toRows)
private def box27686_17_gram475_run0 : Option (Grid 12) := box27686_17_gram475_run0Rows.map Grid.ofRows
private theorem box27686_17_gram475_run0_eq : (box27686_17_gram474_left.bind (run row27686Orientation.signs 9 0x4031843080a3a0734371a931a03175a371a3)) = box27686_17_gram475_run0 := by decide +kernel

private theorem box27686_17_gram475_run : box27686_17_gram474_left.bind (run row27686Orientation.signs 9 0x4031843080a3a0734371a931a03175a371a3) = box27686_17_gram475_run0 :=
  box27686_17_gram475_run0_eq

private def box27686_17_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram475_run0 0 0 1 10 (174478353860052) false).map Grid.toRows)
private def box27686_17_gram475_left : Option (Grid 12) := box27686_17_gram475_leftRows.map Grid.ofRows
private theorem box27686_17_gram475_left_eq : splitChild? row27686Orientation.signs box27686_17_gram475_run0 0 0 1 10 (174478353860052) false = box27686_17_gram475_left := by decide +kernel

private def box27686_17_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram475_run0 0 0 1 10 (174478353860052) true).map Grid.toRows)
private def box27686_17_gram475_right : Option (Grid 12) := box27686_17_gram475_rightRows.map Grid.ofRows
private theorem box27686_17_gram475_right_eq : splitChild? row27686Orientation.signs box27686_17_gram475_run0 0 0 1 10 (174478353860052) true = box27686_17_gram475_right := by decide +kernel

private def box27686_17_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram475_left.bind (run row27686Orientation.signs 11 0x97a380a38471a341a031a94087a387a175a1a471a341))).map Grid.toRows)
private def box27686_17_gram476_run0 : Option (Grid 12) := box27686_17_gram476_run0Rows.map Grid.ofRows
private theorem box27686_17_gram476_run0_eq : (box27686_17_gram475_left.bind (run row27686Orientation.signs 11 0x97a380a38471a341a031a94087a387a175a1a471a341)) = box27686_17_gram476_run0 := by decide +kernel

private theorem box27686_17_gram476_run : box27686_17_gram475_left.bind (run row27686Orientation.signs 11 0x97a380a38471a341a031a94087a387a175a1a471a341) = box27686_17_gram476_run0 :=
  box27686_17_gram476_run0_eq

private def box27686_17_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram476_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram476_left : Option (Grid 12) := box27686_17_gram476_leftRows.map Grid.ofRows
private theorem box27686_17_gram476_left_eq : splitChild? row27686Orientation.signs box27686_17_gram476_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram476_left := by decide +kernel

private def box27686_17_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram476_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram476_right : Option (Grid 12) := box27686_17_gram476_rightRows.map Grid.ofRows
private theorem box27686_17_gram476_right_eq : splitChild? row27686Orientation.signs box27686_17_gram476_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram476_right := by decide +kernel

private def box27686_17_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram476_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781537132a0b398b1988793b1939873a273327097409140b3a8b79497a387a381a3a073914375a1a37143717031984071a390a380a3a983a073a3717031))).map Grid.toRows)
private def box27686_17_gram477_run0 : Option (Grid 12) := box27686_17_gram477_run0Rows.map Grid.ofRows
private theorem box27686_17_gram477_run0_eq : (box27686_17_gram476_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273ba81b781537132a0b398b1988793b1939873a273327097409140b3a8b79497a387a381a3a073914375a1a37143717031984071a390a380a3a983a073a3717031)) = box27686_17_gram477_run0 := by decide +kernel

private def box27686_17_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram477_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273))).map Grid.toRows)
private def box27686_17_gram477_run32 : Option (Grid 12) := box27686_17_gram477_run32Rows.map Grid.ofRows
private theorem box27686_17_gram477_run32_eq : (box27686_17_gram477_run0.bind (run row27686Orientation.signs 5 0x52b6b2a3b573a2735273)) = box27686_17_gram477_run32 := by decide +kernel

private theorem box27686_17_gram477_run : box27686_17_gram476_left.bind (run row27686Orientation.signs 37 0x52b6b2a3b573a2735273ba81b781537132a0b398b1988793b1939873a273327097409140b3a8b79497a387a381a3a073914375a1a37143717031984071a390a380a3a983a073a3717031) = box27686_17_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b2a3b573a2735273ba81b781537132a0b398b1988793b1939873a273327097409140b3a8b79497a387a381a3a073914375a1a37143717031984071a390a380a3a983a073a3717031 box27686_17_gram477_run0_eq (box27686_17_gram477_run32_eq)

def box27686_17_gram477 : Tree 12 := .close 37 0x52b6b2a3b573a2735273ba81b781537132a0b398b1988793b1939873a273327097409140b3a8b79497a387a381a3a073914375a1a37143717031984071a390a380a3a983a073a3717031
private theorem box27686_17_gram477_checked : box27686_17_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram477_run (by decide +kernel)

private def box27686_17_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram476_right.bind (run row27686Orientation.signs 11 0xa27332a0a940a27332a0a27332709840a07380737031))).map Grid.toRows)
private def box27686_17_gram478_run0 : Option (Grid 12) := box27686_17_gram478_run0Rows.map Grid.ofRows
private theorem box27686_17_gram478_run0_eq : (box27686_17_gram476_right.bind (run row27686Orientation.signs 11 0xa27332a0a940a27332a0a27332709840a07380737031)) = box27686_17_gram478_run0 := by decide +kernel

private theorem box27686_17_gram478_run : box27686_17_gram476_right.bind (run row27686Orientation.signs 11 0xa27332a0a940a27332a0a27332709840a07380737031) = box27686_17_gram478_run0 :=
  box27686_17_gram478_run0_eq

private def box27686_17_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram478_run0 0 0 1 7 (-103401529601317) false).map Grid.toRows)
private def box27686_17_gram478_left : Option (Grid 12) := box27686_17_gram478_leftRows.map Grid.ofRows
private theorem box27686_17_gram478_left_eq : splitChild? row27686Orientation.signs box27686_17_gram478_run0 0 0 1 7 (-103401529601317) false = box27686_17_gram478_left := by decide +kernel

private def box27686_17_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram478_run0 0 0 1 7 (-103401529601317) true).map Grid.toRows)
private def box27686_17_gram478_right : Option (Grid 12) := box27686_17_gram478_rightRows.map Grid.ofRows
private theorem box27686_17_gram478_right_eq : splitChild? row27686Orientation.signs box27686_17_gram478_run0 0 0 1 7 (-103401529601317) true = box27686_17_gram478_right := by decide +kernel

private def box27686_17_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram478_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a381a390a3a98375a1a371537143717031))).map Grid.toRows)
private def box27686_17_gram479_run0 : Option (Grid 12) := box27686_17_gram479_run0Rows.map Grid.ofRows
private theorem box27686_17_gram479_run0_eq : (box27686_17_gram478_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a381a390a3a98375a1a371537143717031)) = box27686_17_gram479_run0 := by decide +kernel

private theorem box27686_17_gram479_run : box27686_17_gram478_left.bind (run row27686Orientation.signs 31 0x52b6b265b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a381a390a3a98375a1a371537143717031) = box27686_17_gram479_run0 :=
  box27686_17_gram479_run0_eq

def box27686_17_gram479 : Tree 12 := .close 31 0x52b6b265b2a3b573ba81b781b7a8b398b1988793b193ba8398739740b3989873a2735273917340313270974087a381a390a3a98375a1a371537143717031
private theorem box27686_17_gram479_checked : box27686_17_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram479_run (by decide +kernel)

private def box27686_17_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram478_right.bind (run row27686Orientation.signs 32 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b7839873a27352736372605287a1a4715371a0315031403132a0a940974097a387a375a381a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_17_gram480_run0 : Option (Grid 12) := box27686_17_gram480_run0Rows.map Grid.ofRows
private theorem box27686_17_gram480_run0_eq : (box27686_17_gram478_right.bind (run row27686Orientation.signs 32 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b7839873a27352736372605287a1a4715371a0315031403132a0a940974097a387a375a381a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0)) = box27686_17_gram480_run0 := by decide +kernel

private def box27686_17_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram480_run0.bind (run row27686Orientation.signs 32 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b783))).map Grid.toRows)
private def box27686_17_gram480_run32 : Option (Grid 12) := box27686_17_gram480_run32Rows.map Grid.ofRows
private theorem box27686_17_gram480_run32_eq : (box27686_17_gram480_run0.bind (run row27686Orientation.signs 32 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b783)) = box27686_17_gram480_run32 := by decide +kernel

private def box27686_17_gram480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram480_run32.bind (run row27686Orientation.signs 10 0x926596a392a3a693957392735273a653635296a0))).map Grid.toRows)
private def box27686_17_gram480_run64 : Option (Grid 12) := box27686_17_gram480_run64Rows.map Grid.ofRows
private theorem box27686_17_gram480_run64_eq : (box27686_17_gram480_run32.bind (run row27686Orientation.signs 10 0x926596a392a3a693957392735273a653635296a0)) = box27686_17_gram480_run64 := by decide +kernel

private theorem box27686_17_gram480_run : box27686_17_gram478_right.bind (run row27686Orientation.signs 74 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b7839873a27352736372605287a1a4715371a0315031403132a0a940974097a387a375a381a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0) = box27686_17_gram480_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b7839873a27352736372605287a1a4715371a0315031403132a0a940974097a387a375a381a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0 box27686_17_gram480_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b783 box27686_17_gram480_run32_eq (box27686_17_gram480_run64_eq))

def box27686_17_gram480 : Tree 12 := .close 74 0x926596a392a3a693957392735273a653635296a092a032a0a690a94063b9b39895b6b375b79497a375a390a3b7839873b573a2735273a65363526052537196a032a0a9409740b398a675b79497a375a390a3b7839873a27352736372605287a1a4715371a0315031403132a0a940974097a387a375a381a390a350a3a983a2735273a173a07375a1a471a37153714371703132a0
private theorem box27686_17_gram480_checked : box27686_17_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram480_run (by decide +kernel)

def box27686_17_gram478 : Tree 12 := .split 11 0xa27332a0a940a27332a0a27332709840a07380737031 1 7 (-103401529601317) box27686_17_gram479 box27686_17_gram480
private theorem box27686_17_gram478_checked : box27686_17_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram478_run box27686_17_gram478_left_eq box27686_17_gram478_right_eq box27686_17_gram479_checked box27686_17_gram480_checked

def box27686_17_gram476 : Tree 12 := .split 11 0x97a380a38471a341a031a94087a387a175a1a471a341 3 7 (-19427885268775) box27686_17_gram477 box27686_17_gram478
private theorem box27686_17_gram476_checked : box27686_17_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram476_run box27686_17_gram476_left_eq box27686_17_gram476_right_eq box27686_17_gram477_checked box27686_17_gram478_checked

private def box27686_17_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram475_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_17_gram481_run0 : Option (Grid 12) := box27686_17_gram481_run0Rows.map Grid.ofRows
private theorem box27686_17_gram481_run0_eq : (box27686_17_gram475_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_17_gram481_run0 := by decide +kernel

private theorem box27686_17_gram481_run : box27686_17_gram475_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_17_gram481_run0 :=
  box27686_17_gram481_run0_eq

def box27686_17_gram481 : Tree 12 := .close 1 0xa031
private theorem box27686_17_gram481_checked : box27686_17_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram475_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram481_run (by decide +kernel)

def box27686_17_gram475 : Tree 12 := .split 9 0x4031843080a3a0734371a931a03175a371a3 1 10 (174478353860052) box27686_17_gram476 box27686_17_gram481
theorem box27686_17_gram475_checked : box27686_17_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram474_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram475_run box27686_17_gram475_left_eq box27686_17_gram475_right_eq box27686_17_gram476_checked box27686_17_gram481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
