module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram454_right.bind (run row27686Orientation.signs 3 0x43a7a451a351))).map Grid.toRows)
private def box27686_22_gram658_run0 : Option (Grid 12) := box27686_22_gram658_run0Rows.map Grid.ofRows
private theorem box27686_22_gram658_run0_eq : (box27686_22_gram454_right.bind (run row27686Orientation.signs 3 0x43a7a451a351)) = box27686_22_gram658_run0 := by decide +kernel

private theorem box27686_22_gram658_run : box27686_22_gram454_right.bind (run row27686Orientation.signs 3 0x43a7a451a351) = box27686_22_gram658_run0 :=
  box27686_22_gram658_run0_eq

private def box27686_22_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram658_run0 0 0 3 7 (-5278847594277) false).map Grid.toRows)
private def box27686_22_gram658_left : Option (Grid 12) := box27686_22_gram658_leftRows.map Grid.ofRows
private theorem box27686_22_gram658_left_eq : splitChild? row27686Orientation.signs box27686_22_gram658_run0 0 0 3 7 (-5278847594277) false = box27686_22_gram658_left := by decide +kernel

private def box27686_22_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram658_run0 0 0 3 7 (-5278847594277) true).map Grid.toRows)
private def box27686_22_gram658_right : Option (Grid 12) := box27686_22_gram658_rightRows.map Grid.ofRows
private theorem box27686_22_gram658_right_eq : splitChild? row27686Orientation.signs box27686_22_gram658_run0 0 0 3 7 (-5278847594277) true = box27686_22_gram658_right := by decide +kernel

private def box27686_22_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram658_left.bind (run row27686Orientation.signs 24 0xa9409840974087a3a47184719741a031403181a380a38493a173914387a1a3714371a931a0317031923087a371a33270))).map Grid.toRows)
private def box27686_22_gram659_run0 : Option (Grid 12) := box27686_22_gram659_run0Rows.map Grid.ofRows
private theorem box27686_22_gram659_run0_eq : (box27686_22_gram658_left.bind (run row27686Orientation.signs 24 0xa9409840974087a3a47184719741a031403181a380a38493a173914387a1a3714371a931a0317031923087a371a33270)) = box27686_22_gram659_run0 := by decide +kernel

private theorem box27686_22_gram659_run : box27686_22_gram658_left.bind (run row27686Orientation.signs 24 0xa9409840974087a3a47184719741a031403181a380a38493a173914387a1a3714371a931a0317031923087a371a33270) = box27686_22_gram659_run0 :=
  box27686_22_gram659_run0_eq

private def box27686_22_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram659_run0 0 0 3 7 (-16788051139941) false).map Grid.toRows)
private def box27686_22_gram659_left : Option (Grid 12) := box27686_22_gram659_leftRows.map Grid.ofRows
private theorem box27686_22_gram659_left_eq : splitChild? row27686Orientation.signs box27686_22_gram659_run0 0 0 3 7 (-16788051139941) false = box27686_22_gram659_left := by decide +kernel

private def box27686_22_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram659_run0 0 0 3 7 (-16788051139941) true).map Grid.toRows)
private def box27686_22_gram659_right : Option (Grid 12) := box27686_22_gram659_rightRows.map Grid.ofRows
private theorem box27686_22_gram659_right_eq : splitChild? row27686Orientation.signs box27686_22_gram659_run0 0 0 3 7 (-16788051139941) true = box27686_22_gram659_right := by decide +kernel

private def box27686_22_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram659_left.bind (run row27686Orientation.signs 32 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983b783a9739873a2735273a1732173a07387a175a173a1a471a3715371a0317031403132a097409140b3a887a375a371a3a273a1739173a073a371437170313270))).map Grid.toRows)
private def box27686_22_gram660_run0 : Option (Grid 12) := box27686_22_gram660_run0Rows.map Grid.ofRows
private theorem box27686_22_gram660_run0_eq : (box27686_22_gram659_left.bind (run row27686Orientation.signs 32 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983b783a9739873a2735273a1732173a07387a175a173a1a471a3715371a0317031403132a097409140b3a887a375a371a3a273a1739173a073a371437170313270)) = box27686_22_gram660_run0 := by decide +kernel

private def box27686_22_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram660_run0.bind (run row27686Orientation.signs 32 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983))).map Grid.toRows)
private def box27686_22_gram660_run32 : Option (Grid 12) := box27686_22_gram660_run32Rows.map Grid.ofRows
private theorem box27686_22_gram660_run32_eq : (box27686_22_gram660_run0.bind (run row27686Orientation.signs 32 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983)) = box27686_22_gram660_run32 := by decide +kernel

private def box27686_22_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram660_run32.bind (run row27686Orientation.signs 3 0x21b6b1756175))).map Grid.toRows)
private def box27686_22_gram660_run64 : Option (Grid 12) := box27686_22_gram660_run64Rows.map Grid.ofRows
private theorem box27686_22_gram660_run64_eq : (box27686_22_gram660_run32.bind (run row27686Orientation.signs 3 0x21b6b1756175)) = box27686_22_gram660_run64 := by decide +kernel

private theorem box27686_22_gram660_run : box27686_22_gram659_left.bind (run row27686Orientation.signs 67 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983b783a9739873a2735273a1732173a07387a175a173a1a471a3715371a0317031403132a097409140b3a887a375a371a3a273a1739173a073a371437170313270) = box27686_22_gram660_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983b783a9739873a2735273a1732173a07387a175a173a1a471a3715371a0317031403132a097409140b3a887a375a371a3a273a1739173a073a371437170313270 box27686_22_gram660_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983 box27686_22_gram660_run32_eq (box27686_22_gram660_run64_eq))

def box27686_22_gram660 : Tree 12 := .close 67 0x21b6b1756175b7a375a3b2a321a3b793b573a273217376929672615275a173a1ba81a371537192a032a021a0a9409740b7a8b3a8b1a8b398b19897a381a390a3b193ba83a983b783a9739873a2735273a1732173a07387a175a173a1a471a3715371a0317031403132a097409140b3a887a375a371a3a273a1739173a073a371437170313270
private theorem box27686_22_gram660_checked : box27686_22_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram660_run (by decide +kernel)

private def box27686_22_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram659_right.bind (run row27686Orientation.signs 32 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba815371a341a03132a0a940b39887a390a3b1939873917387a175a1a471a341a0313270a94097409140b3a8b39887a381a390a3a9839873a273a173a073a3717031))).map Grid.toRows)
private def box27686_22_gram661_run0 : Option (Grid 12) := box27686_22_gram661_run0Rows.map Grid.ofRows
private theorem box27686_22_gram661_run0_eq : (box27686_22_gram659_right.bind (run row27686Orientation.signs 32 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba815371a341a03132a0a940b39887a390a3b1939873917387a175a1a471a341a0313270a94097409140b3a8b39887a381a390a3a9839873a273a173a073a3717031)) = box27686_22_gram661_run0 := by decide +kernel

private def box27686_22_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram661_run0.bind (run row27686Orientation.signs 32 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba81))).map Grid.toRows)
private def box27686_22_gram661_run32 : Option (Grid 12) := box27686_22_gram661_run32Rows.map Grid.ofRows
private theorem box27686_22_gram661_run32_eq : (box27686_22_gram661_run0.bind (run row27686Orientation.signs 32 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba81)) = box27686_22_gram661_run32 := by decide +kernel

private def box27686_22_gram661_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram661_run32.bind (run row27686Orientation.signs 13 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8))).map Grid.toRows)
private def box27686_22_gram661_run64 : Option (Grid 12) := box27686_22_gram661_run64Rows.map Grid.ofRows
private theorem box27686_22_gram661_run64_eq : (box27686_22_gram661_run32.bind (run row27686Orientation.signs 13 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8)) = box27686_22_gram661_run64 := by decide +kernel

private theorem box27686_22_gram661_run : box27686_22_gram659_right.bind (run row27686Orientation.signs 77 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba815371a341a03132a0a940b39887a390a3b1939873917387a175a1a471a341a0313270a94097409140b3a8b39887a381a390a3a9839873a273a173a073a3717031) = box27686_22_gram661_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba815371a341a03132a0a940b39887a390a3b1939873917387a175a1a471a341a0313270a94097409140b3a8b39887a381a390a3a9839873a273a173a073a3717031 box27686_22_gram661_run0_eq (run_from_eq row27686Orientation.signs 32 13 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba81 box27686_22_gram661_run32_eq (box27686_22_gram661_run64_eq))

def box27686_22_gram661 : Tree 12 := .close 77 0xa15252b621a3b573a27352732173b79275a192a032a0a940a9b8b7a8b2a8b398b375b26590a397839873b573a27382735273a17382a1ba81b7815371a03132a0a940b7a8b398b19887a375a381a390a3b193a9839873a273ba815371a341a03132a0a940b39887a390a3b1939873917387a175a1a471a341a0313270a94097409140b3a8b39887a381a390a3a9839873a273a173a073a3717031
private theorem box27686_22_gram661_checked : box27686_22_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram661_run (by decide +kernel)

def box27686_22_gram659 : Tree 12 := .split 24 0xa9409840974087a3a47184719741a031403181a380a38493a173914387a1a3714371a931a0317031923087a371a33270 3 7 (-16788051139941) box27686_22_gram660 box27686_22_gram661
private theorem box27686_22_gram659_checked : box27686_22_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram659_run box27686_22_gram659_left_eq box27686_22_gram659_right_eq box27686_22_gram660_checked box27686_22_gram661_checked

private def box27686_22_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram658_right.bind (run row27686Orientation.signs 2 0x87a387a1))).map Grid.toRows)
private def box27686_22_gram662_run0 : Option (Grid 12) := box27686_22_gram662_run0Rows.map Grid.ofRows
private theorem box27686_22_gram662_run0_eq : (box27686_22_gram658_right.bind (run row27686Orientation.signs 2 0x87a387a1)) = box27686_22_gram662_run0 := by decide +kernel

private theorem box27686_22_gram662_run : box27686_22_gram658_right.bind (run row27686Orientation.signs 2 0x87a387a1) = box27686_22_gram662_run0 :=
  box27686_22_gram662_run0_eq

private def box27686_22_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram662_run0 0 0 1 7 (-99614280503582) false).map Grid.toRows)
private def box27686_22_gram662_left : Option (Grid 12) := box27686_22_gram662_leftRows.map Grid.ofRows
private theorem box27686_22_gram662_left_eq : splitChild? row27686Orientation.signs box27686_22_gram662_run0 0 0 1 7 (-99614280503582) false = box27686_22_gram662_left := by decide +kernel

private def box27686_22_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram662_run0 0 0 1 7 (-99614280503582) true).map Grid.toRows)
private def box27686_22_gram662_right : Option (Grid 12) := box27686_22_gram662_rightRows.map Grid.ofRows
private theorem box27686_22_gram662_right_eq : splitChild? row27686Orientation.signs box27686_22_gram662_run0 0 0 1 7 (-99614280503582) true = box27686_22_gram662_right := by decide +kernel

private def box27686_22_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram662_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371))).map Grid.toRows)
private def box27686_22_gram663_run0 : Option (Grid 12) := box27686_22_gram663_run0Rows.map Grid.ofRows
private theorem box27686_22_gram663_run0_eq : (box27686_22_gram662_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371)) = box27686_22_gram663_run0 := by decide +kernel

private theorem box27686_22_gram663_run : box27686_22_gram662_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371) = box27686_22_gram663_run0 :=
  box27686_22_gram663_run0_eq

private def box27686_22_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram663_run0 0 0 1 10 (175799842036882) false).map Grid.toRows)
private def box27686_22_gram663_left : Option (Grid 12) := box27686_22_gram663_leftRows.map Grid.ofRows
private theorem box27686_22_gram663_left_eq : splitChild? row27686Orientation.signs box27686_22_gram663_run0 0 0 1 10 (175799842036882) false = box27686_22_gram663_left := by decide +kernel

private def box27686_22_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram663_run0 0 0 1 10 (175799842036882) true).map Grid.toRows)
private def box27686_22_gram663_right : Option (Grid 12) := box27686_22_gram663_rightRows.map Grid.ofRows
private theorem box27686_22_gram663_right_eq : splitChild? row27686Orientation.signs box27686_22_gram663_run0 0 0 1 10 (175799842036882) true = box27686_22_gram663_right := by decide +kernel

private def box27686_22_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram663_left.bind (run row27686Orientation.signs 6 0x847187a381a387a1a341a471))).map Grid.toRows)
private def box27686_22_gram664_run0 : Option (Grid 12) := box27686_22_gram664_run0Rows.map Grid.ofRows
private theorem box27686_22_gram664_run0_eq : (box27686_22_gram663_left.bind (run row27686Orientation.signs 6 0x847187a381a387a1a341a471)) = box27686_22_gram664_run0 := by decide +kernel

private theorem box27686_22_gram664_run : box27686_22_gram663_left.bind (run row27686Orientation.signs 6 0x847187a381a387a1a341a471) = box27686_22_gram664_run0 :=
  box27686_22_gram664_run0_eq

private def box27686_22_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram664_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram664_left : Option (Grid 12) := box27686_22_gram664_leftRows.map Grid.ofRows
private theorem box27686_22_gram664_left_eq : splitChild? row27686Orientation.signs box27686_22_gram664_run0 0 0 3 7 (6571999275863) false = box27686_22_gram664_left := by decide +kernel

private def box27686_22_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram664_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram664_right : Option (Grid 12) := box27686_22_gram664_rightRows.map Grid.ofRows
private theorem box27686_22_gram664_right_eq : splitChild? row27686Orientation.signs box27686_22_gram664_run0 0 0 3 7 (6571999275863) true = box27686_22_gram664_right := by decide +kernel

private def box27686_22_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram664_left.bind (run row27686Orientation.signs 7 0xa940a983a0734031984080737031))).map Grid.toRows)
private def box27686_22_gram665_run0 : Option (Grid 12) := box27686_22_gram665_run0Rows.map Grid.ofRows
private theorem box27686_22_gram665_run0_eq : (box27686_22_gram664_left.bind (run row27686Orientation.signs 7 0xa940a983a0734031984080737031)) = box27686_22_gram665_run0 := by decide +kernel

private theorem box27686_22_gram665_run : box27686_22_gram664_left.bind (run row27686Orientation.signs 7 0xa940a983a0734031984080737031) = box27686_22_gram665_run0 :=
  box27686_22_gram665_run0_eq

private def box27686_22_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram665_run0 0 0 1 7 (-108190231870126) false).map Grid.toRows)
private def box27686_22_gram665_left : Option (Grid 12) := box27686_22_gram665_leftRows.map Grid.ofRows
private theorem box27686_22_gram665_left_eq : splitChild? row27686Orientation.signs box27686_22_gram665_run0 0 0 1 7 (-108190231870126) false = box27686_22_gram665_left := by decide +kernel

private def box27686_22_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram665_run0 0 0 1 7 (-108190231870126) true).map Grid.toRows)
private def box27686_22_gram665_right : Option (Grid 12) := box27686_22_gram665_rightRows.map Grid.ofRows
private theorem box27686_22_gram665_right_eq : splitChild? row27686Orientation.signs box27686_22_gram665_run0 0 0 1 7 (-108190231870126) true = box27686_22_gram665_right := by decide +kernel

private def box27686_22_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram665_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b781b7a8b398b198b193ba839873917387a19740b3a8b39887a381a390a39873a341a03140313270a9409840974087a390a380a375a1a471a37143717031))).map Grid.toRows)
private def box27686_22_gram666_run0 : Option (Grid 12) := box27686_22_gram666_run0Rows.map Grid.ofRows
private theorem box27686_22_gram666_run0_eq : (box27686_22_gram665_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b573a27352732173ba81b781b7a8b398b198b193ba839873917387a19740b3a8b39887a381a390a39873a341a03140313270a9409840974087a390a380a375a1a471a37143717031)) = box27686_22_gram666_run0 := by decide +kernel

private def box27686_22_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram666_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b2a3b573a27352732173))).map Grid.toRows)
private def box27686_22_gram666_run32 : Option (Grid 12) := box27686_22_gram666_run32Rows.map Grid.ofRows
private theorem box27686_22_gram666_run32_eq : (box27686_22_gram666_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b2a3b573a27352732173)) = box27686_22_gram666_run32 := by decide +kernel

private theorem box27686_22_gram666_run : box27686_22_gram665_left.bind (run row27686Orientation.signs 40 0xa15252b6b265b2a3b573a27352732173ba81b781b7a8b398b198b193ba839873917387a19740b3a8b39887a381a390a39873a341a03140313270a9409840974087a390a380a375a1a471a37143717031) = box27686_22_gram666_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa15252b6b265b2a3b573a27352732173ba81b781b7a8b398b198b193ba839873917387a19740b3a8b39887a381a390a39873a341a03140313270a9409840974087a390a380a375a1a471a37143717031 box27686_22_gram666_run0_eq (box27686_22_gram666_run32_eq)

def box27686_22_gram666 : Tree 12 := .close 40 0xa15252b6b265b2a3b573a27352732173ba81b781b7a8b398b198b193ba839873917387a19740b3a8b39887a381a390a39873a341a03140313270a9409840974087a390a380a375a1a471a37143717031
private theorem box27686_22_gram666_checked : box27686_22_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram666_run (by decide +kernel)

private def box27686_22_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram665_right.bind (run row27686Orientation.signs 32 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba81537197409140b3a8b39887a375a381a390a3b1939873a27352735371a341a03140313270a940984097409140b3a897a387a375a3914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_22_gram667_run0 : Option (Grid 12) := box27686_22_gram667_run0Rows.map Grid.ofRows
private theorem box27686_22_gram667_run0_eq : (box27686_22_gram665_right.bind (run row27686Orientation.signs 32 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba81537197409140b3a8b39887a375a381a390a3b1939873a27352735371a341a03140313270a940984097409140b3a897a387a375a3914375a1a4718471a37143717031)) = box27686_22_gram667_run0 := by decide +kernel

private def box27686_22_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram667_run0.bind (run row27686Orientation.signs 32 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba815371))).map Grid.toRows)
private def box27686_22_gram667_run32 : Option (Grid 12) := box27686_22_gram667_run32Rows.map Grid.ofRows
private theorem box27686_22_gram667_run32_eq : (box27686_22_gram667_run0.bind (run row27686Orientation.signs 32 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba815371)) = box27686_22_gram667_run32 := by decide +kernel

private def box27686_22_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram667_run32.bind (run row27686Orientation.signs 4 0xb562b261b2a861a5))).map Grid.toRows)
private def box27686_22_gram667_run64 : Option (Grid 12) := box27686_22_gram667_run64Rows.map Grid.ofRows
private theorem box27686_22_gram667_run64_eq : (box27686_22_gram667_run32.bind (run row27686Orientation.signs 4 0xb562b261b2a861a5)) = box27686_22_gram667_run64 := by decide +kernel

private theorem box27686_22_gram667_run : box27686_22_gram665_right.bind (run row27686Orientation.signs 68 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba81537197409140b3a8b39887a375a381a390a3b1939873a27352735371a341a03140313270a940984097409140b3a897a387a375a3914375a1a4718471a37143717031) = box27686_22_gram667_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba81537197409140b3a8b39887a375a381a390a3b1939873a27352735371a341a03140313270a940984097409140b3a897a387a375a3914375a1a4718471a37143717031 box27686_22_gram667_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba815371 box27686_22_gram667_run32_eq (box27686_22_gram667_run64_eq))

def box27686_22_gram667 : Tree 12 := .close 68 0xb562b261b2a861a5a675b175b265b7a3b573a273827352732173a653635282a1ba81b78132a06320b7a8b1a8b398b19875a3b19398735273a17391732173a073605287a1ba81537197409140b3a8b39887a375a381a390a3b1939873a27352735371a341a03140313270a940984097409140b3a897a387a375a3914375a1a4718471a37143717031
private theorem box27686_22_gram667_checked : box27686_22_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram667_run (by decide +kernel)

def box27686_22_gram665 : Tree 12 := .split 7 0xa940a983a0734031984080737031 1 7 (-108190231870126) box27686_22_gram666 box27686_22_gram667
private theorem box27686_22_gram665_checked : box27686_22_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram664_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram665_run box27686_22_gram665_left_eq box27686_22_gram665_right_eq box27686_22_gram666_checked box27686_22_gram667_checked

private def box27686_22_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram664_right.bind (run row27686Orientation.signs 6 0x4031984075a3807343717031))).map Grid.toRows)
private def box27686_22_gram668_run0 : Option (Grid 12) := box27686_22_gram668_run0Rows.map Grid.ofRows
private theorem box27686_22_gram668_run0_eq : (box27686_22_gram664_right.bind (run row27686Orientation.signs 6 0x4031984075a3807343717031)) = box27686_22_gram668_run0 := by decide +kernel

private theorem box27686_22_gram668_run : box27686_22_gram664_right.bind (run row27686Orientation.signs 6 0x4031984075a3807343717031) = box27686_22_gram668_run0 :=
  box27686_22_gram668_run0_eq

private def box27686_22_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram668_run0 0 0 1 7 (-108190231870126) false).map Grid.toRows)
private def box27686_22_gram668_left : Option (Grid 12) := box27686_22_gram668_leftRows.map Grid.ofRows
private theorem box27686_22_gram668_left_eq : splitChild? row27686Orientation.signs box27686_22_gram668_run0 0 0 1 7 (-108190231870126) false = box27686_22_gram668_left := by decide +kernel

private def box27686_22_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram668_run0 0 0 1 7 (-108190231870126) true).map Grid.toRows)
private def box27686_22_gram668_right : Option (Grid 12) := box27686_22_gram668_rightRows.map Grid.ofRows
private theorem box27686_22_gram668_right_eq : splitChild? row27686Orientation.signs box27686_22_gram668_run0 0 0 1 7 (-108190231870126) true = box27686_22_gram668_right := by decide +kernel

private def box27686_22_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram668_left.bind (run row27686Orientation.signs 32 0x70527532503152b6b265b2a3b573a2735273ba81b7815371b7a8b398b19875a38793b193ba8398739740b3a8b39887a381a390a3a9839873a051a34140313270a9409740a07350739143a471537143717031))).map Grid.toRows)
private def box27686_22_gram669_run0 : Option (Grid 12) := box27686_22_gram669_run0Rows.map Grid.ofRows
private theorem box27686_22_gram669_run0_eq : (box27686_22_gram668_left.bind (run row27686Orientation.signs 32 0x70527532503152b6b265b2a3b573a2735273ba81b7815371b7a8b398b19875a38793b193ba8398739740b3a8b39887a381a390a3a9839873a051a34140313270a9409740a07350739143a471537143717031)) = box27686_22_gram669_run0 := by decide +kernel

private def box27686_22_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram669_run0.bind (run row27686Orientation.signs 9 0x70527532503152b6b265b2a3b573a2735273))).map Grid.toRows)
private def box27686_22_gram669_run32 : Option (Grid 12) := box27686_22_gram669_run32Rows.map Grid.ofRows
private theorem box27686_22_gram669_run32_eq : (box27686_22_gram669_run0.bind (run row27686Orientation.signs 9 0x70527532503152b6b265b2a3b573a2735273)) = box27686_22_gram669_run32 := by decide +kernel

private theorem box27686_22_gram669_run : box27686_22_gram668_left.bind (run row27686Orientation.signs 41 0x70527532503152b6b265b2a3b573a2735273ba81b7815371b7a8b398b19875a38793b193ba8398739740b3a8b39887a381a390a3a9839873a051a34140313270a9409740a07350739143a471537143717031) = box27686_22_gram669_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70527532503152b6b265b2a3b573a2735273ba81b7815371b7a8b398b19875a38793b193ba8398739740b3a8b39887a381a390a3a9839873a051a34140313270a9409740a07350739143a471537143717031 box27686_22_gram669_run0_eq (box27686_22_gram669_run32_eq)

def box27686_22_gram669 : Tree 12 := .close 41 0x70527532503152b6b265b2a3b573a2735273ba81b7815371b7a8b398b19875a38793b193ba8398739740b3a8b39887a381a390a3a9839873a051a34140313270a9409740a07350739143a471537143717031
private theorem box27686_22_gram669_checked : box27686_22_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram669_run (by decide +kernel)

private def box27686_22_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram668_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3b1939873a273917387a1ba8132a0a9409740b3a8b39887a375a381a390a3b1939873a273a34140313270a94097409140b3a8a0739143a471a371537143717031))).map Grid.toRows)
private def box27686_22_gram670_run0 : Option (Grid 12) := box27686_22_gram670_run0Rows.map Grid.ofRows
private theorem box27686_22_gram670_run0_eq : (box27686_22_gram668_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3b1939873a273917387a1ba8132a0a9409740b3a8b39887a375a381a390a3b1939873a273a34140313270a94097409140b3a8a0739143a471a371537143717031)) = box27686_22_gram670_run0 := by decide +kernel

private def box27686_22_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram670_run0.bind (run row27686Orientation.signs 25 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3))).map Grid.toRows)
private def box27686_22_gram670_run32 : Option (Grid 12) := box27686_22_gram670_run32Rows.map Grid.ofRows
private theorem box27686_22_gram670_run32_eq : (box27686_22_gram670_run0.bind (run row27686Orientation.signs 25 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3)) = box27686_22_gram670_run32 := by decide +kernel

private theorem box27686_22_gram670_run : box27686_22_gram668_right.bind (run row27686Orientation.signs 57 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3b1939873a273917387a1ba8132a0a9409740b3a8b39887a375a381a390a3b1939873a273a34140313270a94097409140b3a8a0739143a471a371537143717031) = box27686_22_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3b1939873a273917387a1ba8132a0a9409740b3a8b39887a375a381a390a3b1939873a273a34140313270a94097409140b3a8a0739143a471a371537143717031 box27686_22_gram670_run0_eq (box27686_22_gram670_run32_eq)

def box27686_22_gram670 : Tree 12 := .close 57 0xb265b573b273b753b562b732b7a8b2a8b398b375b2659873b573a27382735273ba81b781537132a09740b7a8b398b19890a3b1939873a273917387a1ba8132a0a9409740b3a8b39887a375a381a390a3b1939873a273a34140313270a94097409140b3a8a0739143a471a371537143717031
private theorem box27686_22_gram670_checked : box27686_22_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram670_run (by decide +kernel)

def box27686_22_gram668 : Tree 12 := .split 6 0x4031984075a3807343717031 1 7 (-108190231870126) box27686_22_gram669 box27686_22_gram670
private theorem box27686_22_gram668_checked : box27686_22_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram664_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram668_run box27686_22_gram668_left_eq box27686_22_gram668_right_eq box27686_22_gram669_checked box27686_22_gram670_checked

def box27686_22_gram664 : Tree 12 := .split 6 0x847187a381a387a1a341a471 3 7 (6571999275863) box27686_22_gram665 box27686_22_gram668
private theorem box27686_22_gram664_checked : box27686_22_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram664_run box27686_22_gram664_left_eq box27686_22_gram664_right_eq box27686_22_gram665_checked box27686_22_gram668_checked

private def box27686_22_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram663_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram671_run0 : Option (Grid 12) := box27686_22_gram671_run0Rows.map Grid.ofRows
private theorem box27686_22_gram671_run0_eq : (box27686_22_gram663_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram671_run0 := by decide +kernel

private theorem box27686_22_gram671_run : box27686_22_gram663_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram671_run0 :=
  box27686_22_gram671_run0_eq

def box27686_22_gram671 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram671_checked : box27686_22_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram671_run (by decide +kernel)

def box27686_22_gram663 : Tree 12 := .split 5 0x974184a79143a4714371 1 10 (175799842036882) box27686_22_gram664 box27686_22_gram671
private theorem box27686_22_gram663_checked : box27686_22_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram662_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram663_run box27686_22_gram663_left_eq box27686_22_gram663_right_eq box27686_22_gram664_checked box27686_22_gram671_checked

private def box27686_22_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram662_right.bind (run row27686Orientation.signs 32 0x87a1ba81a47175a381a371a3b193a273a073914353714371a341a031403132a0b3a843a7a341a03143a7a4719283a273a173a07375a182a17031327071a3a3717031))).map Grid.toRows)
private def box27686_22_gram672_run0 : Option (Grid 12) := box27686_22_gram672_run0Rows.map Grid.ofRows
private theorem box27686_22_gram672_run0_eq : (box27686_22_gram662_right.bind (run row27686Orientation.signs 32 0x87a1ba81a47175a381a371a3b193a273a073914353714371a341a031403132a0b3a843a7a341a03143a7a4719283a273a173a07375a182a17031327071a3a3717031)) = box27686_22_gram672_run0 := by decide +kernel

private def box27686_22_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram672_run0.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_22_gram672_run32 : Option (Grid 12) := box27686_22_gram672_run32Rows.map Grid.ofRows
private theorem box27686_22_gram672_run32_eq : (box27686_22_gram672_run0.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_22_gram672_run32 := by decide +kernel

private theorem box27686_22_gram672_run : box27686_22_gram662_right.bind (run row27686Orientation.signs 33 0x87a1ba81a47175a381a371a3b193a273a073914353714371a341a031403132a0b3a843a7a341a03143a7a4719283a273a173a07375a182a17031327071a3a3717031) = box27686_22_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a1ba81a47175a381a371a3b193a273a073914353714371a341a031403132a0b3a843a7a341a03143a7a4719283a273a173a07375a182a17031327071a3a3717031 box27686_22_gram672_run0_eq (box27686_22_gram672_run32_eq)

private def box27686_22_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram672_run32 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram672_left : Option (Grid 12) := box27686_22_gram672_leftRows.map Grid.ofRows
private theorem box27686_22_gram672_left_eq : splitChild? row27686Orientation.signs box27686_22_gram672_run32 0 0 3 7 (6571999275863) false = box27686_22_gram672_left := by decide +kernel

private def box27686_22_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram672_run32 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram672_right : Option (Grid 12) := box27686_22_gram672_rightRows.map Grid.ofRows
private theorem box27686_22_gram672_right_eq : splitChild? row27686Orientation.signs box27686_22_gram672_run32 0 0 3 7 (6571999275863) true = box27686_22_gram672_right := by decide +kernel

private def box27686_22_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram672_left.bind (run row27686Orientation.signs 32 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a390a3b783a273a1732173a07387a173a1ba81a471a37153714371a0317031403132a0a940b7a881a787a375a371a3b193a273a173a073914353714371703132a0))).map Grid.toRows)
private def box27686_22_gram673_run0 : Option (Grid 12) := box27686_22_gram673_run0Rows.map Grid.ofRows
private theorem box27686_22_gram673_run0_eq : (box27686_22_gram672_left.bind (run row27686Orientation.signs 32 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a390a3b783a273a1732173a07387a173a1ba81a471a37153714371a0317031403132a0a940b7a881a787a375a371a3b193a273a173a073914353714371703132a0)) = box27686_22_gram673_run0 := by decide +kernel

private def box27686_22_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram673_run0.bind (run row27686Orientation.signs 22 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a3))).map Grid.toRows)
private def box27686_22_gram673_run32 : Option (Grid 12) := box27686_22_gram673_run32Rows.map Grid.ofRows
private theorem box27686_22_gram673_run32_eq : (box27686_22_gram673_run0.bind (run row27686Orientation.signs 22 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a3)) = box27686_22_gram673_run32 := by decide +kernel

private theorem box27686_22_gram673_run : box27686_22_gram672_left.bind (run row27686Orientation.signs 54 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a390a3b783a273a1732173a07387a173a1ba81a471a37153714371a0317031403132a0a940b7a881a787a375a371a3b193a273a173a073914353714371703132a0) = box27686_22_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a390a3b783a273a1732173a07387a173a1ba81a471a37153714371a0317031403132a0a940b7a881a787a375a371a3b193a273a173a073914353714371703132a0 box27686_22_gram673_run0_eq (box27686_22_gram673_run32_eq)

def box27686_22_gram673 : Tree 12 := .close 54 0xb562b5a8b2a8b265ba93b5738573a2738273527387a175a173a182a15371a34132a0a940b7a8b37587a375a390a3b783a273a1732173a07387a173a1ba81a471a37153714371a0317031403132a0a940b7a881a787a375a371a3b193a273a173a073914353714371703132a0
private theorem box27686_22_gram673_checked : box27686_22_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram673_run (by decide +kernel)

private def box27686_22_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram672_right.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a3a273a073a4715371a341a031403132a043a775a3a273a173a07353714371703132a0))).map Grid.toRows)
private def box27686_22_gram674_run0 : Option (Grid 12) := box27686_22_gram674_run0Rows.map Grid.ofRows
private theorem box27686_22_gram674_run0_eq : (box27686_22_gram672_right.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a3a273a073a4715371a341a031403132a043a775a3a273a173a07353714371703132a0)) = box27686_22_gram674_run0 := by decide +kernel

private def box27686_22_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram674_run0.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a273))).map Grid.toRows)
private def box27686_22_gram674_run32 : Option (Grid 12) := box27686_22_gram674_run32Rows.map Grid.ofRows
private theorem box27686_22_gram674_run32_eq : (box27686_22_gram674_run0.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a273)) = box27686_22_gram674_run32 := by decide +kernel

private def box27686_22_gram674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram674_run32.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a3))).map Grid.toRows)
private def box27686_22_gram674_run64 : Option (Grid 12) := box27686_22_gram674_run64Rows.map Grid.ofRows
private theorem box27686_22_gram674_run64_eq : (box27686_22_gram674_run32.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a3)) = box27686_22_gram674_run64 := by decide +kernel

private def box27686_22_gram674_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram674_run64.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a3))).map Grid.toRows)
private def box27686_22_gram674_run96 : Option (Grid 12) := box27686_22_gram674_run96Rows.map Grid.ofRows
private theorem box27686_22_gram674_run96_eq : (box27686_22_gram674_run64.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a3)) = box27686_22_gram674_run96 := by decide +kernel

private def box27686_22_gram674_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram674_run96.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3))).map Grid.toRows)
private def box27686_22_gram674_run128 : Option (Grid 12) := box27686_22_gram674_run128Rows.map Grid.ofRows
private theorem box27686_22_gram674_run128_eq : (box27686_22_gram674_run96.bind (run row27686Orientation.signs 32 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3)) = box27686_22_gram674_run128 := by decide +kernel

private def box27686_22_gram674_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram674_run128.bind (run row27686Orientation.signs 30 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a3))).map Grid.toRows)
private def box27686_22_gram674_run160 : Option (Grid 12) := box27686_22_gram674_run160Rows.map Grid.ofRows
private theorem box27686_22_gram674_run160_eq : (box27686_22_gram674_run128.bind (run row27686Orientation.signs 30 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a3)) = box27686_22_gram674_run160 := by decide +kernel

private theorem box27686_22_gram674_run : box27686_22_gram672_right.bind (run row27686Orientation.signs 190 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a3a273a073a4715371a341a031403132a043a775a3a273a173a07353714371703132a0) = box27686_22_gram674_run160 :=
  run_from_eq row27686Orientation.signs 32 158 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a3a273a073a4715371a341a031403132a043a775a3a273a173a07353714371703132a0 box27686_22_gram674_run0_eq (run_from_eq row27686Orientation.signs 32 126 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a273 box27686_22_gram674_run32_eq (run_from_eq row27686Orientation.signs 32 94 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a3 box27686_22_gram674_run64_eq (run_from_eq row27686Orientation.signs 32 62 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a3 box27686_22_gram674_run96_eq (run_from_eq row27686Orientation.signs 32 30 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3 box27686_22_gram674_run128_eq (box27686_22_gram674_run160_eq)))))

def box27686_22_gram674 : Tree 12 := .close 190 0x9761769060a996b898b661a597a396739143769260529671a6218621632192a032a0a9409840974086b963b996b8b3a843a761a521a390a380a370a38493a2738273527321739671a4718471a03150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a392a381a321a390a380a370a3a2738273a1732173a073914376929671a47184715371a341a03170314031a621862192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a2738273a1732173a07380739143769287a1a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a380a370a3a273a1732173a073a65363526052a47184715371a341a0317031403132a0a94043a775a381a371a390a38493a2735273a173a0736372a4715371a341a0317031403132a0a94043a775a371a3a273a073a4715371a341a031403132a043a775a3a273a173a07353714371703132a0
private theorem box27686_22_gram674_checked : box27686_22_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram672_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram674_run (by decide +kernel)

def box27686_22_gram672 : Tree 12 := .split 33 0x87a1ba81a47175a381a371a3b193a273a073914353714371a341a031403132a0b3a843a7a341a03143a7a4719283a273a173a07375a182a17031327071a3a3717031 3 7 (6571999275863) box27686_22_gram673 box27686_22_gram674
private theorem box27686_22_gram672_checked : box27686_22_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram672_run box27686_22_gram672_left_eq box27686_22_gram672_right_eq box27686_22_gram673_checked box27686_22_gram674_checked

def box27686_22_gram662 : Tree 12 := .split 2 0x87a387a1 1 7 (-99614280503582) box27686_22_gram663 box27686_22_gram672
private theorem box27686_22_gram662_checked : box27686_22_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram662_run box27686_22_gram662_left_eq box27686_22_gram662_right_eq box27686_22_gram663_checked box27686_22_gram672_checked

def box27686_22_gram658 : Tree 12 := .split 3 0x43a7a451a351 3 7 (-5278847594277) box27686_22_gram659 box27686_22_gram662
theorem box27686_22_gram658_checked : box27686_22_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram658_run box27686_22_gram658_left_eq box27686_22_gram658_right_eq box27686_22_gram659_checked box27686_22_gram662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
