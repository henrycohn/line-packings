module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram392_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
private def box27686_21_gram578_run0 : Option (Grid 12) := box27686_21_gram578_run0Rows.map Grid.ofRows
private theorem box27686_21_gram578_run0_eq : (box27686_21_gram392_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_21_gram578_run0 := by decide +kernel

private theorem box27686_21_gram578_run : box27686_21_gram392_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_21_gram578_run0 :=
  box27686_21_gram578_run0_eq

private def box27686_21_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram578_run0 0 0 3 7 (-5726427362695) false).map Grid.toRows)
private def box27686_21_gram578_left : Option (Grid 12) := box27686_21_gram578_leftRows.map Grid.ofRows
private theorem box27686_21_gram578_left_eq : splitChild? row27686Orientation.signs box27686_21_gram578_run0 0 0 3 7 (-5726427362695) false = box27686_21_gram578_left := by decide +kernel

private def box27686_21_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram578_run0 0 0 3 7 (-5726427362695) true).map Grid.toRows)
private def box27686_21_gram578_right : Option (Grid 12) := box27686_21_gram578_rightRows.map Grid.ofRows
private theorem box27686_21_gram578_right_eq : splitChild? row27686Orientation.signs box27686_21_gram578_run0 0 0 3 7 (-5726427362695) true = box27686_21_gram578_right := by decide +kernel

private def box27686_21_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram578_left.bind (run row27686Orientation.signs 12 0x981080a39741a03140319230a1739143a371437171a33270))).map Grid.toRows)
private def box27686_21_gram579_run0 : Option (Grid 12) := box27686_21_gram579_run0Rows.map Grid.ofRows
private theorem box27686_21_gram579_run0_eq : (box27686_21_gram578_left.bind (run row27686Orientation.signs 12 0x981080a39741a03140319230a1739143a371437171a33270)) = box27686_21_gram579_run0 := by decide +kernel

private theorem box27686_21_gram579_run : box27686_21_gram578_left.bind (run row27686Orientation.signs 12 0x981080a39741a03140319230a1739143a371437171a33270) = box27686_21_gram579_run0 :=
  box27686_21_gram579_run0_eq

private def box27686_21_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram579_run0 0 0 3 7 (-17591877666999) false).map Grid.toRows)
private def box27686_21_gram579_left : Option (Grid 12) := box27686_21_gram579_leftRows.map Grid.ofRows
private theorem box27686_21_gram579_left_eq : splitChild? row27686Orientation.signs box27686_21_gram579_run0 0 0 3 7 (-17591877666999) false = box27686_21_gram579_left := by decide +kernel

private def box27686_21_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram579_run0 0 0 3 7 (-17591877666999) true).map Grid.toRows)
private def box27686_21_gram579_right : Option (Grid 12) := box27686_21_gram579_rightRows.map Grid.ofRows
private theorem box27686_21_gram579_right_eq : splitChild? row27686Orientation.signs box27686_21_gram579_run0 0 0 3 7 (-17591877666999) true = box27686_21_gram579_right := by decide +kernel

private def box27686_21_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram579_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273527375a173a1ba81b78153713270b7a8b1a8b398b19875a381a3b193ba839873a173914387a1a371437170319740b3a887a371a370a3a3717031))).map Grid.toRows)
private def box27686_21_gram580_run0 : Option (Grid 12) := box27686_21_gram580_run0Rows.map Grid.ofRows
private theorem box27686_21_gram580_run0_eq : (box27686_21_gram579_left.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273527375a173a1ba81b78153713270b7a8b1a8b398b19875a381a3b193ba839873a173914387a1a371437170319740b3a887a371a370a3a3717031)) = box27686_21_gram580_run0 := by decide +kernel

private def box27686_21_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram580_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_21_gram580_run32 : Option (Grid 12) := box27686_21_gram580_run32Rows.map Grid.ofRows
private theorem box27686_21_gram580_run32_eq : (box27686_21_gram580_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_21_gram580_run32 := by decide +kernel

private theorem box27686_21_gram580_run : box27686_21_gram579_left.bind (run row27686Orientation.signs 34 0x52b6b265b2a3b573a273527375a173a1ba81b78153713270b7a8b1a8b398b19875a381a3b193ba839873a173914387a1a371437170319740b3a887a371a370a3a3717031) = box27686_21_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b2a3b573a273527375a173a1ba81b78153713270b7a8b1a8b398b19875a381a3b193ba839873a173914387a1a371437170319740b3a887a371a370a3a3717031 box27686_21_gram580_run0_eq (box27686_21_gram580_run32_eq)

def box27686_21_gram580 : Tree 12 := .close 34 0x52b6b265b2a3b573a273527375a173a1ba81b78153713270b7a8b1a8b398b19875a381a3b193ba839873a173914387a1a371437170319740b3a887a371a370a3a3717031
private theorem box27686_21_gram580_checked : box27686_21_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram579_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram580_run (by decide +kernel)

private def box27686_21_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram579_right.bind (run row27686Orientation.signs 26 0xb7a8ba81b193b78332a0b3a8b398a27387a15371a341a03175a381a3a983987387a3917375a1a47132709740a173a073a3717031))).map Grid.toRows)
private def box27686_21_gram581_run0 : Option (Grid 12) := box27686_21_gram581_run0Rows.map Grid.ofRows
private theorem box27686_21_gram581_run0_eq : (box27686_21_gram579_right.bind (run row27686Orientation.signs 26 0xb7a8ba81b193b78332a0b3a8b398a27387a15371a341a03175a381a3a983987387a3917375a1a47132709740a173a073a3717031)) = box27686_21_gram581_run0 := by decide +kernel

private theorem box27686_21_gram581_run : box27686_21_gram579_right.bind (run row27686Orientation.signs 26 0xb7a8ba81b193b78332a0b3a8b398a27387a15371a341a03175a381a3a983987387a3917375a1a47132709740a173a073a3717031) = box27686_21_gram581_run0 :=
  box27686_21_gram581_run0_eq

private def box27686_21_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram581_run0 0 0 1 10 (170443259197704) false).map Grid.toRows)
private def box27686_21_gram581_left : Option (Grid 12) := box27686_21_gram581_leftRows.map Grid.ofRows
private theorem box27686_21_gram581_left_eq : splitChild? row27686Orientation.signs box27686_21_gram581_run0 0 0 1 10 (170443259197704) false = box27686_21_gram581_left := by decide +kernel

private def box27686_21_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram581_run0 0 0 1 10 (170443259197704) true).map Grid.toRows)
private def box27686_21_gram581_right : Option (Grid 12) := box27686_21_gram581_rightRows.map Grid.ofRows
private theorem box27686_21_gram581_right_eq : splitChild? row27686Orientation.signs box27686_21_gram581_run0 0 0 1 10 (170443259197704) true = box27686_21_gram581_right := by decide +kernel

private def box27686_21_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram581_left.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a381a390a3a9839873b573a2735273b792ba815371a341a03192a032a0a940b7a8b3a8b26597a387a392a390a3a983a973b573a273527387a175a1a471a341a031))).map Grid.toRows)
private def box27686_21_gram582_run0 : Option (Grid 12) := box27686_21_gram582_run0Rows.map Grid.ofRows
private theorem box27686_21_gram582_run0_eq : (box27686_21_gram581_left.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a381a390a3a9839873b573a2735273b792ba815371a341a03192a032a0a940b7a8b3a8b26597a387a392a390a3a983a973b573a273527387a175a1a471a341a031)) = box27686_21_gram582_run0 := by decide +kernel

private def box27686_21_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram582_run0.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a3))).map Grid.toRows)
private def box27686_21_gram582_run32 : Option (Grid 12) := box27686_21_gram582_run32Rows.map Grid.ofRows
private theorem box27686_21_gram582_run32_eq : (box27686_21_gram582_run0.bind (run row27686Orientation.signs 32 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a3)) = box27686_21_gram582_run32 := by decide +kernel

private def box27686_21_gram582_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram582_run32.bind (run row27686Orientation.signs 2 0x52b6b573))).map Grid.toRows)
private def box27686_21_gram582_run64 : Option (Grid 12) := box27686_21_gram582_run64Rows.map Grid.ofRows
private theorem box27686_21_gram582_run64_eq : (box27686_21_gram582_run32.bind (run row27686Orientation.signs 2 0x52b6b573)) = box27686_21_gram582_run64 := by decide +kernel

private theorem box27686_21_gram582_run : box27686_21_gram581_left.bind (run row27686Orientation.signs 66 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a381a390a3a9839873b573a2735273b792ba815371a341a03192a032a0a940b7a8b3a8b26597a387a392a390a3a983a973b573a273527387a175a1a471a341a031) = box27686_21_gram582_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a381a390a3a9839873b573a2735273b792ba815371a341a03192a032a0a940b7a8b3a8b26597a387a392a390a3a983a973b573a273527387a175a1a471a341a031 box27686_21_gram582_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a3 box27686_21_gram582_run32_eq (box27686_21_gram582_run64_eq))

def box27686_21_gram582 : Tree 12 := .close 66 0x52b6b573b7a8b2a8b375ba93b7935273b79282a1ba8132a0b398b375b26592a3b1939873b573a2738273b792537192a032a0a9409140b7a8b398b26597a387a375a392a381a390a3a9839873b573a2735273b792ba815371a341a03192a032a0a940b7a8b3a8b26597a387a392a390a3a983a973b573a273527387a175a1a471a341a031
private theorem box27686_21_gram582_checked : box27686_21_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram582_run (by decide +kernel)

private def box27686_21_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram581_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram583_run0 : Option (Grid 12) := box27686_21_gram583_run0Rows.map Grid.ofRows
private theorem box27686_21_gram583_run0_eq : (box27686_21_gram581_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram583_run0 := by decide +kernel

private theorem box27686_21_gram583_run : box27686_21_gram581_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram583_run0 :=
  box27686_21_gram583_run0_eq

def box27686_21_gram583 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram583_checked : box27686_21_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram583_run (by decide +kernel)

def box27686_21_gram581 : Tree 12 := .split 26 0xb7a8ba81b193b78332a0b3a8b398a27387a15371a341a03175a381a3a983987387a3917375a1a47132709740a173a073a3717031 1 10 (170443259197704) box27686_21_gram582 box27686_21_gram583
private theorem box27686_21_gram581_checked : box27686_21_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram581_run box27686_21_gram581_left_eq box27686_21_gram581_right_eq box27686_21_gram582_checked box27686_21_gram583_checked

def box27686_21_gram579 : Tree 12 := .split 12 0x981080a39741a03140319230a1739143a371437171a33270 3 7 (-17591877666999) box27686_21_gram580 box27686_21_gram581
private theorem box27686_21_gram579_checked : box27686_21_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram579_run box27686_21_gram579_left_eq box27686_21_gram579_right_eq box27686_21_gram580_checked box27686_21_gram581_checked

private def box27686_21_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram578_right.bind (run row27686Orientation.signs 7 0x954187a1547187a375a371a3a173))).map Grid.toRows)
private def box27686_21_gram584_run0 : Option (Grid 12) := box27686_21_gram584_run0Rows.map Grid.ofRows
private theorem box27686_21_gram584_run0_eq : (box27686_21_gram578_right.bind (run row27686Orientation.signs 7 0x954187a1547187a375a371a3a173)) = box27686_21_gram584_run0 := by decide +kernel

private theorem box27686_21_gram584_run : box27686_21_gram578_right.bind (run row27686Orientation.signs 7 0x954187a1547187a375a371a3a173) = box27686_21_gram584_run0 :=
  box27686_21_gram584_run0_eq

private def box27686_21_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram584_run0 0 0 1 7 (-98196966255214) false).map Grid.toRows)
private def box27686_21_gram584_left : Option (Grid 12) := box27686_21_gram584_leftRows.map Grid.ofRows
private theorem box27686_21_gram584_left_eq : splitChild? row27686Orientation.signs box27686_21_gram584_run0 0 0 1 7 (-98196966255214) false = box27686_21_gram584_left := by decide +kernel

private def box27686_21_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram584_run0 0 0 1 7 (-98196966255214) true).map Grid.toRows)
private def box27686_21_gram584_right : Option (Grid 12) := box27686_21_gram584_rightRows.map Grid.ofRows
private theorem box27686_21_gram584_right_eq : splitChild? row27686Orientation.signs box27686_21_gram584_run0 0 0 1 7 (-98196966255214) true = box27686_21_gram584_right := by decide +kernel

private def box27686_21_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram584_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371))).map Grid.toRows)
private def box27686_21_gram585_run0 : Option (Grid 12) := box27686_21_gram585_run0Rows.map Grid.ofRows
private theorem box27686_21_gram585_run0_eq : (box27686_21_gram584_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371)) = box27686_21_gram585_run0 := by decide +kernel

private theorem box27686_21_gram585_run : box27686_21_gram584_left.bind (run row27686Orientation.signs 5 0x974184a79143a4714371) = box27686_21_gram585_run0 :=
  box27686_21_gram585_run0_eq

private def box27686_21_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram585_run0 0 0 1 10 (176061048703886) false).map Grid.toRows)
private def box27686_21_gram585_left : Option (Grid 12) := box27686_21_gram585_leftRows.map Grid.ofRows
private theorem box27686_21_gram585_left_eq : splitChild? row27686Orientation.signs box27686_21_gram585_run0 0 0 1 10 (176061048703886) false = box27686_21_gram585_left := by decide +kernel

private def box27686_21_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram585_run0 0 0 1 10 (176061048703886) true).map Grid.toRows)
private def box27686_21_gram585_right : Option (Grid 12) := box27686_21_gram585_rightRows.map Grid.ofRows
private theorem box27686_21_gram585_right_eq : splitChild? row27686Orientation.signs box27686_21_gram585_run0 0 0 1 10 (176061048703886) true = box27686_21_gram585_right := by decide +kernel

private def box27686_21_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram585_left.bind (run row27686Orientation.signs 7 0x80a38471a03187a381a3a471a341))).map Grid.toRows)
private def box27686_21_gram586_run0 : Option (Grid 12) := box27686_21_gram586_run0Rows.map Grid.ofRows
private theorem box27686_21_gram586_run0_eq : (box27686_21_gram585_left.bind (run row27686Orientation.signs 7 0x80a38471a03187a381a3a471a341)) = box27686_21_gram586_run0 := by decide +kernel

private theorem box27686_21_gram586_run : box27686_21_gram585_left.bind (run row27686Orientation.signs 7 0x80a38471a03187a381a3a471a341) = box27686_21_gram586_run0 :=
  box27686_21_gram586_run0_eq

private def box27686_21_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram586_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram586_left : Option (Grid 12) := box27686_21_gram586_leftRows.map Grid.ofRows
private theorem box27686_21_gram586_left_eq : splitChild? row27686Orientation.signs box27686_21_gram586_run0 0 0 3 7 (6139022941609) false = box27686_21_gram586_left := by decide +kernel

private def box27686_21_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram586_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram586_right : Option (Grid 12) := box27686_21_gram586_rightRows.map Grid.ofRows
private theorem box27686_21_gram586_right_eq : splitChild? row27686Orientation.signs box27686_21_gram586_run0 0 0 3 7 (6139022941609) true = box27686_21_gram586_right := by decide +kernel

private def box27686_21_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram586_left.bind (run row27686Orientation.signs 10 0xa94075a3a983a073a34140313270984043717031))).map Grid.toRows)
private def box27686_21_gram587_run0 : Option (Grid 12) := box27686_21_gram587_run0Rows.map Grid.ofRows
private theorem box27686_21_gram587_run0_eq : (box27686_21_gram586_left.bind (run row27686Orientation.signs 10 0xa94075a3a983a073a34140313270984043717031)) = box27686_21_gram587_run0 := by decide +kernel

private theorem box27686_21_gram587_run : box27686_21_gram586_left.bind (run row27686Orientation.signs 10 0xa94075a3a983a073a34140313270984043717031) = box27686_21_gram587_run0 :=
  box27686_21_gram587_run0_eq

private def box27686_21_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram587_run0 0 0 1 7 (-107299053204391) false).map Grid.toRows)
private def box27686_21_gram587_left : Option (Grid 12) := box27686_21_gram587_leftRows.map Grid.ofRows
private theorem box27686_21_gram587_left_eq : splitChild? row27686Orientation.signs box27686_21_gram587_run0 0 0 1 7 (-107299053204391) false = box27686_21_gram587_left := by decide +kernel

private def box27686_21_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram587_run0 0 0 1 7 (-107299053204391) true).map Grid.toRows)
private def box27686_21_gram587_right : Option (Grid 12) := box27686_21_gram587_rightRows.map Grid.ofRows
private theorem box27686_21_gram587_right_eq : splitChild? row27686Orientation.signs box27686_21_gram587_run0 0 0 1 7 (-107299053204391) true = box27686_21_gram587_right := by decide +kernel

private def box27686_21_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram587_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781b7a8b398b198b193ba8398738273527391739740b3a8b39887a375a381a390a39873a27387a182a15371a34140313270a9409840974087a375a1a47143717031))).map Grid.toRows)
private def box27686_21_gram588_run0 : Option (Grid 12) := box27686_21_gram588_run0Rows.map Grid.ofRows
private theorem box27686_21_gram588_run0_eq : (box27686_21_gram587_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781b7a8b398b198b193ba8398738273527391739740b3a8b39887a375a381a390a39873a27387a182a15371a34140313270a9409840974087a375a1a47143717031)) = box27686_21_gram588_run0 := by decide +kernel

private def box27686_21_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram588_run0.bind (run row27686Orientation.signs 12 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781))).map Grid.toRows)
private def box27686_21_gram588_run32 : Option (Grid 12) := box27686_21_gram588_run32Rows.map Grid.ofRows
private theorem box27686_21_gram588_run32_eq : (box27686_21_gram588_run0.bind (run row27686Orientation.signs 12 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781)) = box27686_21_gram588_run32 := by decide +kernel

private theorem box27686_21_gram588_run : box27686_21_gram587_left.bind (run row27686Orientation.signs 44 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781b7a8b398b198b193ba8398738273527391739740b3a8b39887a375a381a390a39873a27387a182a15371a34140313270a9409840974087a375a1a47143717031) = box27686_21_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781b7a8b398b198b193ba8398738273527391739740b3a8b39887a375a381a390a39873a27387a182a15371a34140313270a9409840974087a375a1a47143717031 box27686_21_gram588_run0_eq (box27686_21_gram588_run32_eq)

def box27686_21_gram588 : Tree 12 := .close 44 0xb753b562b732b2a8b39752b6b265b7a3b2a3b573ba81b781b7a8b398b198b193ba8398738273527391739740b3a8b39887a375a381a390a39873a27387a182a15371a34140313270a9409840974087a375a1a47143717031
private theorem box27686_21_gram588_checked : box27686_21_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram587_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram588_run (by decide +kernel)

private def box27686_21_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram587_right.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a390a3b1939873a2735273a173a073a4715371a341a031403132a03270a940984097409140b3a887a375a390a3a983a273a173a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram589_run0 : Option (Grid 12) := box27686_21_gram589_run0Rows.map Grid.ofRows
private theorem box27686_21_gram589_run0_eq : (box27686_21_gram587_right.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a390a3b1939873a2735273a173a073a4715371a341a031403132a03270a940984097409140b3a887a375a390a3a983a273a173a07375a1a471a371537143717031)) = box27686_21_gram589_run0 := by decide +kernel

private def box27686_21_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram589_run0.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a3))).map Grid.toRows)
private def box27686_21_gram589_run32 : Option (Grid 12) := box27686_21_gram589_run32Rows.map Grid.ofRows
private theorem box27686_21_gram589_run32_eq : (box27686_21_gram589_run0.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a3)) = box27686_21_gram589_run32 := by decide +kernel

private def box27686_21_gram589_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram589_run32.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653))).map Grid.toRows)
private def box27686_21_gram589_run64 : Option (Grid 12) := box27686_21_gram589_run64Rows.map Grid.ofRows
private theorem box27686_21_gram589_run64_eq : (box27686_21_gram589_run32.bind (run row27686Orientation.signs 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653)) = box27686_21_gram589_run64 := by decide +kernel

private theorem box27686_21_gram589_run : box27686_21_gram587_right.bind (run row27686Orientation.signs 96 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a390a3b1939873a2735273a173a073a4715371a341a031403132a03270a940984097409140b3a887a375a390a3a983a273a173a07375a1a471a371537143717031) = box27686_21_gram589_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a390a3b1939873a2735273a173a073a4715371a341a031403132a03270a940984097409140b3a887a375a390a3a983a273a173a07375a1a471a371537143717031 box27686_21_gram589_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a3 box27686_21_gram589_run32_eq (box27686_21_gram589_run64_eq))

def box27686_21_gram589 : Tree 12 := .close 96 0x85b995b8b5a885b6ba939873b5739573b3a2b732b7815371b261862132a0b7a8b1a8b398b19861a5a675b26587a375a381a3b1939873b573a27382732173a653635287a185a1ba815371a34132a06320b7a8b39887a375a381a3b193b7839873a2735273a17391736052ba81a4715371a341a03132a097409140b3a8b39875a390a3b1939873a2735273a173a073a4715371a341a031403132a03270a940984097409140b3a887a375a390a3a983a273a173a07375a1a471a371537143717031
private theorem box27686_21_gram589_checked : box27686_21_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram587_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram589_run (by decide +kernel)

def box27686_21_gram587 : Tree 12 := .split 10 0xa94075a3a983a073a34140313270984043717031 1 7 (-107299053204391) box27686_21_gram588 box27686_21_gram589
private theorem box27686_21_gram587_checked : box27686_21_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram586_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram587_run box27686_21_gram587_left_eq box27686_21_gram587_right_eq box27686_21_gram588_checked box27686_21_gram589_checked

private def box27686_21_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram586_right.bind (run row27686Orientation.signs 8 0x87a187a3a34140319840807343717031))).map Grid.toRows)
private def box27686_21_gram590_run0 : Option (Grid 12) := box27686_21_gram590_run0Rows.map Grid.ofRows
private theorem box27686_21_gram590_run0_eq : (box27686_21_gram586_right.bind (run row27686Orientation.signs 8 0x87a187a3a34140319840807343717031)) = box27686_21_gram590_run0 := by decide +kernel

private theorem box27686_21_gram590_run : box27686_21_gram586_right.bind (run row27686Orientation.signs 8 0x87a187a3a34140319840807343717031) = box27686_21_gram590_run0 :=
  box27686_21_gram590_run0_eq

private def box27686_21_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram590_run0 0 0 1 7 (-107299053204391) false).map Grid.toRows)
private def box27686_21_gram590_left : Option (Grid 12) := box27686_21_gram590_leftRows.map Grid.ofRows
private theorem box27686_21_gram590_left_eq : splitChild? row27686Orientation.signs box27686_21_gram590_run0 0 0 1 7 (-107299053204391) false = box27686_21_gram590_left := by decide +kernel

private def box27686_21_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram590_run0 0 0 1 7 (-107299053204391) true).map Grid.toRows)
private def box27686_21_gram590_right : Option (Grid 12) := box27686_21_gram590_rightRows.map Grid.ofRows
private theorem box27686_21_gram590_right_eq : splitChild? row27686Orientation.signs box27686_21_gram590_run0 0 0 1 7 (-107299053204391) true = box27686_21_gram590_right := by decide +kernel

private def box27686_21_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram590_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b5735273ba81b781b7a8b398b1988793b193ba83987391739740b3a8b39887a375a381a390a3a9839873a2732173a051a34140313270a9409740a0735073a47143717031))).map Grid.toRows)
private def box27686_21_gram591_run0 : Option (Grid 12) := box27686_21_gram591_run0Rows.map Grid.ofRows
private theorem box27686_21_gram591_run0_eq : (box27686_21_gram590_left.bind (run row27686Orientation.signs 32 0xa15252b6b265b2a3b5735273ba81b781b7a8b398b1988793b193ba83987391739740b3a8b39887a375a381a390a3a9839873a2732173a051a34140313270a9409740a0735073a47143717031)) = box27686_21_gram591_run0 := by decide +kernel

private def box27686_21_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram591_run0.bind (run row27686Orientation.signs 6 0xa15252b6b265b2a3b5735273))).map Grid.toRows)
private def box27686_21_gram591_run32 : Option (Grid 12) := box27686_21_gram591_run32Rows.map Grid.ofRows
private theorem box27686_21_gram591_run32_eq : (box27686_21_gram591_run0.bind (run row27686Orientation.signs 6 0xa15252b6b265b2a3b5735273)) = box27686_21_gram591_run32 := by decide +kernel

private theorem box27686_21_gram591_run : box27686_21_gram590_left.bind (run row27686Orientation.signs 38 0xa15252b6b265b2a3b5735273ba81b781b7a8b398b1988793b193ba83987391739740b3a8b39887a375a381a390a3a9839873a2732173a051a34140313270a9409740a0735073a47143717031) = box27686_21_gram591_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa15252b6b265b2a3b5735273ba81b781b7a8b398b1988793b193ba83987391739740b3a8b39887a375a381a390a3a9839873a2732173a051a34140313270a9409740a0735073a47143717031 box27686_21_gram591_run0_eq (box27686_21_gram591_run32_eq)

def box27686_21_gram591 : Tree 12 := .close 38 0xa15252b6b265b2a3b5735273ba81b781b7a8b398b1988793b193ba83987391739740b3a8b39887a375a381a390a3a9839873a2732173a051a34140313270a9409740a0735073a47143717031
private theorem box27686_21_gram591_checked : box27686_21_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram591_run (by decide +kernel)

private def box27686_21_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram590_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a27382735273ba81b781b7a8b398b19875a3b1939873ba8153719740b39875a390a3b1939873917387a1a9409740b3a887a381a3a073a34140313270a47143717031))).map Grid.toRows)
private def box27686_21_gram592_run0 : Option (Grid 12) := box27686_21_gram592_run0Rows.map Grid.ofRows
private theorem box27686_21_gram592_run0_eq : (box27686_21_gram590_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a27382735273ba81b781b7a8b398b19875a3b1939873ba8153719740b39875a390a3b1939873917387a1a9409740b3a887a381a3a073a34140313270a47143717031)) = box27686_21_gram592_run0 := by decide +kernel

private def box27686_21_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram592_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a273))).map Grid.toRows)
private def box27686_21_gram592_run32 : Option (Grid 12) := box27686_21_gram592_run32Rows.map Grid.ofRows
private theorem box27686_21_gram592_run32_eq : (box27686_21_gram592_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a273)) = box27686_21_gram592_run32 := by decide +kernel

private theorem box27686_21_gram592_run : box27686_21_gram590_right.bind (run row27686Orientation.signs 44 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a27382735273ba81b781b7a8b398b19875a3b1939873ba8153719740b39875a390a3b1939873917387a1a9409740b3a887a381a3a073a34140313270a47143717031) = box27686_21_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a27382735273ba81b781b7a8b398b19875a3b1939873ba8153719740b39875a390a3b1939873917387a1a9409740b3a887a381a3a073a34140313270a47143717031 box27686_21_gram592_run0_eq (box27686_21_gram592_run32_eq)

def box27686_21_gram592 : Tree 12 := .close 44 0xb265b573b273b753b562b732b7a8b2a8b375b265b573a27382735273ba81b781b7a8b398b19875a3b1939873ba8153719740b39875a390a3b1939873917387a1a9409740b3a887a381a3a073a34140313270a47143717031
private theorem box27686_21_gram592_checked : box27686_21_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram592_run (by decide +kernel)

def box27686_21_gram590 : Tree 12 := .split 8 0x87a187a3a34140319840807343717031 1 7 (-107299053204391) box27686_21_gram591 box27686_21_gram592
private theorem box27686_21_gram590_checked : box27686_21_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram590_run box27686_21_gram590_left_eq box27686_21_gram590_right_eq box27686_21_gram591_checked box27686_21_gram592_checked

def box27686_21_gram586 : Tree 12 := .split 7 0x80a38471a03187a381a3a471a341 3 7 (6139022941609) box27686_21_gram587 box27686_21_gram590
private theorem box27686_21_gram586_checked : box27686_21_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram585_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram586_run box27686_21_gram586_left_eq box27686_21_gram586_right_eq box27686_21_gram587_checked box27686_21_gram590_checked

private def box27686_21_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram585_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram593_run0 : Option (Grid 12) := box27686_21_gram593_run0Rows.map Grid.ofRows
private theorem box27686_21_gram593_run0_eq : (box27686_21_gram585_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram593_run0 := by decide +kernel

private theorem box27686_21_gram593_run : box27686_21_gram585_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram593_run0 :=
  box27686_21_gram593_run0_eq

def box27686_21_gram593 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram593_checked : box27686_21_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram593_run (by decide +kernel)

def box27686_21_gram585 : Tree 12 := .split 5 0x974184a79143a4714371 1 10 (176061048703886) box27686_21_gram586 box27686_21_gram593
private theorem box27686_21_gram585_checked : box27686_21_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram584_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram585_run box27686_21_gram585_left_eq box27686_21_gram585_right_eq box27686_21_gram586_checked box27686_21_gram593_checked

private def box27686_21_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram584_right.bind (run row27686Orientation.signs 31 0xba81a47175a381a371a3b193a273a173914332a09140b3a84371a34171a39283a273827387a1a471a341a03140313270a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_21_gram594_run0 : Option (Grid 12) := box27686_21_gram594_run0Rows.map Grid.ofRows
private theorem box27686_21_gram594_run0_eq : (box27686_21_gram584_right.bind (run row27686Orientation.signs 31 0xba81a47175a381a371a3b193a273a173914332a09140b3a84371a34171a39283a273827387a1a471a341a03140313270a173a073a471a371537143717031)) = box27686_21_gram594_run0 := by decide +kernel

private theorem box27686_21_gram594_run : box27686_21_gram584_right.bind (run row27686Orientation.signs 31 0xba81a47175a381a371a3b193a273a173914332a09140b3a84371a34171a39283a273827387a1a471a341a03140313270a173a073a471a371537143717031) = box27686_21_gram594_run0 :=
  box27686_21_gram594_run0_eq

private def box27686_21_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram594_run0 0 0 3 7 (6139022941609) false).map Grid.toRows)
private def box27686_21_gram594_left : Option (Grid 12) := box27686_21_gram594_leftRows.map Grid.ofRows
private theorem box27686_21_gram594_left_eq : splitChild? row27686Orientation.signs box27686_21_gram594_run0 0 0 3 7 (6139022941609) false = box27686_21_gram594_left := by decide +kernel

private def box27686_21_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram594_run0 0 0 3 7 (6139022941609) true).map Grid.toRows)
private def box27686_21_gram594_right : Option (Grid 12) := box27686_21_gram594_rightRows.map Grid.ofRows
private theorem box27686_21_gram594_right_eq : splitChild? row27686Orientation.signs box27686_21_gram594_run0 0 0 3 7 (6139022941609) true = box27686_21_gram594_right := by decide +kernel

private def box27686_21_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram594_left.bind (run row27686Orientation.signs 32 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8a675b37587a375a3b783a2735273a1732173a07387a1ba81a471a37153714371a031703140313270b7a843a787a375a371a370a3b193a1739143537143717031))).map Grid.toRows)
private def box27686_21_gram595_run0 : Option (Grid 12) := box27686_21_gram595_run0Rows.map Grid.ofRows
private theorem box27686_21_gram595_run0_eq : (box27686_21_gram594_left.bind (run row27686Orientation.signs 32 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8a675b37587a375a3b783a2735273a1732173a07387a1ba81a471a37153714371a031703140313270b7a843a787a375a371a370a3b193a1739143537143717031)) = box27686_21_gram595_run0 := by decide +kernel

private def box27686_21_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram595_run0.bind (run row27686Orientation.signs 32 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8))).map Grid.toRows)
private def box27686_21_gram595_run32 : Option (Grid 12) := box27686_21_gram595_run32Rows.map Grid.ofRows
private theorem box27686_21_gram595_run32_eq : (box27686_21_gram595_run0.bind (run row27686Orientation.signs 32 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8)) = box27686_21_gram595_run32 := by decide +kernel

private theorem box27686_21_gram595_run : box27686_21_gram594_left.bind (run row27686Orientation.signs 64 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8a675b37587a375a3b783a2735273a1732173a07387a1ba81a471a37153714371a031703140313270b7a843a787a375a371a370a3b193a1739143537143717031) = box27686_21_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8a675b37587a375a3b783a2735273a1732173a07387a1ba81a471a37153714371a031703140313270b7a843a787a375a371a370a3b193a1739143537143717031 box27686_21_gram595_run0_eq (box27686_21_gram595_run32_eq)

def box27686_21_gram595 : Tree 12 := .close 64 0xb592b5629562965296a092a0a9409540b2a8b26590a350a3ba93b573a27382735273605275a173a182a1ba81a47154715371a341a0315031403132a0a940b7a8a675b37587a375a3b783a2735273a1732173a07387a1ba81a471a37153714371a031703140313270b7a843a787a375a371a370a3b193a1739143537143717031
private theorem box27686_21_gram595_checked : box27686_21_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram594_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram595_run (by decide +kernel)

private def box27686_21_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram594_right.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371a341a03170315031403132a0a940984043a775a371a380a38493a2735273a073a47184715371a341a031403132a043a775a3a273a173a07353714371703132a0))).map Grid.toRows)
private def box27686_21_gram596_run0 : Option (Grid 12) := box27686_21_gram596_run0Rows.map Grid.ofRows
private theorem box27686_21_gram596_run0_eq : (box27686_21_gram594_right.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371a341a03170315031403132a0a940984043a775a371a380a38493a2735273a073a47184715371a341a031403132a043a775a3a273a173a07353714371703132a0)) = box27686_21_gram596_run0 := by decide +kernel

private def box27686_21_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run0.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371))).map Grid.toRows)
private def box27686_21_gram596_run32 : Option (Grid 12) := box27686_21_gram596_run32Rows.map Grid.ofRows
private theorem box27686_21_gram596_run32_eq : (box27686_21_gram596_run0.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371)) = box27686_21_gram596_run32 := by decide +kernel

private def box27686_21_gram596_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run32.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a3))).map Grid.toRows)
private def box27686_21_gram596_run64 : Option (Grid 12) := box27686_21_gram596_run64Rows.map Grid.ofRows
private theorem box27686_21_gram596_run64_eq : (box27686_21_gram596_run32.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a3)) = box27686_21_gram596_run64 := by decide +kernel

private def box27686_21_gram596_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run64.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493))).map Grid.toRows)
private def box27686_21_gram596_run96 : Option (Grid 12) := box27686_21_gram596_run96Rows.map Grid.ofRows
private theorem box27686_21_gram596_run96_eq : (box27686_21_gram596_run64.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493)) = box27686_21_gram596_run96 := by decide +kernel

private def box27686_21_gram596_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run96.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273))).map Grid.toRows)
private def box27686_21_gram596_run128 : Option (Grid 12) := box27686_21_gram596_run128Rows.map Grid.ofRows
private theorem box27686_21_gram596_run128_eq : (box27686_21_gram596_run96.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273)) = box27686_21_gram596_run128 := by decide +kernel

private def box27686_21_gram596_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run128.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a2738273))).map Grid.toRows)
private def box27686_21_gram596_run160 : Option (Grid 12) := box27686_21_gram596_run160Rows.map Grid.ofRows
private theorem box27686_21_gram596_run160_eq : (box27686_21_gram596_run128.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a2738273)) = box27686_21_gram596_run160 := by decide +kernel

private def box27686_21_gram596_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run160.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a3))).map Grid.toRows)
private def box27686_21_gram596_run192 : Option (Grid 12) := box27686_21_gram596_run192Rows.map Grid.ofRows
private theorem box27686_21_gram596_run192_eq : (box27686_21_gram596_run160.bind (run row27686Orientation.signs 32 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a3)) = box27686_21_gram596_run192 := by decide +kernel

private def box27686_21_gram596_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram596_run192.bind (run row27686Orientation.signs 2 0x63216190))).map Grid.toRows)
private def box27686_21_gram596_run224 : Option (Grid 12) := box27686_21_gram596_run224Rows.map Grid.ofRows
private theorem box27686_21_gram596_run224_eq : (box27686_21_gram596_run192.bind (run row27686Orientation.signs 2 0x63216190)) = box27686_21_gram596_run224 := by decide +kernel

private theorem box27686_21_gram596_run : box27686_21_gram594_right.bind (run row27686Orientation.signs 226 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371a341a03170315031403132a0a940984043a775a371a380a38493a2735273a073a47184715371a341a031403132a043a775a3a273a173a07353714371703132a0) = box27686_21_gram596_run224 :=
  run_from_eq row27686Orientation.signs 32 194 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371a341a03170315031403132a0a940984043a775a371a380a38493a2735273a073a47184715371a341a031403132a043a775a3a273a173a07353714371703132a0 box27686_21_gram596_run0_eq (run_from_eq row27686Orientation.signs 32 162 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371 box27686_21_gram596_run32_eq (run_from_eq row27686Orientation.signs 32 130 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a3 box27686_21_gram596_run64_eq (run_from_eq row27686Orientation.signs 32 98 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493 box27686_21_gram596_run96_eq (run_from_eq row27686Orientation.signs 32 66 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273 box27686_21_gram596_run128_eq (run_from_eq row27686Orientation.signs 32 34 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a2738273 box27686_21_gram596_run160_eq (run_from_eq row27686Orientation.signs 32 2 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a3 box27686_21_gram596_run192_eq (box27686_21_gram596_run224_eq)))))))

def box27686_21_gram596 : Tree 12 := .close 226 0x6321619063b960a996b8b39898b661a5a675967595749174975475a390a3a693a9539753769295626052547153718621632192a0a94098409740954086b996b861a597a392a321a390a39671a471847150314031a621862132a0a94098409740914086b996b843a761a5a67597a387a375a381a371a321a390a380a370a350a3a273827352732173a07380739143769296715371a341a03170314031a621862192a032a0a94098409740914086b943a761a5a67597a375a392a321a390a38493a2738273a173217380739143769287a19671a471847154715371a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a371a321a390a380a370a38493a273a1732173a073807391437692a47184715371a341a03170314031a62196a092a032a0a9409840974043a761a5a67597a387a375a392a381a371a321a390a370a3a273a1732173a073a653635287a1a47184715371a341a0317031403132a0a940632043a775a381a371a390a38493a2735273a173a073605287a1a4715371a341a03170315031403132a0a940984043a775a371a380a38493a2735273a073a47184715371a341a031403132a043a775a3a273a173a07353714371703132a0
private theorem box27686_21_gram596_checked : box27686_21_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram594_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram596_run (by decide +kernel)

def box27686_21_gram594 : Tree 12 := .split 31 0xba81a47175a381a371a3b193a273a173914332a09140b3a84371a34171a39283a273827387a1a471a341a03140313270a173a073a471a371537143717031 3 7 (6139022941609) box27686_21_gram595 box27686_21_gram596
private theorem box27686_21_gram594_checked : box27686_21_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram594_run box27686_21_gram594_left_eq box27686_21_gram594_right_eq box27686_21_gram595_checked box27686_21_gram596_checked

def box27686_21_gram584 : Tree 12 := .split 7 0x954187a1547187a375a371a3a173 1 7 (-98196966255214) box27686_21_gram585 box27686_21_gram594
private theorem box27686_21_gram584_checked : box27686_21_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram584_run box27686_21_gram584_left_eq box27686_21_gram584_right_eq box27686_21_gram585_checked box27686_21_gram594_checked

def box27686_21_gram578 : Tree 12 := .split 3 0x43a7a471a351 3 7 (-5726427362695) box27686_21_gram579 box27686_21_gram584
theorem box27686_21_gram578_checked : box27686_21_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram392_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram578_run box27686_21_gram578_left_eq box27686_21_gram578_right_eq box27686_21_gram579_checked box27686_21_gram584_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
