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
private def box27686_28_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2009_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_28_gram2010_run0 : Option (Grid 12) := box27686_28_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2010_run0_eq : (box27686_28_gram2009_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram2010_run0 := by decide +kernel

private theorem box27686_28_gram2010_run : box27686_28_gram2009_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram2010_run0 :=
  box27686_28_gram2010_run0_eq

private def box27686_28_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2010_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2010_left : Option (Grid 12) := box27686_28_gram2010_leftRows.map Grid.ofRows
private theorem box27686_28_gram2010_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2010_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2010_left := by decide +kernel

private def box27686_28_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2010_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2010_right : Option (Grid 12) := box27686_28_gram2010_rightRows.map Grid.ofRows
private theorem box27686_28_gram2010_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2010_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2010_right := by decide +kernel

private def box27686_28_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2010_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471))).map Grid.toRows)
private def box27686_28_gram2011_run0 : Option (Grid 12) := box27686_28_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2011_run0_eq : (box27686_28_gram2010_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471)) = box27686_28_gram2011_run0 := by decide +kernel

private theorem box27686_28_gram2011_run : box27686_28_gram2010_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471) = box27686_28_gram2011_run0 :=
  box27686_28_gram2011_run0_eq

private def box27686_28_gram2011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2011_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2011_left : Option (Grid 12) := box27686_28_gram2011_leftRows.map Grid.ofRows
private theorem box27686_28_gram2011_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2011_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2011_left := by decide +kernel

private def box27686_28_gram2011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2011_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2011_right : Option (Grid 12) := box27686_28_gram2011_rightRows.map Grid.ofRows
private theorem box27686_28_gram2011_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2011_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2011_right := by decide +kernel

private def box27686_28_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2011_left.bind (run row27686Orientation.signs 14 0x98408073847187a3a341403184a7914375a1a4716371437197417031))).map Grid.toRows)
private def box27686_28_gram2012_run0 : Option (Grid 12) := box27686_28_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2012_run0_eq : (box27686_28_gram2011_left.bind (run row27686Orientation.signs 14 0x98408073847187a3a341403184a7914375a1a4716371437197417031)) = box27686_28_gram2012_run0 := by decide +kernel

private theorem box27686_28_gram2012_run : box27686_28_gram2011_left.bind (run row27686Orientation.signs 14 0x98408073847187a3a341403184a7914375a1a4716371437197417031) = box27686_28_gram2012_run0 :=
  box27686_28_gram2012_run0_eq

private def box27686_28_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2012_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2012_left : Option (Grid 12) := box27686_28_gram2012_leftRows.map Grid.ofRows
private theorem box27686_28_gram2012_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2012_run0 0 0 3 7 (26836568162469) false = box27686_28_gram2012_left := by decide +kernel

private def box27686_28_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2012_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2012_right : Option (Grid 12) := box27686_28_gram2012_rightRows.map Grid.ofRows
private theorem box27686_28_gram2012_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2012_run0 0 0 3 7 (26836568162469) true = box27686_28_gram2012_right := by decide +kernel

private def box27686_28_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2012_left.bind (run row27686Orientation.signs 12 0x217340313270a940a0739143637253714371973170313270))).map Grid.toRows)
private def box27686_28_gram2013_run0 : Option (Grid 12) := box27686_28_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2013_run0_eq : (box27686_28_gram2012_left.bind (run row27686Orientation.signs 12 0x217340313270a940a0739143637253714371973170313270)) = box27686_28_gram2013_run0 := by decide +kernel

private theorem box27686_28_gram2013_run : box27686_28_gram2012_left.bind (run row27686Orientation.signs 12 0x217340313270a940a0739143637253714371973170313270) = box27686_28_gram2013_run0 :=
  box27686_28_gram2013_run0_eq

private def box27686_28_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2013_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2013_left : Option (Grid 12) := box27686_28_gram2013_leftRows.map Grid.ofRows
private theorem box27686_28_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2013_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2013_left := by decide +kernel

private def box27686_28_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2013_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2013_right : Option (Grid 12) := box27686_28_gram2013_rightRows.map Grid.ofRows
private theorem box27686_28_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2013_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2013_right := by decide +kernel

private def box27686_28_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2013_left.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a3a9839873a2735273a073a653769263525371a34192a0a9409740a67587a392a390a3a983a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_28_gram2014_run0 : Option (Grid 12) := box27686_28_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2014_run0_eq : (box27686_28_gram2013_left.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a3a9839873a2735273a073a653769263525371a34192a0a9409740a67587a392a390a3a983a2735273a07375a1a471a371a341)) = box27686_28_gram2014_run0 := by decide +kernel

private def box27686_28_gram2014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2014_run0.bind (run row27686Orientation.signs 22 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671))).map Grid.toRows)
private def box27686_28_gram2014_run32 : Option (Grid 12) := box27686_28_gram2014_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2014_run32_eq : (box27686_28_gram2014_run0.bind (run row27686Orientation.signs 22 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671)) = box27686_28_gram2014_run32 := by decide +kernel

private theorem box27686_28_gram2014_run : box27686_28_gram2013_left.bind (run row27686Orientation.signs 54 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a3a9839873a2735273a073a653769263525371a34192a0a9409740a67587a392a390a3a983a2735273a07375a1a471a371a341) = box27686_28_gram2014_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a3a9839873a2735273a073a653769263525371a34192a0a9409740a67587a392a390a3a983a2735273a07375a1a471a371a341 box27686_28_gram2014_run0_eq (box27686_28_gram2014_run32_eq)

def box27686_28_gram2014 : Tree 12 := .close 54 0x9762769196719761926196b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a3a9839873a2735273a073a653769263525371a34192a0a9409740a67587a392a390a3a983a2735273a07375a1a471a371a341
private theorem box27686_28_gram2014_checked : box27686_28_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2013_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2014_run (by decide +kernel)

private def box27686_28_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2013_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a381939873a2738273914376929671a621a9409740914061a587a390a3a653769263525371a341403192a0a940974043a7a67592a390a3a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_28_gram2015_run0 : Option (Grid 12) := box27686_28_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2015_run0_eq : (box27686_28_gram2013_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a381939873a2738273914376929671a621a9409740914061a587a390a3a653769263525371a341403192a0a940974043a7a67592a390a3a2735273a07375a1a471a341)) = box27686_28_gram2015_run0 := by decide +kernel

private def box27686_28_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2015_run0.bind (run row27686Orientation.signs 17 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a38193))).map Grid.toRows)
private def box27686_28_gram2015_run32 : Option (Grid 12) := box27686_28_gram2015_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2015_run32_eq : (box27686_28_gram2015_run0.bind (run row27686Orientation.signs 17 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a38193)) = box27686_28_gram2015_run32 := by decide +kernel

private theorem box27686_28_gram2015_run : box27686_28_gram2013_right.bind (run row27686Orientation.signs 49 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a381939873a2738273914376929671a621a9409740914061a587a390a3a653769263525371a341403192a0a940974043a7a67592a390a3a2735273a07375a1a471a341) = box27686_28_gram2015_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a381939873a2738273914376929671a621a9409740914061a587a390a3a653769263525371a341403192a0a940974043a7a67592a390a3a2735273a07375a1a471a341 box27686_28_gram2015_run0_eq (box27686_28_gram2015_run32_eq)

def box27686_28_gram2015 : Tree 12 := .close 49 0x76327691976163a996b898b661a591439671a6218621762186b943a761a596a381939873a2738273914376929671a621a9409740914061a587a390a3a653769263525371a341403192a0a940974043a7a67592a390a3a2735273a07375a1a471a341
private theorem box27686_28_gram2015_checked : box27686_28_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2013_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2015_run (by decide +kernel)

def box27686_28_gram2013 : Tree 12 := .split 12 0x217340313270a940a0739143637253714371973170313270 1 10 (147143773887987) box27686_28_gram2014 box27686_28_gram2015
private theorem box27686_28_gram2013_checked : box27686_28_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2012_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2013_run box27686_28_gram2013_left_eq box27686_28_gram2013_right_eq box27686_28_gram2014_checked box27686_28_gram2015_checked

private def box27686_28_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2012_right.bind (run row27686Orientation.signs 12 0xa94090a32173637240313270a940a0736371537143717031))).map Grid.toRows)
private def box27686_28_gram2016_run0 : Option (Grid 12) := box27686_28_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2016_run0_eq : (box27686_28_gram2012_right.bind (run row27686Orientation.signs 12 0xa94090a32173637240313270a940a0736371537143717031)) = box27686_28_gram2016_run0 := by decide +kernel

private theorem box27686_28_gram2016_run : box27686_28_gram2012_right.bind (run row27686Orientation.signs 12 0xa94090a32173637240313270a940a0736371537143717031) = box27686_28_gram2016_run0 :=
  box27686_28_gram2016_run0_eq

private def box27686_28_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2016_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2016_left : Option (Grid 12) := box27686_28_gram2016_leftRows.map Grid.ofRows
private theorem box27686_28_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2016_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2016_left := by decide +kernel

private def box27686_28_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2016_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2016_right : Option (Grid 12) := box27686_28_gram2016_rightRows.map Grid.ofRows
private theorem box27686_28_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2016_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2016_right := by decide +kernel

private def box27686_28_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2016_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a596a381939873827376926352a62192a032a0a94061a597a387a3a9839873a2735273a073a653967263525371a34197409140a67597a387a392a390a3a983a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_28_gram2017_run0 : Option (Grid 12) := box27686_28_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2017_run0_eq : (box27686_28_gram2016_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b961a596a381939873827376926352a62192a032a0a94061a597a387a3a9839873a2735273a073a653967263525371a34197409140a67597a387a392a390a3a983a2735273a07375a1a471a371a341)) = box27686_28_gram2017_run0 := by decide +kernel

private def box27686_28_gram2017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2017_run0.bind (run row27686Orientation.signs 12 0x98b696718621762186b961a596a381939873827376926352))).map Grid.toRows)
private def box27686_28_gram2017_run32 : Option (Grid 12) := box27686_28_gram2017_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2017_run32_eq : (box27686_28_gram2017_run0.bind (run row27686Orientation.signs 12 0x98b696718621762186b961a596a381939873827376926352)) = box27686_28_gram2017_run32 := by decide +kernel

private theorem box27686_28_gram2017_run : box27686_28_gram2016_left.bind (run row27686Orientation.signs 44 0x98b696718621762186b961a596a381939873827376926352a62192a032a0a94061a597a387a3a9839873a2735273a073a653967263525371a34197409140a67597a387a392a390a3a983a2735273a07375a1a471a371a341) = box27686_28_gram2017_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696718621762186b961a596a381939873827376926352a62192a032a0a94061a597a387a3a9839873a2735273a073a653967263525371a34197409140a67597a387a392a390a3a983a2735273a07375a1a471a371a341 box27686_28_gram2017_run0_eq (box27686_28_gram2017_run32_eq)

def box27686_28_gram2017 : Tree 12 := .close 44 0x98b696718621762186b961a596a381939873827376926352a62192a032a0a94061a597a387a3a9839873a2735273a073a653967263525371a34197409140a67597a387a392a390a3a983a2735273a07375a1a471a371a341
private theorem box27686_28_gram2017_checked : box27686_28_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2016_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2017_run (by decide +kernel)

private def box27686_28_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2016_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a35273a6537653914363525371a3414031a94043a7a675a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_28_gram2018_run0 : Option (Grid 12) := box27686_28_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2018_run0_eq : (box27686_28_gram2016_right.bind (run row27686Orientation.signs 32 0x76327691976163a996b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a35273a6537653914363525371a3414031a94043a7a675a2735273a07375a1a471a341)) = box27686_28_gram2018_run0 := by decide +kernel

private def box27686_28_gram2018_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2018_run0.bind (run row27686Orientation.signs 13 0x76327691976163a996b898b661a59671a62186217621974086b9))).map Grid.toRows)
private def box27686_28_gram2018_run32 : Option (Grid 12) := box27686_28_gram2018_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2018_run32_eq : (box27686_28_gram2018_run0.bind (run row27686Orientation.signs 13 0x76327691976163a996b898b661a59671a62186217621974086b9)) = box27686_28_gram2018_run32 := by decide +kernel

private theorem box27686_28_gram2018_run : box27686_28_gram2016_right.bind (run row27686Orientation.signs 45 0x76327691976163a996b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a35273a6537653914363525371a3414031a94043a7a675a2735273a07375a1a471a341) = box27686_28_gram2018_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x76327691976163a996b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a35273a6537653914363525371a3414031a94043a7a675a2735273a07375a1a471a341 box27686_28_gram2018_run0_eq (box27686_28_gram2018_run32_eq)

def box27686_28_gram2018 : Tree 12 := .close 45 0x76327691976163a996b898b661a59671a62186217621974086b961a596a390a381939873827363529671a621a9409740914061a587a390a35273a6537653914363525371a3414031a94043a7a675a2735273a07375a1a471a341
private theorem box27686_28_gram2018_checked : box27686_28_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2016_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2018_run (by decide +kernel)

def box27686_28_gram2016 : Tree 12 := .split 12 0xa94090a32173637240313270a940a0736371537143717031 1 10 (147143773887987) box27686_28_gram2017 box27686_28_gram2018
private theorem box27686_28_gram2016_checked : box27686_28_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2012_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2016_run box27686_28_gram2016_left_eq box27686_28_gram2016_right_eq box27686_28_gram2017_checked box27686_28_gram2018_checked

def box27686_28_gram2012 : Tree 12 := .split 14 0x98408073847187a3a341403184a7914375a1a4716371437197417031 3 7 (26836568162469) box27686_28_gram2013 box27686_28_gram2016
private theorem box27686_28_gram2012_checked : box27686_28_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2011_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2012_run box27686_28_gram2012_left_eq box27686_28_gram2012_right_eq box27686_28_gram2013_checked box27686_28_gram2016_checked

private def box27686_28_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2011_right.bind (run row27686Orientation.signs 14 0x8471984043a787a38471a341403184a7807387a175a1a47143717031))).map Grid.toRows)
private def box27686_28_gram2019_run0 : Option (Grid 12) := box27686_28_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2019_run0_eq : (box27686_28_gram2011_right.bind (run row27686Orientation.signs 14 0x8471984043a787a38471a341403184a7807387a175a1a47143717031)) = box27686_28_gram2019_run0 := by decide +kernel

private theorem box27686_28_gram2019_run : box27686_28_gram2011_right.bind (run row27686Orientation.signs 14 0x8471984043a787a38471a341403184a7807387a175a1a47143717031) = box27686_28_gram2019_run0 :=
  box27686_28_gram2019_run0_eq

private def box27686_28_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2019_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2019_left : Option (Grid 12) := box27686_28_gram2019_leftRows.map Grid.ofRows
private theorem box27686_28_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2019_run0 0 0 3 7 (26836568162469) false = box27686_28_gram2019_left := by decide +kernel

private def box27686_28_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2019_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2019_right : Option (Grid 12) := box27686_28_gram2019_rightRows.map Grid.ofRows
private theorem box27686_28_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2019_run0 0 0 3 7 (26836568162469) true = box27686_28_gram2019_right := by decide +kernel

private def box27686_28_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2019_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a38273817376924031a621a940974043a761a587a392a390a3a2732173a073a6536352a3419731403192a03270a940984084935273a0738073914363725371437170313270))).map Grid.toRows)
private def box27686_28_gram2020_run0 : Option (Grid 12) := box27686_28_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2020_run0_eq : (box27686_28_gram2019_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a38273817376924031a621a940974043a761a587a392a390a3a2732173a073a6536352a3419731403192a03270a940984084935273a0738073914363725371437170313270)) = box27686_28_gram2020_run0 := by decide +kernel

private def box27686_28_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2020_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a382738173))).map Grid.toRows)
private def box27686_28_gram2020_run32 : Option (Grid 12) := box27686_28_gram2020_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2020_run32_eq : (box27686_28_gram2020_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a382738173)) = box27686_28_gram2020_run32 := by decide +kernel

private theorem box27686_28_gram2020_run : box27686_28_gram2019_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a38273817376924031a621a940974043a761a587a392a390a3a2732173a073a6536352a3419731403192a03270a940984084935273a0738073914363725371437170313270) = box27686_28_gram2020_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a38273817376924031a621a940974043a761a587a392a390a3a2732173a073a6536352a3419731403192a03270a940984084935273a0738073914363725371437170313270 box27686_28_gram2020_run0_eq (box27686_28_gram2020_run32_eq)

def box27686_28_gram2020 : Tree 12 := .close 56 0x63b996b8b39898b686b996b898b69671862176216321914086b961a5987387a19671a6217621974061a590a38273817376924031a621a940974043a761a587a392a390a3a2732173a073a6536352a3419731403192a03270a940984084935273a0738073914363725371437170313270
private theorem box27686_28_gram2020_checked : box27686_28_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2019_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2020_run (by decide +kernel)

private def box27686_28_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2019_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671a62176219740914061a576929731a621974061a592a390a3a27382732173a65391436352403192a03270a940984043a787a35273a07380736372537170313270))).map Grid.toRows)
private def box27686_28_gram2021_run0 : Option (Grid 12) := box27686_28_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2021_run0_eq : (box27686_28_gram2019_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671a62176219740914061a576929731a621974061a592a390a3a27382732173a65391436352403192a03270a940984043a787a35273a07380736372537170313270)) = box27686_28_gram2021_run0 := by decide +kernel

private def box27686_28_gram2021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2021_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671))).map Grid.toRows)
private def box27686_28_gram2021_run32 : Option (Grid 12) := box27686_28_gram2021_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2021_run32_eq : (box27686_28_gram2021_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671)) = box27686_28_gram2021_run32 := by decide +kernel

private theorem box27686_28_gram2021_run : box27686_28_gram2019_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671a62176219740914061a576929731a621974061a592a390a3a27382732173a65391436352403192a03270a940984043a787a35273a07380736372537170313270) = box27686_28_gram2021_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671a62176219740914061a576929731a621974061a592a390a3a27382732173a65391436352403192a03270a940984043a787a35273a07380736372537170313270 box27686_28_gram2021_run0_eq (box27686_28_gram2021_run32_eq)

def box27686_28_gram2021 : Tree 12 := .close 50 0x63b996b8b39898b68621632186b996b898b661a596718261a621862186b961a598739671a62176219740914061a576929731a621974061a592a390a3a27382732173a65391436352403192a03270a940984043a787a35273a07380736372537170313270
private theorem box27686_28_gram2021_checked : box27686_28_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2019_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2021_run (by decide +kernel)

def box27686_28_gram2019 : Tree 12 := .split 14 0x8471984043a787a38471a341403184a7807387a175a1a47143717031 3 7 (26836568162469) box27686_28_gram2020 box27686_28_gram2021
private theorem box27686_28_gram2019_checked : box27686_28_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2011_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2019_run box27686_28_gram2019_left_eq box27686_28_gram2019_right_eq box27686_28_gram2020_checked box27686_28_gram2021_checked

def box27686_28_gram2011 : Tree 12 := .split 6 0x914087a3403143a787a1a471 1 7 (-84321838097613) box27686_28_gram2012 box27686_28_gram2019
private theorem box27686_28_gram2011_checked : box27686_28_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2010_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2011_run box27686_28_gram2011_left_eq box27686_28_gram2011_right_eq box27686_28_gram2012_checked box27686_28_gram2019_checked

private def box27686_28_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2010_right.bind (run row27686Orientation.signs 24 0xa27332a0a273a341a031403132a043a7a273a34132a043a7a273a073a34143a7a34143a7a34184a743a787a387a1a471))).map Grid.toRows)
private def box27686_28_gram2022_run0 : Option (Grid 12) := box27686_28_gram2022_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2022_run0_eq : (box27686_28_gram2010_right.bind (run row27686Orientation.signs 24 0xa27332a0a273a341a031403132a043a7a273a34132a043a7a273a073a34143a7a34143a7a34184a743a787a387a1a471)) = box27686_28_gram2022_run0 := by decide +kernel

private theorem box27686_28_gram2022_run : box27686_28_gram2010_right.bind (run row27686Orientation.signs 24 0xa27332a0a273a341a031403132a043a7a273a34132a043a7a273a073a34143a7a34143a7a34184a743a787a387a1a471) = box27686_28_gram2022_run0 :=
  box27686_28_gram2022_run0_eq

private def box27686_28_gram2022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2022_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2022_left : Option (Grid 12) := box27686_28_gram2022_leftRows.map Grid.ofRows
private theorem box27686_28_gram2022_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2022_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2022_left := by decide +kernel

private def box27686_28_gram2022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2022_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2022_right : Option (Grid 12) := box27686_28_gram2022_rightRows.map Grid.ofRows
private theorem box27686_28_gram2022_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2022_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2022_right := by decide +kernel

private def box27686_28_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2022_left.bind (run row27686Orientation.signs 11 0xa341a940984043a7a67580a376a275a1a47184719731))).map Grid.toRows)
private def box27686_28_gram2023_run0 : Option (Grid 12) := box27686_28_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2023_run0_eq : (box27686_28_gram2022_left.bind (run row27686Orientation.signs 11 0xa341a940984043a7a67580a376a275a1a47184719731)) = box27686_28_gram2023_run0 := by decide +kernel

private theorem box27686_28_gram2023_run : box27686_28_gram2022_left.bind (run row27686Orientation.signs 11 0xa341a940984043a7a67580a376a275a1a47184719731) = box27686_28_gram2023_run0 :=
  box27686_28_gram2023_run0_eq

private def box27686_28_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2023_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2023_left : Option (Grid 12) := box27686_28_gram2023_leftRows.map Grid.ofRows
private theorem box27686_28_gram2023_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2023_run0 0 0 3 7 (26836568162469) false = box27686_28_gram2023_left := by decide +kernel

private def box27686_28_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2023_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2023_right : Option (Grid 12) := box27686_28_gram2023_rightRows.map Grid.ofRows
private theorem box27686_28_gram2023_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2023_run0 0 0 3 7 (26836568162469) true = box27686_28_gram2023_right := by decide +kernel

private def box27686_28_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2023_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a65391437692967263525371a341403192a032a0a940974043a797a387a375a392a390a3a2735273a07363725371a341403132a03270a94075a3a073537143717031))).map Grid.toRows)
private def box27686_28_gram2024_run0 : Option (Grid 12) := box27686_28_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2024_run0_eq : (box27686_28_gram2023_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a65391437692967263525371a341403192a032a0a940974043a797a387a375a392a390a3a2735273a07363725371a341403132a03270a94075a3a073537143717031)) = box27686_28_gram2024_run0 := by decide +kernel

private def box27686_28_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2024_run0.bind (run row27686Orientation.signs 25 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a653))).map Grid.toRows)
private def box27686_28_gram2024_run32 : Option (Grid 12) := box27686_28_gram2024_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2024_run32_eq : (box27686_28_gram2024_run0.bind (run row27686Orientation.signs 25 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a653)) = box27686_28_gram2024_run32 := by decide +kernel

private theorem box27686_28_gram2024_run : box27686_28_gram2023_left.bind (run row27686Orientation.signs 57 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a65391437692967263525371a341403192a032a0a940974043a797a387a375a392a390a3a2735273a07363725371a341403132a03270a94075a3a073537143717031) = box27686_28_gram2024_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a65391437692967263525371a341403192a032a0a940974043a797a387a375a392a390a3a2735273a07363725371a341403132a03270a94075a3a073537143717031 box27686_28_gram2024_run0_eq (box27686_28_gram2024_run32_eq)

def box27686_28_gram2024 : Tree 12 := .close 57 0x96b898b698739671862176219740914086b961a581a390a39873827321739671a621762132a09740914061a5a6752173a65391437692967263525371a341403192a032a0a940974043a797a387a375a392a390a3a2735273a07363725371a341403132a03270a94075a3a073537143717031
private theorem box27686_28_gram2024_checked : box27686_28_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2023_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2024_run (by decide +kernel)

private def box27686_28_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2023_right.bind (run row27686Orientation.signs 32 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a596a392a390a382732173a073a6539143967263524031a9409740914043a787a392a390a3a27352736372a341403132a03270a94043a790a3a073637153717031))).map Grid.toRows)
private def box27686_28_gram2025_run0 : Option (Grid 12) := box27686_28_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2025_run0_eq : (box27686_28_gram2023_right.bind (run row27686Orientation.signs 32 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a596a392a390a382732173a073a6539143967263524031a9409740914043a787a392a390a3a27352736372a341403132a03270a94043a790a3a073637153717031)) = box27686_28_gram2025_run0 := by decide +kernel

private def box27686_28_gram2025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2025_run0.bind (run row27686Orientation.signs 32 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a5))).map Grid.toRows)
private def box27686_28_gram2025_run32 : Option (Grid 12) := box27686_28_gram2025_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2025_run32_eq : (box27686_28_gram2025_run0.bind (run row27686Orientation.signs 32 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a5)) = box27686_28_gram2025_run32 := by decide +kernel

private def box27686_28_gram2025_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2025_run32.bind (run row27686Orientation.signs 6 0x876287327632869176919761))).map Grid.toRows)
private def box27686_28_gram2025_run64 : Option (Grid 12) := box27686_28_gram2025_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2025_run64_eq : (box27686_28_gram2025_run32.bind (run row27686Orientation.signs 6 0x876287327632869176919761)) = box27686_28_gram2025_run64 := by decide +kernel

private theorem box27686_28_gram2025_run : box27686_28_gram2023_right.bind (run row27686Orientation.signs 70 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a596a392a390a382732173a073a6539143967263524031a9409740914043a787a392a390a3a27352736372a341403132a03270a94043a790a3a073637153717031) = box27686_28_gram2025_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a596a392a390a382732173a073a6539143967263524031a9409740914043a787a392a390a3a27352736372a341403132a03270a94043a790a3a073637153717031 box27686_28_gram2025_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a5 box27686_28_gram2025_run32_eq (box27686_28_gram2025_run64_eq))

def box27686_28_gram2025 : Tree 12 := .close 70 0x876287327632869176919761826186217621974086b963a996b898b661a590a391439671a62186217621914086b943a761a5819398739673a27376926352a341a62192a032a0a940974061a596a392a390a382732173a073a6539143967263524031a9409740914043a787a392a390a3a27352736372a341403132a03270a94043a790a3a073637153717031
private theorem box27686_28_gram2025_checked : box27686_28_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2023_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2025_run (by decide +kernel)

def box27686_28_gram2023 : Tree 12 := .split 11 0xa341a940984043a7a67580a376a275a1a47184719731 3 7 (26836568162469) box27686_28_gram2024 box27686_28_gram2025
private theorem box27686_28_gram2023_checked : box27686_28_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2022_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2023_run box27686_28_gram2023_left_eq box27686_28_gram2023_right_eq box27686_28_gram2024_checked box27686_28_gram2025_checked

private def box27686_28_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2022_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073a6539143769263525371a341a031403192a032a0a94043a797a375a390a3a2735273a07363725371a341403132a0a94084a743a7a273a07375a1a471703132a0))).map Grid.toRows)
private def box27686_28_gram2026_run0 : Option (Grid 12) := box27686_28_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2026_run0_eq : (box27686_28_gram2022_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073a6539143769263525371a341a031403192a032a0a94043a797a375a390a3a2735273a07363725371a341403132a0a94084a743a7a273a07375a1a471703132a0)) = box27686_28_gram2026_run0 := by decide +kernel

private def box27686_28_gram2026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2026_run0.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073))).map Grid.toRows)
private def box27686_28_gram2026_run32 : Option (Grid 12) := box27686_28_gram2026_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2026_run32_eq : (box27686_28_gram2026_run0.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073)) = box27686_28_gram2026_run32 := by decide +kernel

private def box27686_28_gram2026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2026_run32.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a3))).map Grid.toRows)
private def box27686_28_gram2026_run64 : Option (Grid 12) := box27686_28_gram2026_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2026_run64_eq : (box27686_28_gram2026_run32.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a3)) = box27686_28_gram2026_run64 := by decide +kernel

private def box27686_28_gram2026_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2026_run64.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a3))).map Grid.toRows)
private def box27686_28_gram2026_run96 : Option (Grid 12) := box27686_28_gram2026_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2026_run96_eq : (box27686_28_gram2026_run64.bind (run row27686Orientation.signs 32 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a3)) = box27686_28_gram2026_run96 := by decide +kernel

private def box27686_28_gram2026_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2026_run96.bind (run row27686Orientation.signs 14 0x409696a564a5a695a965609490a3a693a673a9536492637260729562))).map Grid.toRows)
private def box27686_28_gram2026_run128 : Option (Grid 12) := box27686_28_gram2026_run128Rows.map Grid.ofRows
private theorem box27686_28_gram2026_run128_eq : (box27686_28_gram2026_run96.bind (run row27686Orientation.signs 14 0x409696a564a5a695a965609490a3a693a673a9536492637260729562)) = box27686_28_gram2026_run128 := by decide +kernel

private theorem box27686_28_gram2026_run : box27686_28_gram2022_right.bind (run row27686Orientation.signs 142 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073a6539143769263525371a341a031403192a032a0a94043a797a375a390a3a2735273a07363725371a341403132a0a94084a743a7a273a07375a1a471703132a0) = box27686_28_gram2026_run128 :=
  run_from_eq row27686Orientation.signs 32 110 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073a6539143769263525371a341a031403192a032a0a94043a797a375a390a3a2735273a07363725371a341403132a0a94084a743a7a273a07375a1a471703132a0 box27686_28_gram2026_run0_eq (run_from_eq row27686Orientation.signs 32 78 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073 box27686_28_gram2026_run32_eq (run_from_eq row27686Orientation.signs 32 46 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a3 box27686_28_gram2026_run64_eq (run_from_eq row27686Orientation.signs 32 14 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a3 box27686_28_gram2026_run96_eq (box27686_28_gram2026_run128_eq))))

def box27686_28_gram2026 : Tree 12 := .close 142 0x409696a564a5a695a965609490a3a693a673a95364926372607295627691648196719571547186b996b898b661a597a392a352739143769295629671a621862192a042a032a0a94098409740914086b943a761a597a375a392a381a390a380a3a2738273217380739143769287a1967184715371a3414231a0314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a07380739143769287a196718471a341a0314031a62192a032a0a9409840974043a761a5a67597a387a392a381a390a380a36473a2732173a073a6539143769263525371a341a031403192a032a0a94043a797a375a390a3a2735273a07363725371a341403132a0a94084a743a7a273a07375a1a471703132a0
private theorem box27686_28_gram2026_checked : box27686_28_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2022_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2026_run (by decide +kernel)

def box27686_28_gram2022 : Tree 12 := .split 24 0xa27332a0a273a341a031403132a043a7a273a34132a043a7a273a073a34143a7a34143a7a34184a743a787a387a1a471 1 7 (-84321838097613) box27686_28_gram2023 box27686_28_gram2026
private theorem box27686_28_gram2022_checked : box27686_28_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2010_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2022_run box27686_28_gram2022_left_eq box27686_28_gram2022_right_eq box27686_28_gram2023_checked box27686_28_gram2026_checked

def box27686_28_gram2010 : Tree 12 := .split 1 0x7031 1 10 (152780222060810) box27686_28_gram2011 box27686_28_gram2022
theorem box27686_28_gram2010_checked : box27686_28_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2009_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2010_run box27686_28_gram2010_left_eq box27686_28_gram2010_right_eq box27686_28_gram2011_checked box27686_28_gram2022_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
