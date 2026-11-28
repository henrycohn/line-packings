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
private theorem box27686_28_gram2027_run : box27686_28_gram2009_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2009_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2009_right

private def box27686_28_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2009_right 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2027_left : Option (Grid 12) := box27686_28_gram2027_leftRows.map Grid.ofRows
private theorem box27686_28_gram2027_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2009_right 0 0 1 10 (152780222060810) false = box27686_28_gram2027_left := by decide +kernel

private def box27686_28_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2009_right 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2027_right : Option (Grid 12) := box27686_28_gram2027_rightRows.map Grid.ofRows
private theorem box27686_28_gram2027_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2009_right 0 0 1 10 (152780222060810) true = box27686_28_gram2027_right := by decide +kernel

private theorem box27686_28_gram2028_run : box27686_28_gram2027_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2027_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2027_left

private def box27686_28_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2027_left 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2028_left : Option (Grid 12) := box27686_28_gram2028_leftRows.map Grid.ofRows
private theorem box27686_28_gram2028_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2027_left 0 0 1 7 (-84321838097613) false = box27686_28_gram2028_left := by decide +kernel

private def box27686_28_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2027_left 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2028_right : Option (Grid 12) := box27686_28_gram2028_rightRows.map Grid.ofRows
private theorem box27686_28_gram2028_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2027_left 0 0 1 7 (-84321838097613) true = box27686_28_gram2028_right := by decide +kernel

private def box27686_28_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2028_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_28_gram2029_run0 : Option (Grid 12) := box27686_28_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2029_run0_eq : (box27686_28_gram2028_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031)) = box27686_28_gram2029_run0 := by decide +kernel

private theorem box27686_28_gram2029_run : box27686_28_gram2028_left.bind (run row27686Orientation.signs 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031) = box27686_28_gram2029_run0 :=
  box27686_28_gram2029_run0_eq

private def box27686_28_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2029_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2029_left : Option (Grid 12) := box27686_28_gram2029_leftRows.map Grid.ofRows
private theorem box27686_28_gram2029_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2029_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2029_left := by decide +kernel

private def box27686_28_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2029_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2029_right : Option (Grid 12) := box27686_28_gram2029_rightRows.map Grid.ofRows
private theorem box27686_28_gram2029_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2029_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2029_right := by decide +kernel

private def box27686_28_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2029_left.bind (run row27686Orientation.signs 7 0x63723270a9409143537143717031))).map Grid.toRows)
private def box27686_28_gram2030_run0 : Option (Grid 12) := box27686_28_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2030_run0_eq : (box27686_28_gram2029_left.bind (run row27686Orientation.signs 7 0x63723270a9409143537143717031)) = box27686_28_gram2030_run0 := by decide +kernel

private theorem box27686_28_gram2030_run : box27686_28_gram2029_left.bind (run row27686Orientation.signs 7 0x63723270a9409143537143717031) = box27686_28_gram2030_run0 :=
  box27686_28_gram2030_run0_eq

private def box27686_28_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2030_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2030_left : Option (Grid 12) := box27686_28_gram2030_leftRows.map Grid.ofRows
private theorem box27686_28_gram2030_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2030_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2030_left := by decide +kernel

private def box27686_28_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2030_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2030_right : Option (Grid 12) := box27686_28_gram2030_rightRows.map Grid.ofRows
private theorem box27686_28_gram2030_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2030_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2030_right := by decide +kernel

private def box27686_28_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2030_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a381939873827363528261a6218621a9409740914086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a341a94097409140a67597a387a35273a07375a1a471a341))).map Grid.toRows)
private def box27686_28_gram2031_run0 : Option (Grid 12) := box27686_28_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2031_run0_eq : (box27686_28_gram2030_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a381939873827363528261a6218621a9409740914086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a341a94097409140a67597a387a35273a07375a1a471a341)) = box27686_28_gram2031_run0 := by decide +kernel

private def box27686_28_gram2031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2031_run0.bind (run row27686Orientation.signs 12 0x862186b996b861a598a396a381939873827363528261a621))).map Grid.toRows)
private def box27686_28_gram2031_run32 : Option (Grid 12) := box27686_28_gram2031_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2031_run32_eq : (box27686_28_gram2031_run0.bind (run row27686Orientation.signs 12 0x862186b996b861a598a396a381939873827363528261a621)) = box27686_28_gram2031_run32 := by decide +kernel

private theorem box27686_28_gram2031_run : box27686_28_gram2030_left.bind (run row27686Orientation.signs 44 0x862186b996b861a598a396a381939873827363528261a6218621a9409740914086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a341a94097409140a67597a387a35273a07375a1a471a341) = box27686_28_gram2031_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b861a598a396a381939873827363528261a6218621a9409740914086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a341a94097409140a67597a387a35273a07375a1a471a341 box27686_28_gram2031_run0_eq (box27686_28_gram2031_run32_eq)

def box27686_28_gram2031 : Tree 12 := .close 44 0x862186b996b861a598a396a381939873827363528261a6218621a9409740914086b961a587a396a390a38193a9839873a273827352732173a073a65363525371a341a94097409140a67597a387a35273a07375a1a471a341
private theorem box27686_28_gram2031_checked : box27686_28_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2030_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2031_run (by decide +kernel)

private def box27686_28_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2030_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a2738273914363529671a3414031a621a9409740914043a761a587a390a3a27352732173a653765363525371a3414031a94043a7a6755273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2032_run0 : Option (Grid 12) := box27686_28_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2032_run0_eq : (box27686_28_gram2030_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a2738273914363529671a3414031a621a9409740914043a761a587a390a3a27352732173a653765363525371a3414031a94043a7a6755273a07375a1a471a051a341)) = box27686_28_gram2032_run0 := by decide +kernel

private def box27686_28_gram2032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2032_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a273))).map Grid.toRows)
private def box27686_28_gram2032_run32 : Option (Grid 12) := box27686_28_gram2032_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2032_run32_eq : (box27686_28_gram2032_run0.bind (run row27686Orientation.signs 18 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a273)) = box27686_28_gram2032_run32 := by decide +kernel

private theorem box27686_28_gram2032_run : box27686_28_gram2030_right.bind (run row27686Orientation.signs 50 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a2738273914363529671a3414031a621a9409740914043a761a587a390a3a27352732173a653765363525371a3414031a94043a7a6755273a07375a1a471a051a341) = box27686_28_gram2032_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a2738273914363529671a3414031a621a9409740914043a761a587a390a3a27352732173a653765363525371a3414031a94043a7a6755273a07375a1a471a051a341 box27686_28_gram2032_run0_eq (box27686_28_gram2032_run32_eq)

def box27686_28_gram2032 : Tree 12 := .close 50 0x862186b996b898b661a59671a621862176219740914086b961a596a390a381939873a2738273914363529671a3414031a621a9409740914043a761a587a390a3a27352732173a653765363525371a3414031a94043a7a6755273a07375a1a471a051a341
private theorem box27686_28_gram2032_checked : box27686_28_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2030_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2032_run (by decide +kernel)

def box27686_28_gram2030 : Tree 12 := .split 7 0x63723270a9409143537143717031 1 10 (147143773887987) box27686_28_gram2031 box27686_28_gram2032
private theorem box27686_28_gram2030_checked : box27686_28_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2029_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2030_run box27686_28_gram2030_left_eq box27686_28_gram2030_right_eq box27686_28_gram2031_checked box27686_28_gram2032_checked

private def box27686_28_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2029_right.bind (run row27686Orientation.signs 16 0x32a0a9402173a0739073a3414031327097409143637263715371437170313270))).map Grid.toRows)
private def box27686_28_gram2033_run0 : Option (Grid 12) := box27686_28_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2033_run0_eq : (box27686_28_gram2029_right.bind (run row27686Orientation.signs 16 0x32a0a9402173a0739073a3414031327097409143637263715371437170313270)) = box27686_28_gram2033_run0 := by decide +kernel

private theorem box27686_28_gram2033_run : box27686_28_gram2029_right.bind (run row27686Orientation.signs 16 0x32a0a9402173a0739073a3414031327097409143637263715371437170313270) = box27686_28_gram2033_run0 :=
  box27686_28_gram2033_run0_eq

private def box27686_28_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2033_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2033_left : Option (Grid 12) := box27686_28_gram2033_leftRows.map Grid.ofRows
private theorem box27686_28_gram2033_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2033_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2033_left := by decide +kernel

private def box27686_28_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2033_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2033_right : Option (Grid 12) := box27686_28_gram2033_rightRows.map Grid.ofRows
private theorem box27686_28_gram2033_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2033_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2033_right := by decide +kernel

private def box27686_28_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2033_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a36352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a2738273a65363525371a341a9409140a67587a3527375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2034_run0 : Option (Grid 12) := box27686_28_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2034_run0_eq : (box27686_28_gram2033_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a36352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a2738273a65363525371a341a9409140a67587a3527375a1a471a051a341)) = box27686_28_gram2034_run0 := by decide +kernel

private def box27686_28_gram2034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2034_run0.bind (run row27686Orientation.signs 3 0x93a898b698a3))).map Grid.toRows)
private def box27686_28_gram2034_run32 : Option (Grid 12) := box27686_28_gram2034_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2034_run32_eq : (box27686_28_gram2034_run0.bind (run row27686Orientation.signs 3 0x93a898b698a3)) = box27686_28_gram2034_run32 := by decide +kernel

private theorem box27686_28_gram2034_run : box27686_28_gram2033_left.bind (run row27686Orientation.signs 35 0x93a898b698a396a36352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a2738273a65363525371a341a9409140a67587a3527375a1a471a051a341) = box27686_28_gram2034_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a898b698a396a36352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a2738273a65363525371a341a9409140a67587a3527375a1a471a051a341 box27686_28_gram2034_run0_eq (box27686_28_gram2034_run32_eq)

def box27686_28_gram2034 : Tree 12 := .close 35 0x93a898b698a396a36352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a2738273a65363525371a341a9409140a67587a3527375a1a471a051a341
private theorem box27686_28_gram2034_checked : box27686_28_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2033_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2034_run (by decide +kernel)

private def box27686_28_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2033_right.bind (run row27686Orientation.signs 32 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740914086b943a761a587a396a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2035_run0 : Option (Grid 12) := box27686_28_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2035_run0_eq : (box27686_28_gram2033_right.bind (run row27686Orientation.signs 32 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740914086b943a761a587a396a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341)) = box27686_28_gram2035_run0 := by decide +kernel

private def box27686_28_gram2035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2035_run0.bind (run row27686Orientation.signs 32 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740))).map Grid.toRows)
private def box27686_28_gram2035_run32 : Option (Grid 12) := box27686_28_gram2035_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2035_run32_eq : (box27686_28_gram2035_run0.bind (run row27686Orientation.signs 32 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740)) = box27686_28_gram2035_run32 := by decide +kernel

private def box27686_28_gram2035_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2035_run32.bind (run row27686Orientation.signs 3 0x876287327632))).map Grid.toRows)
private def box27686_28_gram2035_run64 : Option (Grid 12) := box27686_28_gram2035_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2035_run64_eq : (box27686_28_gram2035_run32.bind (run row27686Orientation.signs 3 0x876287327632)) = box27686_28_gram2035_run64 := by decide +kernel

private theorem box27686_28_gram2035_run : box27686_28_gram2033_right.bind (run row27686Orientation.signs 67 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740914086b943a761a587a396a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341) = box27686_28_gram2035_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740914086b943a761a587a396a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341 box27686_28_gram2035_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740 box27686_28_gram2035_run32_eq (box27686_28_gram2035_run64_eq))

def box27686_28_gram2035 : Tree 12 := .close 67 0x876287327632869176919671976182618621762132a09740914086b963a996b861a596a390a38193a98398738273a073914376926352a3414031a621862192a032a0a9409740914086b943a761a587a396a390a38193a9839873a2738273a65363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_28_gram2035_checked : box27686_28_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2033_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2035_run (by decide +kernel)

def box27686_28_gram2033 : Tree 12 := .split 16 0x32a0a9402173a0739073a3414031327097409143637263715371437170313270 1 10 (147143773887987) box27686_28_gram2034 box27686_28_gram2035
private theorem box27686_28_gram2033_checked : box27686_28_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2029_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2033_run box27686_28_gram2033_left_eq box27686_28_gram2033_right_eq box27686_28_gram2034_checked box27686_28_gram2035_checked

def box27686_28_gram2029 : Tree 12 := .split 15 0x984084a787a380a3a073a051a3414031507375a1a4716371437197317031 3 7 (38598383364183) box27686_28_gram2030 box27686_28_gram2033
private theorem box27686_28_gram2029_checked : box27686_28_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2028_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2029_run box27686_28_gram2029_left_eq box27686_28_gram2029_right_eq box27686_28_gram2030_checked box27686_28_gram2033_checked

private def box27686_28_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2028_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2036_run0 : Option (Grid 12) := box27686_28_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2036_run0_eq : (box27686_28_gram2028_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a387a175a1a471a3717031)) = box27686_28_gram2036_run0 := by decide +kernel

private theorem box27686_28_gram2036_run : box27686_28_gram2028_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a387a175a1a471a3717031) = box27686_28_gram2036_run0 :=
  box27686_28_gram2036_run0_eq

private def box27686_28_gram2036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2036_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2036_left : Option (Grid 12) := box27686_28_gram2036_leftRows.map Grid.ofRows
private theorem box27686_28_gram2036_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2036_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2036_left := by decide +kernel

private def box27686_28_gram2036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2036_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2036_right : Option (Grid 12) := box27686_28_gram2036_rightRows.map Grid.ofRows
private theorem box27686_28_gram2036_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2036_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2036_right := by decide +kernel

private def box27686_28_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2036_left.bind (run row27686Orientation.signs 32 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a3914376924031a62192a0a9409840974043a761a592a390a38493a2732173a0738073a6536352a341973140313270a94087a35273a0739143904363725371437170313270))).map Grid.toRows)
private def box27686_28_gram2037_run0 : Option (Grid 12) := box27686_28_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2037_run0_eq : (box27686_28_gram2036_left.bind (run row27686Orientation.signs 32 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a3914376924031a62192a0a9409840974043a761a592a390a38493a2732173a0738073a6536352a341973140313270a94087a35273a0739143904363725371437170313270)) = box27686_28_gram2037_run0 := by decide +kernel

private def box27686_28_gram2037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2037_run0.bind (run row27686Orientation.signs 30 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a391437692))).map Grid.toRows)
private def box27686_28_gram2037_run32 : Option (Grid 12) := box27686_28_gram2037_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2037_run32_eq : (box27686_28_gram2037_run0.bind (run row27686Orientation.signs 30 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a391437692)) = box27686_28_gram2037_run32 := by decide +kernel

private theorem box27686_28_gram2037_run : box27686_28_gram2036_left.bind (run row27686Orientation.signs 62 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a3914376924031a62192a0a9409840974043a761a592a390a38493a2732173a0738073a6536352a341973140313270a94087a35273a0739143904363725371437170313270) = box27686_28_gram2037_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a3914376924031a62192a0a9409840974043a761a592a390a38493a2732173a0738073a6536352a341973140313270a94087a35273a0739143904363725371437170313270 box27686_28_gram2037_run0_eq (box27686_28_gram2037_run32_eq)

def box27686_28_gram2037 : Tree 12 := .close 62 0x869186b996b898b69671862186b996b898b661a59671a6218621762186b961a581939873827396719731a62176219740914061a587a390a3914376924031a62192a0a9409840974043a761a592a390a38493a2732173a0738073a6536352a341973140313270a94087a35273a0739143904363725371437170313270
private theorem box27686_28_gram2037_checked : box27686_28_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2036_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2037_run (by decide +kernel)

private def box27686_28_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2036_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a34031a621914043a761a5a2739143904376a2a34197314031a62143a761a5a2732173a6536352a341327098408493527380739143904363725371437170313270))).map Grid.toRows)
private def box27686_28_gram2038_run0 : Option (Grid 12) := box27686_28_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2038_run0_eq : (box27686_28_gram2036_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a34031a621914043a761a5a2739143904376a2a34197314031a62143a761a5a2732173a6536352a341327098408493527380739143904363725371437170313270)) = box27686_28_gram2038_run0 := by decide +kernel

private def box27686_28_gram2038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2038_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a3))).map Grid.toRows)
private def box27686_28_gram2038_run32 : Option (Grid 12) := box27686_28_gram2038_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2038_run32_eq : (box27686_28_gram2038_run0.bind (run row27686Orientation.signs 26 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a3)) = box27686_28_gram2038_run32 := by decide +kernel

private theorem box27686_28_gram2038_run : box27686_28_gram2036_right.bind (run row27686Orientation.signs 58 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a34031a621914043a761a5a2739143904376a2a34197314031a62143a761a5a2732173a6536352a341327098408493527380739143904363725371437170313270) = box27686_28_gram2038_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a34031a621914043a761a5a2739143904376a2a34197314031a62143a761a5a2732173a6536352a341327098408493527380739143904363725371437170313270 box27686_28_gram2038_run0_eq (box27686_28_gram2038_run32_eq)

def box27686_28_gram2038 : Tree 12 := .close 58 0x63b996b8b39898b68621632186b996b898b661a59671a6218621762186b961a581939873827396719731a6217621974061a587a34031a621914043a761a5a2739143904376a2a34197314031a62143a761a5a2732173a6536352a341327098408493527380739143904363725371437170313270
private theorem box27686_28_gram2038_checked : box27686_28_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2036_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2038_run (by decide +kernel)

def box27686_28_gram2036 : Tree 12 := .split 12 0x403198408073847184a743a787a387a175a1a471a3717031 3 7 (38598383364183) box27686_28_gram2037 box27686_28_gram2038
private theorem box27686_28_gram2036_checked : box27686_28_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2028_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2036_run box27686_28_gram2036_left_eq box27686_28_gram2036_right_eq box27686_28_gram2037_checked box27686_28_gram2038_checked

def box27686_28_gram2028 : Tree 12 := .split 0 0x0 1 7 (-84321838097613) box27686_28_gram2029 box27686_28_gram2036
private theorem box27686_28_gram2028_checked : box27686_28_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2027_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2028_run box27686_28_gram2028_left_eq box27686_28_gram2028_right_eq box27686_28_gram2029_checked box27686_28_gram2036_checked

private def box27686_28_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2027_right.bind (run row27686Orientation.signs 7 0x914343a787a387a1a34143a7a471))).map Grid.toRows)
private def box27686_28_gram2039_run0 : Option (Grid 12) := box27686_28_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2039_run0_eq : (box27686_28_gram2027_right.bind (run row27686Orientation.signs 7 0x914343a787a387a1a34143a7a471)) = box27686_28_gram2039_run0 := by decide +kernel

private theorem box27686_28_gram2039_run : box27686_28_gram2027_right.bind (run row27686Orientation.signs 7 0x914343a787a387a1a34143a7a471) = box27686_28_gram2039_run0 :=
  box27686_28_gram2039_run0_eq

private def box27686_28_gram2039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2039_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2039_left : Option (Grid 12) := box27686_28_gram2039_leftRows.map Grid.ofRows
private theorem box27686_28_gram2039_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2039_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2039_left := by decide +kernel

private def box27686_28_gram2039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2039_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2039_right : Option (Grid 12) := box27686_28_gram2039_rightRows.map Grid.ofRows
private theorem box27686_28_gram2039_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2039_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2039_right := by decide +kernel

private def box27686_28_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2039_left.bind (run row27686Orientation.signs 14 0xa34176a253714031984084a7a675a273807375a1a471637197417031))).map Grid.toRows)
private def box27686_28_gram2040_run0 : Option (Grid 12) := box27686_28_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2040_run0_eq : (box27686_28_gram2039_left.bind (run row27686Orientation.signs 14 0xa34176a253714031984084a7a675a273807375a1a471637197417031)) = box27686_28_gram2040_run0 := by decide +kernel

private theorem box27686_28_gram2040_run : box27686_28_gram2039_left.bind (run row27686Orientation.signs 14 0xa34176a253714031984084a7a675a273807375a1a471637197417031) = box27686_28_gram2040_run0 :=
  box27686_28_gram2040_run0_eq

private def box27686_28_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2040_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2040_left : Option (Grid 12) := box27686_28_gram2040_leftRows.map Grid.ofRows
private theorem box27686_28_gram2040_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2040_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2040_left := by decide +kernel

private def box27686_28_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2040_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2040_right : Option (Grid 12) := box27686_28_gram2040_rightRows.map Grid.ofRows
private theorem box27686_28_gram2040_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2040_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2040_right := by decide +kernel

private def box27686_28_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2040_left.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a392a390a3a273827352732173a073a653914396726352a341403132a0a940974043a787a392a390a3a2735273a0736372a341403132a03270a94043a7a0737031))).map Grid.toRows)
private def box27686_28_gram2041_run0 : Option (Grid 12) := box27686_28_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2041_run0_eq : (box27686_28_gram2040_left.bind (run row27686Orientation.signs 32 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a392a390a3a273827352732173a073a653914396726352a341403132a0a940974043a787a392a390a3a2735273a0736372a341403132a03270a94043a7a0737031)) = box27686_28_gram2041_run0 := by decide +kernel

private def box27686_28_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2041_run0.bind (run row27686Orientation.signs 31 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a3))).map Grid.toRows)
private def box27686_28_gram2041_run32 : Option (Grid 12) := box27686_28_gram2041_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2041_run32_eq : (box27686_28_gram2041_run0.bind (run row27686Orientation.signs 31 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a3)) = box27686_28_gram2041_run32 := by decide +kernel

private theorem box27686_28_gram2041_run : box27686_28_gram2040_left.bind (run row27686Orientation.signs 63 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a392a390a3a273827352732173a073a653914396726352a341403132a0a940974043a787a392a390a3a2735273a0736372a341403132a03270a94043a7a0737031) = box27686_28_gram2041_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a392a390a3a273827352732173a073a653914396726352a341403132a0a940974043a787a392a390a3a2735273a0736372a341403132a03270a94043a7a0737031 box27686_28_gram2041_run0_eq (box27686_28_gram2041_run32_eq)

def box27686_28_gram2041 : Tree 12 := .close 63 0x9762769196719761926196b898b661a59671a621862176219740914086b961a590a381939873967376926352a62192a032a0a9409740914061a587a396a392a390a3a273827352732173a073a653914396726352a341403132a0a940974043a787a392a390a3a2735273a0736372a341403132a03270a94043a7a0737031
private theorem box27686_28_gram2041_checked : box27686_28_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2040_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2041_run (by decide +kernel)

private def box27686_28_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2040_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a621974061a587a396a390a3a073a65396726352a3414031a9409740914043a792a390a3a2738273527321736372a341403132a03270a94043a787a3a073637153717031))).map Grid.toRows)
private def box27686_28_gram2042_run0 : Option (Grid 12) := box27686_28_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2042_run0_eq : (box27686_28_gram2040_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a621974061a587a396a390a3a073a65396726352a3414031a9409740914043a792a390a3a2738273527321736372a341403132a03270a94043a787a3a073637153717031)) = box27686_28_gram2042_run0 := by decide +kernel

private def box27686_28_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2042_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a6219740))).map Grid.toRows)
private def box27686_28_gram2042_run32 : Option (Grid 12) := box27686_28_gram2042_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2042_run32_eq : (box27686_28_gram2042_run0.bind (run row27686Orientation.signs 19 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a6219740)) = box27686_28_gram2042_run32 := by decide +kernel

private theorem box27686_28_gram2042_run : box27686_28_gram2040_right.bind (run row27686Orientation.signs 51 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a621974061a587a396a390a3a073a65396726352a3414031a9409740914043a792a390a3a2738273527321736372a341403132a03270a94043a787a3a073637153717031) = box27686_28_gram2042_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a621974061a587a396a390a3a073a65396726352a3414031a9409740914043a792a390a3a2738273527321736372a341403132a03270a94043a787a3a073637153717031 box27686_28_gram2042_run0_eq (box27686_28_gram2042_run32_eq)

def box27686_28_gram2042 : Tree 12 := .close 51 0x98b696718621762186b996b861a59671a6218621762186b961a58193987391437692a621974061a587a396a390a3a073a65396726352a3414031a9409740914043a792a390a3a2738273527321736372a341403132a03270a94043a787a3a073637153717031
private theorem box27686_28_gram2042_checked : box27686_28_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2040_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2042_run (by decide +kernel)

def box27686_28_gram2040 : Tree 12 := .split 14 0xa34176a253714031984084a7a675a273807375a1a471637197417031 3 7 (38598383364183) box27686_28_gram2041 box27686_28_gram2042
private theorem box27686_28_gram2040_checked : box27686_28_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2039_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2040_run box27686_28_gram2040_left_eq box27686_28_gram2040_right_eq box27686_28_gram2041_checked box27686_28_gram2042_checked

private def box27686_28_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2039_right.bind (run row27686Orientation.signs 27 0xa3414031a94043a790a3a3414031a94043a79043a051a3415031984084a743a75371a341403143a7a675a0738073507375a1a4717031))).map Grid.toRows)
private def box27686_28_gram2043_run0 : Option (Grid 12) := box27686_28_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2043_run0_eq : (box27686_28_gram2039_right.bind (run row27686Orientation.signs 27 0xa3414031a94043a790a3a3414031a94043a79043a051a3415031984084a743a75371a341403143a7a675a0738073507375a1a4717031)) = box27686_28_gram2043_run0 := by decide +kernel

private theorem box27686_28_gram2043_run : box27686_28_gram2039_right.bind (run row27686Orientation.signs 27 0xa3414031a94043a790a3a3414031a94043a79043a051a3415031984084a743a75371a341403143a7a675a0738073507375a1a4717031) = box27686_28_gram2043_run0 :=
  box27686_28_gram2043_run0_eq

private def box27686_28_gram2043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2043_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram2043_left : Option (Grid 12) := box27686_28_gram2043_leftRows.map Grid.ofRows
private theorem box27686_28_gram2043_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2043_run0 0 0 3 7 (38598383364183) false = box27686_28_gram2043_left := by decide +kernel

private def box27686_28_gram2043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2043_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram2043_right : Option (Grid 12) := box27686_28_gram2043_rightRows.map Grid.ofRows
private theorem box27686_28_gram2043_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2043_run0 0 0 3 7 (38598383364183) true = box27686_28_gram2043_right := by decide +kernel

private def box27686_28_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2043_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a598738273217396714031a621762132a0974043a761a587a3a27381732173a073a653914376926352a341973192a03270914043a787a392a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_28_gram2044_run0 : Option (Grid 12) := box27686_28_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2044_run0_eq : (box27686_28_gram2043_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a598738273217396714031a621762132a0974043a761a587a3a27381732173a073a653914376926352a341973192a03270914043a787a392a3a2735273a0736372537170313270)) = box27686_28_gram2044_run0 := by decide +kernel

private def box27686_28_gram2044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2044_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719731862176219740914086b961a5987382732173))).map Grid.toRows)
private def box27686_28_gram2044_run32 : Option (Grid 12) := box27686_28_gram2044_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2044_run32_eq : (box27686_28_gram2044_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719731862176219740914086b961a5987382732173)) = box27686_28_gram2044_run32 := by decide +kernel

private theorem box27686_28_gram2044_run : box27686_28_gram2043_left.bind (run row27686Orientation.signs 46 0x96b898b6987396719731862176219740914086b961a598738273217396714031a621762132a0974043a761a587a3a27381732173a073a653914376926352a341973192a03270914043a787a392a3a2735273a0736372537170313270) = box27686_28_gram2044_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b6987396719731862176219740914086b961a598738273217396714031a621762132a0974043a761a587a3a27381732173a073a653914376926352a341973192a03270914043a787a392a3a2735273a0736372537170313270 box27686_28_gram2044_run0_eq (box27686_28_gram2044_run32_eq)

def box27686_28_gram2044 : Tree 12 := .close 46 0x96b898b6987396719731862176219740914086b961a598738273217396714031a621762132a0974043a761a587a3a27381732173a073a653914376926352a341973192a03270914043a787a392a3a2735273a0736372537170313270
private theorem box27686_28_gram2044_checked : box27686_28_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2043_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2044_run (by decide +kernel)

private def box27686_28_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2043_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a3a27352732173a073a6539143904376926352a051a3415031403192a032a03270a94043a797a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_28_gram2045_run0 : Option (Grid 12) := box27686_28_gram2045_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2045_run0_eq : (box27686_28_gram2043_right.bind (run row27686Orientation.signs 32 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a3a27352732173a073a6539143904376926352a051a3415031403192a032a03270a94043a797a392a390a3a2735273a0736372537170313270)) = box27686_28_gram2045_run0 := by decide +kernel

private def box27686_28_gram2045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2045_run0.bind (run row27686Orientation.signs 31 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a94097409140))).map Grid.toRows)
private def box27686_28_gram2045_run32 : Option (Grid 12) := box27686_28_gram2045_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2045_run32_eq : (box27686_28_gram2045_run0.bind (run row27686Orientation.signs 31 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a94097409140)) = box27686_28_gram2045_run32 := by decide +kernel

private theorem box27686_28_gram2045_run : box27686_28_gram2043_right.bind (run row27686Orientation.signs 63 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a3a27352732173a073a6539143904376926352a051a3415031403192a032a03270a94043a797a392a390a3a2735273a0736372537170313270) = box27686_28_gram2045_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a3a27352732173a073a6539143904376926352a051a3415031403192a032a03270a94043a797a392a390a3a2735273a0736372537170313270 box27686_28_gram2045_run0_eq (box27686_28_gram2045_run32_eq)

def box27686_28_gram2045 : Tree 12 := .close 63 0x86b996b898b6987396719731862176219740914086b961a587a381939873827391439043965296719571a34197314031a621762192a032a0a9409740914043a761a587a392a3a27352732173a073a6539143904376926352a051a3415031403192a032a03270a94043a797a392a390a3a2735273a0736372537170313270
private theorem box27686_28_gram2045_checked : box27686_28_gram2045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2043_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2045_run (by decide +kernel)

def box27686_28_gram2043 : Tree 12 := .split 27 0xa3414031a94043a790a3a3414031a94043a79043a051a3415031984084a743a75371a341403143a7a675a0738073507375a1a4717031 3 7 (38598383364183) box27686_28_gram2044 box27686_28_gram2045
private theorem box27686_28_gram2043_checked : box27686_28_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2039_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2043_run box27686_28_gram2043_left_eq box27686_28_gram2043_right_eq box27686_28_gram2044_checked box27686_28_gram2045_checked

def box27686_28_gram2039 : Tree 12 := .split 7 0x914343a787a387a1a34143a7a471 1 7 (-84321838097613) box27686_28_gram2040 box27686_28_gram2043
private theorem box27686_28_gram2039_checked : box27686_28_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2027_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2039_run box27686_28_gram2039_left_eq box27686_28_gram2039_right_eq box27686_28_gram2040_checked box27686_28_gram2043_checked

def box27686_28_gram2027 : Tree 12 := .split 0 0x0 1 10 (152780222060810) box27686_28_gram2028 box27686_28_gram2039
theorem box27686_28_gram2027_checked : box27686_28_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2009_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2027_run box27686_28_gram2027_left_eq box27686_28_gram2027_right_eq box27686_28_gram2028_checked box27686_28_gram2039_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
