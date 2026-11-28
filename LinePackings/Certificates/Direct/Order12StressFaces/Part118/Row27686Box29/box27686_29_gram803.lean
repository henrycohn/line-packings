module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram802_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031))).map Grid.toRows)
private def box27686_29_gram803_run0 : Option (Grid 12) := box27686_29_gram803_run0Rows.map Grid.ofRows
private theorem box27686_29_gram803_run0_eq : (box27686_29_gram802_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031)) = box27686_29_gram803_run0 := by decide +kernel

private theorem box27686_29_gram803_run : box27686_29_gram802_left.bind (run row27686Orientation.signs 5 0x75a3a0313270a3717031) = box27686_29_gram803_run0 :=
  box27686_29_gram803_run0_eq

private def box27686_29_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram803_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram803_left : Option (Grid 12) := box27686_29_gram803_leftRows.map Grid.ofRows
private theorem box27686_29_gram803_left_eq : splitChild? row27686Orientation.signs box27686_29_gram803_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram803_left := by decide +kernel

private def box27686_29_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram803_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram803_right : Option (Grid 12) := box27686_29_gram803_rightRows.map Grid.ofRows
private theorem box27686_29_gram803_right_eq : splitChild? row27686Orientation.signs box27686_29_gram803_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram803_right := by decide +kernel

private def box27686_29_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram803_left.bind (run row27686Orientation.signs 27 0xa9409840632052736052a47184716451973150314031327087a380a384935273a173a07398539543914375a15471a371537143717031))).map Grid.toRows)
private def box27686_29_gram804_run0 : Option (Grid 12) := box27686_29_gram804_run0Rows.map Grid.ofRows
private theorem box27686_29_gram804_run0_eq : (box27686_29_gram803_left.bind (run row27686Orientation.signs 27 0xa9409840632052736052a47184716451973150314031327087a380a384935273a173a07398539543914375a15471a371537143717031)) = box27686_29_gram804_run0 := by decide +kernel

private theorem box27686_29_gram804_run : box27686_29_gram803_left.bind (run row27686Orientation.signs 27 0xa9409840632052736052a47184716451973150314031327087a380a384935273a173a07398539543914375a15471a371537143717031) = box27686_29_gram804_run0 :=
  box27686_29_gram804_run0_eq

private def box27686_29_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram804_run0 0 0 1 10 (150822657470845) false).map Grid.toRows)
private def box27686_29_gram804_left : Option (Grid 12) := box27686_29_gram804_leftRows.map Grid.ofRows
private theorem box27686_29_gram804_left_eq : splitChild? row27686Orientation.signs box27686_29_gram804_run0 0 0 1 10 (150822657470845) false = box27686_29_gram804_left := by decide +kernel

private def box27686_29_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram804_run0 0 0 1 10 (150822657470845) true).map Grid.toRows)
private def box27686_29_gram804_right : Option (Grid 12) := box27686_29_gram804_rightRows.map Grid.ofRows
private theorem box27686_29_gram804_right_eq : splitChild? row27686Orientation.signs box27686_29_gram804_run0 0 0 1 10 (150822657470845) true = box27686_29_gram804_right := by decide +kernel

private def box27686_29_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram804_left.bind (run row27686Orientation.signs 24 0xa675763296a032a0a940a67590a3a27363526052763287a132a0a940a2735273635232a090a3a273527375a1a471a031))).map Grid.toRows)
private def box27686_29_gram805_run0 : Option (Grid 12) := box27686_29_gram805_run0Rows.map Grid.ofRows
private theorem box27686_29_gram805_run0_eq : (box27686_29_gram804_left.bind (run row27686Orientation.signs 24 0xa675763296a032a0a940a67590a3a27363526052763287a132a0a940a2735273635232a090a3a273527375a1a471a031)) = box27686_29_gram805_run0 := by decide +kernel

private theorem box27686_29_gram805_run : box27686_29_gram804_left.bind (run row27686Orientation.signs 24 0xa675763296a032a0a940a67590a3a27363526052763287a132a0a940a2735273635232a090a3a273527375a1a471a031) = box27686_29_gram805_run0 :=
  box27686_29_gram805_run0_eq

private def box27686_29_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram805_run0 0 0 3 7 (-19732024956193) false).map Grid.toRows)
private def box27686_29_gram805_left : Option (Grid 12) := box27686_29_gram805_leftRows.map Grid.ofRows
private theorem box27686_29_gram805_left_eq : splitChild? row27686Orientation.signs box27686_29_gram805_run0 0 0 3 7 (-19732024956193) false = box27686_29_gram805_left := by decide +kernel

private def box27686_29_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram805_run0 0 0 3 7 (-19732024956193) true).map Grid.toRows)
private def box27686_29_gram805_right : Option (Grid 12) := box27686_29_gram805_rightRows.map Grid.ofRows
private theorem box27686_29_gram805_right_eq : splitChild? row27686Orientation.signs box27686_29_gram805_run0 0 0 3 7 (-19732024956193) true = box27686_29_gram805_right := by decide +kernel

private def box27686_29_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram805_left.bind (run row27686Orientation.signs 32 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a65363527632547163715371a031403132a0a9409740a67587a375a390a3a2735273a0735073a371537143717031))).map Grid.toRows)
private def box27686_29_gram806_run0 : Option (Grid 12) := box27686_29_gram806_run0Rows.map Grid.ofRows
private theorem box27686_29_gram806_run0_eq : (box27686_29_gram805_left.bind (run row27686Orientation.signs 32 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a65363527632547163715371a031403132a0a9409740a67587a375a390a3a2735273a0735073a371537143717031)) = box27686_29_gram806_run0 := by decide +kernel

private def box27686_29_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram806_run0.bind (run row27686Orientation.signs 28 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a5))).map Grid.toRows)
private def box27686_29_gram806_run32 : Option (Grid 12) := box27686_29_gram806_run32Rows.map Grid.ofRows
private theorem box27686_29_gram806_run32_eq : (box27686_29_gram806_run0.bind (run row27686Orientation.signs 28 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a5)) = box27686_29_gram806_run32 := by decide +kernel

private theorem box27686_29_gram806_run : box27686_29_gram805_left.bind (run row27686Orientation.signs 60 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a65363527632547163715371a031403132a0a9409740a67587a375a390a3a2735273a0735073a371537143717031) = box27686_29_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a65363527632547163715371a031403132a0a9409740a67587a375a390a3a2735273a0735073a371537143717031 box27686_29_gram806_run0_eq (box27686_29_gram806_run32_eq)

def box27686_29_gram806 : Tree 12 := .close 60 0x64a0a6906490a9606450961060a996b898b661a5a67590a398739673a653769263526052763263715031862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a65363527632547163715371a031403132a0a9409740a67587a375a390a3a2735273a0735073a371537143717031
private theorem box27686_29_gram806_checked : box27686_29_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram805_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram806_run (by decide +kernel)

private def box27686_29_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram805_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9539562635296b896a392a3a2735273a6536352862192a032a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031))).map Grid.toRows)
private def box27686_29_gram807_run0 : Option (Grid 12) := box27686_29_gram807_run0Rows.map Grid.ofRows
private theorem box27686_29_gram807_run0_eq : (box27686_29_gram805_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9539562635296b896a392a3a2735273a6536352862192a032a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031)) = box27686_29_gram807_run0 := by decide +kernel

private def box27686_29_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram807_run0.bind (run row27686Orientation.signs 15 0x529696a592a3a693a9539562635296b896a392a3a2735273a65363528621))).map Grid.toRows)
private def box27686_29_gram807_run32 : Option (Grid 12) := box27686_29_gram807_run32Rows.map Grid.ofRows
private theorem box27686_29_gram807_run32_eq : (box27686_29_gram807_run0.bind (run row27686Orientation.signs 15 0x529696a592a3a693a9539562635296b896a392a3a2735273a65363528621)) = box27686_29_gram807_run32 := by decide +kernel

private theorem box27686_29_gram807_run : box27686_29_gram805_right.bind (run row27686Orientation.signs 47 0x529696a592a3a693a9539562635296b896a392a3a2735273a6536352862192a032a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031) = box27686_29_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x529696a592a3a693a9539562635296b896a392a3a2735273a6536352862192a032a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031 box27686_29_gram807_run0_eq (box27686_29_gram807_run32_eq)

def box27686_29_gram807 : Tree 12 := .close 47 0x529696a592a3a693a9539562635296b896a392a3a2735273a6536352862192a032a0a94086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1a03132a0a940974087a390a3a27352738173a073a37163717031
private theorem box27686_29_gram807_checked : box27686_29_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram805_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram807_run (by decide +kernel)

def box27686_29_gram805 : Tree 12 := .split 24 0xa675763296a032a0a940a67590a3a27363526052763287a132a0a940a2735273635232a090a3a273527375a1a471a031 3 7 (-19732024956193) box27686_29_gram806 box27686_29_gram807
private theorem box27686_29_gram805_checked : box27686_29_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram804_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram805_run box27686_29_gram805_left_eq box27686_29_gram805_right_eq box27686_29_gram806_checked box27686_29_gram807_checked

private def box27686_29_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram804_right.bind (run row27686Orientation.signs 28 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram808_run0 : Option (Grid 12) := box27686_29_gram808_run0Rows.map Grid.ofRows
private theorem box27686_29_gram808_run0_eq : (box27686_29_gram804_right.bind (run row27686Orientation.signs 28 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031)) = box27686_29_gram808_run0 := by decide +kernel

private theorem box27686_29_gram808_run : box27686_29_gram804_right.bind (run row27686Orientation.signs 28 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031) = box27686_29_gram808_run0 :=
  box27686_29_gram808_run0_eq

def box27686_29_gram808 : Tree 12 := .close 28 0x529696a3527395439562635275a15471a37163715371437196a092a032a0a940a67571a390a3a2735273a173605275a173a1a471a371a031
private theorem box27686_29_gram808_checked : box27686_29_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram804_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram808_run (by decide +kernel)

def box27686_29_gram804 : Tree 12 := .split 27 0xa9409840632052736052a47184716451973150314031327087a380a384935273a173a07398539543914375a15471a371537143717031 1 10 (150822657470845) box27686_29_gram805 box27686_29_gram808
private theorem box27686_29_gram804_checked : box27686_29_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram804_run box27686_29_gram804_left_eq box27686_29_gram804_right_eq box27686_29_gram805_checked box27686_29_gram808_checked

private def box27686_29_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram803_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a953975395629652961061a592a3a2735273a6536352605292a032a0a940954090a350a3a2735273a47154715371a0315031403132a0a9406320321075a3a273a1732173a0739143a471a3715371437170312130))).map Grid.toRows)
private def box27686_29_gram809_run0 : Option (Grid 12) := box27686_29_gram809_run0Rows.map Grid.ofRows
private theorem box27686_29_gram809_run0_eq : (box27686_29_gram803_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a953975395629652961061a592a3a2735273a6536352605292a032a0a940954090a350a3a2735273a47154715371a0315031403132a0a9406320321075a3a273a1732173a0739143a471a3715371437170312130)) = box27686_29_gram809_run0 := by decide +kernel

private def box27686_29_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram809_run0.bind (run row27686Orientation.signs 14 0x52969265957492a3a953975395629652961061a592a3a2735273a653))).map Grid.toRows)
private def box27686_29_gram809_run32 : Option (Grid 12) := box27686_29_gram809_run32Rows.map Grid.ofRows
private theorem box27686_29_gram809_run32_eq : (box27686_29_gram809_run0.bind (run row27686Orientation.signs 14 0x52969265957492a3a953975395629652961061a592a3a2735273a653)) = box27686_29_gram809_run32 := by decide +kernel

private theorem box27686_29_gram809_run : box27686_29_gram803_right.bind (run row27686Orientation.signs 46 0x52969265957492a3a953975395629652961061a592a3a2735273a6536352605292a032a0a940954090a350a3a2735273a47154715371a0315031403132a0a9406320321075a3a273a1732173a0739143a471a3715371437170312130) = box27686_29_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52969265957492a3a953975395629652961061a592a3a2735273a6536352605292a032a0a940954090a350a3a2735273a47154715371a0315031403132a0a9406320321075a3a273a1732173a0739143a471a3715371437170312130 box27686_29_gram809_run0_eq (box27686_29_gram809_run32_eq)

def box27686_29_gram809 : Tree 12 := .close 46 0x52969265957492a3a953975395629652961061a592a3a2735273a6536352605292a032a0a940954090a350a3a2735273a47154715371a0315031403132a0a9406320321075a3a273a1732173a0739143a471a3715371437170312130
private theorem box27686_29_gram809_checked : box27686_29_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram809_run (by decide +kernel)

def box27686_29_gram803 : Tree 12 := .split 5 0x75a3a0313270a3717031 1 7 (-85577842500924) box27686_29_gram804 box27686_29_gram809
theorem box27686_29_gram803_checked : box27686_29_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram802_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram803_run box27686_29_gram803_left_eq box27686_29_gram803_right_eq box27686_29_gram804_checked box27686_29_gram809_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
