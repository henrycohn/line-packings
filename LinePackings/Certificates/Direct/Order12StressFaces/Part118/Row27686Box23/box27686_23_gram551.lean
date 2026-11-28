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
private theorem box27686_23_gram551_run : box27686_23_gram533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram533_right

private def box27686_23_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram533_right 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram551_left : Option (Grid 12) := box27686_23_gram551_leftRows.map Grid.ofRows
private theorem box27686_23_gram551_left_eq : splitChild? row27686Orientation.signs box27686_23_gram533_right 0 0 1 7 (-82972851789727) false = box27686_23_gram551_left := by decide +kernel

private def box27686_23_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram533_right 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram551_right : Option (Grid 12) := box27686_23_gram551_rightRows.map Grid.ofRows
private theorem box27686_23_gram551_right_eq : splitChild? row27686Orientation.signs box27686_23_gram533_right 0 0 1 7 (-82972851789727) true = box27686_23_gram551_right := by decide +kernel

private def box27686_23_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram551_left.bind (run row27686Orientation.signs 7 0x9831403132709143537143717031))).map Grid.toRows)
private def box27686_23_gram552_run0 : Option (Grid 12) := box27686_23_gram552_run0Rows.map Grid.ofRows
private theorem box27686_23_gram552_run0_eq : (box27686_23_gram551_left.bind (run row27686Orientation.signs 7 0x9831403132709143537143717031)) = box27686_23_gram552_run0 := by decide +kernel

private theorem box27686_23_gram552_run : box27686_23_gram551_left.bind (run row27686Orientation.signs 7 0x9831403132709143537143717031) = box27686_23_gram552_run0 :=
  box27686_23_gram552_run0_eq

private def box27686_23_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram552_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram552_left : Option (Grid 12) := box27686_23_gram552_leftRows.map Grid.ofRows
private theorem box27686_23_gram552_left_eq : splitChild? row27686Orientation.signs box27686_23_gram552_run0 0 0 1 10 (128517674419536) false = box27686_23_gram552_left := by decide +kernel

private def box27686_23_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram552_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram552_right : Option (Grid 12) := box27686_23_gram552_rightRows.map Grid.ofRows
private theorem box27686_23_gram552_right_eq : splitChild? row27686Orientation.signs box27686_23_gram552_run0 0 0 1 10 (128517674419536) true = box27686_23_gram552_right := by decide +kernel

private def box27686_23_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram552_left.bind (run row27686Orientation.signs 28 0x817384718741817384936473635297415031a94098409140632052738073605284715471537187a384935273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram553_run0 : Option (Grid 12) := box27686_23_gram553_run0Rows.map Grid.ofRows
private theorem box27686_23_gram553_run0_eq : (box27686_23_gram552_left.bind (run row27686Orientation.signs 28 0x817384718741817384936473635297415031a94098409140632052738073605284715471537187a384935273a073507387a175a1a471a371)) = box27686_23_gram553_run0 := by decide +kernel

private theorem box27686_23_gram553_run : box27686_23_gram552_left.bind (run row27686Orientation.signs 28 0x817384718741817384936473635297415031a94098409140632052738073605284715471537187a384935273a073507387a175a1a471a371) = box27686_23_gram553_run0 :=
  box27686_23_gram553_run0_eq

private def box27686_23_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram553_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram553_left : Option (Grid 12) := box27686_23_gram553_leftRows.map Grid.ofRows
private theorem box27686_23_gram553_left_eq : splitChild? row27686Orientation.signs box27686_23_gram553_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram553_left := by decide +kernel

private def box27686_23_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram553_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram553_right : Option (Grid 12) := box27686_23_gram553_rightRows.map Grid.ofRows
private theorem box27686_23_gram553_right_eq : splitChild? row27686Orientation.signs box27686_23_gram553_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram553_right := by decide +kernel

private def box27686_23_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram553_left.bind (run row27686Orientation.signs 32 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a2738273527381732173a653635296a186213270a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a65363527632a37153714371874170313270))).map Grid.toRows)
private def box27686_23_gram554_run0 : Option (Grid 12) := box27686_23_gram554_run0Rows.map Grid.ofRows
private theorem box27686_23_gram554_run0_eq : (box27686_23_gram553_left.bind (run row27686Orientation.signs 32 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a2738273527381732173a653635296a186213270a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a65363527632a37153714371874170313270)) = box27686_23_gram554_run0 := by decide +kernel

private def box27686_23_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram554_run0.bind (run row27686Orientation.signs 30 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a27382735273))).map Grid.toRows)
private def box27686_23_gram554_run32 : Option (Grid 12) := box27686_23_gram554_run32Rows.map Grid.ofRows
private theorem box27686_23_gram554_run32_eq : (box27686_23_gram554_run0.bind (run row27686Orientation.signs 30 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a27382735273)) = box27686_23_gram554_run32 := by decide +kernel

private theorem box27686_23_gram554_run : box27686_23_gram553_left.bind (run row27686Orientation.signs 62 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a2738273527381732173a653635296a186213270a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a65363527632a37153714371874170313270) = box27686_23_gram554_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a2738273527381732173a653635296a186213270a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a65363527632a37153714371874170313270 box27686_23_gram554_run0_eq (box27686_23_gram554_run32_eq)

def box27686_23_gram554 : Tree 12 := .close 62 0x765476936493549396739753769264929562635276919681648184714231862186b963b996b8b39842a761a5917498a392a397839873a2738273527381732173a653635296a186213270a940974061a5a675917497a387a382a390a3a983a2738273527381732173a073a65363527632a37153714371874170313270
private theorem box27686_23_gram554_checked : box27686_23_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram553_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram554_run (by decide +kernel)

private def box27686_23_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram553_right.bind (run row27686Orientation.signs 32 0x956296a1a6919681a961a6518621a6906190961086b996b861a59574917498a392a3978398739173a6536352605296a186213270a940974061a5917497a387a382a390a3a983a2738273527381732173a073a6536352a371874170313270))).map Grid.toRows)
private def box27686_23_gram555_run0 : Option (Grid 12) := box27686_23_gram555_run0Rows.map Grid.ofRows
private theorem box27686_23_gram555_run0_eq : (box27686_23_gram553_right.bind (run row27686Orientation.signs 32 0x956296a1a6919681a961a6518621a6906190961086b996b861a59574917498a392a3978398739173a6536352605296a186213270a940974061a5917497a387a382a390a3a983a2738273527381732173a073a6536352a371874170313270)) = box27686_23_gram555_run0 := by decide +kernel

private def box27686_23_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram555_run0.bind (run row27686Orientation.signs 15 0x956296a1a6919681a961a6518621a6906190961086b996b861a595749174))).map Grid.toRows)
private def box27686_23_gram555_run32 : Option (Grid 12) := box27686_23_gram555_run32Rows.map Grid.ofRows
private theorem box27686_23_gram555_run32_eq : (box27686_23_gram555_run0.bind (run row27686Orientation.signs 15 0x956296a1a6919681a961a6518621a6906190961086b996b861a595749174)) = box27686_23_gram555_run32 := by decide +kernel

private theorem box27686_23_gram555_run : box27686_23_gram553_right.bind (run row27686Orientation.signs 47 0x956296a1a6919681a961a6518621a6906190961086b996b861a59574917498a392a3978398739173a6536352605296a186213270a940974061a5917497a387a382a390a3a983a2738273527381732173a073a6536352a371874170313270) = box27686_23_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x956296a1a6919681a961a6518621a6906190961086b996b861a59574917498a392a3978398739173a6536352605296a186213270a940974061a5917497a387a382a390a3a983a2738273527381732173a073a6536352a371874170313270 box27686_23_gram555_run0_eq (box27686_23_gram555_run32_eq)

def box27686_23_gram555 : Tree 12 := .close 47 0x956296a1a6919681a961a6518621a6906190961086b996b861a59574917498a392a3978398739173a6536352605296a186213270a940974061a5917497a387a382a390a3a983a2738273527381732173a073a6536352a371874170313270
private theorem box27686_23_gram555_checked : box27686_23_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram553_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram555_run (by decide +kernel)

def box27686_23_gram553 : Tree 12 := .split 28 0x817384718741817384936473635297415031a94098409140632052738073605284715471537187a384935273a073507387a175a1a471a371 3 7 (-10748148303349) box27686_23_gram554 box27686_23_gram555
private theorem box27686_23_gram553_checked : box27686_23_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram552_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram553_run box27686_23_gram553_left_eq box27686_23_gram553_right_eq box27686_23_gram554_checked box27686_23_gram555_checked

private def box27686_23_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram552_right.bind (run row27686Orientation.signs 10 0x63206052847184a787a35273507387a175a1a471))).map Grid.toRows)
private def box27686_23_gram556_run0 : Option (Grid 12) := box27686_23_gram556_run0Rows.map Grid.ofRows
private theorem box27686_23_gram556_run0_eq : (box27686_23_gram552_right.bind (run row27686Orientation.signs 10 0x63206052847184a787a35273507387a175a1a471)) = box27686_23_gram556_run0 := by decide +kernel

private theorem box27686_23_gram556_run : box27686_23_gram552_right.bind (run row27686Orientation.signs 10 0x63206052847184a787a35273507387a175a1a471) = box27686_23_gram556_run0 :=
  box27686_23_gram556_run0_eq

private def box27686_23_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram556_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram556_left : Option (Grid 12) := box27686_23_gram556_leftRows.map Grid.ofRows
private theorem box27686_23_gram556_left_eq : splitChild? row27686Orientation.signs box27686_23_gram556_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram556_left := by decide +kernel

private def box27686_23_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram556_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram556_right : Option (Grid 12) := box27686_23_gram556_rightRows.map Grid.ofRows
private theorem box27686_23_gram556_right_eq : splitChild? row27686Orientation.signs box27686_23_gram556_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram556_right := by decide +kernel

private def box27686_23_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram556_left.bind (run row27686Orientation.signs 16 0x6052503140313270a940984075a384935273a0738073a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram557_run0 : Option (Grid 12) := box27686_23_gram557_run0Rows.map Grid.ofRows
private theorem box27686_23_gram557_run0_eq : (box27686_23_gram556_left.bind (run row27686Orientation.signs 16 0x6052503140313270a940984075a384935273a0738073a3715371437170313270)) = box27686_23_gram557_run0 := by decide +kernel

private theorem box27686_23_gram557_run : box27686_23_gram556_left.bind (run row27686Orientation.signs 16 0x6052503140313270a940984075a384935273a0738073a3715371437170313270) = box27686_23_gram557_run0 :=
  box27686_23_gram557_run0_eq

private def box27686_23_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram557_run0 0 0 1 7 (-88665954618454) false).map Grid.toRows)
private def box27686_23_gram557_left : Option (Grid 12) := box27686_23_gram557_leftRows.map Grid.ofRows
private theorem box27686_23_gram557_left_eq : splitChild? row27686Orientation.signs box27686_23_gram557_run0 0 0 1 7 (-88665954618454) false = box27686_23_gram557_left := by decide +kernel

private def box27686_23_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram557_run0 0 0 1 7 (-88665954618454) true).map Grid.toRows)
private def box27686_23_gram557_right : Option (Grid 12) := box27686_23_gram557_rightRows.map Grid.ofRows
private theorem box27686_23_gram557_right_eq : splitChild? row27686Orientation.signs box27686_23_gram557_run0 0 0 1 7 (-88665954618454) true = box27686_23_gram557_right := by decide +kernel

private def box27686_23_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram557_left.bind (run row27686Orientation.signs 28 0x529696a5a67592a3a6939573a27363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram558_run0 : Option (Grid 12) := box27686_23_gram558_run0Rows.map Grid.ofRows
private theorem box27686_23_gram558_run0_eq : (box27686_23_gram557_left.bind (run row27686Orientation.signs 28 0x529696a5a67592a3a6939573a27363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031)) = box27686_23_gram558_run0 := by decide +kernel

private theorem box27686_23_gram558_run : box27686_23_gram557_left.bind (run row27686Orientation.signs 28 0x529696a5a67592a3a6939573a27363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031) = box27686_23_gram558_run0 :=
  box27686_23_gram558_run0_eq

def box27686_23_gram558 : Tree 12 := .close 28 0x529696a5a67592a3a6939573a27363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_23_gram558_checked : box27686_23_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram558_run (by decide +kernel)

private def box27686_23_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram557_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a27352736352957153713270a9409740961061a597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram559_run0 : Option (Grid 12) := box27686_23_gram559_run0Rows.map Grid.ofRows
private theorem box27686_23_gram559_run0_eq : (box27686_23_gram557_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a27352736352957153713270a9409740961061a597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031)) = box27686_23_gram559_run0 := by decide +kernel

private theorem box27686_23_gram559_run : box27686_23_gram557_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a27352736352957153713270a9409740961061a597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031) = box27686_23_gram559_run0 :=
  box27686_23_gram559_run0_eq

def box27686_23_gram559 : Tree 12 := .close 32 0x529696a5a67592a3a6939573a27352736352957153713270a9409740961061a597a375a390a3a9835273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_23_gram559_checked : box27686_23_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram559_run (by decide +kernel)

def box27686_23_gram557 : Tree 12 := .split 16 0x6052503140313270a940984075a384935273a0738073a3715371437170313270 1 7 (-88665954618454) box27686_23_gram558 box27686_23_gram559
private theorem box27686_23_gram557_checked : box27686_23_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram556_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram557_run box27686_23_gram557_left_eq box27686_23_gram557_right_eq box27686_23_gram558_checked box27686_23_gram559_checked

private def box27686_23_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram556_right.bind (run row27686Orientation.signs 11 0x60523270a940984084935273a0738073507370313270))).map Grid.toRows)
private def box27686_23_gram560_run0 : Option (Grid 12) := box27686_23_gram560_run0Rows.map Grid.ofRows
private theorem box27686_23_gram560_run0_eq : (box27686_23_gram556_right.bind (run row27686Orientation.signs 11 0x60523270a940984084935273a0738073507370313270)) = box27686_23_gram560_run0 := by decide +kernel

private theorem box27686_23_gram560_run : box27686_23_gram556_right.bind (run row27686Orientation.signs 11 0x60523270a940984084935273a0738073507370313270) = box27686_23_gram560_run0 :=
  box27686_23_gram560_run0_eq

private def box27686_23_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram560_run0 0 0 1 7 (-88665954618454) false).map Grid.toRows)
private def box27686_23_gram560_left : Option (Grid 12) := box27686_23_gram560_leftRows.map Grid.ofRows
private theorem box27686_23_gram560_left_eq : splitChild? row27686Orientation.signs box27686_23_gram560_run0 0 0 1 7 (-88665954618454) false = box27686_23_gram560_left := by decide +kernel

private def box27686_23_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram560_run0 0 0 1 7 (-88665954618454) true).map Grid.toRows)
private def box27686_23_gram560_right : Option (Grid 12) := box27686_23_gram560_rightRows.map Grid.ofRows
private theorem box27686_23_gram560_right_eq : splitChild? row27686Orientation.signs box27686_23_gram560_run0 0 0 1 7 (-88665954618454) true = box27686_23_gram560_right := by decide +kernel

private def box27686_23_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram560_left.bind (run row27686Orientation.signs 32 0x529696a5a675957475a3a69397835273956263525471537198a092a03270a940961061a597a387a392a390a380a3a983a2735273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram561_run0 : Option (Grid 12) := box27686_23_gram561_run0Rows.map Grid.ofRows
private theorem box27686_23_gram561_run0_eq : (box27686_23_gram560_left.bind (run row27686Orientation.signs 32 0x529696a5a675957475a3a69397835273956263525471537198a092a03270a940961061a597a387a392a390a380a3a983a2735273a073a6539143635275a1a471a3716371537143717031)) = box27686_23_gram561_run0 := by decide +kernel

private def box27686_23_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram561_run0.bind (run row27686Orientation.signs 5 0x529696a5a675957475a3))).map Grid.toRows)
private def box27686_23_gram561_run32 : Option (Grid 12) := box27686_23_gram561_run32Rows.map Grid.ofRows
private theorem box27686_23_gram561_run32_eq : (box27686_23_gram561_run0.bind (run row27686Orientation.signs 5 0x529696a5a675957475a3)) = box27686_23_gram561_run32 := by decide +kernel

private theorem box27686_23_gram561_run : box27686_23_gram560_left.bind (run row27686Orientation.signs 37 0x529696a5a675957475a3a69397835273956263525471537198a092a03270a940961061a597a387a392a390a380a3a983a2735273a073a6539143635275a1a471a3716371537143717031) = box27686_23_gram561_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x529696a5a675957475a3a69397835273956263525471537198a092a03270a940961061a597a387a392a390a380a3a983a2735273a073a6539143635275a1a471a3716371537143717031 box27686_23_gram561_run0_eq (box27686_23_gram561_run32_eq)

def box27686_23_gram561 : Tree 12 := .close 37 0x529696a5a675957475a3a69397835273956263525471537198a092a03270a940961061a597a387a392a390a380a3a983a2735273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_23_gram561_checked : box27686_23_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram561_run (by decide +kernel)

private def box27686_23_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram560_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395439562635296a154715371a62192a03270a94061a5a67575a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram562_run0 : Option (Grid 12) := box27686_23_gram562_run0Rows.map Grid.ofRows
private theorem box27686_23_gram562_run0_eq : (box27686_23_gram560_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395439562635296a154715371a62192a03270a94061a5a67575a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031)) = box27686_23_gram562_run0 := by decide +kernel

private def box27686_23_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram562_run0.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_23_gram562_run32 : Option (Grid 12) := box27686_23_gram562_run32Rows.map Grid.ofRows
private theorem box27686_23_gram562_run32_eq : (box27686_23_gram562_run0.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_23_gram562_run32 := by decide +kernel

private theorem box27686_23_gram562_run : box27686_23_gram560_right.bind (run row27686Orientation.signs 34 0x529696a592a3a693527395439562635296a154715371a62192a03270a94061a5a67575a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031) = box27686_23_gram562_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529696a592a3a693527395439562635296a154715371a62192a03270a94061a5a67575a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031 box27686_23_gram562_run0_eq (box27686_23_gram562_run32_eq)

def box27686_23_gram562 : Tree 12 := .close 34 0x529696a592a3a693527395439562635296a154715371a62192a03270a94061a5a67575a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_23_gram562_checked : box27686_23_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram562_run (by decide +kernel)

def box27686_23_gram560 : Tree 12 := .split 11 0x60523270a940984084935273a0738073507370313270 1 7 (-88665954618454) box27686_23_gram561 box27686_23_gram562
private theorem box27686_23_gram560_checked : box27686_23_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram556_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram560_run box27686_23_gram560_left_eq box27686_23_gram560_right_eq box27686_23_gram561_checked box27686_23_gram562_checked

def box27686_23_gram556 : Tree 12 := .split 10 0x63206052847184a787a35273507387a175a1a471 3 7 (-10748148303349) box27686_23_gram557 box27686_23_gram560
private theorem box27686_23_gram556_checked : box27686_23_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram552_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram556_run box27686_23_gram556_left_eq box27686_23_gram556_right_eq box27686_23_gram557_checked box27686_23_gram560_checked

def box27686_23_gram552 : Tree 12 := .split 7 0x9831403132709143537143717031 1 10 (128517674419536) box27686_23_gram553 box27686_23_gram556
private theorem box27686_23_gram552_checked : box27686_23_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram552_run box27686_23_gram552_left_eq box27686_23_gram552_right_eq box27686_23_gram553_checked box27686_23_gram556_checked

private def box27686_23_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram551_right.bind (run row27686Orientation.signs 10 0x2173403121306320321021736072437170312130))).map Grid.toRows)
private def box27686_23_gram563_run0 : Option (Grid 12) := box27686_23_gram563_run0Rows.map Grid.ofRows
private theorem box27686_23_gram563_run0_eq : (box27686_23_gram551_right.bind (run row27686Orientation.signs 10 0x2173403121306320321021736072437170312130)) = box27686_23_gram563_run0 := by decide +kernel

private theorem box27686_23_gram563_run : box27686_23_gram551_right.bind (run row27686Orientation.signs 10 0x2173403121306320321021736072437170312130) = box27686_23_gram563_run0 :=
  box27686_23_gram563_run0_eq

private def box27686_23_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram563_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram563_left : Option (Grid 12) := box27686_23_gram563_leftRows.map Grid.ofRows
private theorem box27686_23_gram563_left_eq : splitChild? row27686Orientation.signs box27686_23_gram563_run0 0 0 1 10 (128517674419536) false = box27686_23_gram563_left := by decide +kernel

private def box27686_23_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram563_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram563_right : Option (Grid 12) := box27686_23_gram563_rightRows.map Grid.ofRows
private theorem box27686_23_gram563_right_eq : splitChild? row27686Orientation.signs box27686_23_gram563_run0 0 0 1 10 (128517674419536) true = box27686_23_gram563_right := by decide +kernel

private def box27686_23_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram563_left.bind (run row27686Orientation.signs 27 0x9840763284716352321052732130321081732173213032102173807353712130321084a787a375a3217387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_23_gram564_run0 : Option (Grid 12) := box27686_23_gram564_run0Rows.map Grid.ofRows
private theorem box27686_23_gram564_run0_eq : (box27686_23_gram563_left.bind (run row27686Orientation.signs 27 0x9840763284716352321052732130321081732173213032102173807353712130321084a787a375a3217387a175a1a471a37121303210)) = box27686_23_gram564_run0 := by decide +kernel

private theorem box27686_23_gram564_run : box27686_23_gram563_left.bind (run row27686Orientation.signs 27 0x9840763284716352321052732130321081732173213032102173807353712130321084a787a375a3217387a175a1a471a37121303210) = box27686_23_gram564_run0 :=
  box27686_23_gram564_run0_eq

private def box27686_23_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram564_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram564_left : Option (Grid 12) := box27686_23_gram564_leftRows.map Grid.ofRows
private theorem box27686_23_gram564_left_eq : splitChild? row27686Orientation.signs box27686_23_gram564_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram564_left := by decide +kernel

private def box27686_23_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram564_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram564_right : Option (Grid 12) := box27686_23_gram564_rightRows.map Grid.ofRows
private theorem box27686_23_gram564_right_eq : splitChild? row27686Orientation.signs box27686_23_gram564_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram564_right := by decide +kernel

private def box27686_23_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram564_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696836352862198402130321086b961a596a3987382735273817321738073a653635296a18471637153719731a9409840321061a5a67587a375a38493a98352732173a073a65391437632a371537143717031))).map Grid.toRows)
private def box27686_23_gram565_run0 : Option (Grid 12) := box27686_23_gram565_run0Rows.map Grid.ofRows
private theorem box27686_23_gram565_run0_eq : (box27686_23_gram564_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696836352862198402130321086b961a596a3987382735273817321738073a653635296a18471637153719731a9409840321061a5a67587a375a38493a98352732173a073a65391437632a371537143717031)) = box27686_23_gram565_run0 := by decide +kernel

private def box27686_23_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram565_run0.bind (run row27686Orientation.signs 14 0x63a996b863b8b39898b696836352862198402130321086b961a596a3))).map Grid.toRows)
private def box27686_23_gram565_run32 : Option (Grid 12) := box27686_23_gram565_run32Rows.map Grid.ofRows
private theorem box27686_23_gram565_run32_eq : (box27686_23_gram565_run0.bind (run row27686Orientation.signs 14 0x63a996b863b8b39898b696836352862198402130321086b961a596a3)) = box27686_23_gram565_run32 := by decide +kernel

private theorem box27686_23_gram565_run : box27686_23_gram564_left.bind (run row27686Orientation.signs 46 0x63a996b863b8b39898b696836352862198402130321086b961a596a3987382735273817321738073a653635296a18471637153719731a9409840321061a5a67587a375a38493a98352732173a073a65391437632a371537143717031) = box27686_23_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63a996b863b8b39898b696836352862198402130321086b961a596a3987382735273817321738073a653635296a18471637153719731a9409840321061a5a67587a375a38493a98352732173a073a65391437632a371537143717031 box27686_23_gram565_run0_eq (box27686_23_gram565_run32_eq)

def box27686_23_gram565 : Tree 12 := .close 46 0x63a996b863b8b39898b696836352862198402130321086b961a596a3987382735273817321738073a653635296a18471637153719731a9409840321061a5a67587a375a38493a98352732173a073a65391437632a371537143717031
private theorem box27686_23_gram565_checked : box27686_23_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram565_run (by decide +kernel)

private def box27686_23_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram564_right.bind (run row27686Orientation.signs 32 0x92659574968397539562635286219840321086b996b896a392a39873527381732173807396a18471547197318621a9409840321061a5a67587a375a382a38493a983a273827381732173a073a6539143a37163714371))).map Grid.toRows)
private def box27686_23_gram566_run0 : Option (Grid 12) := box27686_23_gram566_run0Rows.map Grid.ofRows
private theorem box27686_23_gram566_run0_eq : (box27686_23_gram564_right.bind (run row27686Orientation.signs 32 0x92659574968397539562635286219840321086b996b896a392a39873527381732173807396a18471547197318621a9409840321061a5a67587a375a382a38493a983a273827381732173a073a6539143a37163714371)) = box27686_23_gram566_run0 := by decide +kernel

private def box27686_23_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram566_run0.bind (run row27686Orientation.signs 11 0x92659574968397539562635286219840321086b996b8))).map Grid.toRows)
private def box27686_23_gram566_run32 : Option (Grid 12) := box27686_23_gram566_run32Rows.map Grid.ofRows
private theorem box27686_23_gram566_run32_eq : (box27686_23_gram566_run0.bind (run row27686Orientation.signs 11 0x92659574968397539562635286219840321086b996b8)) = box27686_23_gram566_run32 := by decide +kernel

private theorem box27686_23_gram566_run : box27686_23_gram564_right.bind (run row27686Orientation.signs 43 0x92659574968397539562635286219840321086b996b896a392a39873527381732173807396a18471547197318621a9409840321061a5a67587a375a382a38493a983a273827381732173a073a6539143a37163714371) = box27686_23_gram566_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x92659574968397539562635286219840321086b996b896a392a39873527381732173807396a18471547197318621a9409840321061a5a67587a375a382a38493a983a273827381732173a073a6539143a37163714371 box27686_23_gram566_run0_eq (box27686_23_gram566_run32_eq)

def box27686_23_gram566 : Tree 12 := .close 43 0x92659574968397539562635286219840321086b996b896a392a39873527381732173807396a18471547197318621a9409840321061a5a67587a375a382a38493a983a273827381732173a073a6539143a37163714371
private theorem box27686_23_gram566_checked : box27686_23_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram566_run (by decide +kernel)

def box27686_23_gram564 : Tree 12 := .split 27 0x9840763284716352321052732130321081732173213032102173807353712130321084a787a375a3217387a175a1a471a37121303210 3 7 (-10748148303349) box27686_23_gram565 box27686_23_gram566
private theorem box27686_23_gram564_checked : box27686_23_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram563_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram564_run box27686_23_gram564_left_eq box27686_23_gram564_right_eq box27686_23_gram565_checked box27686_23_gram566_checked

private def box27686_23_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram563_right.bind (run row27686Orientation.signs 5 0x6152527375a1a4713210))).map Grid.toRows)
private def box27686_23_gram567_run0 : Option (Grid 12) := box27686_23_gram567_run0Rows.map Grid.ofRows
private theorem box27686_23_gram567_run0_eq : (box27686_23_gram563_right.bind (run row27686Orientation.signs 5 0x6152527375a1a4713210)) = box27686_23_gram567_run0 := by decide +kernel

private theorem box27686_23_gram567_run : box27686_23_gram563_right.bind (run row27686Orientation.signs 5 0x6152527375a1a4713210) = box27686_23_gram567_run0 :=
  box27686_23_gram567_run0_eq

private def box27686_23_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram567_run0 0 0 3 7 (-10748148303349) false).map Grid.toRows)
private def box27686_23_gram567_left : Option (Grid 12) := box27686_23_gram567_leftRows.map Grid.ofRows
private theorem box27686_23_gram567_left_eq : splitChild? row27686Orientation.signs box27686_23_gram567_run0 0 0 3 7 (-10748148303349) false = box27686_23_gram567_left := by decide +kernel

private def box27686_23_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram567_run0 0 0 3 7 (-10748148303349) true).map Grid.toRows)
private def box27686_23_gram567_right : Option (Grid 12) := box27686_23_gram567_rightRows.map Grid.ofRows
private theorem box27686_23_gram567_right_eq : splitChild? row27686Orientation.signs box27686_23_gram567_run0 0 0 3 7 (-10748148303349) true = box27686_23_gram567_right := by decide +kernel

private def box27686_23_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram567_left.bind (run row27686Orientation.signs 32 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130321061a58493a2732173763287a1984021303210217380735073a653635284715371503140312130321087a375a3849352732173a0739143a371537143717031))).map Grid.toRows)
private def box27686_23_gram568_run0 : Option (Grid 12) := box27686_23_gram568_run0Rows.map Grid.ofRows
private theorem box27686_23_gram568_run0_eq : (box27686_23_gram567_left.bind (run row27686Orientation.signs 32 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130321061a58493a2732173763287a1984021303210217380735073a653635284715371503140312130321087a375a3849352732173a0739143a371537143717031)) = box27686_23_gram568_run0 := by decide +kernel

private def box27686_23_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram568_run0.bind (run row27686Orientation.signs 25 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130))).map Grid.toRows)
private def box27686_23_gram568_run32 : Option (Grid 12) := box27686_23_gram568_run32Rows.map Grid.ofRows
private theorem box27686_23_gram568_run32_eq : (box27686_23_gram568_run0.bind (run row27686Orientation.signs 25 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130)) = box27686_23_gram568_run32 := by decide +kernel

private theorem box27686_23_gram568_run : box27686_23_gram567_left.bind (run row27686Orientation.signs 57 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130321061a58493a2732173763287a1984021303210217380735073a653635284715371503140312130321087a375a3849352732173a0739143a371537143717031) = box27686_23_gram568_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130321061a58493a2732173763287a1984021303210217380735073a653635284715371503140312130321087a375a3849352732173a0739143a371537143717031 box27686_23_gram568_run0_eq (box27686_23_gram568_run32_eq)

private def box27686_23_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram568_run32 0 0 1 7 (-77279748961001) false).map Grid.toRows)
private def box27686_23_gram568_left : Option (Grid 12) := box27686_23_gram568_leftRows.map Grid.ofRows
private theorem box27686_23_gram568_left_eq : splitChild? row27686Orientation.signs box27686_23_gram568_run32 0 0 1 7 (-77279748961001) false = box27686_23_gram568_left := by decide +kernel

private def box27686_23_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram568_run32 0 0 1 7 (-77279748961001) true).map Grid.toRows)
private def box27686_23_gram568_right : Option (Grid 12) := box27686_23_gram568_rightRows.map Grid.ofRows
private theorem box27686_23_gram568_right_eq : splitChild? row27686Orientation.signs box27686_23_gram568_run32 0 0 1 7 (-77279748961001) true = box27686_23_gram568_right := by decide +kernel

private def box27686_23_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram568_left.bind (run row27686Orientation.signs 32 0xa965957475a3a693a953975395439562635254715371a621a9409610321061a575a392a390a3a693a983a27352732173a073914360726352605275a1a471a371537143717031762196103210))).map Grid.toRows)
private def box27686_23_gram569_run0 : Option (Grid 12) := box27686_23_gram569_run0Rows.map Grid.ofRows
private theorem box27686_23_gram569_run0_eq : (box27686_23_gram568_left.bind (run row27686Orientation.signs 32 0xa965957475a3a693a953975395439562635254715371a621a9409610321061a575a392a390a3a693a983a27352732173a073914360726352605275a1a471a371537143717031762196103210)) = box27686_23_gram569_run0 := by decide +kernel

private def box27686_23_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram569_run0.bind (run row27686Orientation.signs 6 0xa965957475a3a693a9539753))).map Grid.toRows)
private def box27686_23_gram569_run32 : Option (Grid 12) := box27686_23_gram569_run32Rows.map Grid.ofRows
private theorem box27686_23_gram569_run32_eq : (box27686_23_gram569_run0.bind (run row27686Orientation.signs 6 0xa965957475a3a693a9539753)) = box27686_23_gram569_run32 := by decide +kernel

private theorem box27686_23_gram569_run : box27686_23_gram568_left.bind (run row27686Orientation.signs 38 0xa965957475a3a693a953975395439562635254715371a621a9409610321061a575a392a390a3a693a983a27352732173a073914360726352605275a1a471a371537143717031762196103210) = box27686_23_gram569_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa965957475a3a693a953975395439562635254715371a621a9409610321061a575a392a390a3a693a983a27352732173a073914360726352605275a1a471a371537143717031762196103210 box27686_23_gram569_run0_eq (box27686_23_gram569_run32_eq)

def box27686_23_gram569 : Tree 12 := .close 38 0xa965957475a3a693a953975395439562635254715371a621a9409610321061a575a392a390a3a693a983a27352732173a073914360726352605275a1a471a371537143717031762196103210
private theorem box27686_23_gram569_checked : box27686_23_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram569_run (by decide +kernel)

private def box27686_23_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram568_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965957490a3a693a95397539543956263526052967154715371974197315031a6217621a94091402130321061a575a392a390a3a693a27352732173a0739143635275a19671a471a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram570_run0 : Option (Grid 12) := box27686_23_gram570_run0Rows.map Grid.ofRows
private theorem box27686_23_gram570_run0_eq : (box27686_23_gram568_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965957490a3a693a95397539543956263526052967154715371974197315031a6217621a94091402130321061a575a392a390a3a693a27352732173a0739143635275a19671a471a3715371437197317031)) = box27686_23_gram570_run0 := by decide +kernel

private def box27686_23_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram570_run0.bind (run row27686Orientation.signs 12 0xa09696a5a695a965957490a3a693a9539753954395626352))).map Grid.toRows)
private def box27686_23_gram570_run32 : Option (Grid 12) := box27686_23_gram570_run32Rows.map Grid.ofRows
private theorem box27686_23_gram570_run32_eq : (box27686_23_gram570_run0.bind (run row27686Orientation.signs 12 0xa09696a5a695a965957490a3a693a9539753954395626352)) = box27686_23_gram570_run32 := by decide +kernel

private theorem box27686_23_gram570_run : box27686_23_gram568_right.bind (run row27686Orientation.signs 44 0xa09696a5a695a965957490a3a693a95397539543956263526052967154715371974197315031a6217621a94091402130321061a575a392a390a3a693a27352732173a0739143635275a19671a471a3715371437197317031) = box27686_23_gram570_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa09696a5a695a965957490a3a693a95397539543956263526052967154715371974197315031a6217621a94091402130321061a575a392a390a3a693a27352732173a0739143635275a19671a471a3715371437197317031 box27686_23_gram570_run0_eq (box27686_23_gram570_run32_eq)

def box27686_23_gram570 : Tree 12 := .close 44 0xa09696a5a695a965957490a3a693a95397539543956263526052967154715371974197315031a6217621a94091402130321061a575a392a390a3a693a27352732173a0739143635275a19671a471a3715371437197317031
private theorem box27686_23_gram570_checked : box27686_23_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram568_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram570_run (by decide +kernel)

def box27686_23_gram568 : Tree 12 := .split 57 0x61a5a621a94098402130321090a38493a273527321737653635260522130321061a55273217384716371a621a94098402130321061a58493a2732173763287a1984021303210217380735073a653635284715371503140312130321087a375a3849352732173a0739143a371537143717031 1 7 (-77279748961001) box27686_23_gram569 box27686_23_gram570
private theorem box27686_23_gram568_checked : box27686_23_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram568_run box27686_23_gram568_left_eq box27686_23_gram568_right_eq box27686_23_gram569_checked box27686_23_gram570_checked

private def box27686_23_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram567_right.bind (run row27686Orientation.signs 18 0x61a5a27321736352a621a9403210a27352732173914032102173537132102173a073a371))).map Grid.toRows)
private def box27686_23_gram571_run0 : Option (Grid 12) := box27686_23_gram571_run0Rows.map Grid.ofRows
private theorem box27686_23_gram571_run0_eq : (box27686_23_gram567_right.bind (run row27686Orientation.signs 18 0x61a5a27321736352a621a9403210a27352732173914032102173537132102173a073a371)) = box27686_23_gram571_run0 := by decide +kernel

private theorem box27686_23_gram571_run : box27686_23_gram567_right.bind (run row27686Orientation.signs 18 0x61a5a27321736352a621a9403210a27352732173914032102173537132102173a073a371) = box27686_23_gram571_run0 :=
  box27686_23_gram571_run0_eq

private def box27686_23_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram571_run0 0 0 1 7 (-77279748961001) false).map Grid.toRows)
private def box27686_23_gram571_left : Option (Grid 12) := box27686_23_gram571_leftRows.map Grid.ofRows
private theorem box27686_23_gram571_left_eq : splitChild? row27686Orientation.signs box27686_23_gram571_run0 0 0 1 7 (-77279748961001) false = box27686_23_gram571_left := by decide +kernel

private def box27686_23_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram571_run0 0 0 1 7 (-77279748961001) true).map Grid.toRows)
private def box27686_23_gram571_right : Option (Grid 12) := box27686_23_gram571_rightRows.map Grid.ofRows
private theorem box27686_23_gram571_right_eq : splitChild? row27686Orientation.signs box27686_23_gram571_run0 0 0 1 7 (-77279748961001) true = box27686_23_gram571_right := by decide +kernel

private def box27686_23_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram571_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395436352547163715371a9409610321061a5a675957475a390a352732173a07391436072763275a1a4715471a3715371437197317031a6213210))).map Grid.toRows)
private def box27686_23_gram572_run0 : Option (Grid 12) := box27686_23_gram572_run0Rows.map Grid.ofRows
private theorem box27686_23_gram572_run0_eq : (box27686_23_gram571_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693527395436352547163715371a9409610321061a5a675957475a390a352732173a07391436072763275a1a4715471a3715371437197317031a6213210)) = box27686_23_gram572_run0 := by decide +kernel

private def box27686_23_gram572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram572_run0.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_23_gram572_run32 : Option (Grid 12) := box27686_23_gram572_run32Rows.map Grid.ofRows
private theorem box27686_23_gram572_run32_eq : (box27686_23_gram572_run0.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_23_gram572_run32 := by decide +kernel

private theorem box27686_23_gram572_run : box27686_23_gram571_left.bind (run row27686Orientation.signs 34 0x529696a592a3a693527395436352547163715371a9409610321061a5a675957475a390a352732173a07391436072763275a1a4715471a3715371437197317031a6213210) = box27686_23_gram572_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529696a592a3a693527395436352547163715371a9409610321061a5a675957475a390a352732173a07391436072763275a1a4715471a3715371437197317031a6213210 box27686_23_gram572_run0_eq (box27686_23_gram572_run32_eq)

def box27686_23_gram572 : Tree 12 := .close 34 0x529696a592a3a693527395436352547163715371a9409610321061a5a675957475a390a352732173a07391436072763275a1a4715471a3715371437197317031a6213210
private theorem box27686_23_gram572_checked : box27686_23_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram571_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram572_run (by decide +kernel)

private def box27686_23_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram571_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273954363525471637153719741a621a9409610321061a575a390a352732173a07391436072763275a1a471a371537143717031a6213210))).map Grid.toRows)
private def box27686_23_gram573_run0 : Option (Grid 12) := box27686_23_gram573_run0Rows.map Grid.ofRows
private theorem box27686_23_gram573_run0_eq : (box27686_23_gram571_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a2735273954363525471637153719741a621a9409610321061a575a390a352732173a07391436072763275a1a471a371537143717031a6213210)) = box27686_23_gram573_run0 := by decide +kernel

private def box27686_23_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram573_run0.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_23_gram573_run32 : Option (Grid 12) := box27686_23_gram573_run32Rows.map Grid.ofRows
private theorem box27686_23_gram573_run32_eq : (box27686_23_gram573_run0.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_23_gram573_run32 := by decide +kernel

private theorem box27686_23_gram573_run : box27686_23_gram571_right.bind (run row27686Orientation.signs 34 0x529696a5957492a3a693a2735273954363525471637153719741a621a9409610321061a575a390a352732173a07391436072763275a1a471a371537143717031a6213210) = box27686_23_gram573_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x529696a5957492a3a693a2735273954363525471637153719741a621a9409610321061a575a390a352732173a07391436072763275a1a471a371537143717031a6213210 box27686_23_gram573_run0_eq (box27686_23_gram573_run32_eq)

def box27686_23_gram573 : Tree 12 := .close 34 0x529696a5957492a3a693a2735273954363525471637153719741a621a9409610321061a575a390a352732173a07391436072763275a1a471a371537143717031a6213210
private theorem box27686_23_gram573_checked : box27686_23_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram571_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram573_run (by decide +kernel)

def box27686_23_gram571 : Tree 12 := .split 18 0x61a5a27321736352a621a9403210a27352732173914032102173537132102173a073a371 1 7 (-77279748961001) box27686_23_gram572 box27686_23_gram573
private theorem box27686_23_gram571_checked : box27686_23_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram571_run box27686_23_gram571_left_eq box27686_23_gram571_right_eq box27686_23_gram572_checked box27686_23_gram573_checked

def box27686_23_gram567 : Tree 12 := .split 5 0x6152527375a1a4713210 3 7 (-10748148303349) box27686_23_gram568 box27686_23_gram571
private theorem box27686_23_gram567_checked : box27686_23_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram567_run box27686_23_gram567_left_eq box27686_23_gram567_right_eq box27686_23_gram568_checked box27686_23_gram571_checked

def box27686_23_gram563 : Tree 12 := .split 10 0x2173403121306320321021736072437170312130 1 10 (128517674419536) box27686_23_gram564 box27686_23_gram567
private theorem box27686_23_gram563_checked : box27686_23_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram563_run box27686_23_gram563_left_eq box27686_23_gram563_right_eq box27686_23_gram564_checked box27686_23_gram567_checked

def box27686_23_gram551 : Tree 12 := .split 0 0x0 1 7 (-82972851789727) box27686_23_gram552 box27686_23_gram563
theorem box27686_23_gram551_checked : box27686_23_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram533_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram551_run box27686_23_gram551_left_eq box27686_23_gram551_right_eq box27686_23_gram552_checked box27686_23_gram563_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
