module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27873Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27873 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27873_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27873Pattern row27873Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27873_14_start : Option (Grid 12) := box27873_14_startRows.map Grid.ofRows
private theorem box27873_14_start_eq : (some (angleStart row27873Pattern row27873Cuts (208959985835573, 209329421742506))) = box27873_14_start := by decide +kernel

private def box27873_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_start.bind (run row27873Orientation.signs 26 0x81b471b4b784b18484b154b1b781b481438182712130321081b471b4b1847184a87484b121303210b184b781b481a04121303210))).map Grid.toRows)
private def box27873_14_gram0_run0 : Option (Grid 12) := box27873_14_gram0_run0Rows.map Grid.ofRows
private theorem box27873_14_gram0_run0_eq : (box27873_14_start.bind (run row27873Orientation.signs 26 0x81b471b4b784b18484b154b1b781b481438182712130321081b471b4b1847184a87484b121303210b184b781b481a04121303210)) = box27873_14_gram0_run0 := by decide +kernel

private theorem box27873_14_gram0_run : box27873_14_start.bind (run row27873Orientation.signs 26 0x81b471b4b784b18484b154b1b781b481438182712130321081b471b4b1847184a87484b121303210b184b781b481a04121303210) = box27873_14_gram0_run0 :=
  box27873_14_gram0_run0_eq

private def box27873_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram0_run0 0 0 3 4 (132072974348079) false).map Grid.toRows)
private def box27873_14_gram0_left : Option (Grid 12) := box27873_14_gram0_leftRows.map Grid.ofRows
private theorem box27873_14_gram0_left_eq : splitChild? row27873Orientation.signs box27873_14_gram0_run0 0 0 3 4 (132072974348079) false = box27873_14_gram0_left := by decide +kernel

private def box27873_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram0_run0 0 0 3 4 (132072974348079) true).map Grid.toRows)
private def box27873_14_gram0_right : Option (Grid 12) := box27873_14_gram0_rightRows.map Grid.ofRows
private theorem box27873_14_gram0_right_eq : splitChild? row27873Orientation.signs box27873_14_gram0_run0 0 0 3 4 (132072974348079) true = box27873_14_gram0_right := by decide +kernel

private def box27873_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram0_left.bind (run row27873Orientation.signs 6 0x50315043b3415341b0415431))).map Grid.toRows)
private def box27873_14_gram1_run0 : Option (Grid 12) := box27873_14_gram1_run0Rows.map Grid.ofRows
private theorem box27873_14_gram1_run0_eq : (box27873_14_gram0_left.bind (run row27873Orientation.signs 6 0x50315043b3415341b0415431)) = box27873_14_gram1_run0 := by decide +kernel

private theorem box27873_14_gram1_run : box27873_14_gram0_left.bind (run row27873Orientation.signs 6 0x50315043b3415341b0415431) = box27873_14_gram1_run0 :=
  box27873_14_gram1_run0_eq

private def box27873_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_run0 0 0 1 7 (-90782209086202) false).map Grid.toRows)
private def box27873_14_gram1_left : Option (Grid 12) := box27873_14_gram1_leftRows.map Grid.ofRows
private theorem box27873_14_gram1_left_eq : splitChild? row27873Orientation.signs box27873_14_gram1_run0 0 0 1 7 (-90782209086202) false = box27873_14_gram1_left := by decide +kernel

private def box27873_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_run0 0 0 1 7 (-90782209086202) true).map Grid.toRows)
private def box27873_14_gram1_right : Option (Grid 12) := box27873_14_gram1_rightRows.map Grid.ofRows
private theorem box27873_14_gram1_right_eq : splitChild? row27873Orientation.signs box27873_14_gram1_run0 0 0 1 7 (-90782209086202) true = box27873_14_gram1_right := by decide +kernel

private theorem box27873_14_gram2_run : box27873_14_gram1_left.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram1_left :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram1_left

private def box27873_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_left 0 0 3 4 (105236763268851) false).map Grid.toRows)
private def box27873_14_gram2_left : Option (Grid 12) := box27873_14_gram2_leftRows.map Grid.ofRows
private theorem box27873_14_gram2_left_eq : splitChild? row27873Orientation.signs box27873_14_gram1_left 0 0 3 4 (105236763268851) false = box27873_14_gram2_left := by decide +kernel

private def box27873_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_left 0 0 3 4 (105236763268851) true).map Grid.toRows)
private def box27873_14_gram2_right : Option (Grid 12) := box27873_14_gram2_rightRows.map Grid.ofRows
private theorem box27873_14_gram2_right_eq : splitChild? row27873Orientation.signs box27873_14_gram1_left 0 0 3 4 (105236763268851) true = box27873_14_gram2_right := by decide +kernel

private def box27873_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram2_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431))).map Grid.toRows)
private def box27873_14_gram3_run0 : Option (Grid 12) := box27873_14_gram3_run0Rows.map Grid.ofRows
private theorem box27873_14_gram3_run0_eq : (box27873_14_gram2_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431)) = box27873_14_gram3_run0 := by decide +kernel

private theorem box27873_14_gram3_run : box27873_14_gram2_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431) = box27873_14_gram3_run0 :=
  box27873_14_gram3_run0_eq

def box27873_14_gram3 : Tree 12 := .close 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431
private theorem box27873_14_gram3_checked : box27873_14_gram3.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram3_run (by decide +kernel)

private def box27873_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram2_right.bind (run row27873Orientation.signs 6 0xa03173b8a394a19491434031))).map Grid.toRows)
private def box27873_14_gram4_run0 : Option (Grid 12) := box27873_14_gram4_run0Rows.map Grid.ofRows
private theorem box27873_14_gram4_run0_eq : (box27873_14_gram2_right.bind (run row27873Orientation.signs 6 0xa03173b8a394a19491434031)) = box27873_14_gram4_run0 := by decide +kernel

private theorem box27873_14_gram4_run : box27873_14_gram2_right.bind (run row27873Orientation.signs 6 0xa03173b8a394a19491434031) = box27873_14_gram4_run0 :=
  box27873_14_gram4_run0_eq

private def box27873_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram4_run0 0 0 1 7 (-108491246180223) false).map Grid.toRows)
private def box27873_14_gram4_left : Option (Grid 12) := box27873_14_gram4_leftRows.map Grid.ofRows
private theorem box27873_14_gram4_left_eq : splitChild? row27873Orientation.signs box27873_14_gram4_run0 0 0 1 7 (-108491246180223) false = box27873_14_gram4_left := by decide +kernel

private def box27873_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram4_run0 0 0 1 7 (-108491246180223) true).map Grid.toRows)
private def box27873_14_gram4_right : Option (Grid 12) := box27873_14_gram4_rightRows.map Grid.ofRows
private theorem box27873_14_gram4_right_eq : splitChild? row27873Orientation.signs box27873_14_gram4_run0 0 0 1 7 (-108491246180223) true = box27873_14_gram4_right := by decide +kernel

private def box27873_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram4_left.bind (run row27873Orientation.signs 12 0xa062a231602161402130321032a121303210218781743271))).map Grid.toRows)
private def box27873_14_gram5_run0 : Option (Grid 12) := box27873_14_gram5_run0Rows.map Grid.ofRows
private theorem box27873_14_gram5_run0_eq : (box27873_14_gram4_left.bind (run row27873Orientation.signs 12 0xa062a231602161402130321032a121303210218781743271)) = box27873_14_gram5_run0 := by decide +kernel

private theorem box27873_14_gram5_run : box27873_14_gram4_left.bind (run row27873Orientation.signs 12 0xa062a231602161402130321032a121303210218781743271) = box27873_14_gram5_run0 :=
  box27873_14_gram5_run0_eq

def box27873_14_gram5 : Tree 12 := .close 12 0xa062a231602161402130321032a121303210218781743271
private theorem box27873_14_gram5_checked : box27873_14_gram5.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram5_run (by decide +kernel)

private theorem box27873_14_gram6_run : box27873_14_gram4_right.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram4_right :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram4_right

private def box27873_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram4_right 0 0 3 4 (118654868808465) false).map Grid.toRows)
private def box27873_14_gram6_left : Option (Grid 12) := box27873_14_gram6_leftRows.map Grid.ofRows
private theorem box27873_14_gram6_left_eq : splitChild? row27873Orientation.signs box27873_14_gram4_right 0 0 3 4 (118654868808465) false = box27873_14_gram6_left := by decide +kernel

private def box27873_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram4_right 0 0 3 4 (118654868808465) true).map Grid.toRows)
private def box27873_14_gram6_right : Option (Grid 12) := box27873_14_gram6_rightRows.map Grid.ofRows
private theorem box27873_14_gram6_right_eq : splitChild? row27873Orientation.signs box27873_14_gram4_right 0 0 3 4 (118654868808465) true = box27873_14_gram6_right := by decide +kernel

private def box27873_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram6_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341))).map Grid.toRows)
private def box27873_14_gram7_run0 : Option (Grid 12) := box27873_14_gram7_run0Rows.map Grid.ofRows
private theorem box27873_14_gram7_run0_eq : (box27873_14_gram6_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341)) = box27873_14_gram7_run0 := by decide +kernel

private theorem box27873_14_gram7_run : box27873_14_gram6_left.bind (run row27873Orientation.signs 12 0xa06260a1a231a03121303210a394a1942173914332717341) = box27873_14_gram7_run0 :=
  box27873_14_gram7_run0_eq

def box27873_14_gram7 : Tree 12 := .close 12 0xa06260a1a231a03121303210a394a1942173914332717341
private theorem box27873_14_gram7_checked : box27873_14_gram7.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram7_run (by decide +kernel)

private def box27873_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram6_right.bind (run row27873Orientation.signs 14 0xa062605252a6a543a231a03121303210a394a1942173914332717341))).map Grid.toRows)
private def box27873_14_gram8_run0 : Option (Grid 12) := box27873_14_gram8_run0Rows.map Grid.ofRows
private theorem box27873_14_gram8_run0_eq : (box27873_14_gram6_right.bind (run row27873Orientation.signs 14 0xa062605252a6a543a231a03121303210a394a1942173914332717341)) = box27873_14_gram8_run0 := by decide +kernel

private theorem box27873_14_gram8_run : box27873_14_gram6_right.bind (run row27873Orientation.signs 14 0xa062605252a6a543a231a03121303210a394a1942173914332717341) = box27873_14_gram8_run0 :=
  box27873_14_gram8_run0_eq

def box27873_14_gram8 : Tree 12 := .close 14 0xa062605252a6a543a231a03121303210a394a1942173914332717341
private theorem box27873_14_gram8_checked : box27873_14_gram8.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram8_run (by decide +kernel)

def box27873_14_gram6 : Tree 12 := .split 0 0x0 3 4 (118654868808465) box27873_14_gram7 box27873_14_gram8
private theorem box27873_14_gram6_checked : box27873_14_gram6.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram6_run box27873_14_gram6_left_eq box27873_14_gram6_right_eq box27873_14_gram7_checked box27873_14_gram8_checked

def box27873_14_gram4 : Tree 12 := .split 6 0xa03173b8a394a19491434031 1 7 (-108491246180223) box27873_14_gram5 box27873_14_gram6
private theorem box27873_14_gram4_checked : box27873_14_gram4.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram4_run box27873_14_gram4_left_eq box27873_14_gram4_right_eq box27873_14_gram5_checked box27873_14_gram6_checked

def box27873_14_gram2 : Tree 12 := .split 0 0x0 3 4 (105236763268851) box27873_14_gram3 box27873_14_gram4
private theorem box27873_14_gram2_checked : box27873_14_gram2.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram2_run box27873_14_gram2_left_eq box27873_14_gram2_right_eq box27873_14_gram3_checked box27873_14_gram4_checked

private theorem box27873_14_gram9_run : box27873_14_gram1_right.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram1_right :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram1_right

private def box27873_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_right 0 0 3 4 (105236763268851) false).map Grid.toRows)
private def box27873_14_gram9_left : Option (Grid 12) := box27873_14_gram9_leftRows.map Grid.ofRows
private theorem box27873_14_gram9_left_eq : splitChild? row27873Orientation.signs box27873_14_gram1_right 0 0 3 4 (105236763268851) false = box27873_14_gram9_left := by decide +kernel

private def box27873_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram1_right 0 0 3 4 (105236763268851) true).map Grid.toRows)
private def box27873_14_gram9_right : Option (Grid 12) := box27873_14_gram9_rightRows.map Grid.ofRows
private theorem box27873_14_gram9_right_eq : splitChild? row27873Orientation.signs box27873_14_gram1_right 0 0 3 4 (105236763268851) true = box27873_14_gram9_right := by decide +kernel

private def box27873_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram9_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431))).map Grid.toRows)
private def box27873_14_gram10_run0 : Option (Grid 12) := box27873_14_gram10_run0Rows.map Grid.ofRows
private theorem box27873_14_gram10_run0_eq : (box27873_14_gram9_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431)) = box27873_14_gram10_run0 := by decide +kernel

private theorem box27873_14_gram10_run : box27873_14_gram9_left.bind (run row27873Orientation.signs 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431) = box27873_14_gram10_run0 :=
  box27873_14_gram10_run0_eq

def box27873_14_gram10 : Tree 12 := .close 18 0xa065a594a094608454939543804350435341403186b564b5439585b4b654549353415431
private theorem box27873_14_gram10_checked : box27873_14_gram10.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram10_run (by decide +kernel)

private def box27873_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram9_right.bind (run row27873Orientation.signs 17 0xa23171b470b4a194b78191b471b4b781b481819398b1a394a094b38498439143b043))).map Grid.toRows)
private def box27873_14_gram11_run0 : Option (Grid 12) := box27873_14_gram11_run0Rows.map Grid.ofRows
private theorem box27873_14_gram11_run0_eq : (box27873_14_gram9_right.bind (run row27873Orientation.signs 17 0xa23171b470b4a194b78191b471b4b781b481819398b1a394a094b38498439143b043)) = box27873_14_gram11_run0 := by decide +kernel

private theorem box27873_14_gram11_run : box27873_14_gram9_right.bind (run row27873Orientation.signs 17 0xa23171b470b4a194b78191b471b4b781b481819398b1a394a094b38498439143b043) = box27873_14_gram11_run0 :=
  box27873_14_gram11_run0_eq

private def box27873_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram11_run0 0 0 1 7 (-73160839853368) false).map Grid.toRows)
private def box27873_14_gram11_left : Option (Grid 12) := box27873_14_gram11_leftRows.map Grid.ofRows
private theorem box27873_14_gram11_left_eq : splitChild? row27873Orientation.signs box27873_14_gram11_run0 0 0 1 7 (-73160839853368) false = box27873_14_gram11_left := by decide +kernel

private def box27873_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram11_run0 0 0 1 7 (-73160839853368) true).map Grid.toRows)
private def box27873_14_gram11_right : Option (Grid 12) := box27873_14_gram11_rightRows.map Grid.ofRows
private theorem box27873_14_gram11_right_eq : splitChild? row27873Orientation.signs box27873_14_gram11_run0 0 0 1 7 (-73160839853368) true = box27873_14_gram11_right := by decide +kernel

private def box27873_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram11_left.bind (run row27873Orientation.signs 3 0xb271b287b781))).map Grid.toRows)
private def box27873_14_gram12_run0 : Option (Grid 12) := box27873_14_gram12_run0Rows.map Grid.ofRows
private theorem box27873_14_gram12_run0_eq : (box27873_14_gram11_left.bind (run row27873Orientation.signs 3 0xb271b287b781)) = box27873_14_gram12_run0 := by decide +kernel

private theorem box27873_14_gram12_run : box27873_14_gram11_left.bind (run row27873Orientation.signs 3 0xb271b287b781) = box27873_14_gram12_run0 :=
  box27873_14_gram12_run0_eq

private def box27873_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram12_run0 0 0 3 4 (118654868808465) false).map Grid.toRows)
private def box27873_14_gram12_left : Option (Grid 12) := box27873_14_gram12_leftRows.map Grid.ofRows
private theorem box27873_14_gram12_left_eq : splitChild? row27873Orientation.signs box27873_14_gram12_run0 0 0 3 4 (118654868808465) false = box27873_14_gram12_left := by decide +kernel

private def box27873_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram12_run0 0 0 3 4 (118654868808465) true).map Grid.toRows)
private def box27873_14_gram12_right : Option (Grid 12) := box27873_14_gram12_rightRows.map Grid.ofRows
private theorem box27873_14_gram12_right_eq : splitChild? row27873Orientation.signs box27873_14_gram12_run0 0 0 3 4 (118654868808465) true = box27873_14_gram12_right := by decide +kernel

private def box27873_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram12_left.bind (run row27873Orientation.signs 20 0xa062a231a03121b060b4a194b094b654b273b781b48164b5a39481939143b043b341734154314031))).map Grid.toRows)
private def box27873_14_gram13_run0 : Option (Grid 12) := box27873_14_gram13_run0Rows.map Grid.ofRows
private theorem box27873_14_gram13_run0_eq : (box27873_14_gram12_left.bind (run row27873Orientation.signs 20 0xa062a231a03121b060b4a194b094b654b273b781b48164b5a39481939143b043b341734154314031)) = box27873_14_gram13_run0 := by decide +kernel

private theorem box27873_14_gram13_run : box27873_14_gram12_left.bind (run row27873Orientation.signs 20 0xa062a231a03121b060b4a194b094b654b273b781b48164b5a39481939143b043b341734154314031) = box27873_14_gram13_run0 :=
  box27873_14_gram13_run0_eq

def box27873_14_gram13 : Tree 12 := .close 20 0xa062a231a03121b060b4a194b094b654b273b781b48164b5a39481939143b043b341734154314031
private theorem box27873_14_gram13_checked : box27873_14_gram13.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram13_run (by decide +kernel)

private def box27873_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram12_right.bind (run row27873Orientation.signs 27 0xa0626052a23121b052a052a6b273a0727091b271a231321097a4a543a741a531a03121b0a394a194b084b2739143b043804373414031))).map Grid.toRows)
private def box27873_14_gram14_run0 : Option (Grid 12) := box27873_14_gram14_run0Rows.map Grid.ofRows
private theorem box27873_14_gram14_run0_eq : (box27873_14_gram12_right.bind (run row27873Orientation.signs 27 0xa0626052a23121b052a052a6b273a0727091b271a231321097a4a543a741a531a03121b0a394a194b084b2739143b043804373414031)) = box27873_14_gram14_run0 := by decide +kernel

private theorem box27873_14_gram14_run : box27873_14_gram12_right.bind (run row27873Orientation.signs 27 0xa0626052a23121b052a052a6b273a0727091b271a231321097a4a543a741a531a03121b0a394a194b084b2739143b043804373414031) = box27873_14_gram14_run0 :=
  box27873_14_gram14_run0_eq

def box27873_14_gram14 : Tree 12 := .close 27 0xa0626052a23121b052a052a6b273a0727091b271a231321097a4a543a741a531a03121b0a394a194b084b2739143b043804373414031
private theorem box27873_14_gram14_checked : box27873_14_gram14.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram14_run (by decide +kernel)

def box27873_14_gram12 : Tree 12 := .split 3 0xb271b287b781 3 4 (118654868808465) box27873_14_gram13 box27873_14_gram14
private theorem box27873_14_gram12_checked : box27873_14_gram12.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram12_run box27873_14_gram12_left_eq box27873_14_gram12_right_eq box27873_14_gram13_checked box27873_14_gram14_checked

private def box27873_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram11_right.bind (run row27873Orientation.signs 5 0x31a0a0727051a7417541))).map Grid.toRows)
private def box27873_14_gram15_run0 : Option (Grid 12) := box27873_14_gram15_run0Rows.map Grid.ofRows
private theorem box27873_14_gram15_run0_eq : (box27873_14_gram11_right.bind (run row27873Orientation.signs 5 0x31a0a0727051a7417541)) = box27873_14_gram15_run0 := by decide +kernel

private theorem box27873_14_gram15_run : box27873_14_gram11_right.bind (run row27873Orientation.signs 5 0x31a0a0727051a7417541) = box27873_14_gram15_run0 :=
  box27873_14_gram15_run0_eq

def box27873_14_gram15 : Tree 12 := .close 5 0x31a0a0727051a7417541
private theorem box27873_14_gram15_checked : box27873_14_gram15.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram15_run (by decide +kernel)

def box27873_14_gram11 : Tree 12 := .split 17 0xa23171b470b4a194b78191b471b4b781b481819398b1a394a094b38498439143b043 1 7 (-73160839853368) box27873_14_gram12 box27873_14_gram15
private theorem box27873_14_gram11_checked : box27873_14_gram11.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram11_run box27873_14_gram11_left_eq box27873_14_gram11_right_eq box27873_14_gram12_checked box27873_14_gram15_checked

def box27873_14_gram9 : Tree 12 := .split 0 0x0 3 4 (105236763268851) box27873_14_gram10 box27873_14_gram11
private theorem box27873_14_gram9_checked : box27873_14_gram9.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram9_run box27873_14_gram9_left_eq box27873_14_gram9_right_eq box27873_14_gram10_checked box27873_14_gram11_checked

def box27873_14_gram1 : Tree 12 := .split 6 0x50315043b3415341b0415431 1 7 (-90782209086202) box27873_14_gram2 box27873_14_gram9
private theorem box27873_14_gram1_checked : box27873_14_gram1.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram1_run box27873_14_gram1_left_eq box27873_14_gram1_right_eq box27873_14_gram2_checked box27873_14_gram9_checked

private theorem box27873_14_gram16_run : box27873_14_gram0_right.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram0_right :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram0_right

private def box27873_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram0_right 0 0 1 7 (-90782209086202) false).map Grid.toRows)
private def box27873_14_gram16_left : Option (Grid 12) := box27873_14_gram16_leftRows.map Grid.ofRows
private theorem box27873_14_gram16_left_eq : splitChild? row27873Orientation.signs box27873_14_gram0_right 0 0 1 7 (-90782209086202) false = box27873_14_gram16_left := by decide +kernel

private def box27873_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram0_right 0 0 1 7 (-90782209086202) true).map Grid.toRows)
private def box27873_14_gram16_right : Option (Grid 12) := box27873_14_gram16_rightRows.map Grid.ofRows
private theorem box27873_14_gram16_right_eq : splitChild? row27873Orientation.signs box27873_14_gram0_right 0 0 1 7 (-90782209086202) true = box27873_14_gram16_right := by decide +kernel

private def box27873_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram16_left.bind (run row27873Orientation.signs 3 0xb287b7818271))).map Grid.toRows)
private def box27873_14_gram17_run0 : Option (Grid 12) := box27873_14_gram17_run0Rows.map Grid.ofRows
private theorem box27873_14_gram17_run0_eq : (box27873_14_gram16_left.bind (run row27873Orientation.signs 3 0xb287b7818271)) = box27873_14_gram17_run0 := by decide +kernel

private theorem box27873_14_gram17_run : box27873_14_gram16_left.bind (run row27873Orientation.signs 3 0xb287b7818271) = box27873_14_gram17_run0 :=
  box27873_14_gram17_run0_eq

private def box27873_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram17_run0 0 0 3 4 (159419987592209) false).map Grid.toRows)
private def box27873_14_gram17_left : Option (Grid 12) := box27873_14_gram17_leftRows.map Grid.ofRows
private theorem box27873_14_gram17_left_eq : splitChild? row27873Orientation.signs box27873_14_gram17_run0 0 0 3 4 (159419987592209) false = box27873_14_gram17_left := by decide +kernel

private def box27873_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram17_run0 0 0 3 4 (159419987592209) true).map Grid.toRows)
private def box27873_14_gram17_right : Option (Grid 12) := box27873_14_gram17_rightRows.map Grid.ofRows
private theorem box27873_14_gram17_right_eq : splitChild? row27873Orientation.signs box27873_14_gram17_run0 0 0 3 4 (159419987592209) true = box27873_14_gram17_right := by decide +kernel

private def box27873_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram17_left.bind (run row27873Orientation.signs 5 0xa394a194914390434031))).map Grid.toRows)
private def box27873_14_gram18_run0 : Option (Grid 12) := box27873_14_gram18_run0Rows.map Grid.ofRows
private theorem box27873_14_gram18_run0_eq : (box27873_14_gram17_left.bind (run row27873Orientation.signs 5 0xa394a194914390434031)) = box27873_14_gram18_run0 := by decide +kernel

private theorem box27873_14_gram18_run : box27873_14_gram17_left.bind (run row27873Orientation.signs 5 0xa394a194914390434031) = box27873_14_gram18_run0 :=
  box27873_14_gram18_run0_eq

private def box27873_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram18_run0 0 0 1 7 (-108491246180223) false).map Grid.toRows)
private def box27873_14_gram18_left : Option (Grid 12) := box27873_14_gram18_leftRows.map Grid.ofRows
private theorem box27873_14_gram18_left_eq : splitChild? row27873Orientation.signs box27873_14_gram18_run0 0 0 1 7 (-108491246180223) false = box27873_14_gram18_left := by decide +kernel

private def box27873_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram18_run0 0 0 1 7 (-108491246180223) true).map Grid.toRows)
private def box27873_14_gram18_right : Option (Grid 12) := box27873_14_gram18_rightRows.map Grid.ofRows
private theorem box27873_14_gram18_right_eq : splitChild? row27873Orientation.signs box27873_14_gram18_run0 0 0 1 7 (-108491246180223) true = box27873_14_gram18_right := by decide +kernel

private def box27873_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram18_left.bind (run row27873Orientation.signs 13 0x913090a4a062a23160212130321032a121303210218781743271))).map Grid.toRows)
private def box27873_14_gram19_run0 : Option (Grid 12) := box27873_14_gram19_run0Rows.map Grid.ofRows
private theorem box27873_14_gram19_run0_eq : (box27873_14_gram18_left.bind (run row27873Orientation.signs 13 0x913090a4a062a23160212130321032a121303210218781743271)) = box27873_14_gram19_run0 := by decide +kernel

private theorem box27873_14_gram19_run : box27873_14_gram18_left.bind (run row27873Orientation.signs 13 0x913090a4a062a23160212130321032a121303210218781743271) = box27873_14_gram19_run0 :=
  box27873_14_gram19_run0_eq

def box27873_14_gram19 : Tree 12 := .close 13 0x913090a4a062a23160212130321032a121303210218781743271
private theorem box27873_14_gram19_checked : box27873_14_gram19.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram19_run (by decide +kernel)

private theorem box27873_14_gram20_run : box27873_14_gram18_right.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram18_right :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram18_right

private def box27873_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram18_right 0 0 3 4 (145746480970144) false).map Grid.toRows)
private def box27873_14_gram20_left : Option (Grid 12) := box27873_14_gram20_leftRows.map Grid.ofRows
private theorem box27873_14_gram20_left_eq : splitChild? row27873Orientation.signs box27873_14_gram18_right 0 0 3 4 (145746480970144) false = box27873_14_gram20_left := by decide +kernel

private def box27873_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram18_right 0 0 3 4 (145746480970144) true).map Grid.toRows)
private def box27873_14_gram20_right : Option (Grid 12) := box27873_14_gram20_rightRows.map Grid.ofRows
private theorem box27873_14_gram20_right_eq : splitChild? row27873Orientation.signs box27873_14_gram18_right 0 0 3 4 (145746480970144) true = box27873_14_gram20_right := by decide +kernel

private def box27873_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram20_left.bind (run row27873Orientation.signs 13 0x312032a12130321032a121b0a394a194b08491438043b0414031))).map Grid.toRows)
private def box27873_14_gram21_run0 : Option (Grid 12) := box27873_14_gram21_run0Rows.map Grid.ofRows
private theorem box27873_14_gram21_run0_eq : (box27873_14_gram20_left.bind (run row27873Orientation.signs 13 0x312032a12130321032a121b0a394a194b08491438043b0414031)) = box27873_14_gram21_run0 := by decide +kernel

private theorem box27873_14_gram21_run : box27873_14_gram20_left.bind (run row27873Orientation.signs 13 0x312032a12130321032a121b0a394a194b08491438043b0414031) = box27873_14_gram21_run0 :=
  box27873_14_gram21_run0_eq

def box27873_14_gram21 : Tree 12 := .close 13 0x312032a12130321032a121b0a394a194b08491438043b0414031
private theorem box27873_14_gram21_checked : box27873_14_gram21.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram21_run (by decide +kernel)

private def box27873_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram20_right.bind (run row27873Orientation.signs 13 0x913090a4a072a2313270a74070417031a0949143904373414031))).map Grid.toRows)
private def box27873_14_gram22_run0 : Option (Grid 12) := box27873_14_gram22_run0Rows.map Grid.ofRows
private theorem box27873_14_gram22_run0_eq : (box27873_14_gram20_right.bind (run row27873Orientation.signs 13 0x913090a4a072a2313270a74070417031a0949143904373414031)) = box27873_14_gram22_run0 := by decide +kernel

private theorem box27873_14_gram22_run : box27873_14_gram20_right.bind (run row27873Orientation.signs 13 0x913090a4a072a2313270a74070417031a0949143904373414031) = box27873_14_gram22_run0 :=
  box27873_14_gram22_run0_eq

def box27873_14_gram22 : Tree 12 := .close 13 0x913090a4a072a2313270a74070417031a0949143904373414031
private theorem box27873_14_gram22_checked : box27873_14_gram22.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram22_run (by decide +kernel)

def box27873_14_gram20 : Tree 12 := .split 0 0x0 3 4 (145746480970144) box27873_14_gram21 box27873_14_gram22
private theorem box27873_14_gram20_checked : box27873_14_gram20.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram20_run box27873_14_gram20_left_eq box27873_14_gram20_right_eq box27873_14_gram21_checked box27873_14_gram22_checked

def box27873_14_gram18 : Tree 12 := .split 5 0xa394a194914390434031 1 7 (-108491246180223) box27873_14_gram19 box27873_14_gram20
private theorem box27873_14_gram18_checked : box27873_14_gram18.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram18_run box27873_14_gram18_left_eq box27873_14_gram18_right_eq box27873_14_gram19_checked box27873_14_gram20_checked

private def box27873_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram17_right.bind (run row27873Orientation.signs 31 0x913090a491839083984391438043a07298b180317031403143b8a7437043b341734184314031a394b1847184b4814381a281a19481939183a84398439143))).map Grid.toRows)
private def box27873_14_gram23_run0 : Option (Grid 12) := box27873_14_gram23_run0Rows.map Grid.ofRows
private theorem box27873_14_gram23_run0_eq : (box27873_14_gram17_right.bind (run row27873Orientation.signs 31 0x913090a491839083984391438043a07298b180317031403143b8a7437043b341734184314031a394b1847184b4814381a281a19481939183a84398439143)) = box27873_14_gram23_run0 := by decide +kernel

private theorem box27873_14_gram23_run : box27873_14_gram17_right.bind (run row27873Orientation.signs 31 0x913090a491839083984391438043a07298b180317031403143b8a7437043b341734184314031a394b1847184b4814381a281a19481939183a84398439143) = box27873_14_gram23_run0 :=
  box27873_14_gram23_run0_eq

def box27873_14_gram23 : Tree 12 := .close 31 0x913090a491839083984391438043a07298b180317031403143b8a7437043b341734184314031a394b1847184b4814381a281a19481939183a84398439143
private theorem box27873_14_gram23_checked : box27873_14_gram23.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram23_run (by decide +kernel)

def box27873_14_gram17 : Tree 12 := .split 3 0xb287b7818271 3 4 (159419987592209) box27873_14_gram18 box27873_14_gram23
private theorem box27873_14_gram17_checked : box27873_14_gram17.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram17_run box27873_14_gram17_left_eq box27873_14_gram17_right_eq box27873_14_gram18_checked box27873_14_gram23_checked

private def box27873_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram16_right.bind (run row27873Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27873_14_gram24_run0 : Option (Grid 12) := box27873_14_gram24_run0Rows.map Grid.ofRows
private theorem box27873_14_gram24_run0_eq : (box27873_14_gram16_right.bind (run row27873Orientation.signs 1 0x9174)) = box27873_14_gram24_run0 := by decide +kernel

private theorem box27873_14_gram24_run : box27873_14_gram16_right.bind (run row27873Orientation.signs 1 0x9174) = box27873_14_gram24_run0 :=
  box27873_14_gram24_run0_eq

private def box27873_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram24_run0 0 0 3 4 (159419987592209) false).map Grid.toRows)
private def box27873_14_gram24_left : Option (Grid 12) := box27873_14_gram24_leftRows.map Grid.ofRows
private theorem box27873_14_gram24_left_eq : splitChild? row27873Orientation.signs box27873_14_gram24_run0 0 0 3 4 (159419987592209) false = box27873_14_gram24_left := by decide +kernel

private def box27873_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram24_run0 0 0 3 4 (159419987592209) true).map Grid.toRows)
private def box27873_14_gram24_right : Option (Grid 12) := box27873_14_gram24_rightRows.map Grid.ofRows
private theorem box27873_14_gram24_right_eq : splitChild? row27873Orientation.signs box27873_14_gram24_run0 0 0 3 4 (159419987592209) true = box27873_14_gram24_right := by decide +kernel

private def box27873_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram24_left.bind (run row27873Orientation.signs 13 0x709497a4a843a7419031a394a194a094b08491438043b0414031))).map Grid.toRows)
private def box27873_14_gram25_run0 : Option (Grid 12) := box27873_14_gram25_run0Rows.map Grid.ofRows
private theorem box27873_14_gram25_run0_eq : (box27873_14_gram24_left.bind (run row27873Orientation.signs 13 0x709497a4a843a7419031a394a194a094b08491438043b0414031)) = box27873_14_gram25_run0 := by decide +kernel

private theorem box27873_14_gram25_run : box27873_14_gram24_left.bind (run row27873Orientation.signs 13 0x709497a4a843a7419031a394a194a094b08491438043b0414031) = box27873_14_gram25_run0 :=
  box27873_14_gram25_run0_eq

private def box27873_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram25_run0 0 0 1 7 (-73073171992181) false).map Grid.toRows)
private def box27873_14_gram25_left : Option (Grid 12) := box27873_14_gram25_leftRows.map Grid.ofRows
private theorem box27873_14_gram25_left_eq : splitChild? row27873Orientation.signs box27873_14_gram25_run0 0 0 1 7 (-73073171992181) false = box27873_14_gram25_left := by decide +kernel

private def box27873_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram25_run0 0 0 1 7 (-73073171992181) true).map Grid.toRows)
private def box27873_14_gram25_right : Option (Grid 12) := box27873_14_gram25_rightRows.map Grid.ofRows
private theorem box27873_14_gram25_right_eq : splitChild? row27873Orientation.signs box27873_14_gram25_run0 0 0 1 7 (-73073171992181) true = box27873_14_gram25_right := by decide +kernel

private theorem box27873_14_gram26_run : box27873_14_gram25_left.bind (run row27873Orientation.signs 0 0x0) = box27873_14_gram25_left :=
  run_from_zero row27873Orientation.signs 0 box27873_14_gram25_left

private def box27873_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram25_left 0 0 3 4 (145746480970144) false).map Grid.toRows)
private def box27873_14_gram26_left : Option (Grid 12) := box27873_14_gram26_leftRows.map Grid.ofRows
private theorem box27873_14_gram26_left_eq : splitChild? row27873Orientation.signs box27873_14_gram25_left 0 0 3 4 (145746480970144) false = box27873_14_gram26_left := by decide +kernel

private def box27873_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27873Orientation.signs box27873_14_gram25_left 0 0 3 4 (145746480970144) true).map Grid.toRows)
private def box27873_14_gram26_right : Option (Grid 12) := box27873_14_gram26_rightRows.map Grid.ofRows
private theorem box27873_14_gram26_right_eq : splitChild? row27873Orientation.signs box27873_14_gram25_left 0 0 3 4 (145746480970144) true = box27873_14_gram26_right := by decide +kernel

private def box27873_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram26_left.bind (run row27873Orientation.signs 9 0xa072a741a231a0317031a394a19491437341))).map Grid.toRows)
private def box27873_14_gram27_run0 : Option (Grid 12) := box27873_14_gram27_run0Rows.map Grid.ofRows
private theorem box27873_14_gram27_run0_eq : (box27873_14_gram26_left.bind (run row27873Orientation.signs 9 0xa072a741a231a0317031a394a19491437341)) = box27873_14_gram27_run0 := by decide +kernel

private theorem box27873_14_gram27_run : box27873_14_gram26_left.bind (run row27873Orientation.signs 9 0xa072a741a231a0317031a394a19491437341) = box27873_14_gram27_run0 :=
  box27873_14_gram27_run0_eq

def box27873_14_gram27 : Tree 12 := .close 9 0xa072a741a231a0317031a394a19491437341
private theorem box27873_14_gram27_checked : box27873_14_gram27.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27873_14_gram27_run (by decide +kernel)

private def box27873_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram26_right.bind (run row27873Orientation.signs 7 0xa072a731a231a0317031a3947341))).map Grid.toRows)
private def box27873_14_gram28_run0 : Option (Grid 12) := box27873_14_gram28_run0Rows.map Grid.ofRows
private theorem box27873_14_gram28_run0_eq : (box27873_14_gram26_right.bind (run row27873Orientation.signs 7 0xa072a731a231a0317031a3947341)) = box27873_14_gram28_run0 := by decide +kernel

private theorem box27873_14_gram28_run : box27873_14_gram26_right.bind (run row27873Orientation.signs 7 0xa072a731a231a0317031a3947341) = box27873_14_gram28_run0 :=
  box27873_14_gram28_run0_eq

def box27873_14_gram28 : Tree 12 := .close 7 0xa072a731a231a0317031a3947341
private theorem box27873_14_gram28_checked : box27873_14_gram28.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram28_run (by decide +kernel)

def box27873_14_gram26 : Tree 12 := .split 0 0x0 3 4 (145746480970144) box27873_14_gram27 box27873_14_gram28
private theorem box27873_14_gram26_checked : box27873_14_gram26.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram26_run box27873_14_gram26_left_eq box27873_14_gram26_right_eq box27873_14_gram27_checked box27873_14_gram28_checked

private def box27873_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram25_right.bind (run row27873Orientation.signs 9 0x40a990a440a3a07270b1a281a871b741a741))).map Grid.toRows)
private def box27873_14_gram29_run0 : Option (Grid 12) := box27873_14_gram29_run0Rows.map Grid.ofRows
private theorem box27873_14_gram29_run0_eq : (box27873_14_gram25_right.bind (run row27873Orientation.signs 9 0x40a990a440a3a07270b1a281a871b741a741)) = box27873_14_gram29_run0 := by decide +kernel

private theorem box27873_14_gram29_run : box27873_14_gram25_right.bind (run row27873Orientation.signs 9 0x40a990a440a3a07270b1a281a871b741a741) = box27873_14_gram29_run0 :=
  box27873_14_gram29_run0_eq

def box27873_14_gram29 : Tree 12 := .close 9 0x40a990a440a3a07270b1a281a871b741a741
private theorem box27873_14_gram29_checked : box27873_14_gram29.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram29_run (by decide +kernel)

def box27873_14_gram25 : Tree 12 := .split 13 0x709497a4a843a7419031a394a194a094b08491438043b0414031 1 7 (-73073171992181) box27873_14_gram26 box27873_14_gram29
private theorem box27873_14_gram25_checked : box27873_14_gram25.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27873_14_gram25_run box27873_14_gram25_left_eq box27873_14_gram25_right_eq box27873_14_gram26_checked box27873_14_gram29_checked

private def box27873_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27873_14_gram24_right.bind (run row27873Orientation.signs 14 0xa072a281a8718271a7417041a03170314031a394a194719491437341))).map Grid.toRows)
private def box27873_14_gram30_run0 : Option (Grid 12) := box27873_14_gram30_run0Rows.map Grid.ofRows
private theorem box27873_14_gram30_run0_eq : (box27873_14_gram24_right.bind (run row27873Orientation.signs 14 0xa072a281a8718271a7417041a03170314031a394a194719491437341)) = box27873_14_gram30_run0 := by decide +kernel

private theorem box27873_14_gram30_run : box27873_14_gram24_right.bind (run row27873Orientation.signs 14 0xa072a281a8718271a7417041a03170314031a394a194719491437341) = box27873_14_gram30_run0 :=
  box27873_14_gram30_run0_eq

def box27873_14_gram30 : Tree 12 := .close 14 0xa072a281a8718271a7417041a03170314031a394a194719491437341
private theorem box27873_14_gram30_checked : box27873_14_gram30.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27873_14_gram30_run (by decide +kernel)

def box27873_14_gram24 : Tree 12 := .split 1 0x9174 3 4 (159419987592209) box27873_14_gram25 box27873_14_gram30
private theorem box27873_14_gram24_checked : box27873_14_gram24.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram24_run box27873_14_gram24_left_eq box27873_14_gram24_right_eq box27873_14_gram25_checked box27873_14_gram30_checked

def box27873_14_gram16 : Tree 12 := .split 0 0x0 1 7 (-90782209086202) box27873_14_gram17 box27873_14_gram24
private theorem box27873_14_gram16_checked : box27873_14_gram16.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27873_14_gram16_run box27873_14_gram16_left_eq box27873_14_gram16_right_eq box27873_14_gram17_checked box27873_14_gram24_checked

def box27873_14_gram0 : Tree 12 := .split 26 0x81b471b4b784b18484b154b1b781b481438182712130321081b471b4b1847184a87484b121303210b184b781b481a04121303210 3 4 (132072974348079) box27873_14_gram1 box27873_14_gram16
private theorem box27873_14_gram0_checked : box27873_14_gram0.checkToFrom row27873Orientation.signs (fun _ => false) box27873_14_start = true :=
  Tree.checkToFrom_split_eq box27873_14_gram0_run box27873_14_gram0_left_eq box27873_14_gram0_right_eq box27873_14_gram1_checked box27873_14_gram16_checked

def box27873_14 : CoherenceTree 12 := .box box27873_14_gram0

theorem box27873_14_checked : box27873_14.withAngles row27873Pattern row27873Orientation.signs row27873Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27873Pattern) (s := row27873Orientation.signs) (cuts := row27873Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27873_14_gram0)
    box27873_14_start_eq box27873_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
