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
private def box27686_28_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1952_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_28_gram1966_run0 : Option (Grid 12) := box27686_28_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1966_run0_eq : (box27686_28_gram1952_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_28_gram1966_run0 := by decide +kernel

private theorem box27686_28_gram1966_run : box27686_28_gram1952_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_28_gram1966_run0 :=
  box27686_28_gram1966_run0_eq

private def box27686_28_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram1966_left : Option (Grid 12) := box27686_28_gram1966_leftRows.map Grid.ofRows
private theorem box27686_28_gram1966_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_run0 0 0 1 10 (130234429369519) false = box27686_28_gram1966_left := by decide +kernel

private def box27686_28_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram1966_right : Option (Grid 12) := box27686_28_gram1966_rightRows.map Grid.ofRows
private theorem box27686_28_gram1966_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_run0 0 0 1 10 (130234429369519) true = box27686_28_gram1966_right := by decide +kernel

private theorem box27686_28_gram1967_run : box27686_28_gram1966_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1966_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1966_left

private def box27686_28_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_left 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1967_left : Option (Grid 12) := box27686_28_gram1967_leftRows.map Grid.ofRows
private theorem box27686_28_gram1967_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_left 0 0 1 7 (-84321838097613) false = box27686_28_gram1967_left := by decide +kernel

private def box27686_28_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_left 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1967_right : Option (Grid 12) := box27686_28_gram1967_rightRows.map Grid.ofRows
private theorem box27686_28_gram1967_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_left 0 0 1 7 (-84321838097613) true = box27686_28_gram1967_right := by decide +kernel

private def box27686_28_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1967_left.bind (run row27686Orientation.signs 32 0x93a8987387a1a341a490a940974081939173a073a0919031917498a3a98397839873a94098409740914097a387a384938073a3414031a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1968_run0 : Option (Grid 12) := box27686_28_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1968_run0_eq : (box27686_28_gram1967_left.bind (run row27686Orientation.signs 32 0x93a8987387a1a341a490a940974081939173a073a0919031917498a3a98397839873a94098409740914097a387a384938073a3414031a940984084a787a380a38493a073a471a37143717031)) = box27686_28_gram1968_run0 := by decide +kernel

private def box27686_28_gram1968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1968_run0.bind (run row27686Orientation.signs 6 0x93a8987387a1a341a490a940))).map Grid.toRows)
private def box27686_28_gram1968_run32 : Option (Grid 12) := box27686_28_gram1968_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1968_run32_eq : (box27686_28_gram1968_run0.bind (run row27686Orientation.signs 6 0x93a8987387a1a341a490a940)) = box27686_28_gram1968_run32 := by decide +kernel

private theorem box27686_28_gram1968_run : box27686_28_gram1967_left.bind (run row27686Orientation.signs 38 0x93a8987387a1a341a490a940974081939173a073a0919031917498a3a98397839873a94098409740914097a387a384938073a3414031a940984084a787a380a38493a073a471a37143717031) = box27686_28_gram1968_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x93a8987387a1a341a490a940974081939173a073a0919031917498a3a98397839873a94098409740914097a387a384938073a3414031a940984084a787a380a38493a073a471a37143717031 box27686_28_gram1968_run0_eq (box27686_28_gram1968_run32_eq)

def box27686_28_gram1968 : Tree 12 := .close 38 0x93a8987387a1a341a490a940974081939173a073a0919031917498a3a98397839873a94098409740914097a387a384938073a3414031a940984084a787a380a38493a073a471a37143717031
private theorem box27686_28_gram1968_checked : box27686_28_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1967_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1968_run (by decide +kernel)

private def box27686_28_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1967_right.bind (run row27686Orientation.signs 32 0xa940974090a38193a9839873a073a05170515031a94098409740914087a3a073807384715371a34150419731403184a7a67587a3914387a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_28_gram1969_run0 : Option (Grid 12) := box27686_28_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1969_run0_eq : (box27686_28_gram1967_right.bind (run row27686Orientation.signs 32 0xa940974090a38193a9839873a073a05170515031a94098409740914087a3a073807384715371a34150419731403184a7a67587a3914387a175a1a471a371637143717031)) = box27686_28_gram1969_run0 := by decide +kernel

private def box27686_28_gram1969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1969_run0.bind (run row27686Orientation.signs 2 0xa9409740))).map Grid.toRows)
private def box27686_28_gram1969_run32 : Option (Grid 12) := box27686_28_gram1969_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1969_run32_eq : (box27686_28_gram1969_run0.bind (run row27686Orientation.signs 2 0xa9409740)) = box27686_28_gram1969_run32 := by decide +kernel

private theorem box27686_28_gram1969_run : box27686_28_gram1967_right.bind (run row27686Orientation.signs 34 0xa940974090a38193a9839873a073a05170515031a94098409740914087a3a073807384715371a34150419731403184a7a67587a3914387a175a1a471a371637143717031) = box27686_28_gram1969_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa940974090a38193a9839873a073a05170515031a94098409740914087a3a073807384715371a34150419731403184a7a67587a3914387a175a1a471a371637143717031 box27686_28_gram1969_run0_eq (box27686_28_gram1969_run32_eq)

private def box27686_28_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1969_run32 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram1969_left : Option (Grid 12) := box27686_28_gram1969_leftRows.map Grid.ofRows
private theorem box27686_28_gram1969_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1969_run32 0 0 3 7 (38598383364183) false = box27686_28_gram1969_left := by decide +kernel

private def box27686_28_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1969_run32 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram1969_right : Option (Grid 12) := box27686_28_gram1969_rightRows.map Grid.ofRows
private theorem box27686_28_gram1969_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1969_run32 0 0 3 7 (38598383364183) true = box27686_28_gram1969_right := by decide +kernel

private def box27686_28_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1969_left.bind (run row27686Orientation.signs 32 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a38193a9839873a273827352732173a073a65363528741a34140313270a9409740914087a390a38493819398735273a073914363728471a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1970_run0 : Option (Grid 12) := box27686_28_gram1970_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1970_run0_eq : (box27686_28_gram1969_left.bind (run row27686Orientation.signs 32 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a38193a9839873a273827352732173a073a65363528741a34140313270a9409740914087a390a38493819398735273a073914363728471a3715371437170313270)) = box27686_28_gram1970_run0 := by decide +kernel

private def box27686_28_gram1970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1970_run0.bind (run row27686Orientation.signs 25 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a3))).map Grid.toRows)
private def box27686_28_gram1970_run32 : Option (Grid 12) := box27686_28_gram1970_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1970_run32_eq : (box27686_28_gram1970_run0.bind (run row27686Orientation.signs 25 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a3)) = box27686_28_gram1970_run32 := by decide +kernel

private theorem box27686_28_gram1970_run : box27686_28_gram1969_left.bind (run row27686Orientation.signs 57 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a38193a9839873a273827352732173a073a65363528741a34140313270a9409740914087a390a38493819398735273a073914363728471a3715371437170313270) = box27686_28_gram1970_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a38193a9839873a273827352732173a073a65363528741a34140313270a9409740914087a390a38493819398735273a073914363728471a3715371437170313270 box27686_28_gram1970_run0_eq (box27686_28_gram1970_run32_eq)

def box27686_28_gram1970 : Tree 12 := .close 57 0xa165a693a38261828261a94086b996b861a598a396a390a3819382736352a6218621a940914086b961a598a387a396a390a38193a9839873a273827352732173a073a65363528741a34140313270a9409740914087a390a38493819398735273a073914363728471a3715371437170313270
private theorem box27686_28_gram1970_checked : box27686_28_gram1970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1969_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1970_run (by decide +kernel)

private def box27686_28_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1969_right.bind (run row27686Orientation.signs 32 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a94086b961a5917498a396a381939783a273827352732173a65390436352874140313270a94098a387a38493a9835273a07363726072a37163715371437170313270))).map Grid.toRows)
private def box27686_28_gram1971_run0 : Option (Grid 12) := box27686_28_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1971_run0_eq : (box27686_28_gram1969_right.bind (run row27686Orientation.signs 32 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a94086b961a5917498a396a381939783a273827352732173a65390436352874140313270a94098a387a38493a9835273a07363726072a37163715371437170313270)) = box27686_28_gram1971_run0 := by decide +kernel

private def box27686_28_gram1971_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1971_run0.bind (run row27686Orientation.signs 32 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a940))).map Grid.toRows)
private def box27686_28_gram1971_run32 : Option (Grid 12) := box27686_28_gram1971_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1971_run32_eq : (box27686_28_gram1971_run0.bind (run row27686Orientation.signs 32 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a940)) = box27686_28_gram1971_run32 := by decide +kernel

private theorem box27686_28_gram1971_run : box27686_28_gram1969_right.bind (run row27686Orientation.signs 64 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a94086b961a5917498a396a381939783a273827352732173a65390436352874140313270a94098a387a38493a9835273a07363726072a37163715371437170313270) = box27686_28_gram1971_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a94086b961a5917498a396a381939783a273827352732173a65390436352874140313270a94098a387a38493a9835273a07363726072a37163715371437170313270 box27686_28_gram1971_run0_eq (box27686_28_gram1971_run32_eq)

def box27686_28_gram1971 : Tree 12 := .close 64 0x9761762061a960a996b8a695a685617591749783987385737692956287a19571857187419031862192a0974086b996b898a396a392a38193917363528621a94086b961a5917498a396a381939783a273827352732173a65390436352874140313270a94098a387a38493a9835273a07363726072a37163715371437170313270
private theorem box27686_28_gram1971_checked : box27686_28_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1969_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1971_run (by decide +kernel)

def box27686_28_gram1969 : Tree 12 := .split 34 0xa940974090a38193a9839873a073a05170515031a94098409740914087a3a073807384715371a34150419731403184a7a67587a3914387a175a1a471a371637143717031 3 7 (38598383364183) box27686_28_gram1970 box27686_28_gram1971
private theorem box27686_28_gram1969_checked : box27686_28_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1967_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1969_run box27686_28_gram1969_left_eq box27686_28_gram1969_right_eq box27686_28_gram1970_checked box27686_28_gram1971_checked

def box27686_28_gram1967 : Tree 12 := .split 0 0x0 1 7 (-84321838097613) box27686_28_gram1968 box27686_28_gram1969
private theorem box27686_28_gram1967_checked : box27686_28_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1966_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1967_run box27686_28_gram1967_left_eq box27686_28_gram1967_right_eq box27686_28_gram1968_checked box27686_28_gram1969_checked

private theorem box27686_28_gram1972_run : box27686_28_gram1966_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1966_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1966_right

private def box27686_28_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_right 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram1972_left : Option (Grid 12) := box27686_28_gram1972_leftRows.map Grid.ofRows
private theorem box27686_28_gram1972_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_right 0 0 1 7 (-84321838097613) false = box27686_28_gram1972_left := by decide +kernel

private def box27686_28_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1966_right 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram1972_right : Option (Grid 12) := box27686_28_gram1972_rightRows.map Grid.ofRows
private theorem box27686_28_gram1972_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1966_right 0 0 1 7 (-84321838097613) true = box27686_28_gram1972_right := by decide +kernel

private def box27686_28_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1972_left.bind (run row27686Orientation.signs 20 0x84718193987398409740914084a797a387a380a3a3414031a940a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1973_run0 : Option (Grid 12) := box27686_28_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1973_run0_eq : (box27686_28_gram1972_left.bind (run row27686Orientation.signs 20 0x84718193987398409740914084a797a387a380a3a3414031a940a073914375a1a471a37143717031)) = box27686_28_gram1973_run0 := by decide +kernel

private theorem box27686_28_gram1973_run : box27686_28_gram1972_left.bind (run row27686Orientation.signs 20 0x84718193987398409740914084a797a387a380a3a3414031a940a073914375a1a471a37143717031) = box27686_28_gram1973_run0 :=
  box27686_28_gram1973_run0_eq

private def box27686_28_gram1973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1973_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram1973_left : Option (Grid 12) := box27686_28_gram1973_leftRows.map Grid.ofRows
private theorem box27686_28_gram1973_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1973_run0 0 0 3 7 (38598383364183) false = box27686_28_gram1973_left := by decide +kernel

private def box27686_28_gram1973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1973_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram1973_right : Option (Grid 12) := box27686_28_gram1973_rightRows.map Grid.ofRows
private theorem box27686_28_gram1973_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1973_run0 0 0 3 7 (38598383364183) true = box27686_28_gram1973_right := by decide +kernel

private def box27686_28_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1973_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b193819397839873b57397409140b398b79487a392a3a983b7839873a2735273a07390738741a341403132709740b39887a3849381939783987390739143537143717031))).map Grid.toRows)
private def box27686_28_gram1974_run0 : Option (Grid 12) := box27686_28_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1974_run0_eq : (box27686_28_gram1973_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b193819397839873b57397409140b398b79487a392a3a983b7839873a2735273a07390738741a341403132709740b39887a3849381939783987390739143537143717031)) = box27686_28_gram1974_run0 := by decide +kernel

private def box27686_28_gram1974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1974_run0.bind (run row27686Orientation.signs 20 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b1938193))).map Grid.toRows)
private def box27686_28_gram1974_run32 : Option (Grid 12) := box27686_28_gram1974_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1974_run32_eq : (box27686_28_gram1974_run0.bind (run row27686Orientation.signs 20 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b1938193)) = box27686_28_gram1974_run32 := by decide +kernel

private theorem box27686_28_gram1974_run : box27686_28_gram1973_left.bind (run row27686Orientation.signs 52 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b193819397839873b57397409140b398b79487a392a3a983b7839873a2735273a07390738741a341403132709740b39887a3849381939783987390739143537143717031) = box27686_28_gram1974_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b193819397839873b57397409140b398b79487a392a3a983b7839873a2735273a07390738741a341403132709740b39887a3849381939783987390739143537143717031 box27686_28_gram1974_run0_eq (box27686_28_gram1974_run32_eq)

def box27686_28_gram1974 : Tree 12 := .close 52 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba8192a0a940b398b198b265b7938793b193819397839873b57397409140b398b79487a392a3a983b7839873a2735273a07390738741a341403132709740b39887a3849381939783987390739143537143717031
private theorem box27686_28_gram1974_checked : box27686_28_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1973_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1974_run (by decide +kernel)

private def box27686_28_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1973_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b1989174b793879381939783b1839873a273527397409140b39898a387a3a9839073a34140313270a9409740a0739143537143717031))).map Grid.toRows)
private def box27686_28_gram1975_run0 : Option (Grid 12) := box27686_28_gram1975_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1975_run0_eq : (box27686_28_gram1973_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b1989174b793879381939783b1839873a273527397409140b39898a387a3a9839073a34140313270a9409740a0739143537143717031)) = box27686_28_gram1975_run0 := by decide +kernel

private def box27686_28_gram1975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1975_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3))).map Grid.toRows)
private def box27686_28_gram1975_run32 : Option (Grid 12) := box27686_28_gram1975_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1975_run32_eq : (box27686_28_gram1975_run0.bind (run row27686Orientation.signs 11 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3)) = box27686_28_gram1975_run32 := by decide +kernel

private theorem box27686_28_gram1975_run : box27686_28_gram1973_right.bind (run row27686Orientation.signs 43 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b1989174b793879381939783b1839873a273527397409140b39898a387a3a9839073a34140313270a9409740a0739143537143717031) = box27686_28_gram1975_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b1989174b793879381939783b1839873a273527397409140b39898a387a3a9839073a34140313270a9409740a0739143537143717031 box27686_28_gram1975_run0_eq (box27686_28_gram1975_run32_eq)

def box27686_28_gram1975 : Tree 12 := .close 43 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b1989174b793879381939783b1839873a273527397409140b39898a387a3a9839073a34140313270a9409740a0739143537143717031
private theorem box27686_28_gram1975_checked : box27686_28_gram1975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1973_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1975_run (by decide +kernel)

def box27686_28_gram1973 : Tree 12 := .split 20 0x84718193987398409740914084a797a387a380a3a3414031a940a073914375a1a471a37143717031 3 7 (38598383364183) box27686_28_gram1974 box27686_28_gram1975
private theorem box27686_28_gram1973_checked : box27686_28_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1972_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1973_run box27686_28_gram1973_left_eq box27686_28_gram1973_right_eq box27686_28_gram1974_checked box27686_28_gram1975_checked

private def box27686_28_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1972_right.bind (run row27686Orientation.signs 14 0xa94098408073a051a3415041403184a787a375a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1976_run0 : Option (Grid 12) := box27686_28_gram1976_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1976_run0_eq : (box27686_28_gram1972_right.bind (run row27686Orientation.signs 14 0xa94098408073a051a3415041403184a787a375a1a471a37143717031)) = box27686_28_gram1976_run0 := by decide +kernel

private theorem box27686_28_gram1976_run : box27686_28_gram1972_right.bind (run row27686Orientation.signs 14 0xa94098408073a051a3415041403184a787a375a1a471a37143717031) = box27686_28_gram1976_run0 :=
  box27686_28_gram1976_run0_eq

private def box27686_28_gram1976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1976_run0 0 0 3 7 (38598383364183) false).map Grid.toRows)
private def box27686_28_gram1976_left : Option (Grid 12) := box27686_28_gram1976_leftRows.map Grid.ofRows
private theorem box27686_28_gram1976_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1976_run0 0 0 3 7 (38598383364183) false = box27686_28_gram1976_left := by decide +kernel

private def box27686_28_gram1976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1976_run0 0 0 3 7 (38598383364183) true).map Grid.toRows)
private def box27686_28_gram1976_right : Option (Grid 12) := box27686_28_gram1976_rightRows.map Grid.ofRows
private theorem box27686_28_gram1976_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1976_run0 0 0 3 7 (38598383364183) true = box27686_28_gram1976_right := by decide +kernel

private def box27686_28_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1976_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940974061a59731a621914061a587a392a3a983a2732173a073a65390436352a34140313270984084a787a380a384935273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1977_run0 : Option (Grid 12) := box27686_28_gram1977_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1977_run0_eq : (box27686_28_gram1976_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940974061a59731a621914061a587a392a3a983a2732173a073a65390436352a34140313270984084a787a380a384935273a07391436372a3715371437170313270)) = box27686_28_gram1977_run0 := by decide +kernel

private def box27686_28_gram1977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1977_run0.bind (run row27686Orientation.signs 25 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940))).map Grid.toRows)
private def box27686_28_gram1977_run32 : Option (Grid 12) := box27686_28_gram1977_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1977_run32_eq : (box27686_28_gram1977_run0.bind (run row27686Orientation.signs 25 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940)) = box27686_28_gram1977_run32 := by decide +kernel

private theorem box27686_28_gram1977_run : box27686_28_gram1976_left.bind (run row27686Orientation.signs 57 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940974061a59731a621914061a587a392a3a983a2732173a073a65390436352a34140313270984084a787a380a384935273a07391436372a3715371437170313270) = box27686_28_gram1977_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940974061a59731a621914061a587a392a3a983a2732173a073a65390436352a34140313270984084a787a380a384935273a07391436372a3715371437170313270 box27686_28_gram1977_run0_eq (box27686_28_gram1977_run32_eq)

def box27686_28_gram1977 : Tree 12 := .close 57 0x96b898b69873967186217621974086b996b861a596719731a62186217621914061a590a38193987382737692a62192a0a940974061a59731a621914061a587a392a3a983a2732173a073a65390436352a34140313270984084a787a380a384935273a07391436372a3715371437170313270
private theorem box27686_28_gram1977_checked : box27686_28_gram1977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1976_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1977_run (by decide +kernel)

private def box27686_28_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1976_right.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a621914061a592a384938193a98397839873a2732173a6536352403192a03270a94098409740914084a797a387a380a35273a073914390436372a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram1978_run0 : Option (Grid 12) := box27686_28_gram1978_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1978_run0_eq : (box27686_28_gram1976_right.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a621914061a592a384938193a98397839873a2732173a6536352403192a03270a94098409740914084a797a387a380a35273a073914390436372a3715371437170313270)) = box27686_28_gram1978_run0 := by decide +kernel

private def box27686_28_gram1978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1978_run0.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a6219140))).map Grid.toRows)
private def box27686_28_gram1978_run32 : Option (Grid 12) := box27686_28_gram1978_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1978_run32_eq : (box27686_28_gram1978_run0.bind (run row27686Orientation.signs 32 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a6219140)) = box27686_28_gram1978_run32 := by decide +kernel

private def box27686_28_gram1978_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1978_run32.bind (run row27686Orientation.signs 11 0x8197918798b697a387a3a9838173a382873296718261))).map Grid.toRows)
private def box27686_28_gram1978_run64 : Option (Grid 12) := box27686_28_gram1978_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1978_run64_eq : (box27686_28_gram1978_run32.bind (run row27686Orientation.signs 11 0x8197918798b697a387a3a9838173a382873296718261)) = box27686_28_gram1978_run64 := by decide +kernel

private theorem box27686_28_gram1978_run : box27686_28_gram1976_right.bind (run row27686Orientation.signs 75 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a621914061a592a384938193a98397839873a2732173a6536352403192a03270a94098409740914084a797a387a380a35273a073914390436372a3715371437170313270) = box27686_28_gram1978_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a621914061a592a384938193a98397839873a2732173a6536352403192a03270a94098409740914084a797a387a380a35273a073914390436372a3715371437170313270 box27686_28_gram1978_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a6219140 box27686_28_gram1978_run32_eq (box27686_28_gram1978_run64_eq))

def box27686_28_gram1978 : Tree 12 := .close 75 0x8197918798b697a387a3a9838173a38287329671826186217621974086b996b861a5827396718741a6218621762161a581938273769284718741a621914061a5819398739031a6219740914061a584719031a621914061a592a384938193a98397839873a2732173a6536352403192a03270a94098409740914084a797a387a380a35273a073914390436372a3715371437170313270
private theorem box27686_28_gram1978_checked : box27686_28_gram1978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1976_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1978_run (by decide +kernel)

def box27686_28_gram1976 : Tree 12 := .split 14 0xa94098408073a051a3415041403184a787a375a1a471a37143717031 3 7 (38598383364183) box27686_28_gram1977 box27686_28_gram1978
private theorem box27686_28_gram1976_checked : box27686_28_gram1976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1972_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1976_run box27686_28_gram1976_left_eq box27686_28_gram1976_right_eq box27686_28_gram1977_checked box27686_28_gram1978_checked

def box27686_28_gram1972 : Tree 12 := .split 0 0x0 1 7 (-84321838097613) box27686_28_gram1973 box27686_28_gram1976
private theorem box27686_28_gram1972_checked : box27686_28_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1966_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1972_run box27686_28_gram1972_left_eq box27686_28_gram1972_right_eq box27686_28_gram1973_checked box27686_28_gram1976_checked

def box27686_28_gram1966 : Tree 12 := .split 2 0x92303270 1 10 (130234429369519) box27686_28_gram1967 box27686_28_gram1972
theorem box27686_28_gram1966_checked : box27686_28_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1952_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1966_run box27686_28_gram1966_left_eq box27686_28_gram1966_right_eq box27686_28_gram1967_checked box27686_28_gram1972_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
