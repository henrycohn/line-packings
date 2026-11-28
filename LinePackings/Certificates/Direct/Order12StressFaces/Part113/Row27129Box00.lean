module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27129_0_start : Option (Grid 12) := box27129_0_startRows.map Grid.ofRows
private theorem box27129_0_start_eq : (some (angleStart row27129Pattern row27129Cuts (203787883138514, 204157319045446))) = box27129_0_start := by decide +kernel

private def box27129_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_start.bind (run row27129Orientation.signs 10 0x21303210649554a350a3a153a043904190312130))).map Grid.toRows)
private def box27129_0_gram0_run0 : Option (Grid 12) := box27129_0_gram0_run0Rows.map Grid.ofRows
private theorem box27129_0_gram0_run0_eq : (box27129_0_start.bind (run row27129Orientation.signs 10 0x21303210649554a350a3a153a043904190312130)) = box27129_0_gram0_run0 := by decide +kernel

private theorem box27129_0_gram0_run : box27129_0_start.bind (run row27129Orientation.signs 10 0x21303210649554a350a3a153a043904190312130) = box27129_0_gram0_run0 :=
  box27129_0_gram0_run0_eq

private def box27129_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram0_run0 0 0 0 6 (108883598559678) false).map Grid.toRows)
private def box27129_0_gram0_left : Option (Grid 12) := box27129_0_gram0_leftRows.map Grid.ofRows
private theorem box27129_0_gram0_left_eq : splitChild? row27129Orientation.signs box27129_0_gram0_run0 0 0 0 6 (108883598559678) false = box27129_0_gram0_left := by decide +kernel

private def box27129_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram0_run0 0 0 0 6 (108883598559678) true).map Grid.toRows)
private def box27129_0_gram0_right : Option (Grid 12) := box27129_0_gram0_rightRows.map Grid.ofRows
private theorem box27129_0_gram0_right_eq : splitChild? row27129Orientation.signs box27129_0_gram0_run0 0 0 0 6 (108883598559678) true = box27129_0_gram0_right := by decide +kernel

private theorem box27129_0_gram1_run : box27129_0_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_0_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_0_gram0_left

private def box27129_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram0_left 0 0 4 6 (-113794553694856) false).map Grid.toRows)
private def box27129_0_gram1_left : Option (Grid 12) := box27129_0_gram1_leftRows.map Grid.ofRows
private theorem box27129_0_gram1_left_eq : splitChild? row27129Orientation.signs box27129_0_gram0_left 0 0 4 6 (-113794553694856) false = box27129_0_gram1_left := by decide +kernel

private def box27129_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram0_left 0 0 4 6 (-113794553694856) true).map Grid.toRows)
private def box27129_0_gram1_right : Option (Grid 12) := box27129_0_gram1_rightRows.map Grid.ofRows
private theorem box27129_0_gram1_right_eq : splitChild? row27129Orientation.signs box27129_0_gram0_left 0 0 4 6 (-113794553694856) true = box27129_0_gram1_right := by decide +kernel

private def box27129_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_0_gram2_run0 : Option (Grid 12) := box27129_0_gram2_run0Rows.map Grid.ofRows
private theorem box27129_0_gram2_run0_eq : (box27129_0_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_0_gram2_run0 := by decide +kernel

private theorem box27129_0_gram2_run : box27129_0_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_0_gram2_run0 :=
  box27129_0_gram2_run0_eq

private def box27129_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram2_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box27129_0_gram2_left : Option (Grid 12) := box27129_0_gram2_leftRows.map Grid.ofRows
private theorem box27129_0_gram2_left_eq : splitChild? row27129Orientation.signs box27129_0_gram2_run0 0 0 0 6 (61246738316794) false = box27129_0_gram2_left := by decide +kernel

private def box27129_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram2_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box27129_0_gram2_right : Option (Grid 12) := box27129_0_gram2_rightRows.map Grid.ofRows
private theorem box27129_0_gram2_right_eq : splitChild? row27129Orientation.signs box27129_0_gram2_run0 0 0 0 6 (61246738316794) true = box27129_0_gram2_right := by decide +kernel

private def box27129_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190))).map Grid.toRows)
private def box27129_0_gram3_run0 : Option (Grid 12) := box27129_0_gram3_run0Rows.map Grid.ofRows
private theorem box27129_0_gram3_run0_eq : (box27129_0_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190)) = box27129_0_gram3_run0 := by decide +kernel

private theorem box27129_0_gram3_run : box27129_0_gram2_left.bind (run row27129Orientation.signs 3 0x609490616190) = box27129_0_gram3_run0 :=
  box27129_0_gram3_run0_eq

def box27129_0_gram3 : Tree 12 := .close 3 0x609490616190
private theorem box27129_0_gram3_checked : box27129_0_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram3_run (by decide +kernel)

private theorem box27129_0_gram4_run : box27129_0_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_0_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_0_gram2_right

private def box27129_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram2_right 0 0 4 6 (-158975936370151) false).map Grid.toRows)
private def box27129_0_gram4_left : Option (Grid 12) := box27129_0_gram4_leftRows.map Grid.ofRows
private theorem box27129_0_gram4_left_eq : splitChild? row27129Orientation.signs box27129_0_gram2_right 0 0 4 6 (-158975936370151) false = box27129_0_gram4_left := by decide +kernel

private def box27129_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram2_right 0 0 4 6 (-158975936370151) true).map Grid.toRows)
private def box27129_0_gram4_right : Option (Grid 12) := box27129_0_gram4_rightRows.map Grid.ofRows
private theorem box27129_0_gram4_right_eq : splitChild? row27129Orientation.signs box27129_0_gram2_right 0 0 4 6 (-158975936370151) true = box27129_0_gram4_right := by decide +kernel

private def box27129_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram4_left.bind (run row27129Orientation.signs 8 0x40a6a09690a460a4a094a964a0649064))).map Grid.toRows)
private def box27129_0_gram5_run0 : Option (Grid 12) := box27129_0_gram5_run0Rows.map Grid.ofRows
private theorem box27129_0_gram5_run0_eq : (box27129_0_gram4_left.bind (run row27129Orientation.signs 8 0x40a6a09690a460a4a094a964a0649064)) = box27129_0_gram5_run0 := by decide +kernel

private theorem box27129_0_gram5_run : box27129_0_gram4_left.bind (run row27129Orientation.signs 8 0x40a6a09690a460a4a094a964a0649064) = box27129_0_gram5_run0 :=
  box27129_0_gram5_run0_eq

def box27129_0_gram5 : Tree 12 := .close 8 0x40a6a09690a460a4a094a964a0649064
private theorem box27129_0_gram5_checked : box27129_0_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram5_run (by decide +kernel)

private def box27129_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram4_right.bind (run row27129Orientation.signs 3 0xa096a964a064))).map Grid.toRows)
private def box27129_0_gram6_run0 : Option (Grid 12) := box27129_0_gram6_run0Rows.map Grid.ofRows
private theorem box27129_0_gram6_run0_eq : (box27129_0_gram4_right.bind (run row27129Orientation.signs 3 0xa096a964a064)) = box27129_0_gram6_run0 := by decide +kernel

private theorem box27129_0_gram6_run : box27129_0_gram4_right.bind (run row27129Orientation.signs 3 0xa096a964a064) = box27129_0_gram6_run0 :=
  box27129_0_gram6_run0_eq

def box27129_0_gram6 : Tree 12 := .close 3 0xa096a964a064
private theorem box27129_0_gram6_checked : box27129_0_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram6_run (by decide +kernel)

def box27129_0_gram4 : Tree 12 := .split 0 0x0 4 6 (-158975936370151) box27129_0_gram5 box27129_0_gram6
private theorem box27129_0_gram4_checked : box27129_0_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_0_gram4_run box27129_0_gram4_left_eq box27129_0_gram4_right_eq box27129_0_gram5_checked box27129_0_gram6_checked

def box27129_0_gram2 : Tree 12 := .split 1 0x61a4 0 6 (61246738316794) box27129_0_gram3 box27129_0_gram4
private theorem box27129_0_gram2_checked : box27129_0_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_0_gram2_run box27129_0_gram2_left_eq box27129_0_gram2_right_eq box27129_0_gram3_checked box27129_0_gram4_checked

private def box27129_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460))).map Grid.toRows)
private def box27129_0_gram7_run0 : Option (Grid 12) := box27129_0_gram7_run0Rows.map Grid.ofRows
private theorem box27129_0_gram7_run0_eq : (box27129_0_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460)) = box27129_0_gram7_run0 := by decide +kernel

private theorem box27129_0_gram7_run : box27129_0_gram1_right.bind (run row27129Orientation.signs 3 0x506450415460) = box27129_0_gram7_run0 :=
  box27129_0_gram7_run0_eq

def box27129_0_gram7 : Tree 12 := .close 3 0x506450415460
private theorem box27129_0_gram7_checked : box27129_0_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram7_run (by decide +kernel)

def box27129_0_gram1 : Tree 12 := .split 0 0x0 4 6 (-113794553694856) box27129_0_gram2 box27129_0_gram7
private theorem box27129_0_gram1_checked : box27129_0_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_0_gram1_run box27129_0_gram1_left_eq box27129_0_gram1_right_eq box27129_0_gram2_checked box27129_0_gram7_checked

private def box27129_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram0_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_0_gram8_run0 : Option (Grid 12) := box27129_0_gram8_run0Rows.map Grid.ofRows
private theorem box27129_0_gram8_run0_eq : (box27129_0_gram0_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_0_gram8_run0 := by decide +kernel

private theorem box27129_0_gram8_run : box27129_0_gram0_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_0_gram8_run0 :=
  box27129_0_gram8_run0_eq

private def box27129_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram8_run0 0 0 4 6 (-113794553694856) false).map Grid.toRows)
private def box27129_0_gram8_left : Option (Grid 12) := box27129_0_gram8_leftRows.map Grid.ofRows
private theorem box27129_0_gram8_left_eq : splitChild? row27129Orientation.signs box27129_0_gram8_run0 0 0 4 6 (-113794553694856) false = box27129_0_gram8_left := by decide +kernel

private def box27129_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram8_run0 0 0 4 6 (-113794553694856) true).map Grid.toRows)
private def box27129_0_gram8_right : Option (Grid 12) := box27129_0_gram8_rightRows.map Grid.ofRows
private theorem box27129_0_gram8_right_eq : splitChild? row27129Orientation.signs box27129_0_gram8_run0 0 0 4 6 (-113794553694856) true = box27129_0_gram8_right := by decide +kernel

private theorem box27129_0_gram9_run : box27129_0_gram8_left.bind (run row27129Orientation.signs 0 0x0) = box27129_0_gram8_left :=
  run_from_zero row27129Orientation.signs 0 box27129_0_gram8_left

private def box27129_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram8_left 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27129_0_gram9_left : Option (Grid 12) := box27129_0_gram9_leftRows.map Grid.ofRows
private theorem box27129_0_gram9_left_eq : splitChild? row27129Orientation.signs box27129_0_gram8_left 0 0 0 6 (156520458802562) false = box27129_0_gram9_left := by decide +kernel

private def box27129_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram8_left 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27129_0_gram9_right : Option (Grid 12) := box27129_0_gram9_rightRows.map Grid.ofRows
private theorem box27129_0_gram9_right_eq : splitChild? row27129Orientation.signs box27129_0_gram8_left 0 0 0 6 (156520458802562) true = box27129_0_gram9_right := by decide +kernel

private theorem box27129_0_gram10_run : box27129_0_gram9_left.bind (run row27129Orientation.signs 0 0x0) = box27129_0_gram9_left :=
  run_from_zero row27129Orientation.signs 0 box27129_0_gram9_left

private def box27129_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram9_left 0 0 4 6 (-158975936370151) false).map Grid.toRows)
private def box27129_0_gram10_left : Option (Grid 12) := box27129_0_gram10_leftRows.map Grid.ofRows
private theorem box27129_0_gram10_left_eq : splitChild? row27129Orientation.signs box27129_0_gram9_left 0 0 4 6 (-158975936370151) false = box27129_0_gram10_left := by decide +kernel

private def box27129_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram9_left 0 0 4 6 (-158975936370151) true).map Grid.toRows)
private def box27129_0_gram10_right : Option (Grid 12) := box27129_0_gram10_rightRows.map Grid.ofRows
private theorem box27129_0_gram10_right_eq : splitChild? row27129Orientation.signs box27129_0_gram9_left 0 0 4 6 (-158975936370151) true = box27129_0_gram10_right := by decide +kernel

private def box27129_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram10_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_0_gram11_run0 : Option (Grid 12) := box27129_0_gram11_run0Rows.map Grid.ofRows
private theorem box27129_0_gram11_run0_eq : (box27129_0_gram10_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_0_gram11_run0 := by decide +kernel

private theorem box27129_0_gram11_run : box27129_0_gram10_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_0_gram11_run0 :=
  box27129_0_gram11_run0_eq

private def box27129_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram11_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27129_0_gram11_left : Option (Grid 12) := box27129_0_gram11_leftRows.map Grid.ofRows
private theorem box27129_0_gram11_left_eq : splitChild? row27129Orientation.signs box27129_0_gram11_run0 0 0 0 6 (132702028681120) false = box27129_0_gram11_left := by decide +kernel

private def box27129_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram11_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27129_0_gram11_right : Option (Grid 12) := box27129_0_gram11_rightRows.map Grid.ofRows
private theorem box27129_0_gram11_right_eq : splitChild? row27129Orientation.signs box27129_0_gram11_run0 0 0 0 6 (132702028681120) true = box27129_0_gram11_right := by decide +kernel

private def box27129_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram11_left.bind (run row27129Orientation.signs 17 0x32404230321042a632a663944231a290931063104296a062a2919261906121606140))).map Grid.toRows)
private def box27129_0_gram12_run0 : Option (Grid 12) := box27129_0_gram12_run0Rows.map Grid.ofRows
private theorem box27129_0_gram12_run0_eq : (box27129_0_gram11_left.bind (run row27129Orientation.signs 17 0x32404230321042a632a663944231a290931063104296a062a2919261906121606140)) = box27129_0_gram12_run0 := by decide +kernel

private theorem box27129_0_gram12_run : box27129_0_gram11_left.bind (run row27129Orientation.signs 17 0x32404230321042a632a663944231a290931063104296a062a2919261906121606140) = box27129_0_gram12_run0 :=
  box27129_0_gram12_run0_eq

def box27129_0_gram12 : Tree 12 := .close 17 0x32404230321042a632a663944231a290931063104296a062a2919261906121606140
private theorem box27129_0_gram12_checked : box27129_0_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram12_run (by decide +kernel)

private def box27129_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram11_right.bind (run row27129Orientation.signs 28 0x651050a770a550a3a053a06270425341423154a0a290a94075403210a28742a6a053a0627062a29182915461926190615061216061406120))).map Grid.toRows)
private def box27129_0_gram13_run0 : Option (Grid 12) := box27129_0_gram13_run0Rows.map Grid.ofRows
private theorem box27129_0_gram13_run0_eq : (box27129_0_gram11_right.bind (run row27129Orientation.signs 28 0x651050a770a550a3a053a06270425341423154a0a290a94075403210a28742a6a053a0627062a29182915461926190615061216061406120)) = box27129_0_gram13_run0 := by decide +kernel

private theorem box27129_0_gram13_run : box27129_0_gram11_right.bind (run row27129Orientation.signs 28 0x651050a770a550a3a053a06270425341423154a0a290a94075403210a28742a6a053a0627062a29182915461926190615061216061406120) = box27129_0_gram13_run0 :=
  box27129_0_gram13_run0_eq

def box27129_0_gram13 : Tree 12 := .close 28 0x651050a770a550a3a053a06270425341423154a0a290a94075403210a28742a6a053a0627062a29182915461926190615061216061406120
private theorem box27129_0_gram13_checked : box27129_0_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram13_run (by decide +kernel)

def box27129_0_gram11 : Tree 12 := .split 1 0xa964 0 6 (132702028681120) box27129_0_gram12 box27129_0_gram13
private theorem box27129_0_gram11_checked : box27129_0_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27129_0_gram11_run box27129_0_gram11_left_eq box27129_0_gram11_right_eq box27129_0_gram12_checked box27129_0_gram13_checked

private def box27129_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram10_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_0_gram14_run0 : Option (Grid 12) := box27129_0_gram14_run0Rows.map Grid.ofRows
private theorem box27129_0_gram14_run0_eq : (box27129_0_gram10_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_0_gram14_run0 := by decide +kernel

private theorem box27129_0_gram14_run : box27129_0_gram10_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_0_gram14_run0 :=
  box27129_0_gram14_run0_eq

private def box27129_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram14_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27129_0_gram14_left : Option (Grid 12) := box27129_0_gram14_leftRows.map Grid.ofRows
private theorem box27129_0_gram14_left_eq : splitChild? row27129Orientation.signs box27129_0_gram14_run0 0 0 0 6 (132702028681120) false = box27129_0_gram14_left := by decide +kernel

private def box27129_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram14_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27129_0_gram14_right : Option (Grid 12) := box27129_0_gram14_rightRows.map Grid.ofRows
private theorem box27129_0_gram14_right_eq : splitChild? row27129Orientation.signs box27129_0_gram14_run0 0 0 0 6 (132702028681120) true = box27129_0_gram14_right := by decide +kernel

private def box27129_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram14_left.bind (run row27129Orientation.signs 13 0xa053a06253415041a29054609260a94090a6a096906150616140))).map Grid.toRows)
private def box27129_0_gram15_run0 : Option (Grid 12) := box27129_0_gram15_run0Rows.map Grid.ofRows
private theorem box27129_0_gram15_run0_eq : (box27129_0_gram14_left.bind (run row27129Orientation.signs 13 0xa053a06253415041a29054609260a94090a6a096906150616140)) = box27129_0_gram15_run0 := by decide +kernel

private theorem box27129_0_gram15_run : box27129_0_gram14_left.bind (run row27129Orientation.signs 13 0xa053a06253415041a29054609260a94090a6a096906150616140) = box27129_0_gram15_run0 :=
  box27129_0_gram15_run0_eq

def box27129_0_gram15 : Tree 12 := .close 13 0xa053a06253415041a29054609260a94090a6a096906150616140
private theorem box27129_0_gram15_checked : box27129_0_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram15_run (by decide +kernel)

private def box27129_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram14_right.bind (run row27129Orientation.signs 7 0x6094906490619041916061406120))).map Grid.toRows)
private def box27129_0_gram16_run0 : Option (Grid 12) := box27129_0_gram16_run0Rows.map Grid.ofRows
private theorem box27129_0_gram16_run0_eq : (box27129_0_gram14_right.bind (run row27129Orientation.signs 7 0x6094906490619041916061406120)) = box27129_0_gram16_run0 := by decide +kernel

private theorem box27129_0_gram16_run : box27129_0_gram14_right.bind (run row27129Orientation.signs 7 0x6094906490619041916061406120) = box27129_0_gram16_run0 :=
  box27129_0_gram16_run0_eq

def box27129_0_gram16 : Tree 12 := .close 7 0x6094906490619041916061406120
private theorem box27129_0_gram16_checked : box27129_0_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram16_run (by decide +kernel)

def box27129_0_gram14 : Tree 12 := .split 1 0xa964 0 6 (132702028681120) box27129_0_gram15 box27129_0_gram16
private theorem box27129_0_gram14_checked : box27129_0_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27129_0_gram14_run box27129_0_gram14_left_eq box27129_0_gram14_right_eq box27129_0_gram15_checked box27129_0_gram16_checked

def box27129_0_gram10 : Tree 12 := .split 0 0x0 4 6 (-158975936370151) box27129_0_gram11 box27129_0_gram14
private theorem box27129_0_gram10_checked : box27129_0_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27129_0_gram10_run box27129_0_gram10_left_eq box27129_0_gram10_right_eq box27129_0_gram11_checked box27129_0_gram14_checked

private def box27129_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram9_right.bind (run row27129Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27129_0_gram17_run0 : Option (Grid 12) := box27129_0_gram17_run0Rows.map Grid.ofRows
private theorem box27129_0_gram17_run0_eq : (box27129_0_gram9_right.bind (run row27129Orientation.signs 1 0x6120)) = box27129_0_gram17_run0 := by decide +kernel

private theorem box27129_0_gram17_run : box27129_0_gram9_right.bind (run row27129Orientation.signs 1 0x6120) = box27129_0_gram17_run0 :=
  box27129_0_gram17_run0_eq

private def box27129_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram17_run0 0 0 4 6 (-158975936370151) false).map Grid.toRows)
private def box27129_0_gram17_left : Option (Grid 12) := box27129_0_gram17_leftRows.map Grid.ofRows
private theorem box27129_0_gram17_left_eq : splitChild? row27129Orientation.signs box27129_0_gram17_run0 0 0 4 6 (-158975936370151) false = box27129_0_gram17_left := by decide +kernel

private def box27129_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram17_run0 0 0 4 6 (-158975936370151) true).map Grid.toRows)
private def box27129_0_gram17_right : Option (Grid 12) := box27129_0_gram17_rightRows.map Grid.ofRows
private theorem box27129_0_gram17_right_eq : splitChild? row27129Orientation.signs box27129_0_gram17_run0 0 0 4 6 (-158975936370151) true = box27129_0_gram17_right := by decide +kernel

private def box27129_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram17_left.bind (run row27129Orientation.signs 5 0x61202196926121606140))).map Grid.toRows)
private def box27129_0_gram18_run0 : Option (Grid 12) := box27129_0_gram18_run0Rows.map Grid.ofRows
private theorem box27129_0_gram18_run0_eq : (box27129_0_gram17_left.bind (run row27129Orientation.signs 5 0x61202196926121606140)) = box27129_0_gram18_run0 := by decide +kernel

private theorem box27129_0_gram18_run : box27129_0_gram17_left.bind (run row27129Orientation.signs 5 0x61202196926121606140) = box27129_0_gram18_run0 :=
  box27129_0_gram18_run0_eq

def box27129_0_gram18 : Tree 12 := .close 5 0x61202196926121606140
private theorem box27129_0_gram18_checked : box27129_0_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram18_run (by decide +kernel)

private theorem box27129_0_gram19_run : box27129_0_gram17_right.bind (run row27129Orientation.signs 0 0x0) = box27129_0_gram17_right :=
  run_from_zero row27129Orientation.signs 0 box27129_0_gram17_right

private def box27129_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram17_right 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27129_0_gram19_left : Option (Grid 12) := box27129_0_gram19_leftRows.map Grid.ofRows
private theorem box27129_0_gram19_left_eq : splitChild? row27129Orientation.signs box27129_0_gram17_right 0 0 0 6 (180338888924004) false = box27129_0_gram19_left := by decide +kernel

private def box27129_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_0_gram17_right 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27129_0_gram19_right : Option (Grid 12) := box27129_0_gram19_rightRows.map Grid.ofRows
private theorem box27129_0_gram19_right_eq : splitChild? row27129Orientation.signs box27129_0_gram17_right 0 0 0 6 (180338888924004) true = box27129_0_gram19_right := by decide +kernel

private def box27129_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram19_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140))).map Grid.toRows)
private def box27129_0_gram20_run0 : Option (Grid 12) := box27129_0_gram20_run0Rows.map Grid.ofRows
private theorem box27129_0_gram20_run0_eq : (box27129_0_gram19_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140)) = box27129_0_gram20_run0 := by decide +kernel

private theorem box27129_0_gram20_run : box27129_0_gram19_left.bind (run row27129Orientation.signs 7 0x9160612021969062926121606140) = box27129_0_gram20_run0 :=
  box27129_0_gram20_run0_eq

def box27129_0_gram20 : Tree 12 := .close 7 0x9160612021969062926121606140
private theorem box27129_0_gram20_checked : box27129_0_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_0_gram20_run (by decide +kernel)

private def box27129_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram19_right.bind (run row27129Orientation.signs 4 0x9162216061406120))).map Grid.toRows)
private def box27129_0_gram21_run0 : Option (Grid 12) := box27129_0_gram21_run0Rows.map Grid.ofRows
private theorem box27129_0_gram21_run0_eq : (box27129_0_gram19_right.bind (run row27129Orientation.signs 4 0x9162216061406120)) = box27129_0_gram21_run0 := by decide +kernel

private theorem box27129_0_gram21_run : box27129_0_gram19_right.bind (run row27129Orientation.signs 4 0x9162216061406120) = box27129_0_gram21_run0 :=
  box27129_0_gram21_run0_eq

def box27129_0_gram21 : Tree 12 := .close 4 0x9162216061406120
private theorem box27129_0_gram21_checked : box27129_0_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram21_run (by decide +kernel)

def box27129_0_gram19 : Tree 12 := .split 0 0x0 0 6 (180338888924004) box27129_0_gram20 box27129_0_gram21
private theorem box27129_0_gram19_checked : box27129_0_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box27129_0_gram19_run box27129_0_gram19_left_eq box27129_0_gram19_right_eq box27129_0_gram20_checked box27129_0_gram21_checked

def box27129_0_gram17 : Tree 12 := .split 1 0x6120 4 6 (-158975936370151) box27129_0_gram18 box27129_0_gram19
private theorem box27129_0_gram17_checked : box27129_0_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box27129_0_gram17_run box27129_0_gram17_left_eq box27129_0_gram17_right_eq box27129_0_gram18_checked box27129_0_gram19_checked

def box27129_0_gram9 : Tree 12 := .split 0 0x0 0 6 (156520458802562) box27129_0_gram10 box27129_0_gram17
private theorem box27129_0_gram9_checked : box27129_0_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box27129_0_gram9_run box27129_0_gram9_left_eq box27129_0_gram9_right_eq box27129_0_gram10_checked box27129_0_gram17_checked

private def box27129_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram8_right.bind (run row27129Orientation.signs 32 0x321021966195926595a465a3546361436372526161906370327076407340213061209210521090a460745064a07260727062327076407340706254a65496a29676a4a964))).map Grid.toRows)
private def box27129_0_gram22_run0 : Option (Grid 12) := box27129_0_gram22_run0Rows.map Grid.ofRows
private theorem box27129_0_gram22_run0_eq : (box27129_0_gram8_right.bind (run row27129Orientation.signs 32 0x321021966195926595a465a3546361436372526161906370327076407340213061209210521090a460745064a07260727062327076407340706254a65496a29676a4a964)) = box27129_0_gram22_run0 := by decide +kernel

private def box27129_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_0_gram22_run0.bind (run row27129Orientation.signs 2 0x32102196))).map Grid.toRows)
private def box27129_0_gram22_run32 : Option (Grid 12) := box27129_0_gram22_run32Rows.map Grid.ofRows
private theorem box27129_0_gram22_run32_eq : (box27129_0_gram22_run0.bind (run row27129Orientation.signs 2 0x32102196)) = box27129_0_gram22_run32 := by decide +kernel

private theorem box27129_0_gram22_run : box27129_0_gram8_right.bind (run row27129Orientation.signs 34 0x321021966195926595a465a3546361436372526161906370327076407340213061209210521090a460745064a07260727062327076407340706254a65496a29676a4a964) = box27129_0_gram22_run32 :=
  run_from_eq row27129Orientation.signs 32 2 0x321021966195926595a465a3546361436372526161906370327076407340213061209210521090a460745064a07260727062327076407340706254a65496a29676a4a964 box27129_0_gram22_run0_eq (box27129_0_gram22_run32_eq)

def box27129_0_gram22 : Tree 12 := .close 34 0x321021966195926595a465a3546361436372526161906370327076407340213061209210521090a460745064a07260727062327076407340706254a65496a29676a4a964
private theorem box27129_0_gram22_checked : box27129_0_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27129_0_gram22_run (by decide +kernel)

def box27129_0_gram8 : Tree 12 := .split 1 0x6120 4 6 (-113794553694856) box27129_0_gram9 box27129_0_gram22
private theorem box27129_0_gram8_checked : box27129_0_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_0_gram8_run box27129_0_gram8_left_eq box27129_0_gram8_right_eq box27129_0_gram9_checked box27129_0_gram22_checked

def box27129_0_gram0 : Tree 12 := .split 10 0x21303210649554a350a3a153a043904190312130 0 6 (108883598559678) box27129_0_gram1 box27129_0_gram8
private theorem box27129_0_gram0_checked : box27129_0_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_0_start = true :=
  Tree.checkToFrom_split_eq box27129_0_gram0_run box27129_0_gram0_left_eq box27129_0_gram0_right_eq box27129_0_gram1_checked box27129_0_gram8_checked

def box27129_0 : CoherenceTree 12 := .box box27129_0_gram0

theorem box27129_0_checked : box27129_0.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27129_0_gram0)
    box27129_0_start_eq box27129_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
