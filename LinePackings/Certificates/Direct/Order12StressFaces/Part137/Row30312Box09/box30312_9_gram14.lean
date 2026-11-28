module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box09.Bounds

/-! # Gram checks for row 30312 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_9_gram14_run : box30312_9_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_9_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_9_gram13_left

private def box30312_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram13_left 0 0 5 11 (-68453218315524) false).map Grid.toRows)
private def box30312_9_gram14_left : Option (Grid 12) := box30312_9_gram14_leftRows.map Grid.ofRows
private theorem box30312_9_gram14_left_eq : splitChild? row30312Orientation.signs box30312_9_gram13_left 0 0 5 11 (-68453218315524) false = box30312_9_gram14_left := by decide +kernel

private def box30312_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram13_left 0 0 5 11 (-68453218315524) true).map Grid.toRows)
private def box30312_9_gram14_right : Option (Grid 12) := box30312_9_gram14_rightRows.map Grid.ofRows
private theorem box30312_9_gram14_right_eq : splitChild? row30312Orientation.signs box30312_9_gram13_left 0 0 5 11 (-68453218315524) true = box30312_9_gram14_right := by decide +kernel

private def box30312_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_9_gram15_run0 : Option (Grid 12) := box30312_9_gram15_run0Rows.map Grid.ofRows
private theorem box30312_9_gram15_run0_eq : (box30312_9_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_9_gram15_run0 := by decide +kernel

private theorem box30312_9_gram15_run : box30312_9_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_9_gram15_run0 :=
  box30312_9_gram15_run0_eq

private def box30312_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram15_run0 0 0 1 6 (10614576893673) false).map Grid.toRows)
private def box30312_9_gram15_left : Option (Grid 12) := box30312_9_gram15_leftRows.map Grid.ofRows
private theorem box30312_9_gram15_left_eq : splitChild? row30312Orientation.signs box30312_9_gram15_run0 0 0 1 6 (10614576893673) false = box30312_9_gram15_left := by decide +kernel

private def box30312_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram15_run0 0 0 1 6 (10614576893673) true).map Grid.toRows)
private def box30312_9_gram15_right : Option (Grid 12) := box30312_9_gram15_rightRows.map Grid.ofRows
private theorem box30312_9_gram15_right_eq : splitChild? row30312Orientation.signs box30312_9_gram15_run0 0 0 1 6 (10614576893673) true = box30312_9_gram15_right := by decide +kernel

private def box30312_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram15_left.bind (run row30312Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30312_9_gram16_run0 : Option (Grid 12) := box30312_9_gram16_run0Rows.map Grid.ofRows
private theorem box30312_9_gram16_run0_eq : (box30312_9_gram15_left.bind (run row30312Orientation.signs 1 0x3270)) = box30312_9_gram16_run0 := by decide +kernel

private theorem box30312_9_gram16_run : box30312_9_gram15_left.bind (run row30312Orientation.signs 1 0x3270) = box30312_9_gram16_run0 :=
  box30312_9_gram16_run0_eq

private def box30312_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram16_run0 0 0 5 6 (54816161610876) false).map Grid.toRows)
private def box30312_9_gram16_left : Option (Grid 12) := box30312_9_gram16_leftRows.map Grid.ofRows
private theorem box30312_9_gram16_left_eq : splitChild? row30312Orientation.signs box30312_9_gram16_run0 0 0 5 6 (54816161610876) false = box30312_9_gram16_left := by decide +kernel

private def box30312_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram16_run0 0 0 5 6 (54816161610876) true).map Grid.toRows)
private def box30312_9_gram16_right : Option (Grid 12) := box30312_9_gram16_rightRows.map Grid.ofRows
private theorem box30312_9_gram16_right_eq : splitChild? row30312Orientation.signs box30312_9_gram16_run0 0 0 5 6 (54816161610876) true = box30312_9_gram16_right := by decide +kernel

private def box30312_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_9_gram17_run0 : Option (Grid 12) := box30312_9_gram17_run0Rows.map Grid.ofRows
private theorem box30312_9_gram17_run0_eq : (box30312_9_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_9_gram17_run0 := by decide +kernel

private theorem box30312_9_gram17_run : box30312_9_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_9_gram17_run0 :=
  box30312_9_gram17_run0_eq

def box30312_9_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_9_gram17_checked : box30312_9_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram17_run (by decide +kernel)

private def box30312_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram16_right.bind (run row30312Orientation.signs 12 0x82a686a9b372b2a9a97596a1ba61a7613120a26571652165))).map Grid.toRows)
private def box30312_9_gram18_run0 : Option (Grid 12) := box30312_9_gram18_run0Rows.map Grid.ofRows
private theorem box30312_9_gram18_run0_eq : (box30312_9_gram16_right.bind (run row30312Orientation.signs 12 0x82a686a9b372b2a9a97596a1ba61a7613120a26571652165)) = box30312_9_gram18_run0 := by decide +kernel

private theorem box30312_9_gram18_run : box30312_9_gram16_right.bind (run row30312Orientation.signs 12 0x82a686a9b372b2a9a97596a1ba61a7613120a26571652165) = box30312_9_gram18_run0 :=
  box30312_9_gram18_run0_eq

private def box30312_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram18_run0 0 0 5 11 (-91021124042329) false).map Grid.toRows)
private def box30312_9_gram18_left : Option (Grid 12) := box30312_9_gram18_leftRows.map Grid.ofRows
private theorem box30312_9_gram18_left_eq : splitChild? row30312Orientation.signs box30312_9_gram18_run0 0 0 5 11 (-91021124042329) false = box30312_9_gram18_left := by decide +kernel

private def box30312_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram18_run0 0 0 5 11 (-91021124042329) true).map Grid.toRows)
private def box30312_9_gram18_right : Option (Grid 12) := box30312_9_gram18_rightRows.map Grid.ofRows
private theorem box30312_9_gram18_right_eq : splitChild? row30312Orientation.signs box30312_9_gram18_run0 0 0 5 11 (-91021124042329) true = box30312_9_gram18_right := by decide +kernel

private def box30312_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram18_left.bind (run row30312Orientation.signs 32 0xba81b871b86181949872873297618761984182313120321096ba81bab8a982a9317672a5a9758194637276b1a76198413120321082ba81bab8a931b7b27672a521a57195a97598a481949672a7b176b1a491ba6197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_9_gram19_run0 : Option (Grid 12) := box30312_9_gram19_run0Rows.map Grid.ofRows
private theorem box30312_9_gram19_run0_eq : (box30312_9_gram18_left.bind (run row30312Orientation.signs 32 0xba81b871b86181949872873297618761984182313120321096ba81bab8a982a9317672a5a9758194637276b1a76198413120321082ba81bab8a931b7b27672a521a57195a97598a481949672a7b176b1a491ba6197b5a1b591b5b1a5b195)) = box30312_9_gram19_run0 := by decide +kernel

private def box30312_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram19_run0.bind (run row30312Orientation.signs 15 0xba81b871b86181949872873297618761984182313120321096ba81bab8a9))).map Grid.toRows)
private def box30312_9_gram19_run32 : Option (Grid 12) := box30312_9_gram19_run32Rows.map Grid.ofRows
private theorem box30312_9_gram19_run32_eq : (box30312_9_gram19_run0.bind (run row30312Orientation.signs 15 0xba81b871b86181949872873297618761984182313120321096ba81bab8a9)) = box30312_9_gram19_run32 := by decide +kernel

private theorem box30312_9_gram19_run : box30312_9_gram18_left.bind (run row30312Orientation.signs 47 0xba81b871b86181949872873297618761984182313120321096ba81bab8a982a9317672a5a9758194637276b1a76198413120321082ba81bab8a931b7b27672a521a57195a97598a481949672a7b176b1a491ba6197b5a1b591b5b1a5b195) = box30312_9_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0xba81b871b86181949872873297618761984182313120321096ba81bab8a982a9317672a5a9758194637276b1a76198413120321082ba81bab8a931b7b27672a521a57195a97598a481949672a7b176b1a491ba6197b5a1b591b5b1a5b195 box30312_9_gram19_run0_eq (box30312_9_gram19_run32_eq)

def box30312_9_gram19 : Tree 12 := .close 47 0xba81b871b86181949872873297618761984182313120321096ba81bab8a982a9317672a5a9758194637276b1a76198413120321082ba81bab8a931b7b27672a521a57195a97598a481949672a7b176b1a491ba6197b5a1b591b5b1a5b195
private theorem box30312_9_gram19_checked : box30312_9_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram19_run (by decide +kernel)

private def box30312_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram18_right.bind (run row30312Orientation.signs 3 0x97b5a1b5b195))).map Grid.toRows)
private def box30312_9_gram20_run0 : Option (Grid 12) := box30312_9_gram20_run0Rows.map Grid.ofRows
private theorem box30312_9_gram20_run0_eq : (box30312_9_gram18_right.bind (run row30312Orientation.signs 3 0x97b5a1b5b195)) = box30312_9_gram20_run0 := by decide +kernel

private theorem box30312_9_gram20_run : box30312_9_gram18_right.bind (run row30312Orientation.signs 3 0x97b5a1b5b195) = box30312_9_gram20_run0 :=
  box30312_9_gram20_run0_eq

private def box30312_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram20_run0 0 0 1 6 (-8055597242120) false).map Grid.toRows)
private def box30312_9_gram20_left : Option (Grid 12) := box30312_9_gram20_leftRows.map Grid.ofRows
private theorem box30312_9_gram20_left_eq : splitChild? row30312Orientation.signs box30312_9_gram20_run0 0 0 1 6 (-8055597242120) false = box30312_9_gram20_left := by decide +kernel

private def box30312_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram20_run0 0 0 1 6 (-8055597242120) true).map Grid.toRows)
private def box30312_9_gram20_right : Option (Grid 12) := box30312_9_gram20_rightRows.map Grid.ofRows
private theorem box30312_9_gram20_right_eq : splitChild? row30312Orientation.signs box30312_9_gram20_run0 0 0 1 6 (-8055597242120) true = box30312_9_gram20_right := by decide +kernel

private def box30312_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram20_left.bind (run row30312Orientation.signs 7 0xb372b265b2a9a975ba61a761b165))).map Grid.toRows)
private def box30312_9_gram21_run0 : Option (Grid 12) := box30312_9_gram21_run0Rows.map Grid.ofRows
private theorem box30312_9_gram21_run0_eq : (box30312_9_gram20_left.bind (run row30312Orientation.signs 7 0xb372b265b2a9a975ba61a761b165)) = box30312_9_gram21_run0 := by decide +kernel

private theorem box30312_9_gram21_run : box30312_9_gram20_left.bind (run row30312Orientation.signs 7 0xb372b265b2a9a975ba61a761b165) = box30312_9_gram21_run0 :=
  box30312_9_gram21_run0_eq

private def box30312_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram21_run0 0 0 5 6 (68573211973143) false).map Grid.toRows)
private def box30312_9_gram21_left : Option (Grid 12) := box30312_9_gram21_leftRows.map Grid.ofRows
private theorem box30312_9_gram21_left_eq : splitChild? row30312Orientation.signs box30312_9_gram21_run0 0 0 5 6 (68573211973143) false = box30312_9_gram21_left := by decide +kernel

private def box30312_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram21_run0 0 0 5 6 (68573211973143) true).map Grid.toRows)
private def box30312_9_gram21_right : Option (Grid 12) := box30312_9_gram21_rightRows.map Grid.ofRows
private theorem box30312_9_gram21_right_eq : splitChild? row30312Orientation.signs box30312_9_gram21_run0 0 0 5 6 (68573211973143) true = box30312_9_gram21_right := by decide +kernel

private def box30312_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265))).map Grid.toRows)
private def box30312_9_gram22_run0 : Option (Grid 12) := box30312_9_gram22_run0Rows.map Grid.ofRows
private theorem box30312_9_gram22_run0_eq : (box30312_9_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265)) = box30312_9_gram22_run0 := by decide +kernel

private theorem box30312_9_gram22_run : box30312_9_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265) = box30312_9_gram22_run0 :=
  box30312_9_gram22_run0_eq

def box30312_9_gram22 : Tree 12 := .close 4 0xa2b6b26565a2a265
private theorem box30312_9_gram22_checked : box30312_9_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram22_run (by decide +kernel)

private def box30312_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram21_right.bind (run row30312Orientation.signs 32 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372637287328761984182313120321082ba81bab8a9b2763176a76598a48194637276b1a491ba613120321031b772a5a9759175a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_9_gram23_run0 : Option (Grid 12) := box30312_9_gram23_run0Rows.map Grid.ofRows
private theorem box30312_9_gram23_run0_eq : (box30312_9_gram21_right.bind (run row30312Orientation.signs 32 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372637287328761984182313120321082ba81bab8a9b2763176a76598a48194637276b1a491ba613120321031b772a5a9759175a765b265a265b165a16571652165)) = box30312_9_gram23_run0 := by decide +kernel

private def box30312_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram23_run0.bind (run row30312Orientation.signs 19 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372))).map Grid.toRows)
private def box30312_9_gram23_run32 : Option (Grid 12) := box30312_9_gram23_run32Rows.map Grid.ofRows
private theorem box30312_9_gram23_run32_eq : (box30312_9_gram23_run0.bind (run row30312Orientation.signs 19 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372)) = box30312_9_gram23_run32 := by decide +kernel

private theorem box30312_9_gram23_run : box30312_9_gram21_right.bind (run row30312Orientation.signs 51 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372637287328761984182313120321082ba81bab8a9b2763176a76598a48194637276b1a491ba613120321031b772a5a9759175a765b265a265b165a16571652165) = box30312_9_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 19 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372637287328761984182313120321082ba81bab8a9b2763176a76598a48194637276b1a491ba613120321031b772a5a9759175a765b265a265b165a16571652165 box30312_9_gram23_run0_eq (box30312_9_gram23_run32_eq)

def box30312_9_gram23 : Tree 12 := .close 51 0x9283927398434392937293424271321082ba74b9b8a9b4a974a843a83176b873a392b3729372637287328761984182313120321082ba81bab8a9b2763176a76598a48194637276b1a491ba613120321031b772a5a9759175a765b265a265b165a16571652165
private theorem box30312_9_gram23_checked : box30312_9_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram23_run (by decide +kernel)

def box30312_9_gram21 : Tree 12 := .split 7 0xb372b265b2a9a975ba61a761b165 5 6 (68573211973143) box30312_9_gram22 box30312_9_gram23
private theorem box30312_9_gram21_checked : box30312_9_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram21_run box30312_9_gram21_left_eq box30312_9_gram21_right_eq box30312_9_gram22_checked box30312_9_gram23_checked

private def box30312_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram20_right.bind (run row30312Orientation.signs 6 0x6052502174b942a921a676b1))).map Grid.toRows)
private def box30312_9_gram24_run0 : Option (Grid 12) := box30312_9_gram24_run0Rows.map Grid.ofRows
private theorem box30312_9_gram24_run0_eq : (box30312_9_gram20_right.bind (run row30312Orientation.signs 6 0x6052502174b942a921a676b1)) = box30312_9_gram24_run0 := by decide +kernel

private theorem box30312_9_gram24_run : box30312_9_gram20_right.bind (run row30312Orientation.signs 6 0x6052502174b942a921a676b1) = box30312_9_gram24_run0 :=
  box30312_9_gram24_run0_eq

private def box30312_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram24_run0 0 0 5 6 (68573211973143) false).map Grid.toRows)
private def box30312_9_gram24_left : Option (Grid 12) := box30312_9_gram24_leftRows.map Grid.ofRows
private theorem box30312_9_gram24_left_eq : splitChild? row30312Orientation.signs box30312_9_gram24_run0 0 0 5 6 (68573211973143) false = box30312_9_gram24_left := by decide +kernel

private def box30312_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram24_run0 0 0 5 6 (68573211973143) true).map Grid.toRows)
private def box30312_9_gram24_right : Option (Grid 12) := box30312_9_gram24_rightRows.map Grid.ofRows
private theorem box30312_9_gram24_right_eq : splitChild? row30312Orientation.signs box30312_9_gram24_run0 0 0 5 6 (68573211973143) true = box30312_9_gram24_right := by decide +kernel

private def box30312_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265))).map Grid.toRows)
private def box30312_9_gram25_run0 : Option (Grid 12) := box30312_9_gram25_run0Rows.map Grid.ofRows
private theorem box30312_9_gram25_run0_eq : (box30312_9_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265)) = box30312_9_gram25_run0 := by decide +kernel

private theorem box30312_9_gram25_run : box30312_9_gram24_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265) = box30312_9_gram25_run0 :=
  box30312_9_gram25_run0_eq

def box30312_9_gram25 : Tree 12 := .close 4 0xa2b6b26565a2a265
private theorem box30312_9_gram25_checked : box30312_9_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram25_run (by decide +kernel)

private def box30312_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram24_right.bind (run row30312Orientation.signs 32 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81bab8a9317698a4819463723120321096baa498b276317698a47492637276b1a4914271ba613270312072a5a9759175a765b265b165a16571652165706260525061))).map Grid.toRows)
private def box30312_9_gram26_run0 : Option (Grid 12) := box30312_9_gram26_run0Rows.map Grid.ofRows
private theorem box30312_9_gram26_run0_eq : (box30312_9_gram24_right.bind (run row30312Orientation.signs 32 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81bab8a9317698a4819463723120321096baa498b276317698a47492637276b1a4914271ba613270312072a5a9759175a765b265b165a16571652165706260525061)) = box30312_9_gram26_run0 := by decide +kernel

private def box30312_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram26_run0.bind (run row30312Orientation.signs 30 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81ba))).map Grid.toRows)
private def box30312_9_gram26_run32 : Option (Grid 12) := box30312_9_gram26_run32Rows.map Grid.ofRows
private theorem box30312_9_gram26_run32_eq : (box30312_9_gram26_run0.bind (run row30312Orientation.signs 30 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81ba)) = box30312_9_gram26_run32 := by decide +kernel

private theorem box30312_9_gram26_run : box30312_9_gram24_right.bind (run row30312Orientation.signs 62 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81bab8a9317698a4819463723120321096baa498b276317698a47492637276b1a4914271ba613270312072a5a9759175a765b265b165a16571652165706260525061) = box30312_9_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 30 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81bab8a9317698a4819463723120321096baa498b276317698a47492637276b1a4914271ba613270312072a5a9759175a765b265b165a16571652165706260525061 box30312_9_gram26_run0_eq (box30312_9_gram26_run32_eq)

def box30312_9_gram26 : Tree 12 := .close 62 0x91849832321082ba81bab8a99842427182a6b8537432863185bab8a943a885a653768293a392b3729372637242719361984186313120321082ba81bab8a9317698a4819463723120321096baa498b276317698a47492637276b1a4914271ba613270312072a5a9759175a765b265b165a16571652165706260525061
private theorem box30312_9_gram26_checked : box30312_9_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram26_run (by decide +kernel)

def box30312_9_gram24 : Tree 12 := .split 6 0x6052502174b942a921a676b1 5 6 (68573211973143) box30312_9_gram25 box30312_9_gram26
private theorem box30312_9_gram24_checked : box30312_9_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram24_run box30312_9_gram24_left_eq box30312_9_gram24_right_eq box30312_9_gram25_checked box30312_9_gram26_checked

def box30312_9_gram20 : Tree 12 := .split 3 0x97b5a1b5b195 1 6 (-8055597242120) box30312_9_gram21 box30312_9_gram24
private theorem box30312_9_gram20_checked : box30312_9_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram20_run box30312_9_gram20_left_eq box30312_9_gram20_right_eq box30312_9_gram21_checked box30312_9_gram24_checked

def box30312_9_gram18 : Tree 12 := .split 12 0x82a686a9b372b2a9a97596a1ba61a7613120a26571652165 5 11 (-91021124042329) box30312_9_gram19 box30312_9_gram20
private theorem box30312_9_gram18_checked : box30312_9_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram18_run box30312_9_gram18_left_eq box30312_9_gram18_right_eq box30312_9_gram19_checked box30312_9_gram20_checked

def box30312_9_gram16 : Tree 12 := .split 1 0x3270 5 6 (54816161610876) box30312_9_gram17 box30312_9_gram18
private theorem box30312_9_gram16_checked : box30312_9_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram16_run box30312_9_gram16_left_eq box30312_9_gram16_right_eq box30312_9_gram17_checked box30312_9_gram18_checked

private def box30312_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b372327086a9b2a9a265b4a9ba619651))).map Grid.toRows)
private def box30312_9_gram27_run0 : Option (Grid 12) := box30312_9_gram27_run0Rows.map Grid.ofRows
private theorem box30312_9_gram27_run0_eq : (box30312_9_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b372327086a9b2a9a265b4a9ba619651)) = box30312_9_gram27_run0 := by decide +kernel

private theorem box30312_9_gram27_run : box30312_9_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b372327086a9b2a9a265b4a9ba619651) = box30312_9_gram27_run0 :=
  box30312_9_gram27_run0_eq

private def box30312_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram27_run0 0 0 5 11 (-91021124042329) false).map Grid.toRows)
private def box30312_9_gram27_left : Option (Grid 12) := box30312_9_gram27_leftRows.map Grid.ofRows
private theorem box30312_9_gram27_left_eq : splitChild? row30312Orientation.signs box30312_9_gram27_run0 0 0 5 11 (-91021124042329) false = box30312_9_gram27_left := by decide +kernel

private def box30312_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram27_run0 0 0 5 11 (-91021124042329) true).map Grid.toRows)
private def box30312_9_gram27_right : Option (Grid 12) := box30312_9_gram27_rightRows.map Grid.ofRows
private theorem box30312_9_gram27_right_eq : splitChild? row30312Orientation.signs box30312_9_gram27_run0 0 0 5 11 (-91021124042329) true = box30312_9_gram27_right := by decide +kernel

private def box30312_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram27_left.bind (run row30312Orientation.signs 32 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491427198413120321082ba81ba74b9b8a931b721a6b27672a542957195a975a26598a48194a7b176b165a1a4915491ba61312093b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_9_gram28_run0 : Option (Grid 12) := box30312_9_gram28_run0Rows.map Grid.ofRows
private theorem box30312_9_gram28_run0_eq : (box30312_9_gram27_left.bind (run row30312Orientation.signs 32 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491427198413120321082ba81ba74b9b8a931b721a6b27672a542957195a975a26598a48194a7b176b165a1a4915491ba61312093b721a697b5a1b591b5b1a5b195)) = box30312_9_gram28_run0 := by decide +kernel

private def box30312_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram28_run0.bind (run row30312Orientation.signs 32 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491))).map Grid.toRows)
private def box30312_9_gram28_run32 : Option (Grid 12) := box30312_9_gram28_run32Rows.map Grid.ofRows
private theorem box30312_9_gram28_run32_eq : (box30312_9_gram28_run0.bind (run row30312Orientation.signs 32 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491)) = box30312_9_gram28_run32 := by decide +kernel

private def box30312_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram28_run32.bind (run row30312Orientation.signs 4 0xa384a493a483a392))).map Grid.toRows)
private def box30312_9_gram28_run64 : Option (Grid 12) := box30312_9_gram28_run64Rows.map Grid.ofRows
private theorem box30312_9_gram28_run64_eq : (box30312_9_gram28_run32.bind (run row30312Orientation.signs 4 0xa384a493a483a392)) = box30312_9_gram28_run64 := by decide +kernel

private theorem box30312_9_gram28_run : box30312_9_gram27_left.bind (run row30312Orientation.signs 68 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491427198413120321082ba81ba74b9b8a931b721a6b27672a542957195a975a26598a48194a7b176b165a1a4915491ba61312093b721a697b5a1b591b5b1a5b195) = box30312_9_gram28_run64 :=
  run_from_eq row30312Orientation.signs 32 36 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491427198413120321082ba81ba74b9b8a931b721a6b27672a542957195a975a26598a48194a7b176b165a1a4915491ba61312093b721a697b5a1b591b5b1a5b195 box30312_9_gram28_run0_eq (run_from_eq row30312Orientation.signs 32 4 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491 box30312_9_gram28_run32_eq (box30312_9_gram28_run64_eq))

def box30312_9_gram28 : Tree 12 := .close 68 0xa384a493a483a3924392937293429732427193414231321043a87492a3924392938293723172a4b14271984131203210b4a982a9a498317672a5a975819474926372a7b176b1a491427198413120321082ba81ba74b9b8a931b721a6b27672a542957195a975a26598a48194a7b176b165a1a4915491ba61312093b721a697b5a1b591b5b1a5b195
private theorem box30312_9_gram28_checked : box30312_9_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram28_run (by decide +kernel)

private def box30312_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5))).map Grid.toRows)
private def box30312_9_gram29_run0 : Option (Grid 12) := box30312_9_gram29_run0Rows.map Grid.ofRows
private theorem box30312_9_gram29_run0_eq : (box30312_9_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5)) = box30312_9_gram29_run0 := by decide +kernel

private theorem box30312_9_gram29_run : box30312_9_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5) = box30312_9_gram29_run0 :=
  box30312_9_gram29_run0_eq

private def box30312_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram29_run0 0 0 5 6 (62350093056431) false).map Grid.toRows)
private def box30312_9_gram29_left : Option (Grid 12) := box30312_9_gram29_leftRows.map Grid.ofRows
private theorem box30312_9_gram29_left_eq : splitChild? row30312Orientation.signs box30312_9_gram29_run0 0 0 5 6 (62350093056431) false = box30312_9_gram29_left := by decide +kernel

private def box30312_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram29_run0 0 0 5 6 (62350093056431) true).map Grid.toRows)
private def box30312_9_gram29_right : Option (Grid 12) := box30312_9_gram29_rightRows.map Grid.ofRows
private theorem box30312_9_gram29_right_eq : splitChild? row30312Orientation.signs box30312_9_gram29_run0 0 0 5 6 (62350093056431) true = box30312_9_gram29_right := by decide +kernel

private def box30312_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_9_gram30_run0 : Option (Grid 12) := box30312_9_gram30_run0Rows.map Grid.ofRows
private theorem box30312_9_gram30_run0_eq : (box30312_9_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_9_gram30_run0 := by decide +kernel

private theorem box30312_9_gram30_run : box30312_9_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_9_gram30_run0 :=
  box30312_9_gram30_run0_eq

def box30312_9_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_9_gram30_checked : box30312_9_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram30_run (by decide +kernel)

private def box30312_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram29_right.bind (run row30312Orientation.signs 12 0x32707032327093b7702172a5a765a265b165716521656152))).map Grid.toRows)
private def box30312_9_gram31_run0 : Option (Grid 12) := box30312_9_gram31_run0Rows.map Grid.ofRows
private theorem box30312_9_gram31_run0_eq : (box30312_9_gram29_right.bind (run row30312Orientation.signs 12 0x32707032327093b7702172a5a765a265b165716521656152)) = box30312_9_gram31_run0 := by decide +kernel

private theorem box30312_9_gram31_run : box30312_9_gram29_right.bind (run row30312Orientation.signs 12 0x32707032327093b7702172a5a765a265b165716521656152) = box30312_9_gram31_run0 :=
  box30312_9_gram31_run0_eq

private def box30312_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram31_run0 0 0 1 6 (26055445829846) false).map Grid.toRows)
private def box30312_9_gram31_left : Option (Grid 12) := box30312_9_gram31_leftRows.map Grid.ofRows
private theorem box30312_9_gram31_left_eq : splitChild? row30312Orientation.signs box30312_9_gram31_run0 0 0 1 6 (26055445829846) false = box30312_9_gram31_left := by decide +kernel

private def box30312_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram31_run0 0 0 1 6 (26055445829846) true).map Grid.toRows)
private def box30312_9_gram31_right : Option (Grid 12) := box30312_9_gram31_rightRows.map Grid.ofRows
private theorem box30312_9_gram31_right_eq : splitChild? row30312Orientation.signs box30312_9_gram31_run0 0 0 1 6 (26055445829846) true = box30312_9_gram31_right := by decide +kernel

private def box30312_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram31_left.bind (run row30312Orientation.signs 27 0x317231203210317231203210317698a4a4926372427132103176749263724271312096ba72a5a975749276b14271ba61a761a1657165))).map Grid.toRows)
private def box30312_9_gram32_run0 : Option (Grid 12) := box30312_9_gram32_run0Rows.map Grid.ofRows
private theorem box30312_9_gram32_run0_eq : (box30312_9_gram31_left.bind (run row30312Orientation.signs 27 0x317231203210317231203210317698a4a4926372427132103176749263724271312096ba72a5a975749276b14271ba61a761a1657165)) = box30312_9_gram32_run0 := by decide +kernel

private theorem box30312_9_gram32_run : box30312_9_gram31_left.bind (run row30312Orientation.signs 27 0x317231203210317231203210317698a4a4926372427132103176749263724271312096ba72a5a975749276b14271ba61a761a1657165) = box30312_9_gram32_run0 :=
  box30312_9_gram32_run0_eq

private def box30312_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram32_run0 0 0 5 11 (-79737171178927) false).map Grid.toRows)
private def box30312_9_gram32_left : Option (Grid 12) := box30312_9_gram32_leftRows.map Grid.ofRows
private theorem box30312_9_gram32_left_eq : splitChild? row30312Orientation.signs box30312_9_gram32_run0 0 0 5 11 (-79737171178927) false = box30312_9_gram32_left := by decide +kernel

private def box30312_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_9_gram32_run0 0 0 5 11 (-79737171178927) true).map Grid.toRows)
private def box30312_9_gram32_right : Option (Grid 12) := box30312_9_gram32_rightRows.map Grid.ofRows
private theorem box30312_9_gram32_right_eq : splitChild? row30312Orientation.signs box30312_9_gram32_run0 0 0 5 11 (-79737171178927) true = box30312_9_gram32_right := by decide +kernel

private def box30312_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram32_left.bind (run row30312Orientation.signs 32 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b372937274324271536198413120321085ba81bab8a943a85376b276317672a57195a97581947492a3929372637276b185b1a491ba61321081bab8a9a9b5a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_9_gram33_run0 : Option (Grid 12) := box30312_9_gram33_run0Rows.map Grid.ofRows
private theorem box30312_9_gram33_run0_eq : (box30312_9_gram32_left.bind (run row30312Orientation.signs 32 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b372937274324271536198413120321085ba81bab8a943a85376b276317672a57195a97581947492a3929372637276b185b1a491ba61321081bab8a9a9b5a7b597b5a1b591b5b1a5b195)) = box30312_9_gram33_run0 := by decide +kernel

private def box30312_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram33_run0.bind (run row30312Orientation.signs 20 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b3729372743242715361))).map Grid.toRows)
private def box30312_9_gram33_run32 : Option (Grid 12) := box30312_9_gram33_run32Rows.map Grid.ofRows
private theorem box30312_9_gram33_run32_eq : (box30312_9_gram33_run0.bind (run row30312Orientation.signs 20 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b3729372743242715361)) = box30312_9_gram33_run32 := by decide +kernel

private theorem box30312_9_gram33_run : box30312_9_gram32_left.bind (run row30312Orientation.signs 52 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b372937274324271536198413120321085ba81bab8a943a85376b276317672a57195a97581947492a3929372637276b185b1a491ba61321081bab8a9a9b5a7b597b5a1b591b5b1a5b195) = box30312_9_gram33_run32 :=
  run_from_eq row30312Orientation.signs 32 20 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b372937274324271536198413120321085ba81bab8a943a85376b276317672a57195a97581947492a3929372637276b185b1a491ba61321081bab8a9a9b5a7b597b5a1b591b5b1a5b195 box30312_9_gram33_run0_eq (box30312_9_gram33_run32_eq)

def box30312_9_gram33 : Tree 12 := .close 52 0x87437492439274824382873242718741321082ba81bab8a93184b8534392b372937274324271536198413120321085ba81bab8a943a85376b276317672a57195a97581947492a3929372637276b185b1a491ba61321081bab8a9a9b5a7b597b5a1b591b5b1a5b195
private theorem box30312_9_gram33_checked : box30312_9_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_9_gram33_run (by decide +kernel)

private def box30312_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram32_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b672a5a97598a4a4927492a3929372637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b6a2b692b6b2763176a7b597b596b576b5b265b165637231203210))).map Grid.toRows)
private def box30312_9_gram34_run0 : Option (Grid 12) := box30312_9_gram34_run0Rows.map Grid.ofRows
private theorem box30312_9_gram34_run0_eq : (box30312_9_gram32_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b672a5a97598a4a4927492a3929372637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b6a2b692b6b2763176a7b597b596b576b5b265b165637231203210)) = box30312_9_gram34_run0 := by decide +kernel

private def box30312_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram34_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b6))).map Grid.toRows)
private def box30312_9_gram34_run32 : Option (Grid 12) := box30312_9_gram34_run32Rows.map Grid.ofRows
private theorem box30312_9_gram34_run32_eq : (box30312_9_gram34_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b6)) = box30312_9_gram34_run32 := by decide +kernel

private def box30312_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram34_run32.bind (run row30312Orientation.signs 10 0x74324271321074b9b4a943a8a3843184a493a483))).map Grid.toRows)
private def box30312_9_gram34_run64 : Option (Grid 12) := box30312_9_gram34_run64Rows.map Grid.ofRows
private theorem box30312_9_gram34_run64_eq : (box30312_9_gram34_run32.bind (run row30312Orientation.signs 10 0x74324271321074b9b4a943a8a3843184a493a483)) = box30312_9_gram34_run64 := by decide +kernel

private theorem box30312_9_gram34_run : box30312_9_gram32_right.bind (run row30312Orientation.signs 74 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b672a5a97598a4a4927492a3929372637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b6a2b692b6b2763176a7b597b596b576b5b265b165637231203210) = box30312_9_gram34_run64 :=
  run_from_eq row30312Orientation.signs 32 42 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b672a5a97598a4a4927492a3929372637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b6a2b692b6b2763176a7b597b596b576b5b265b165637231203210 box30312_9_gram34_run0_eq (run_from_eq row30312Orientation.signs 32 10 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b6 box30312_9_gram34_run32_eq (box30312_9_gram34_run64_eq))

def box30312_9_gram34 : Tree 12 := .close 74 0x74324271321074b9b4a943a8a3843184a493a483a492a3924392b47293729342743242713120321081bab8a943a892b698a4b853a4927492a392b372937231727432427153613120321096ba85ba43a8a49892b672a5a97598a4a4927492a3929372637285b14271ba613120321096ba81ba74b9b8a9b4a9a9b6a2b692b6b2763176a7b597b596b576b5b265b165637231203210
private theorem box30312_9_gram34_checked : box30312_9_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram34_run (by decide +kernel)

def box30312_9_gram32 : Tree 12 := .split 27 0x317231203210317231203210317698a4a4926372427132103176749263724271312096ba72a5a975749276b14271ba61a761a1657165 5 11 (-79737171178927) box30312_9_gram33 box30312_9_gram34
private theorem box30312_9_gram32_checked : box30312_9_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram32_run box30312_9_gram32_left_eq box30312_9_gram32_right_eq box30312_9_gram33_checked box30312_9_gram34_checked

private def box30312_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram31_right.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a3929372317242713120321031767492637242713120321031767492637242713270b27672a5a97576b1ba61a7617021312021a6b165a165))).map Grid.toRows)
private def box30312_9_gram35_run0 : Option (Grid 12) := box30312_9_gram35_run0Rows.map Grid.ofRows
private theorem box30312_9_gram35_run0_eq : (box30312_9_gram31_right.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a3929372317242713120321031767492637242713120321031767492637242713270b27672a5a97576b1ba61a7617021312021a6b165a165)) = box30312_9_gram35_run0 := by decide +kernel

private def box30312_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram35_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a392937231727432427131203210))).map Grid.toRows)
private def box30312_9_gram35_run32 : Option (Grid 12) := box30312_9_gram35_run32Rows.map Grid.ofRows
private theorem box30312_9_gram35_run32_eq : (box30312_9_gram35_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a392937231727432427131203210)) = box30312_9_gram35_run32 := by decide +kernel

private def box30312_9_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram35_run32.bind (run row30312Orientation.signs 10 0xa9839843a3924392937298429742934274324271))).map Grid.toRows)
private def box30312_9_gram35_run64 : Option (Grid 12) := box30312_9_gram35_run64Rows.map Grid.ofRows
private theorem box30312_9_gram35_run64_eq : (box30312_9_gram35_run32.bind (run row30312Orientation.signs 10 0xa9839843a3924392937298429742934274324271)) = box30312_9_gram35_run64 := by decide +kernel

private theorem box30312_9_gram35_run : box30312_9_gram31_right.bind (run row30312Orientation.signs 74 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a3929372317242713120321031767492637242713120321031767492637242713270b27672a5a97576b1ba61a7617021312021a6b165a165) = box30312_9_gram35_run64 :=
  run_from_eq row30312Orientation.signs 32 42 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a3929372317242713120321031767492637242713120321031767492637242713270b27672a5a97576b1ba61a7617021312021a6b165a165 box30312_9_gram35_run0_eq (run_from_eq row30312Orientation.signs 32 10 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a392937231727432427131203210 box30312_9_gram35_run32_eq (box30312_9_gram35_run64_eq))

def box30312_9_gram35 : Tree 12 := .close 74 0xa9839843a3924392937298429742934274324271321082bab8a943a898a4a384a4838243a4927492439231727432427143a8a4927492a3929372743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a3929372317242713120321031767492637242713120321031767492637242713270b27672a5a97576b1ba61a7617021312021a6b165a165
private theorem box30312_9_gram35_checked : box30312_9_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram35_run (by decide +kernel)

def box30312_9_gram31 : Tree 12 := .split 12 0x32707032327093b7702172a5a765a265b165716521656152 1 6 (26055445829846) box30312_9_gram32 box30312_9_gram35
private theorem box30312_9_gram31_checked : box30312_9_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram31_run box30312_9_gram31_left_eq box30312_9_gram31_right_eq box30312_9_gram32_checked box30312_9_gram35_checked

def box30312_9_gram29 : Tree 12 := .split 2 0x74b997b5 5 6 (62350093056431) box30312_9_gram30 box30312_9_gram31
private theorem box30312_9_gram29_checked : box30312_9_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram29_run box30312_9_gram29_left_eq box30312_9_gram29_right_eq box30312_9_gram30_checked box30312_9_gram31_checked

def box30312_9_gram27 : Tree 12 := .split 10 0x42a982a6b372327086a9b2a9a265b4a9ba619651 5 11 (-91021124042329) box30312_9_gram28 box30312_9_gram29
private theorem box30312_9_gram27_checked : box30312_9_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_9_gram27_run box30312_9_gram27_left_eq box30312_9_gram27_right_eq box30312_9_gram28_checked box30312_9_gram29_checked

def box30312_9_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (10614576893673) box30312_9_gram16 box30312_9_gram27
private theorem box30312_9_gram15_checked : box30312_9_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram15_run box30312_9_gram15_left_eq box30312_9_gram15_right_eq box30312_9_gram16_checked box30312_9_gram27_checked

private def box30312_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_9_gram14_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5))).map Grid.toRows)
private def box30312_9_gram36_run0 : Option (Grid 12) := box30312_9_gram36_run0Rows.map Grid.ofRows
private theorem box30312_9_gram36_run0_eq : (box30312_9_gram14_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5)) = box30312_9_gram36_run0 := by decide +kernel

private theorem box30312_9_gram36_run : box30312_9_gram14_right.bind (run row30312Orientation.signs 5 0x97b5b59797b5b59797b5) = box30312_9_gram36_run0 :=
  box30312_9_gram36_run0_eq

def box30312_9_gram36 : Tree 12 := .close 5 0x97b5b59797b5b59797b5
private theorem box30312_9_gram36_checked : box30312_9_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_9_gram36_run (by decide +kernel)

def box30312_9_gram14 : Tree 12 := .split 0 0x0 5 11 (-68453218315524) box30312_9_gram15 box30312_9_gram36
theorem box30312_9_gram14_checked : box30312_9_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_9_gram14_run box30312_9_gram14_left_eq box30312_9_gram14_right_eq box30312_9_gram15_checked box30312_9_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
