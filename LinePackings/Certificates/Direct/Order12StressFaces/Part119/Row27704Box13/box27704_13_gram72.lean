module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

/-! # Gram checks for row 27704 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_13_gram72_run : box27704_13_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram0_right

private def box27704_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram0_right 0 0 2 3 (91611540871397) false).map Grid.toRows)
private def box27704_13_gram72_left : Option (Grid 12) := box27704_13_gram72_leftRows.map Grid.ofRows
private theorem box27704_13_gram72_left_eq : splitChild? row27704Orientation.signs box27704_13_gram0_right 0 0 2 3 (91611540871397) false = box27704_13_gram72_left := by decide +kernel

private def box27704_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram0_right 0 0 2 3 (91611540871397) true).map Grid.toRows)
private def box27704_13_gram72_right : Option (Grid 12) := box27704_13_gram72_rightRows.map Grid.ofRows
private theorem box27704_13_gram72_right_eq : splitChild? row27704Orientation.signs box27704_13_gram0_right 0 0 2 3 (91611540871397) true = box27704_13_gram72_right := by decide +kernel

private theorem box27704_13_gram73_run : box27704_13_gram72_left.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram72_left :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram72_left

private def box27704_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram72_left 0 0 0 8 (164640929912196) false).map Grid.toRows)
private def box27704_13_gram73_left : Option (Grid 12) := box27704_13_gram73_leftRows.map Grid.ofRows
private theorem box27704_13_gram73_left_eq : splitChild? row27704Orientation.signs box27704_13_gram72_left 0 0 0 8 (164640929912196) false = box27704_13_gram73_left := by decide +kernel

private def box27704_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram72_left 0 0 0 8 (164640929912196) true).map Grid.toRows)
private def box27704_13_gram73_right : Option (Grid 12) := box27704_13_gram73_rightRows.map Grid.ofRows
private theorem box27704_13_gram73_right_eq : splitChild? row27704Orientation.signs box27704_13_gram72_left 0 0 0 8 (164640929912196) true = box27704_13_gram73_right := by decide +kernel

private def box27704_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram73_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_13_gram74_run0 : Option (Grid 12) := box27704_13_gram74_run0Rows.map Grid.ofRows
private theorem box27704_13_gram74_run0_eq : (box27704_13_gram73_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_13_gram74_run0 := by decide +kernel

private theorem box27704_13_gram74_run : box27704_13_gram73_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_13_gram74_run0 :=
  box27704_13_gram74_run0_eq

private def box27704_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram74_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box27704_13_gram74_left : Option (Grid 12) := box27704_13_gram74_leftRows.map Grid.ofRows
private theorem box27704_13_gram74_left_eq : splitChild? row27704Orientation.signs box27704_13_gram74_run0 0 0 2 3 (59646916486862) false = box27704_13_gram74_left := by decide +kernel

private def box27704_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram74_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box27704_13_gram74_right : Option (Grid 12) := box27704_13_gram74_rightRows.map Grid.ofRows
private theorem box27704_13_gram74_right_eq : splitChild? row27704Orientation.signs box27704_13_gram74_run0 0 0 2 3 (59646916486862) true = box27704_13_gram74_right := by decide +kernel

private def box27704_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram74_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_13_gram75_run0 : Option (Grid 12) := box27704_13_gram75_run0Rows.map Grid.ofRows
private theorem box27704_13_gram75_run0_eq : (box27704_13_gram74_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_13_gram75_run0 := by decide +kernel

private theorem box27704_13_gram75_run : box27704_13_gram74_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_13_gram75_run0 :=
  box27704_13_gram75_run0_eq

private def box27704_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram75_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box27704_13_gram75_left : Option (Grid 12) := box27704_13_gram75_leftRows.map Grid.ofRows
private theorem box27704_13_gram75_left_eq : splitChild? row27704Orientation.signs box27704_13_gram75_run0 0 0 0 8 (142481401950508) false = box27704_13_gram75_left := by decide +kernel

private def box27704_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram75_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box27704_13_gram75_right : Option (Grid 12) := box27704_13_gram75_rightRows.map Grid.ofRows
private theorem box27704_13_gram75_right_eq : splitChild? row27704Orientation.signs box27704_13_gram75_run0 0 0 0 8 (142481401950508) true = box27704_13_gram75_right := by decide +kernel

private def box27704_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram75_left.bind (run row27704Orientation.signs 2 0x43808130))).map Grid.toRows)
private def box27704_13_gram76_run0 : Option (Grid 12) := box27704_13_gram76_run0Rows.map Grid.ofRows
private theorem box27704_13_gram76_run0_eq : (box27704_13_gram75_left.bind (run row27704Orientation.signs 2 0x43808130)) = box27704_13_gram76_run0 := by decide +kernel

private theorem box27704_13_gram76_run : box27704_13_gram75_left.bind (run row27704Orientation.signs 2 0x43808130) = box27704_13_gram76_run0 :=
  box27704_13_gram76_run0_eq

private def box27704_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram76_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram76_left : Option (Grid 12) := box27704_13_gram76_leftRows.map Grid.ofRows
private theorem box27704_13_gram76_left_eq : splitChild? row27704Orientation.signs box27704_13_gram76_run0 0 0 2 3 (43664604294595) false = box27704_13_gram76_left := by decide +kernel

private def box27704_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram76_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram76_right : Option (Grid 12) := box27704_13_gram76_rightRows.map Grid.ofRows
private theorem box27704_13_gram76_right_eq : splitChild? row27704Orientation.signs box27704_13_gram76_run0 0 0 2 3 (43664604294595) true = box27704_13_gram76_right := by decide +kernel

private def box27704_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram76_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_13_gram77_run0 : Option (Grid 12) := box27704_13_gram77_run0Rows.map Grid.ofRows
private theorem box27704_13_gram77_run0_eq : (box27704_13_gram76_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_13_gram77_run0 := by decide +kernel

private theorem box27704_13_gram77_run : box27704_13_gram76_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_13_gram77_run0 :=
  box27704_13_gram77_run0_eq

private def box27704_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram77_run0 0 0 0 8 (131401637969664) false).map Grid.toRows)
private def box27704_13_gram77_left : Option (Grid 12) := box27704_13_gram77_leftRows.map Grid.ofRows
private theorem box27704_13_gram77_left_eq : splitChild? row27704Orientation.signs box27704_13_gram77_run0 0 0 0 8 (131401637969664) false = box27704_13_gram77_left := by decide +kernel

private def box27704_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram77_run0 0 0 0 8 (131401637969664) true).map Grid.toRows)
private def box27704_13_gram77_right : Option (Grid 12) := box27704_13_gram77_rightRows.map Grid.ofRows
private theorem box27704_13_gram77_right_eq : splitChild? row27704Orientation.signs box27704_13_gram77_run0 0 0 0 8 (131401637969664) true = box27704_13_gram77_right := by decide +kernel

private def box27704_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram77_left.bind (run row27704Orientation.signs 10 0x769270949784849092839083a481408182308130))).map Grid.toRows)
private def box27704_13_gram78_run0 : Option (Grid 12) := box27704_13_gram78_run0Rows.map Grid.ofRows
private theorem box27704_13_gram78_run0_eq : (box27704_13_gram77_left.bind (run row27704Orientation.signs 10 0x769270949784849092839083a481408182308130)) = box27704_13_gram78_run0 := by decide +kernel

private theorem box27704_13_gram78_run : box27704_13_gram77_left.bind (run row27704Orientation.signs 10 0x769270949784849092839083a481408182308130) = box27704_13_gram78_run0 :=
  box27704_13_gram78_run0_eq

private def box27704_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram78_run0 0 0 2 3 (35673448198461) false).map Grid.toRows)
private def box27704_13_gram78_left : Option (Grid 12) := box27704_13_gram78_leftRows.map Grid.ofRows
private theorem box27704_13_gram78_left_eq : splitChild? row27704Orientation.signs box27704_13_gram78_run0 0 0 2 3 (35673448198461) false = box27704_13_gram78_left := by decide +kernel

private def box27704_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram78_run0 0 0 2 3 (35673448198461) true).map Grid.toRows)
private def box27704_13_gram78_right : Option (Grid 12) := box27704_13_gram78_rightRows.map Grid.ofRows
private theorem box27704_13_gram78_right_eq : splitChild? row27704Orientation.signs box27704_13_gram78_run0 0 0 2 3 (35673448198461) true = box27704_13_gram78_right := by decide +kernel

private def box27704_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram78_left.bind (run row27704Orientation.signs 32 0x5042503254815490958052a742a7a287a2b587a5ba8552b3756385b2b382956276328532a481502152b6a1b565b3b263b3827382b182428192308230523021307320))).map Grid.toRows)
private def box27704_13_gram79_run0 : Option (Grid 12) := box27704_13_gram79_run0Rows.map Grid.ofRows
private theorem box27704_13_gram79_run0_eq : (box27704_13_gram78_left.bind (run row27704Orientation.signs 32 0x5042503254815490958052a742a7a287a2b587a5ba8552b3756385b2b382956276328532a481502152b6a1b565b3b263b3827382b182428192308230523021307320)) = box27704_13_gram79_run0 := by decide +kernel

private def box27704_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram79_run0.bind (run row27704Orientation.signs 1 0x5042))).map Grid.toRows)
private def box27704_13_gram79_run32 : Option (Grid 12) := box27704_13_gram79_run32Rows.map Grid.ofRows
private theorem box27704_13_gram79_run32_eq : (box27704_13_gram79_run0.bind (run row27704Orientation.signs 1 0x5042)) = box27704_13_gram79_run32 := by decide +kernel

private theorem box27704_13_gram79_run : box27704_13_gram78_left.bind (run row27704Orientation.signs 33 0x5042503254815490958052a742a7a287a2b587a5ba8552b3756385b2b382956276328532a481502152b6a1b565b3b263b3827382b182428192308230523021307320) = box27704_13_gram79_run32 :=
  run_from_eq row27704Orientation.signs 32 1 0x5042503254815490958052a742a7a287a2b587a5ba8552b3756385b2b382956276328532a481502152b6a1b565b3b263b3827382b182428192308230523021307320 box27704_13_gram79_run0_eq (box27704_13_gram79_run32_eq)

def box27704_13_gram79 : Tree 12 := .close 33 0x5042503254815490958052a742a7a287a2b587a5ba8552b3756385b2b382956276328532a481502152b6a1b565b3b263b3827382b182428192308230523021307320
private theorem box27704_13_gram79_checked : box27704_13_gram79.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram79_run (by decide +kernel)

private def box27704_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram78_right.bind (run row27704Orientation.signs 15 0x82a4a274a472a481a28142a7a1b5a274b182a472a2814281423182302130))).map Grid.toRows)
private def box27704_13_gram80_run0 : Option (Grid 12) := box27704_13_gram80_run0Rows.map Grid.ofRows
private theorem box27704_13_gram80_run0_eq : (box27704_13_gram78_right.bind (run row27704Orientation.signs 15 0x82a4a274a472a481a28142a7a1b5a274b182a472a2814281423182302130)) = box27704_13_gram80_run0 := by decide +kernel

private theorem box27704_13_gram80_run : box27704_13_gram78_right.bind (run row27704Orientation.signs 15 0x82a4a274a472a481a28142a7a1b5a274b182a472a2814281423182302130) = box27704_13_gram80_run0 :=
  box27704_13_gram80_run0_eq

def box27704_13_gram80 : Tree 12 := .close 15 0x82a4a274a472a481a28142a7a1b5a274b182a472a2814281423182302130
private theorem box27704_13_gram80_checked : box27704_13_gram80.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram80_run (by decide +kernel)

def box27704_13_gram78 : Tree 12 := .split 10 0x769270949784849092839083a481408182308130 2 3 (35673448198461) box27704_13_gram79 box27704_13_gram80
private theorem box27704_13_gram78_checked : box27704_13_gram78.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram78_run box27704_13_gram78_left_eq box27704_13_gram78_right_eq box27704_13_gram79_checked box27704_13_gram80_checked

private def box27704_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram77_right.bind (run row27704Orientation.signs 19 0x874184907184a09140818490a081408184909180914090837182a09140818490918082308130))).map Grid.toRows)
private def box27704_13_gram81_run0 : Option (Grid 12) := box27704_13_gram81_run0Rows.map Grid.ofRows
private theorem box27704_13_gram81_run0_eq : (box27704_13_gram77_right.bind (run row27704Orientation.signs 19 0x874184907184a09140818490a081408184909180914090837182a09140818490918082308130)) = box27704_13_gram81_run0 := by decide +kernel

private theorem box27704_13_gram81_run : box27704_13_gram77_right.bind (run row27704Orientation.signs 19 0x874184907184a09140818490a081408184909180914090837182a09140818490918082308130) = box27704_13_gram81_run0 :=
  box27704_13_gram81_run0_eq

private def box27704_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram81_run0 0 0 2 3 (35673448198461) false).map Grid.toRows)
private def box27704_13_gram81_left : Option (Grid 12) := box27704_13_gram81_leftRows.map Grid.ofRows
private theorem box27704_13_gram81_left_eq : splitChild? row27704Orientation.signs box27704_13_gram81_run0 0 0 2 3 (35673448198461) false = box27704_13_gram81_left := by decide +kernel

private def box27704_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram81_run0 0 0 2 3 (35673448198461) true).map Grid.toRows)
private def box27704_13_gram81_right : Option (Grid 12) := box27704_13_gram81_rightRows.map Grid.ofRows
private theorem box27704_13_gram81_right_eq : splitChild? row27704Orientation.signs box27704_13_gram81_run0 0 0 2 3 (35673448198461) true = box27704_13_gram81_right := by decide +kernel

private def box27704_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram81_left.bind (run row27704Orientation.signs 32 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3b263b3827182ba32b13287a152a1a481a381a281a380a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b263b382b18271824281a380823052302130))).map Grid.toRows)
private def box27704_13_gram82_run0 : Option (Grid 12) := box27704_13_gram82_run0Rows.map Grid.ofRows
private theorem box27704_13_gram82_run0_eq : (box27704_13_gram81_left.bind (run row27704Orientation.signs 32 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3b263b3827182ba32b13287a152a1a481a381a281a380a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b263b382b18271824281a380823052302130)) = box27704_13_gram82_run0 := by decide +kernel

private def box27704_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram82_run0.bind (run row27704Orientation.signs 20 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3))).map Grid.toRows)
private def box27704_13_gram82_run32 : Option (Grid 12) := box27704_13_gram82_run32Rows.map Grid.ofRows
private theorem box27704_13_gram82_run32_eq : (box27704_13_gram82_run0.bind (run row27704Orientation.signs 20 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3)) = box27704_13_gram82_run32 := by decide +kernel

private theorem box27704_13_gram82_run : box27704_13_gram81_left.bind (run row27704Orientation.signs 52 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3b263b3827182ba32b13287a152a1a481a381a281a380a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b263b382b18271824281a380823052302130) = box27704_13_gram82_run32 :=
  run_from_eq row27704Orientation.signs 32 20 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3b263b3827182ba32b13287a152a1a481a381a281a380a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b263b382b18271824281a380823052302130 box27704_13_gram82_run0_eq (box27704_13_gram82_run32_eq)

def box27704_13_gram82 : Tree 12 := .close 52 0x8275827452b3b26385b27582b382853287a142818541542182405230532042a7a2b5a1b5718452b3b263b3827182ba32b13287a152a1a481a381a281a380a287a1b57184b263b382b182ba32a0818741a2b8a287a1b5b263b382b18271824281a380823052302130
private theorem box27704_13_gram82_checked : box27704_13_gram82.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram82_run (by decide +kernel)

private def box27704_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram81_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274a472b132a28142814231a48082302130))).map Grid.toRows)
private def box27704_13_gram83_run0 : Option (Grid 12) := box27704_13_gram83_run0Rows.map Grid.ofRows
private theorem box27704_13_gram83_run0_eq : (box27704_13_gram81_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274a472b132a28142814231a48082302130)) = box27704_13_gram83_run0 := by decide +kernel

private theorem box27704_13_gram83_run : box27704_13_gram81_right.bind (run row27704Orientation.signs 15 0xa274a472a481a28142a7a1b5a274a472b132a28142814231a48082302130) = box27704_13_gram83_run0 :=
  box27704_13_gram83_run0_eq

def box27704_13_gram83 : Tree 12 := .close 15 0xa274a472a481a28142a7a1b5a274a472b132a28142814231a48082302130
private theorem box27704_13_gram83_checked : box27704_13_gram83.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram83_run (by decide +kernel)

def box27704_13_gram81 : Tree 12 := .split 19 0x874184907184a09140818490a081408184909180914090837182a09140818490918082308130 2 3 (35673448198461) box27704_13_gram82 box27704_13_gram83
private theorem box27704_13_gram81_checked : box27704_13_gram81.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram81_run box27704_13_gram81_left_eq box27704_13_gram81_right_eq box27704_13_gram82_checked box27704_13_gram83_checked

def box27704_13_gram77 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (131401637969664) box27704_13_gram78 box27704_13_gram81
private theorem box27704_13_gram77_checked : box27704_13_gram77.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram77_run box27704_13_gram77_left_eq box27704_13_gram77_right_eq box27704_13_gram78_checked box27704_13_gram81_checked

private def box27704_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram76_right.bind (run row27704Orientation.signs 14 0x842042a7a274a472a481a281a1b5b132ba81b263b132423182302130))).map Grid.toRows)
private def box27704_13_gram84_run0 : Option (Grid 12) := box27704_13_gram84_run0Rows.map Grid.ofRows
private theorem box27704_13_gram84_run0_eq : (box27704_13_gram76_right.bind (run row27704Orientation.signs 14 0x842042a7a274a472a481a281a1b5b132ba81b263b132423182302130)) = box27704_13_gram84_run0 := by decide +kernel

private theorem box27704_13_gram84_run : box27704_13_gram76_right.bind (run row27704Orientation.signs 14 0x842042a7a274a472a481a281a1b5b132ba81b263b132423182302130) = box27704_13_gram84_run0 :=
  box27704_13_gram84_run0_eq

def box27704_13_gram84 : Tree 12 := .close 14 0x842042a7a274a472a481a281a1b5b132ba81b263b132423182302130
private theorem box27704_13_gram84_checked : box27704_13_gram84.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram84_run (by decide +kernel)

def box27704_13_gram76 : Tree 12 := .split 2 0x43808130 2 3 (43664604294595) box27704_13_gram77 box27704_13_gram84
private theorem box27704_13_gram76_checked : box27704_13_gram76.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram76_run box27704_13_gram76_left_eq box27704_13_gram76_right_eq box27704_13_gram77_checked box27704_13_gram84_checked

private def box27704_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram75_right.bind (run row27704Orientation.signs 32 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a0839083408191808130))).map Grid.toRows)
private def box27704_13_gram85_run0 : Option (Grid 12) := box27704_13_gram85_run0Rows.map Grid.ofRows
private theorem box27704_13_gram85_run0_eq : (box27704_13_gram75_right.bind (run row27704Orientation.signs 32 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a0839083408191808130)) = box27704_13_gram85_run0 := by decide +kernel

private def box27704_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram85_run0.bind (run row27704Orientation.signs 32 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140))).map Grid.toRows)
private def box27704_13_gram85_run32 : Option (Grid 12) := box27704_13_gram85_run32Rows.map Grid.ofRows
private theorem box27704_13_gram85_run32_eq : (box27704_13_gram85_run0.bind (run row27704Orientation.signs 32 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140)) = box27704_13_gram85_run32 := by decide +kernel

private def box27704_13_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram85_run32.bind (run row27704Orientation.signs 14 0x81939083408180418490914091308130819390834081804184909140))).map Grid.toRows)
private def box27704_13_gram85_run64 : Option (Grid 12) := box27704_13_gram85_run64Rows.map Grid.ofRows
private theorem box27704_13_gram85_run64_eq : (box27704_13_gram85_run32.bind (run row27704Orientation.signs 14 0x81939083408180418490914091308130819390834081804184909140)) = box27704_13_gram85_run64 := by decide +kernel

private theorem box27704_13_gram85_run : box27704_13_gram75_right.bind (run row27704Orientation.signs 78 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a0839083408191808130) = box27704_13_gram85_run64 :=
  run_from_eq row27704Orientation.signs 32 46 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a0839083408191808130 box27704_13_gram85_run0_eq (run_from_eq row27704Orientation.signs 32 14 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140 box27704_13_gram85_run32_eq (box27704_13_gram85_run64_eq))

private def box27704_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram85_run64 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram85_left : Option (Grid 12) := box27704_13_gram85_leftRows.map Grid.ofRows
private theorem box27704_13_gram85_left_eq : splitChild? row27704Orientation.signs box27704_13_gram85_run64 0 0 2 3 (43664604294595) false = box27704_13_gram85_left := by decide +kernel

private def box27704_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram85_run64 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram85_right : Option (Grid 12) := box27704_13_gram85_rightRows.map Grid.ofRows
private theorem box27704_13_gram85_right_eq : splitChild? row27704Orientation.signs box27704_13_gram85_run64 0 0 2 3 (43664604294595) true = box27704_13_gram85_right := by decide +kernel

private def box27704_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram85_left.bind (run row27704Orientation.signs 32 0x9140913090849083408380434391408184908190914091308094819390834081804184908190914091308193908340818041849091409130813081939083408180418490914091308130))).map Grid.toRows)
private def box27704_13_gram86_run0 : Option (Grid 12) := box27704_13_gram86_run0Rows.map Grid.ofRows
private theorem box27704_13_gram86_run0_eq : (box27704_13_gram85_left.bind (run row27704Orientation.signs 32 0x9140913090849083408380434391408184908190914091308094819390834081804184908190914091308193908340818041849091409130813081939083408180418490914091308130)) = box27704_13_gram86_run0 := by decide +kernel

private def box27704_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram86_run0.bind (run row27704Orientation.signs 5 0x91409130908490834083))).map Grid.toRows)
private def box27704_13_gram86_run32 : Option (Grid 12) := box27704_13_gram86_run32Rows.map Grid.ofRows
private theorem box27704_13_gram86_run32_eq : (box27704_13_gram86_run0.bind (run row27704Orientation.signs 5 0x91409130908490834083)) = box27704_13_gram86_run32 := by decide +kernel

private theorem box27704_13_gram86_run : box27704_13_gram85_left.bind (run row27704Orientation.signs 37 0x9140913090849083408380434391408184908190914091308094819390834081804184908190914091308193908340818041849091409130813081939083408180418490914091308130) = box27704_13_gram86_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x9140913090849083408380434391408184908190914091308094819390834081804184908190914091308193908340818041849091409130813081939083408180418490914091308130 box27704_13_gram86_run0_eq (box27704_13_gram86_run32_eq)

def box27704_13_gram86 : Tree 12 := .close 37 0x9140913090849083408380434391408184908190914091308094819390834081804184908190914091308193908340818041849091409130813081939083408180418490914091308130
private theorem box27704_13_gram86_checked : box27704_13_gram86.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram86_run (by decide +kernel)

private def box27704_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram85_right.bind (run row27704Orientation.signs 17 0x42a7a274a472a281a48042808230a1b58193b132a091ba8140818041913081302130))).map Grid.toRows)
private def box27704_13_gram87_run0 : Option (Grid 12) := box27704_13_gram87_run0Rows.map Grid.ofRows
private theorem box27704_13_gram87_run0_eq : (box27704_13_gram85_right.bind (run row27704Orientation.signs 17 0x42a7a274a472a281a48042808230a1b58193b132a091ba8140818041913081302130)) = box27704_13_gram87_run0 := by decide +kernel

private theorem box27704_13_gram87_run : box27704_13_gram85_right.bind (run row27704Orientation.signs 17 0x42a7a274a472a281a48042808230a1b58193b132a091ba8140818041913081302130) = box27704_13_gram87_run0 :=
  box27704_13_gram87_run0_eq

def box27704_13_gram87 : Tree 12 := .close 17 0x42a7a274a472a281a48042808230a1b58193b132a091ba8140818041913081302130
private theorem box27704_13_gram87_checked : box27704_13_gram87.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram87_run (by decide +kernel)

def box27704_13_gram85 : Tree 12 := .split 78 0x8193908340818041849091409130813081939083408180418490914091308130819390834081804184909140913081308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140819340919140409191409130a0839083408191808130 2 3 (43664604294595) box27704_13_gram86 box27704_13_gram87
private theorem box27704_13_gram85_checked : box27704_13_gram85.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram85_run box27704_13_gram85_left_eq box27704_13_gram85_right_eq box27704_13_gram86_checked box27704_13_gram87_checked

def box27704_13_gram75 : Tree 12 := .split 3 0xb132b2632130 0 8 (142481401950508) box27704_13_gram76 box27704_13_gram85
private theorem box27704_13_gram75_checked : box27704_13_gram75.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram75_run box27704_13_gram75_left_eq box27704_13_gram75_right_eq box27704_13_gram76_checked box27704_13_gram85_checked

private def box27704_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram74_right.bind (run row27704Orientation.signs 3 0xb28182302130))).map Grid.toRows)
private def box27704_13_gram88_run0 : Option (Grid 12) := box27704_13_gram88_run0Rows.map Grid.ofRows
private theorem box27704_13_gram88_run0_eq : (box27704_13_gram74_right.bind (run row27704Orientation.signs 3 0xb28182302130)) = box27704_13_gram88_run0 := by decide +kernel

private theorem box27704_13_gram88_run : box27704_13_gram74_right.bind (run row27704Orientation.signs 3 0xb28182302130) = box27704_13_gram88_run0 :=
  box27704_13_gram88_run0_eq

private def box27704_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram88_run0 0 0 0 8 (142481401950508) false).map Grid.toRows)
private def box27704_13_gram88_left : Option (Grid 12) := box27704_13_gram88_leftRows.map Grid.ofRows
private theorem box27704_13_gram88_left_eq : splitChild? row27704Orientation.signs box27704_13_gram88_run0 0 0 0 8 (142481401950508) false = box27704_13_gram88_left := by decide +kernel

private def box27704_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram88_run0 0 0 0 8 (142481401950508) true).map Grid.toRows)
private def box27704_13_gram88_right : Option (Grid 12) := box27704_13_gram88_rightRows.map Grid.ofRows
private theorem box27704_13_gram88_right_eq : splitChild? row27704Orientation.signs box27704_13_gram88_run0 0 0 0 8 (142481401950508) true = box27704_13_gram88_right := by decide +kernel

private def box27704_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram88_left.bind (run row27704Orientation.signs 6 0x874184909083408143808130))).map Grid.toRows)
private def box27704_13_gram89_run0 : Option (Grid 12) := box27704_13_gram89_run0Rows.map Grid.ofRows
private theorem box27704_13_gram89_run0_eq : (box27704_13_gram88_left.bind (run row27704Orientation.signs 6 0x874184909083408143808130)) = box27704_13_gram89_run0 := by decide +kernel

private theorem box27704_13_gram89_run : box27704_13_gram88_left.bind (run row27704Orientation.signs 6 0x874184909083408143808130) = box27704_13_gram89_run0 :=
  box27704_13_gram89_run0_eq

private def box27704_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram89_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box27704_13_gram89_left : Option (Grid 12) := box27704_13_gram89_leftRows.map Grid.ofRows
private theorem box27704_13_gram89_left_eq : splitChild? row27704Orientation.signs box27704_13_gram89_run0 0 0 2 3 (75629228679129) false = box27704_13_gram89_left := by decide +kernel

private def box27704_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram89_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box27704_13_gram89_right : Option (Grid 12) := box27704_13_gram89_rightRows.map Grid.ofRows
private theorem box27704_13_gram89_right_eq : splitChild? row27704Orientation.signs box27704_13_gram89_run0 0 0 2 3 (75629228679129) true = box27704_13_gram89_right := by decide +kernel

private def box27704_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram89_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a1b5ba81b132b263423182302130))).map Grid.toRows)
private def box27704_13_gram90_run0 : Option (Grid 12) := box27704_13_gram90_run0Rows.map Grid.ofRows
private theorem box27704_13_gram90_run0_eq : (box27704_13_gram89_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a1b5ba81b132b263423182302130)) = box27704_13_gram90_run0 := by decide +kernel

private theorem box27704_13_gram90_run : box27704_13_gram89_left.bind (run row27704Orientation.signs 10 0x42a7a481a281a1b5ba81b132b263423182302130) = box27704_13_gram90_run0 :=
  box27704_13_gram90_run0_eq

private def box27704_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram90_run0 0 0 0 8 (131401637969664) false).map Grid.toRows)
private def box27704_13_gram90_left : Option (Grid 12) := box27704_13_gram90_leftRows.map Grid.ofRows
private theorem box27704_13_gram90_left_eq : splitChild? row27704Orientation.signs box27704_13_gram90_run0 0 0 0 8 (131401637969664) false = box27704_13_gram90_left := by decide +kernel

private def box27704_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram90_run0 0 0 0 8 (131401637969664) true).map Grid.toRows)
private def box27704_13_gram90_right : Option (Grid 12) := box27704_13_gram90_rightRows.map Grid.ofRows
private theorem box27704_13_gram90_right_eq : splitChild? row27704Orientation.signs box27704_13_gram90_run0 0 0 0 8 (131401637969664) true = box27704_13_gram90_right := by decide +kernel

private def box27704_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram90_left.bind (run row27704Orientation.signs 13 0x94324321924042a7a27492839083a472a481a281408182308130))).map Grid.toRows)
private def box27704_13_gram91_run0 : Option (Grid 12) := box27704_13_gram91_run0Rows.map Grid.ofRows
private theorem box27704_13_gram91_run0_eq : (box27704_13_gram90_left.bind (run row27704Orientation.signs 13 0x94324321924042a7a27492839083a472a481a281408182308130)) = box27704_13_gram91_run0 := by decide +kernel

private theorem box27704_13_gram91_run : box27704_13_gram90_left.bind (run row27704Orientation.signs 13 0x94324321924042a7a27492839083a472a481a281408182308130) = box27704_13_gram91_run0 :=
  box27704_13_gram91_run0_eq

def box27704_13_gram91 : Tree 12 := .close 13 0x94324321924042a7a27492839083a472a481a281408182308130
private theorem box27704_13_gram91_checked : box27704_13_gram91.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram91_run (by decide +kernel)

private def box27704_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram90_right.bind (run row27704Orientation.signs 11 0x94324321924042a7a2749283a472a481a28182308130))).map Grid.toRows)
private def box27704_13_gram92_run0 : Option (Grid 12) := box27704_13_gram92_run0Rows.map Grid.ofRows
private theorem box27704_13_gram92_run0_eq : (box27704_13_gram90_right.bind (run row27704Orientation.signs 11 0x94324321924042a7a2749283a472a481a28182308130)) = box27704_13_gram92_run0 := by decide +kernel

private theorem box27704_13_gram92_run : box27704_13_gram90_right.bind (run row27704Orientation.signs 11 0x94324321924042a7a2749283a472a481a28182308130) = box27704_13_gram92_run0 :=
  box27704_13_gram92_run0_eq

def box27704_13_gram92 : Tree 12 := .close 11 0x94324321924042a7a2749283a472a481a28182308130
private theorem box27704_13_gram92_checked : box27704_13_gram92.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram92_run (by decide +kernel)

def box27704_13_gram90 : Tree 12 := .split 10 0x42a7a481a281a1b5ba81b132b263423182302130 0 8 (131401637969664) box27704_13_gram91 box27704_13_gram92
private theorem box27704_13_gram90_checked : box27704_13_gram90.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram90_run box27704_13_gram90_left_eq box27704_13_gram90_right_eq box27704_13_gram91_checked box27704_13_gram92_checked

private def box27704_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram89_right.bind (run row27704Orientation.signs 32 0xa297a274a47297a09740924042a77092a28197a0a4909740a1b57092a082ba81a29097407082b132874182b3b28392837182a082974292814281423182302130))).map Grid.toRows)
private def box27704_13_gram93_run0 : Option (Grid 12) := box27704_13_gram93_run0Rows.map Grid.ofRows
private theorem box27704_13_gram93_run0_eq : (box27704_13_gram89_right.bind (run row27704Orientation.signs 32 0xa297a274a47297a09740924042a77092a28197a0a4909740a1b57092a082ba81a29097407082b132874182b3b28392837182a082974292814281423182302130)) = box27704_13_gram93_run0 := by decide +kernel

private theorem box27704_13_gram93_run : box27704_13_gram89_right.bind (run row27704Orientation.signs 32 0xa297a274a47297a09740924042a77092a28197a0a4909740a1b57092a082ba81a29097407082b132874182b3b28392837182a082974292814281423182302130) = box27704_13_gram93_run0 :=
  box27704_13_gram93_run0_eq

def box27704_13_gram93 : Tree 12 := .close 32 0xa297a274a47297a09740924042a77092a28197a0a4909740a1b57092a082ba81a29097407082b132874182b3b28392837182a082974292814281423182302130
private theorem box27704_13_gram93_checked : box27704_13_gram93.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram93_run (by decide +kernel)

def box27704_13_gram89 : Tree 12 := .split 6 0x874184909083408143808130 2 3 (75629228679129) box27704_13_gram90 box27704_13_gram93
private theorem box27704_13_gram89_checked : box27704_13_gram89.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram89_run box27704_13_gram89_left_eq box27704_13_gram89_right_eq box27704_13_gram90_checked box27704_13_gram93_checked

private def box27704_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram88_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a2814281a1b58193ba819140b19881934091a28091409130a0839083b9824081423184904380918082308130))).map Grid.toRows)
private def box27704_13_gram94_run0 : Option (Grid 12) := box27704_13_gram94_run0Rows.map Grid.ofRows
private theorem box27704_13_gram94_run0_eq : (box27704_13_gram88_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a2814281a1b58193ba819140b19881934091a28091409130a0839083b9824081423184904380918082308130)) = box27704_13_gram94_run0 := by decide +kernel

private theorem box27704_13_gram94_run : box27704_13_gram88_right.bind (run row27704Orientation.signs 26 0x42a7a274a472a481a2814281a1b58193ba819140b19881934091a28091409130a0839083b9824081423184904380918082308130) = box27704_13_gram94_run0 :=
  box27704_13_gram94_run0_eq

def box27704_13_gram94 : Tree 12 := .close 26 0x42a7a274a472a481a2814281a1b58193ba819140b19881934091a28091409130a0839083b9824081423184904380918082308130
private theorem box27704_13_gram94_checked : box27704_13_gram94.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram94_run (by decide +kernel)

def box27704_13_gram88 : Tree 12 := .split 3 0xb28182302130 0 8 (142481401950508) box27704_13_gram89 box27704_13_gram94
private theorem box27704_13_gram88_checked : box27704_13_gram88.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram88_run box27704_13_gram88_left_eq box27704_13_gram88_right_eq box27704_13_gram89_checked box27704_13_gram94_checked

def box27704_13_gram74 : Tree 12 := .split 2 0xa0839083 2 3 (59646916486862) box27704_13_gram75 box27704_13_gram88
private theorem box27704_13_gram74_checked : box27704_13_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram74_run box27704_13_gram74_left_eq box27704_13_gram74_right_eq box27704_13_gram75_checked box27704_13_gram88_checked

private def box27704_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram73_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_13_gram95_run0 : Option (Grid 12) := box27704_13_gram95_run0Rows.map Grid.ofRows
private theorem box27704_13_gram95_run0_eq : (box27704_13_gram73_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_13_gram95_run0 := by decide +kernel

private theorem box27704_13_gram95_run : box27704_13_gram73_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_13_gram95_run0 :=
  box27704_13_gram95_run0_eq

private def box27704_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram95_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box27704_13_gram95_left : Option (Grid 12) := box27704_13_gram95_leftRows.map Grid.ofRows
private theorem box27704_13_gram95_left_eq : splitChild? row27704Orientation.signs box27704_13_gram95_run0 0 0 2 3 (59646916486862) false = box27704_13_gram95_left := by decide +kernel

private def box27704_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram95_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box27704_13_gram95_right : Option (Grid 12) := box27704_13_gram95_rightRows.map Grid.ofRows
private theorem box27704_13_gram95_right_eq : splitChild? row27704Orientation.signs box27704_13_gram95_run0 0 0 2 3 (59646916486862) true = box27704_13_gram95_right := by decide +kernel

private theorem box27704_13_gram96_run : box27704_13_gram95_left.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram95_left :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram95_left

private def box27704_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram95_left 0 0 0 8 (186800457873884) false).map Grid.toRows)
private def box27704_13_gram96_left : Option (Grid 12) := box27704_13_gram96_leftRows.map Grid.ofRows
private theorem box27704_13_gram96_left_eq : splitChild? row27704Orientation.signs box27704_13_gram95_left 0 0 0 8 (186800457873884) false = box27704_13_gram96_left := by decide +kernel

private def box27704_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram95_left 0 0 0 8 (186800457873884) true).map Grid.toRows)
private def box27704_13_gram96_right : Option (Grid 12) := box27704_13_gram96_rightRows.map Grid.ofRows
private theorem box27704_13_gram96_right_eq : splitChild? row27704Orientation.signs box27704_13_gram95_left 0 0 0 8 (186800457873884) true = box27704_13_gram96_right := by decide +kernel

private def box27704_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram96_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_13_gram97_run0 : Option (Grid 12) := box27704_13_gram97_run0Rows.map Grid.ofRows
private theorem box27704_13_gram97_run0_eq : (box27704_13_gram96_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_13_gram97_run0 := by decide +kernel

private theorem box27704_13_gram97_run : box27704_13_gram96_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_13_gram97_run0 :=
  box27704_13_gram97_run0_eq

def box27704_13_gram97 : Tree 12 := .close 3 0x109391808130
private theorem box27704_13_gram97_checked : box27704_13_gram97.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram97_run (by decide +kernel)

private def box27704_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram96_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_13_gram98_run0 : Option (Grid 12) := box27704_13_gram98_run0Rows.map Grid.ofRows
private theorem box27704_13_gram98_run0_eq : (box27704_13_gram96_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_13_gram98_run0 := by decide +kernel

private theorem box27704_13_gram98_run : box27704_13_gram96_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_13_gram98_run0 :=
  box27704_13_gram98_run0_eq

def box27704_13_gram98 : Tree 12 := .close 3 0x983191808130
private theorem box27704_13_gram98_checked : box27704_13_gram98.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram98_run (by decide +kernel)

def box27704_13_gram96 : Tree 12 := .split 0 0x0 0 8 (186800457873884) box27704_13_gram97 box27704_13_gram98
private theorem box27704_13_gram96_checked : box27704_13_gram96.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram96_run box27704_13_gram96_left_eq box27704_13_gram96_right_eq box27704_13_gram97_checked box27704_13_gram98_checked

private def box27704_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram95_right.bind (run row27704Orientation.signs 4 0x823032b882b38230))).map Grid.toRows)
private def box27704_13_gram99_run0 : Option (Grid 12) := box27704_13_gram99_run0Rows.map Grid.ofRows
private theorem box27704_13_gram99_run0_eq : (box27704_13_gram95_right.bind (run row27704Orientation.signs 4 0x823032b882b38230)) = box27704_13_gram99_run0 := by decide +kernel

private theorem box27704_13_gram99_run : box27704_13_gram95_right.bind (run row27704Orientation.signs 4 0x823032b882b38230) = box27704_13_gram99_run0 :=
  box27704_13_gram99_run0_eq

def box27704_13_gram99 : Tree 12 := .close 4 0x823032b882b38230
private theorem box27704_13_gram99_checked : box27704_13_gram99.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram99_run (by decide +kernel)

def box27704_13_gram95 : Tree 12 := .split 2 0x91409083 2 3 (59646916486862) box27704_13_gram96 box27704_13_gram99
private theorem box27704_13_gram95_checked : box27704_13_gram95.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram95_run box27704_13_gram95_left_eq box27704_13_gram95_right_eq box27704_13_gram96_checked box27704_13_gram99_checked

def box27704_13_gram73 : Tree 12 := .split 0 0x0 0 8 (164640929912196) box27704_13_gram74 box27704_13_gram95
private theorem box27704_13_gram73_checked : box27704_13_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram73_run box27704_13_gram73_left_eq box27704_13_gram73_right_eq box27704_13_gram74_checked box27704_13_gram95_checked

private def box27704_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram72_right.bind (run row27704Orientation.signs 32 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b283523121303210b398a298b98282302130))).map Grid.toRows)
private def box27704_13_gram100_run0 : Option (Grid 12) := box27704_13_gram100_run0Rows.map Grid.ofRows
private theorem box27704_13_gram100_run0_eq : (box27704_13_gram72_right.bind (run row27704Orientation.signs 32 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b283523121303210b398a298b98282302130)) = box27704_13_gram100_run0 := by decide +kernel

private def box27704_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram100_run0.bind (run row27704Orientation.signs 23 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082))).map Grid.toRows)
private def box27704_13_gram100_run32 : Option (Grid 12) := box27704_13_gram100_run32Rows.map Grid.ofRows
private theorem box27704_13_gram100_run32_eq : (box27704_13_gram100_run0.bind (run row27704Orientation.signs 23 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082)) = box27704_13_gram100_run32 := by decide +kernel

private theorem box27704_13_gram100_run : box27704_13_gram72_right.bind (run row27704Orientation.signs 55 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b283523121303210b398a298b98282302130) = box27704_13_gram100_run32 :=
  run_from_eq row27704Orientation.signs 32 23 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b283523121303210b398a298b98282302130 box27704_13_gram100_run0_eq (box27704_13_gram100_run32_eq)

def box27704_13_gram100 : Tree 12 := .close 55 0x82a5a27485b382b352b3b28385b2b382a472a2814231a49082302130321032b842a7a1b582b352b3b283a182a082b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b283523121303210b398a298b98282302130
private theorem box27704_13_gram100_checked : box27704_13_gram100.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram100_run (by decide +kernel)

def box27704_13_gram72 : Tree 12 := .split 0 0x0 2 3 (91611540871397) box27704_13_gram73 box27704_13_gram100
theorem box27704_13_gram72_checked : box27704_13_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram72_run box27704_13_gram72_left_eq box27704_13_gram72_right_eq box27704_13_gram73_checked box27704_13_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
