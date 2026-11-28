module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram397_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_10_gram453_run0 : Option (Grid 11) := box36653_10_gram453_run0Rows.map Grid.ofRows
private theorem box36653_10_gram453_run0_eq : (box36653_10_gram397_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_10_gram453_run0 := by decide +kernel

private theorem box36653_10_gram453_run : box36653_10_gram397_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_10_gram453_run0 :=
  box36653_10_gram453_run0_eq

private def box36653_10_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram453_run0 0 0 0 8 (148844954453673) false).map Grid.toRows)
private def box36653_10_gram453_left : Option (Grid 11) := box36653_10_gram453_leftRows.map Grid.ofRows
private theorem box36653_10_gram453_left_eq : splitChild? row36653Orientation.signs box36653_10_gram453_run0 0 0 0 8 (148844954453673) false = box36653_10_gram453_left := by decide +kernel

private def box36653_10_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram453_run0 0 0 0 8 (148844954453673) true).map Grid.toRows)
private def box36653_10_gram453_right : Option (Grid 11) := box36653_10_gram453_rightRows.map Grid.ofRows
private theorem box36653_10_gram453_right_eq : splitChild? row36653Orientation.signs box36653_10_gram453_run0 0 0 0 8 (148844954453673) true = box36653_10_gram453_right := by decide +kernel

private def box36653_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram453_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_10_gram454_run0 : Option (Grid 11) := box36653_10_gram454_run0Rows.map Grid.ofRows
private theorem box36653_10_gram454_run0_eq : (box36653_10_gram453_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_10_gram454_run0 := by decide +kernel

private theorem box36653_10_gram454_run : box36653_10_gram453_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_10_gram454_run0 :=
  box36653_10_gram454_run0_eq

private def box36653_10_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram454_run0 0 0 5 8 (-148844954453674) false).map Grid.toRows)
private def box36653_10_gram454_left : Option (Grid 11) := box36653_10_gram454_leftRows.map Grid.ofRows
private theorem box36653_10_gram454_left_eq : splitChild? row36653Orientation.signs box36653_10_gram454_run0 0 0 5 8 (-148844954453674) false = box36653_10_gram454_left := by decide +kernel

private def box36653_10_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram454_run0 0 0 5 8 (-148844954453674) true).map Grid.toRows)
private def box36653_10_gram454_right : Option (Grid 11) := box36653_10_gram454_rightRows.map Grid.ofRows
private theorem box36653_10_gram454_right_eq : splitChild? row36653Orientation.signs box36653_10_gram454_run0 0 0 5 8 (-148844954453674) true = box36653_10_gram454_right := by decide +kernel

private def box36653_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram454_left.bind (run row36653Orientation.signs 8 0x4086805460525041643065205410408550626052405165805480))).map Grid.toRows)
private def box36653_10_gram455_run0 : Option (Grid 11) := box36653_10_gram455_run0Rows.map Grid.ofRows
private theorem box36653_10_gram455_run0_eq : (box36653_10_gram454_left.bind (run row36653Orientation.signs 8 0x4086805460525041643065205410408550626052405165805480)) = box36653_10_gram455_run0 := by decide +kernel

private def box36653_10_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram455_run0.bind (run row36653Orientation.signs 5 0x40868054605250416430))).map Grid.toRows)
private def box36653_10_gram455_run8 : Option (Grid 11) := box36653_10_gram455_run8Rows.map Grid.ofRows
private theorem box36653_10_gram455_run8_eq : (box36653_10_gram455_run0.bind (run row36653Orientation.signs 5 0x40868054605250416430)) = box36653_10_gram455_run8 := by decide +kernel

private theorem box36653_10_gram455_run : box36653_10_gram454_left.bind (run row36653Orientation.signs 13 0x4086805460525041643065205410408550626052405165805480) = box36653_10_gram455_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4086805460525041643065205410408550626052405165805480 box36653_10_gram455_run0_eq (box36653_10_gram455_run8_eq)

def box36653_10_gram455 : Tree 11 := .close 13 0x4086805460525041643065205410408550626052405165805480
private theorem box36653_10_gram455_checked : box36653_10_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram455_run (by decide +kernel)

private theorem box36653_10_gram456_run : box36653_10_gram454_right.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram454_right :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram454_right

private def box36653_10_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram454_right 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram456_left : Option (Grid 11) := box36653_10_gram456_leftRows.map Grid.ofRows
private theorem box36653_10_gram456_left_eq : splitChild? row36653Orientation.signs box36653_10_gram454_right 0 0 0 5 (173895602054986) false = box36653_10_gram456_left := by decide +kernel

private def box36653_10_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram454_right 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram456_right : Option (Grid 11) := box36653_10_gram456_rightRows.map Grid.ofRows
private theorem box36653_10_gram456_right_eq : splitChild? row36653Orientation.signs box36653_10_gram454_right 0 0 0 5 (173895602054986) true = box36653_10_gram456_right := by decide +kernel

private theorem box36653_10_gram457_run : box36653_10_gram456_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram456_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram456_left

private def box36653_10_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram456_left 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram457_left : Option (Grid 11) := box36653_10_gram457_leftRows.map Grid.ofRows
private theorem box36653_10_gram457_left_eq : splitChild? row36653Orientation.signs box36653_10_gram456_left 0 0 5 8 (-123794306852361) false = box36653_10_gram457_left := by decide +kernel

private def box36653_10_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram456_left 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram457_right : Option (Grid 11) := box36653_10_gram457_rightRows.map Grid.ofRows
private theorem box36653_10_gram457_right_eq : splitChild? row36653Orientation.signs box36653_10_gram456_left 0 0 5 8 (-123794306852361) true = box36653_10_gram457_right := by decide +kernel

private def box36653_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram457_left.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a052605265205410a285408560524051658054808250))).map Grid.toRows)
private def box36653_10_gram458_run0 : Option (Grid 11) := box36653_10_gram458_run0Rows.map Grid.ofRows
private theorem box36653_10_gram458_run0_eq : (box36653_10_gram457_left.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a052605265205410a285408560524051658054808250)) = box36653_10_gram458_run0 := by decide +kernel

private def box36653_10_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram458_run0.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a05260526520))).map Grid.toRows)
private def box36653_10_gram458_run8 : Option (Grid 11) := box36653_10_gram458_run8Rows.map Grid.ofRows
private theorem box36653_10_gram458_run8_eq : (box36653_10_gram458_run0.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a05260526520)) = box36653_10_gram458_run8 := by decide +kernel

private def box36653_10_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram458_run8.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a64360524051))).map Grid.toRows)
private def box36653_10_gram458_run16 : Option (Grid 11) := box36653_10_gram458_run16Rows.map Grid.ofRows
private theorem box36653_10_gram458_run16_eq : (box36653_10_gram458_run8.bind (run row36653Orientation.signs 8 0x6453438053606520541053a840a6a68560a4a054a083a64360524051)) = box36653_10_gram458_run16 := by decide +kernel

private def box36653_10_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram458_run16.bind (run row36653Orientation.signs 6 0x6453438053606520541053a8))).map Grid.toRows)
private def box36653_10_gram458_run24 : Option (Grid 11) := box36653_10_gram458_run24Rows.map Grid.ofRows
private theorem box36653_10_gram458_run24_eq : (box36653_10_gram458_run16.bind (run row36653Orientation.signs 6 0x6453438053606520541053a8)) = box36653_10_gram458_run24 := by decide +kernel

private theorem box36653_10_gram458_run : box36653_10_gram457_left.bind (run row36653Orientation.signs 30 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a052605265205410a285408560524051658054808250) = box36653_10_gram458_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a052605265205410a285408560524051658054808250 box36653_10_gram458_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a05260526520 box36653_10_gram458_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x6453438053606520541053a840a6a68560a4a054a083a64360524051 box36653_10_gram458_run16_eq (box36653_10_gram458_run24_eq)))

def box36653_10_gram458 : Tree 11 := .close 30 0x6453438053606520541053a840a6a68560a4a054a083a643605240514380a3606520a685a054a052605265205410a285408560524051658054808250
private theorem box36653_10_gram458_checked : box36653_10_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram457_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram458_run (by decide +kernel)

private def box36653_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram457_right.bind (run row36653Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36653_10_gram459_run0 : Option (Grid 11) := box36653_10_gram459_run0Rows.map Grid.ofRows
private theorem box36653_10_gram459_run0_eq : (box36653_10_gram457_right.bind (run row36653Orientation.signs 1 0x4085)) = box36653_10_gram459_run0 := by decide +kernel

private theorem box36653_10_gram459_run : box36653_10_gram457_right.bind (run row36653Orientation.signs 1 0x4085) = box36653_10_gram459_run0 :=
  box36653_10_gram459_run0_eq

private def box36653_10_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram459_run0 0 0 0 8 (123794306852360) false).map Grid.toRows)
private def box36653_10_gram459_left : Option (Grid 11) := box36653_10_gram459_leftRows.map Grid.ofRows
private theorem box36653_10_gram459_left_eq : splitChild? row36653Orientation.signs box36653_10_gram459_run0 0 0 0 8 (123794306852360) false = box36653_10_gram459_left := by decide +kernel

private def box36653_10_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram459_run0 0 0 0 8 (123794306852360) true).map Grid.toRows)
private def box36653_10_gram459_right : Option (Grid 11) := box36653_10_gram459_rightRows.map Grid.ofRows
private theorem box36653_10_gram459_right_eq : splitChild? row36653Orientation.signs box36653_10_gram459_run0 0 0 0 8 (123794306852360) true = box36653_10_gram459_right := by decide +kernel

private def box36653_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram459_left.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a643605240515480438065a8a643405154804380))).map Grid.toRows)
private def box36653_10_gram460_run0 : Option (Grid 11) := box36653_10_gram460_run0Rows.map Grid.ofRows
private theorem box36653_10_gram460_run0_eq : (box36653_10_gram459_left.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a643605240515480438065a8a643405154804380)) = box36653_10_gram460_run0 := by decide +kernel

private def box36653_10_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run0.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a6436052))).map Grid.toRows)
private def box36653_10_gram460_run8 : Option (Grid 11) := box36653_10_gram460_run8Rows.map Grid.ofRows
private theorem box36653_10_gram460_run8_eq : (box36653_10_gram460_run0.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a6436052)) = box36653_10_gram460_run8 := by decide +kernel

private def box36653_10_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run8.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a643))).map Grid.toRows)
private def box36653_10_gram460_run16 : Option (Grid 11) := box36653_10_gram460_run16Rows.map Grid.ofRows
private theorem box36653_10_gram460_run16_eq : (box36653_10_gram460_run8.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a643)) = box36653_10_gram460_run16 := by decide +kernel

private def box36653_10_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run16.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a384))).map Grid.toRows)
private def box36653_10_gram460_run24 : Option (Grid 11) := box36653_10_gram460_run24Rows.map Grid.ofRows
private theorem box36653_10_gram460_run24_eq : (box36653_10_gram460_run16.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a384)) = box36653_10_gram460_run24 := by decide +kernel

private def box36653_10_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run24.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a3546052405143805360643065205410))).map Grid.toRows)
private def box36653_10_gram460_run32 : Option (Grid 11) := box36653_10_gram460_run32Rows.map Grid.ofRows
private theorem box36653_10_gram460_run32_eq : (box36653_10_gram460_run24.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086a3546052405143805360643065205410)) = box36653_10_gram460_run32 := by decide +kernel

private def box36653_10_gram460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run32.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086))).map Grid.toRows)
private def box36653_10_gram460_run40 : Option (Grid 11) := box36653_10_gram460_run40Rows.map Grid.ofRows
private theorem box36653_10_gram460_run40_eq : (box36653_10_gram460_run32.bind (run row36653Orientation.signs 8 0x605454636453654360524051504143805360654064306520541053a84086)) = box36653_10_gram460_run40 := by decide +kernel

private def box36653_10_gram460_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram460_run40.bind (run row36653Orientation.signs 7 0x6054546364536543605240515041))).map Grid.toRows)
private def box36653_10_gram460_run48 : Option (Grid 11) := box36653_10_gram460_run48Rows.map Grid.ofRows
private theorem box36653_10_gram460_run48_eq : (box36653_10_gram460_run40.bind (run row36653Orientation.signs 7 0x6054546364536543605240515041)) = box36653_10_gram460_run48 := by decide +kernel

private theorem box36653_10_gram460_run : box36653_10_gram459_left.bind (run row36653Orientation.signs 55 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a643605240515480438065a8a643405154804380) = box36653_10_gram460_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a643605240515480438065a8a643405154804380 box36653_10_gram460_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a6436052 box36653_10_gram460_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a643 box36653_10_gram460_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a384 box36653_10_gram460_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x605454636453654360524051504143805360654064306520541053a84086a3546052405143805360643065205410 box36653_10_gram460_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x605454636453654360524051504143805360654064306520541053a84086 box36653_10_gram460_run40_eq (box36653_10_gram460_run48_eq))))))

def box36653_10_gram460 : Tree 11 := .close 55 0x605454636453654360524051504143805360654064306520541053a84086a354605240514380536064306520541065a84063a6436052438065a853a8a3844063a64360524380652065a84063a6436052438064306520532065a8a643605240515480438065a8a643405154804380
private theorem box36653_10_gram460_checked : box36653_10_gram460.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram459_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram460_run (by decide +kernel)

private def box36653_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram459_right.bind (run row36653Orientation.signs 8 0x408660526430652065a84063a643605243804085405165805480))).map Grid.toRows)
private def box36653_10_gram461_run0 : Option (Grid 11) := box36653_10_gram461_run0Rows.map Grid.ofRows
private theorem box36653_10_gram461_run0_eq : (box36653_10_gram459_right.bind (run row36653Orientation.signs 8 0x408660526430652065a84063a643605243804085405165805480)) = box36653_10_gram461_run0 := by decide +kernel

private def box36653_10_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram461_run0.bind (run row36653Orientation.signs 5 0x408660526430652065a8))).map Grid.toRows)
private def box36653_10_gram461_run8 : Option (Grid 11) := box36653_10_gram461_run8Rows.map Grid.ofRows
private theorem box36653_10_gram461_run8_eq : (box36653_10_gram461_run0.bind (run row36653Orientation.signs 5 0x408660526430652065a8)) = box36653_10_gram461_run8 := by decide +kernel

private theorem box36653_10_gram461_run : box36653_10_gram459_right.bind (run row36653Orientation.signs 13 0x408660526430652065a84063a643605243804085405165805480) = box36653_10_gram461_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x408660526430652065a84063a643605243804085405165805480 box36653_10_gram461_run0_eq (box36653_10_gram461_run8_eq)

def box36653_10_gram461 : Tree 11 := .close 13 0x408660526430652065a84063a643605243804085405165805480
private theorem box36653_10_gram461_checked : box36653_10_gram461.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram459_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram461_run (by decide +kernel)

def box36653_10_gram459 : Tree 11 := .split 1 0x4085 0 8 (123794306852360) box36653_10_gram460 box36653_10_gram461
private theorem box36653_10_gram459_checked : box36653_10_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram457_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram459_run box36653_10_gram459_left_eq box36653_10_gram459_right_eq box36653_10_gram460_checked box36653_10_gram461_checked

def box36653_10_gram457 : Tree 11 := .split 0 0x0 5 8 (-123794306852361) box36653_10_gram458 box36653_10_gram459
private theorem box36653_10_gram457_checked : box36653_10_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram456_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram457_run box36653_10_gram457_left_eq box36653_10_gram457_right_eq box36653_10_gram458_checked box36653_10_gram459_checked

private def box36653_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram456_right.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a6856052405165205410605240516520605265205410408560524051658054802150))).map Grid.toRows)
private def box36653_10_gram462_run0 : Option (Grid 11) := box36653_10_gram462_run0Rows.map Grid.ofRows
private theorem box36653_10_gram462_run0_eq : (box36653_10_gram456_right.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a6856052405165205410605240516520605265205410408560524051658054802150)) = box36653_10_gram462_run0 := by decide +kernel

private def box36653_10_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram462_run0.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a68560524051652054106052405165206052))).map Grid.toRows)
private def box36653_10_gram462_run8 : Option (Grid 11) := box36653_10_gram462_run8Rows.map Grid.ofRows
private theorem box36653_10_gram462_run8_eq : (box36653_10_gram462_run0.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a68560524051652054106052405165206052)) = box36653_10_gram462_run8 := by decide +kernel

private def box36653_10_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram462_run8.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a685))).map Grid.toRows)
private def box36653_10_gram462_run16 : Option (Grid 11) := box36653_10_gram462_run16Rows.map Grid.ofRows
private theorem box36653_10_gram462_run16_eq : (box36653_10_gram462_run8.bind (run row36653Orientation.signs 8 0xa364a64360524051438065205410a685)) = box36653_10_gram462_run16 := by decide +kernel

private theorem box36653_10_gram462_run : box36653_10_gram456_right.bind (run row36653Orientation.signs 24 0xa364a64360524051438065205410a6856052405165205410605240516520605265205410408560524051658054802150) = box36653_10_gram462_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa364a64360524051438065205410a6856052405165205410605240516520605265205410408560524051658054802150 box36653_10_gram462_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa364a64360524051438065205410a68560524051652054106052405165206052 box36653_10_gram462_run8_eq (box36653_10_gram462_run16_eq))

private def box36653_10_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram462_run16 0 0 5 8 (-123794306852361) false).map Grid.toRows)
private def box36653_10_gram462_left : Option (Grid 11) := box36653_10_gram462_leftRows.map Grid.ofRows
private theorem box36653_10_gram462_left_eq : splitChild? row36653Orientation.signs box36653_10_gram462_run16 0 0 5 8 (-123794306852361) false = box36653_10_gram462_left := by decide +kernel

private def box36653_10_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram462_run16 0 0 5 8 (-123794306852361) true).map Grid.toRows)
private def box36653_10_gram462_right : Option (Grid 11) := box36653_10_gram462_rightRows.map Grid.ofRows
private theorem box36653_10_gram462_right_eq : splitChild? row36653Orientation.signs box36653_10_gram462_run16 0 0 5 8 (-123794306852361) true = box36653_10_gram462_right := by decide +kernel

private def box36653_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram462_left.bind (run row36653Orientation.signs 8 0x54606540652054104086408560524051658054806430))).map Grid.toRows)
private def box36653_10_gram463_run0 : Option (Grid 11) := box36653_10_gram463_run0Rows.map Grid.ofRows
private theorem box36653_10_gram463_run0_eq : (box36653_10_gram462_left.bind (run row36653Orientation.signs 8 0x54606540652054104086408560524051658054806430)) = box36653_10_gram463_run0 := by decide +kernel

private def box36653_10_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram463_run0.bind (run row36653Orientation.signs 3 0x546065406520))).map Grid.toRows)
private def box36653_10_gram463_run8 : Option (Grid 11) := box36653_10_gram463_run8Rows.map Grid.ofRows
private theorem box36653_10_gram463_run8_eq : (box36653_10_gram463_run0.bind (run row36653Orientation.signs 3 0x546065406520)) = box36653_10_gram463_run8 := by decide +kernel

private theorem box36653_10_gram463_run : box36653_10_gram462_left.bind (run row36653Orientation.signs 11 0x54606540652054104086408560524051658054806430) = box36653_10_gram463_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x54606540652054104086408560524051658054806430 box36653_10_gram463_run0_eq (box36653_10_gram463_run8_eq)

def box36653_10_gram463 : Tree 11 := .close 11 0x54606540652054104086408560524051658054806430
private theorem box36653_10_gram463_checked : box36653_10_gram463.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram462_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram463_run (by decide +kernel)

private def box36653_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram462_right.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a36065205410a086a6854085a08360526520))).map Grid.toRows)
private def box36653_10_gram464_run0 : Option (Grid 11) := box36653_10_gram464_run0Rows.map Grid.ofRows
private theorem box36653_10_gram464_run0_eq : (box36653_10_gram462_right.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a36065205410a086a6854085a08360526520)) = box36653_10_gram464_run0 := by decide +kernel

private def box36653_10_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram464_run0.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a360))).map Grid.toRows)
private def box36653_10_gram464_run8 : Option (Grid 11) := box36653_10_gram464_run8Rows.map Grid.ofRows
private theorem box36653_10_gram464_run8_eq : (box36653_10_gram464_run0.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a360)) = box36653_10_gram464_run8 := by decide +kernel

private def box36653_10_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram464_run8.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051))).map Grid.toRows)
private def box36653_10_gram464_run16 : Option (Grid 11) := box36653_10_gram464_run16Rows.map Grid.ofRows
private theorem box36653_10_gram464_run16_eq : (box36653_10_gram464_run8.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051)) = box36653_10_gram464_run16 := by decide +kernel

private def box36653_10_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram464_run16.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520))).map Grid.toRows)
private def box36653_10_gram464_run24 : Option (Grid 11) := box36653_10_gram464_run24Rows.map Grid.ofRows
private theorem box36653_10_gram464_run24_eq : (box36653_10_gram464_run16.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520)) = box36653_10_gram464_run24 := by decide +kernel

private def box36653_10_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram464_run24.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a054))).map Grid.toRows)
private def box36653_10_gram464_run32 : Option (Grid 11) := box36653_10_gram464_run32Rows.map Grid.ofRows
private theorem box36653_10_gram464_run32_eq : (box36653_10_gram464_run24.bind (run row36653Orientation.signs 8 0x54205410421042a640a64286a685a2858265a054)) = box36653_10_gram464_run32 := by decide +kernel

private def box36653_10_gram464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram464_run32.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_10_gram464_run40 : Option (Grid 11) := box36653_10_gram464_run40Rows.map Grid.ofRows
private theorem box36653_10_gram464_run40_eq : (box36653_10_gram464_run32.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_10_gram464_run40 := by decide +kernel

private theorem box36653_10_gram464_run : box36653_10_gram462_right.bind (run row36653Orientation.signs 42 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a36065205410a086a6854085a08360526520) = box36653_10_gram464_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a36065205410a086a6854085a08360526520 box36653_10_gram464_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a360 box36653_10_gram464_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051 box36653_10_gram464_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520 box36653_10_gram464_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x54205410421042a640a64286a685a2858265a054 box36653_10_gram464_run32_eq (box36653_10_gram464_run40_eq)))))

def box36653_10_gram464 : Tree 11 := .close 42 0x54205410421042a640a64286a685a2858265a0546453a643654360524051438053606520541053a843a640a660a4a054a0834051a360541040a6a685a054a0834051a36065205410a086a6854085a08360526520
private theorem box36653_10_gram464_checked : box36653_10_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram462_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram464_run (by decide +kernel)

def box36653_10_gram462 : Tree 11 := .split 24 0xa364a64360524051438065205410a6856052405165205410605240516520605265205410408560524051658054802150 5 8 (-123794306852361) box36653_10_gram463 box36653_10_gram464
private theorem box36653_10_gram462_checked : box36653_10_gram462.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram456_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram462_run box36653_10_gram462_left_eq box36653_10_gram462_right_eq box36653_10_gram463_checked box36653_10_gram464_checked

def box36653_10_gram456 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram457 box36653_10_gram462
private theorem box36653_10_gram456_checked : box36653_10_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram454_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram456_run box36653_10_gram456_left_eq box36653_10_gram456_right_eq box36653_10_gram457_checked box36653_10_gram462_checked

def box36653_10_gram454 : Tree 11 := .split 1 0xa083 5 8 (-148844954453674) box36653_10_gram455 box36653_10_gram456
private theorem box36653_10_gram454_checked : box36653_10_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram453_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram454_run box36653_10_gram454_left_eq box36653_10_gram454_right_eq box36653_10_gram455_checked box36653_10_gram456_checked

private def box36653_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram453_right.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a3546143615260526580438031805360645081502150814065205410408553625062805260524051658054808230))).map Grid.toRows)
private def box36653_10_gram465_run0 : Option (Grid 11) := box36653_10_gram465_run0Rows.map Grid.ofRows
private theorem box36653_10_gram465_run0_eq : (box36653_10_gram453_right.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a3546143615260526580438031805360645081502150814065205410408553625062805260524051658054808230)) = box36653_10_gram465_run0 := by decide +kernel

private def box36653_10_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram465_run0.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a35461436152605265804380318053606450815021508140652054104085))).map Grid.toRows)
private def box36653_10_gram465_run8 : Option (Grid 11) := box36653_10_gram465_run8Rows.map Grid.ofRows
private theorem box36653_10_gram465_run8_eq : (box36653_10_gram465_run0.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a35461436152605265804380318053606450815021508140652054104085)) = box36653_10_gram465_run8 := by decide +kernel

private def box36653_10_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram465_run8.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a354614361526052658043803180))).map Grid.toRows)
private def box36653_10_gram465_run16 : Option (Grid 11) := box36653_10_gram465_run16Rows.map Grid.ofRows
private theorem box36653_10_gram465_run16_eq : (box36653_10_gram465_run8.bind (run row36653Orientation.signs 8 0x5431546043603160652053a4a354614361526052658043803180)) = box36653_10_gram465_run16 := by decide +kernel

private def box36653_10_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram465_run16.bind (run row36653Orientation.signs 5 0x54315460436031606520))).map Grid.toRows)
private def box36653_10_gram465_run24 : Option (Grid 11) := box36653_10_gram465_run24Rows.map Grid.ofRows
private theorem box36653_10_gram465_run24_eq : (box36653_10_gram465_run16.bind (run row36653Orientation.signs 5 0x54315460436031606520)) = box36653_10_gram465_run24 := by decide +kernel

private theorem box36653_10_gram465_run : box36653_10_gram453_right.bind (run row36653Orientation.signs 29 0x5431546043603160652053a4a3546143615260526580438031805360645081502150814065205410408553625062805260524051658054808230) = box36653_10_gram465_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x5431546043603160652053a4a3546143615260526580438031805360645081502150814065205410408553625062805260524051658054808230 box36653_10_gram465_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x5431546043603160652053a4a35461436152605265804380318053606450815021508140652054104085 box36653_10_gram465_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5431546043603160652053a4a354614361526052658043803180 box36653_10_gram465_run16_eq (box36653_10_gram465_run24_eq)))

def box36653_10_gram465 : Tree 11 := .close 29 0x5431546043603160652053a4a3546143615260526580438031805360645081502150814065205410408553625062805260524051658054808230
private theorem box36653_10_gram465_checked : box36653_10_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram453_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram465_run (by decide +kernel)

def box36653_10_gram453 : Tree 11 := .split 1 0x4051 0 8 (148844954453673) box36653_10_gram454 box36653_10_gram465
theorem box36653_10_gram453_checked : box36653_10_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram397_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram453_run box36653_10_gram453_left_eq box36653_10_gram453_right_eq box36653_10_gram454_checked box36653_10_gram465_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
