module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27020_13_start : Option (Grid 12) := box27020_13_startRows.map Grid.ofRows
private theorem box27020_13_start_eq : (some (angleStart row27020Pattern row27020Cuts (208590549928640, 208959985835573))) = box27020_13_start := by decide +kernel

private def box27020_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_start.bind (run row27020Orientation.signs 15 0x5021215070525491504196a791545491a7817395b195719592759154a152))).map Grid.toRows)
private def box27020_13_gram0_run0 : Option (Grid 12) := box27020_13_gram0_run0Rows.map Grid.ofRows
private theorem box27020_13_gram0_run0_eq : (box27020_13_start.bind (run row27020Orientation.signs 15 0x5021215070525491504196a791545491a7817395b195719592759154a152)) = box27020_13_gram0_run0 := by decide +kernel

private theorem box27020_13_gram0_run : box27020_13_start.bind (run row27020Orientation.signs 15 0x5021215070525491504196a791545491a7817395b195719592759154a152) = box27020_13_gram0_run0 :=
  box27020_13_gram0_run0_eq

private def box27020_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram0_run0 0 0 1 7 (-115490922158807) false).map Grid.toRows)
private def box27020_13_gram0_left : Option (Grid 12) := box27020_13_gram0_leftRows.map Grid.ofRows
private theorem box27020_13_gram0_left_eq : splitChild? row27020Orientation.signs box27020_13_gram0_run0 0 0 1 7 (-115490922158807) false = box27020_13_gram0_left := by decide +kernel

private def box27020_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram0_run0 0 0 1 7 (-115490922158807) true).map Grid.toRows)
private def box27020_13_gram0_right : Option (Grid 12) := box27020_13_gram0_rightRows.map Grid.ofRows
private theorem box27020_13_gram0_right_eq : splitChild? row27020Orientation.signs box27020_13_gram0_run0 0 0 1 7 (-115490922158807) true = box27020_13_gram0_right := by decide +kernel

private def box27020_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130))).map Grid.toRows)
private def box27020_13_gram1_run0 : Option (Grid 12) := box27020_13_gram1_run0Rows.map Grid.ofRows
private theorem box27020_13_gram1_run0_eq : (box27020_13_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130)) = box27020_13_gram1_run0 := by decide +kernel

private theorem box27020_13_gram1_run : box27020_13_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130) = box27020_13_gram1_run0 :=
  box27020_13_gram1_run0_eq

def box27020_13_gram1 : Tree 12 := .close 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130
private theorem box27020_13_gram1_checked : box27020_13_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram1_run (by decide +kernel)

private def box27020_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram0_right.bind (run row27020Orientation.signs 6 0x421032107495915421505410))).map Grid.toRows)
private def box27020_13_gram2_run0 : Option (Grid 12) := box27020_13_gram2_run0Rows.map Grid.ofRows
private theorem box27020_13_gram2_run0_eq : (box27020_13_gram0_right.bind (run row27020Orientation.signs 6 0x421032107495915421505410)) = box27020_13_gram2_run0 := by decide +kernel

private theorem box27020_13_gram2_run : box27020_13_gram0_right.bind (run row27020Orientation.signs 6 0x421032107495915421505410) = box27020_13_gram2_run0 :=
  box27020_13_gram2_run0_eq

private def box27020_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram2_run0 0 0 3 7 (97036024737692) false).map Grid.toRows)
private def box27020_13_gram2_left : Option (Grid 12) := box27020_13_gram2_leftRows.map Grid.ofRows
private theorem box27020_13_gram2_left_eq : splitChild? row27020Orientation.signs box27020_13_gram2_run0 0 0 3 7 (97036024737692) false = box27020_13_gram2_left := by decide +kernel

private def box27020_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram2_run0 0 0 3 7 (97036024737692) true).map Grid.toRows)
private def box27020_13_gram2_right : Option (Grid 12) := box27020_13_gram2_rightRows.map Grid.ofRows
private theorem box27020_13_gram2_right_eq : splitChild? row27020Orientation.signs box27020_13_gram2_run0 0 0 3 7 (97036024737692) true = box27020_13_gram2_right := by decide +kernel

private def box27020_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_13_gram3_run0 : Option (Grid 12) := box27020_13_gram3_run0Rows.map Grid.ofRows
private theorem box27020_13_gram3_run0_eq : (box27020_13_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_13_gram3_run0 := by decide +kernel

private theorem box27020_13_gram3_run : box27020_13_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_13_gram3_run0 :=
  box27020_13_gram3_run0_eq

private def box27020_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram3_run0 0 0 1 7 (-76323150964827) false).map Grid.toRows)
private def box27020_13_gram3_left : Option (Grid 12) := box27020_13_gram3_leftRows.map Grid.ofRows
private theorem box27020_13_gram3_left_eq : splitChild? row27020Orientation.signs box27020_13_gram3_run0 0 0 1 7 (-76323150964827) false = box27020_13_gram3_left := by decide +kernel

private def box27020_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram3_run0 0 0 1 7 (-76323150964827) true).map Grid.toRows)
private def box27020_13_gram3_right : Option (Grid 12) := box27020_13_gram3_rightRows.map Grid.ofRows
private theorem box27020_13_gram3_right_eq : splitChild? row27020Orientation.signs box27020_13_gram3_run0 0 0 1 7 (-76323150964827) true = box27020_13_gram3_right := by decide +kernel

private def box27020_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451))).map Grid.toRows)
private def box27020_13_gram4_run0 : Option (Grid 12) := box27020_13_gram4_run0Rows.map Grid.ofRows
private theorem box27020_13_gram4_run0_eq : (box27020_13_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451)) = box27020_13_gram4_run0 := by decide +kernel

private theorem box27020_13_gram4_run : box27020_13_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451) = box27020_13_gram4_run0 :=
  box27020_13_gram4_run0_eq

private def box27020_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram4_run0 0 0 3 7 (62359158420010) false).map Grid.toRows)
private def box27020_13_gram4_left : Option (Grid 12) := box27020_13_gram4_leftRows.map Grid.ofRows
private theorem box27020_13_gram4_left_eq : splitChild? row27020Orientation.signs box27020_13_gram4_run0 0 0 3 7 (62359158420010) false = box27020_13_gram4_left := by decide +kernel

private def box27020_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram4_run0 0 0 3 7 (62359158420010) true).map Grid.toRows)
private def box27020_13_gram4_right : Option (Grid 12) := box27020_13_gram4_rightRows.map Grid.ofRows
private theorem box27020_13_gram4_right_eq : splitChild? row27020Orientation.signs box27020_13_gram4_run0 0 0 3 7 (62359158420010) true = box27020_13_gram4_right := by decide +kernel

private def box27020_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_13_gram5_run0 : Option (Grid 12) := box27020_13_gram5_run0Rows.map Grid.ofRows
private theorem box27020_13_gram5_run0_eq : (box27020_13_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_13_gram5_run0 := by decide +kernel

private theorem box27020_13_gram5_run : box27020_13_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_13_gram5_run0 :=
  box27020_13_gram5_run0_eq

private def box27020_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram5_run0 0 0 1 7 (-95907036561817) false).map Grid.toRows)
private def box27020_13_gram5_left : Option (Grid 12) := box27020_13_gram5_leftRows.map Grid.ofRows
private theorem box27020_13_gram5_left_eq : splitChild? row27020Orientation.signs box27020_13_gram5_run0 0 0 1 7 (-95907036561817) false = box27020_13_gram5_left := by decide +kernel

private def box27020_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram5_run0 0 0 1 7 (-95907036561817) true).map Grid.toRows)
private def box27020_13_gram5_right : Option (Grid 12) := box27020_13_gram5_rightRows.map Grid.ofRows
private theorem box27020_13_gram5_right_eq : splitChild? row27020Orientation.signs box27020_13_gram5_run0 0 0 1 7 (-95907036561817) true = box27020_13_gram5_right := by decide +kernel

private def box27020_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram5_left.bind (run row27020Orientation.signs 32 0x319491a293522130321032b792b6b394b453b25392539341213032b7b3949174b453b2539352b59792b6b39497a29352b4719341321096a7a287b18792b6b28621a5a17591749753a781537182717431))).map Grid.toRows)
private def box27020_13_gram6_run0 : Option (Grid 12) := box27020_13_gram6_run0Rows.map Grid.ofRows
private theorem box27020_13_gram6_run0_eq : (box27020_13_gram5_left.bind (run row27020Orientation.signs 32 0x319491a293522130321032b792b6b394b453b25392539341213032b7b3949174b453b2539352b59792b6b39497a29352b4719341321096a7a287b18792b6b28621a5a17591749753a781537182717431)) = box27020_13_gram6_run0 := by decide +kernel

private def box27020_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram6_run0.bind (run row27020Orientation.signs 8 0x319491a293522130321032b792b6b394))).map Grid.toRows)
private def box27020_13_gram6_run32 : Option (Grid 12) := box27020_13_gram6_run32Rows.map Grid.ofRows
private theorem box27020_13_gram6_run32_eq : (box27020_13_gram6_run0.bind (run row27020Orientation.signs 8 0x319491a293522130321032b792b6b394)) = box27020_13_gram6_run32 := by decide +kernel

private theorem box27020_13_gram6_run : box27020_13_gram5_left.bind (run row27020Orientation.signs 40 0x319491a293522130321032b792b6b394b453b25392539341213032b7b3949174b453b2539352b59792b6b39497a29352b4719341321096a7a287b18792b6b28621a5a17591749753a781537182717431) = box27020_13_gram6_run32 :=
  run_from_eq row27020Orientation.signs 32 8 0x319491a293522130321032b792b6b394b453b25392539341213032b7b3949174b453b2539352b59792b6b39497a29352b4719341321096a7a287b18792b6b28621a5a17591749753a781537182717431 box27020_13_gram6_run0_eq (box27020_13_gram6_run32_eq)

def box27020_13_gram6 : Tree 12 := .close 40 0x319491a293522130321032b792b6b394b453b25392539341213032b7b3949174b453b2539352b59792b6b39497a29352b4719341321096a7a287b18792b6b28621a5a17591749753a781537182717431
private theorem box27020_13_gram6_checked : box27020_13_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram6_run (by decide +kernel)

private def box27020_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram5_right.bind (run row27020Orientation.signs 24 0x95b79741b5409174b054b4535491b471b371b051974153415041b597b1749174b072b471547197517451974174317031))).map Grid.toRows)
private def box27020_13_gram7_run0 : Option (Grid 12) := box27020_13_gram7_run0Rows.map Grid.ofRows
private theorem box27020_13_gram7_run0_eq : (box27020_13_gram5_right.bind (run row27020Orientation.signs 24 0x95b79741b5409174b054b4535491b471b371b051974153415041b597b1749174b072b471547197517451974174317031)) = box27020_13_gram7_run0 := by decide +kernel

private theorem box27020_13_gram7_run : box27020_13_gram5_right.bind (run row27020Orientation.signs 24 0x95b79741b5409174b054b4535491b471b371b051974153415041b597b1749174b072b471547197517451974174317031) = box27020_13_gram7_run0 :=
  box27020_13_gram7_run0_eq

def box27020_13_gram7 : Tree 12 := .close 24 0x95b79741b5409174b054b4535491b471b371b051974153415041b597b1749174b072b471547197517451974174317031
private theorem box27020_13_gram7_checked : box27020_13_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_13_gram7_run (by decide +kernel)

def box27020_13_gram5 : Tree 12 := .split 1 0xb387 1 7 (-95907036561817) box27020_13_gram6 box27020_13_gram7
private theorem box27020_13_gram5_checked : box27020_13_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_13_gram5_run box27020_13_gram5_left_eq box27020_13_gram5_right_eq box27020_13_gram6_checked box27020_13_gram7_checked

private def box27020_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram4_right.bind (run row27020Orientation.signs 10 0x3210b597b4959753502121303210423121303271))).map Grid.toRows)
private def box27020_13_gram8_run0 : Option (Grid 12) := box27020_13_gram8_run0Rows.map Grid.ofRows
private theorem box27020_13_gram8_run0_eq : (box27020_13_gram4_right.bind (run row27020Orientation.signs 10 0x3210b597b4959753502121303210423121303271)) = box27020_13_gram8_run0 := by decide +kernel

private theorem box27020_13_gram8_run : box27020_13_gram4_right.bind (run row27020Orientation.signs 10 0x3210b597b4959753502121303210423121303271) = box27020_13_gram8_run0 :=
  box27020_13_gram8_run0_eq

private def box27020_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram8_run0 0 0 1 7 (-95907036561817) false).map Grid.toRows)
private def box27020_13_gram8_left : Option (Grid 12) := box27020_13_gram8_leftRows.map Grid.ofRows
private theorem box27020_13_gram8_left_eq : splitChild? row27020Orientation.signs box27020_13_gram8_run0 0 0 1 7 (-95907036561817) false = box27020_13_gram8_left := by decide +kernel

private def box27020_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram8_run0 0 0 1 7 (-95907036561817) true).map Grid.toRows)
private def box27020_13_gram8_right : Option (Grid 12) := box27020_13_gram8_rightRows.map Grid.ofRows
private theorem box27020_13_gram8_right_eq : splitChild? row27020Orientation.signs box27020_13_gram8_run0 0 0 1 7 (-95907036561817) true = box27020_13_gram8_right := by decide +kernel

private def box27020_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram8_left.bind (run row27020Orientation.signs 32 0x973293419721213032b792b6b3949753b453b25392539143b35293529341534154103210b59792b6b2549154b5739753b453b352504142319321502121305410321096a792a792b6b286b37521735043b372a78154718271327174517431))).map Grid.toRows)
private def box27020_13_gram9_run0 : Option (Grid 12) := box27020_13_gram9_run0Rows.map Grid.ofRows
private theorem box27020_13_gram9_run0_eq : (box27020_13_gram8_left.bind (run row27020Orientation.signs 32 0x973293419721213032b792b6b3949753b453b25392539143b35293529341534154103210b59792b6b2549154b5739753b453b352504142319321502121305410321096a792a792b6b286b37521735043b372a78154718271327174517431)) = box27020_13_gram9_run0 := by decide +kernel

private def box27020_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram9_run0.bind (run row27020Orientation.signs 15 0x973293419721213032b792b6b3949753b453b25392539143b35293529341))).map Grid.toRows)
private def box27020_13_gram9_run32 : Option (Grid 12) := box27020_13_gram9_run32Rows.map Grid.ofRows
private theorem box27020_13_gram9_run32_eq : (box27020_13_gram9_run0.bind (run row27020Orientation.signs 15 0x973293419721213032b792b6b3949753b453b25392539143b35293529341)) = box27020_13_gram9_run32 := by decide +kernel

private theorem box27020_13_gram9_run : box27020_13_gram8_left.bind (run row27020Orientation.signs 47 0x973293419721213032b792b6b3949753b453b25392539143b35293529341534154103210b59792b6b2549154b5739753b453b352504142319321502121305410321096a792a792b6b286b37521735043b372a78154718271327174517431) = box27020_13_gram9_run32 :=
  run_from_eq row27020Orientation.signs 32 15 0x973293419721213032b792b6b3949753b453b25392539143b35293529341534154103210b59792b6b2549154b5739753b453b352504142319321502121305410321096a792a792b6b286b37521735043b372a78154718271327174517431 box27020_13_gram9_run0_eq (box27020_13_gram9_run32_eq)

def box27020_13_gram9 : Tree 12 := .close 47 0x973293419721213032b792b6b3949753b453b25392539143b35293529341534154103210b59792b6b2549154b5739753b453b352504142319321502121305410321096a792a792b6b286b37521735043b372a78154718271327174517431
private theorem box27020_13_gram9_checked : box27020_13_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram9_run (by decide +kernel)

private def box27020_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram8_right.bind (run row27020Orientation.signs 13 0xb375b597b175975393526052504192b6b25354919341b3759175))).map Grid.toRows)
private def box27020_13_gram10_run0 : Option (Grid 12) := box27020_13_gram10_run0Rows.map Grid.ofRows
private theorem box27020_13_gram10_run0_eq : (box27020_13_gram8_right.bind (run row27020Orientation.signs 13 0xb375b597b175975393526052504192b6b25354919341b3759175)) = box27020_13_gram10_run0 := by decide +kernel

private theorem box27020_13_gram10_run : box27020_13_gram8_right.bind (run row27020Orientation.signs 13 0xb375b597b175975393526052504192b6b25354919341b3759175) = box27020_13_gram10_run0 :=
  box27020_13_gram10_run0_eq

private def box27020_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram10_run0 0 0 3 7 (79697591578851) false).map Grid.toRows)
private def box27020_13_gram10_left : Option (Grid 12) := box27020_13_gram10_leftRows.map Grid.ofRows
private theorem box27020_13_gram10_left_eq : splitChild? row27020Orientation.signs box27020_13_gram10_run0 0 0 3 7 (79697591578851) false = box27020_13_gram10_left := by decide +kernel

private def box27020_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram10_run0 0 0 3 7 (79697591578851) true).map Grid.toRows)
private def box27020_13_gram10_right : Option (Grid 12) := box27020_13_gram10_rightRows.map Grid.ofRows
private theorem box27020_13_gram10_right_eq : splitChild? row27020Orientation.signs box27020_13_gram10_run0 0 0 3 7 (79697591578851) true = box27020_13_gram10_right := by decide +kernel

private def box27020_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram10_left.bind (run row27020Orientation.signs 32 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130632064b942b732b7b59792b6b394b0549753b453b253b072b35293525491b0519341b59792b6b394b17491749753b2539253b3729352b4715471537174317031))).map Grid.toRows)
private def box27020_13_gram11_run0 : Option (Grid 12) := box27020_13_gram11_run0Rows.map Grid.ofRows
private theorem box27020_13_gram11_run0_eq : (box27020_13_gram10_left.bind (run row27020Orientation.signs 32 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130632064b942b732b7b59792b6b394b0549753b453b253b072b35293525491b0519341b59792b6b394b17491749753b2539253b3729352b4715471537174317031)) = box27020_13_gram11_run0 := by decide +kernel

private def box27020_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram11_run0.bind (run row27020Orientation.signs 21 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130))).map Grid.toRows)
private def box27020_13_gram11_run32 : Option (Grid 12) := box27020_13_gram11_run32Rows.map Grid.ofRows
private theorem box27020_13_gram11_run32_eq : (box27020_13_gram11_run0.bind (run row27020Orientation.signs 21 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130)) = box27020_13_gram11_run32 := by decide +kernel

private theorem box27020_13_gram11_run : box27020_13_gram10_left.bind (run row27020Orientation.signs 53 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130632064b942b732b7b59792b6b394b0549753b453b253b072b35293525491b0519341b59792b6b394b17491749753b2539253b3729352b4715471537174317031) = box27020_13_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 21 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130632064b942b732b7b59792b6b394b0549753b453b253b072b35293525491b0519341b59792b6b394b17491749753b2539253b3729352b4715471537174317031 box27020_13_gram11_run0_eq (box27020_13_gram11_run32_eq)

def box27020_13_gram11 : Tree 12 := .close 53 0x90626052964265429042643292715271427132715041903197217421902154b0b450b540324042302130632064b942b732b7b59792b6b394b0549753b453b253b072b35293525491b0519341b59792b6b394b17491749753b2539253b3729352b4715471537174317031
private theorem box27020_13_gram11_checked : box27020_13_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram11_run (by decide +kernel)

private def box27020_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram10_right.bind (run row27020Orientation.signs 19 0x3194937292712130321092b691749753b253925393522130321092b62173b253b37132717431))).map Grid.toRows)
private def box27020_13_gram12_run0 : Option (Grid 12) := box27020_13_gram12_run0Rows.map Grid.ofRows
private theorem box27020_13_gram12_run0_eq : (box27020_13_gram10_right.bind (run row27020Orientation.signs 19 0x3194937292712130321092b691749753b253925393522130321092b62173b253b37132717431)) = box27020_13_gram12_run0 := by decide +kernel

private theorem box27020_13_gram12_run : box27020_13_gram10_right.bind (run row27020Orientation.signs 19 0x3194937292712130321092b691749753b253925393522130321092b62173b253b37132717431) = box27020_13_gram12_run0 :=
  box27020_13_gram12_run0_eq

def box27020_13_gram12 : Tree 12 := .close 19 0x3194937292712130321092b691749753b253925393522130321092b62173b253b37132717431
private theorem box27020_13_gram12_checked : box27020_13_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_13_gram12_run (by decide +kernel)

def box27020_13_gram10 : Tree 12 := .split 13 0xb375b597b175975393526052504192b6b25354919341b3759175 3 7 (79697591578851) box27020_13_gram11 box27020_13_gram12
private theorem box27020_13_gram10_checked : box27020_13_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_13_gram10_run box27020_13_gram10_left_eq box27020_13_gram10_right_eq box27020_13_gram11_checked box27020_13_gram12_checked

def box27020_13_gram8 : Tree 12 := .split 10 0x3210b597b4959753502121303210423121303271 1 7 (-95907036561817) box27020_13_gram9 box27020_13_gram10
private theorem box27020_13_gram8_checked : box27020_13_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_13_gram8_run box27020_13_gram8_left_eq box27020_13_gram8_right_eq box27020_13_gram9_checked box27020_13_gram10_checked

def box27020_13_gram4 : Tree 12 := .split 6 0x96a7b187b286a78182717451 3 7 (62359158420010) box27020_13_gram5 box27020_13_gram8
private theorem box27020_13_gram4_checked : box27020_13_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_13_gram4_run box27020_13_gram4_left_eq box27020_13_gram4_right_eq box27020_13_gram5_checked box27020_13_gram8_checked

private def box27020_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram3_right.bind (run row27020Orientation.signs 32 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491937197519051934173417041903150212150b59792b69174b25392537451934153415041b394917454919371975193419041b597b49591745471975174517431))).map Grid.toRows)
private def box27020_13_gram13_run0 : Option (Grid 12) := box27020_13_gram13_run0Rows.map Grid.ofRows
private theorem box27020_13_gram13_run0_eq : (box27020_13_gram3_right.bind (run row27020Orientation.signs 32 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491937197519051934173417041903150212150b59792b69174b25392537451934153415041b394917454919371975193419041b597b49591745471975174517431)) = box27020_13_gram13_run0 := by decide +kernel

private def box27020_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram13_run0.bind (run row27020Orientation.signs 32 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491))).map Grid.toRows)
private def box27020_13_gram13_run32 : Option (Grid 12) := box27020_13_gram13_run32Rows.map Grid.ofRows
private theorem box27020_13_gram13_run32_eq : (box27020_13_gram13_run0.bind (run row27020Orientation.signs 32 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491)) = box27020_13_gram13_run32 := by decide +kernel

private def box27020_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram13_run32.bind (run row27020Orientation.signs 2 0x74927451))).map Grid.toRows)
private def box27020_13_gram13_run64 : Option (Grid 12) := box27020_13_gram13_run64Rows.map Grid.ofRows
private theorem box27020_13_gram13_run64_eq : (box27020_13_gram13_run32.bind (run row27020Orientation.signs 2 0x74927451)) = box27020_13_gram13_run64 := by decide +kernel

private theorem box27020_13_gram13_run : box27020_13_gram3_right.bind (run row27020Orientation.signs 66 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491937197519051934173417041903150212150b59792b69174b25392537451934153415041b394917454919371975193419041b597b49591745471975174517431) = box27020_13_gram13_run64 :=
  run_from_eq row27020Orientation.signs 32 34 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491937197519051934173417041903150212150b59792b69174b25392537451934153415041b394917454919371975193419041b597b49591745471975174517431 box27020_13_gram13_run0_eq (run_from_eq row27020Orientation.signs 32 2 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491 box27020_13_gram13_run32_eq (box27020_13_gram13_run64_eq))

def box27020_13_gram13 : Tree 12 := .close 66 0x749274519231423154b0b5402130321042b721b73295b175b194b054b573b453b072b352934153417031502121303210b5973295b075b3949174b4537092b37270525491937197519051934173417041903150212150b59792b69174b25392537451934153415041b394917454919371975193419041b597b49591745471975174517431
private theorem box27020_13_gram13_checked : box27020_13_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_13_gram13_run (by decide +kernel)

def box27020_13_gram3 : Tree 12 := .split 1 0xb387 1 7 (-76323150964827) box27020_13_gram4 box27020_13_gram13
private theorem box27020_13_gram3_checked : box27020_13_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_13_gram3_run box27020_13_gram3_left_eq box27020_13_gram3_right_eq box27020_13_gram4_checked box27020_13_gram13_checked

private def box27020_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram2_right.bind (run row27020Orientation.signs 6 0xb375925396a7b5979375a753))).map Grid.toRows)
private def box27020_13_gram14_run0 : Option (Grid 12) := box27020_13_gram14_run0Rows.map Grid.ofRows
private theorem box27020_13_gram14_run0_eq : (box27020_13_gram2_right.bind (run row27020Orientation.signs 6 0xb375925396a7b5979375a753)) = box27020_13_gram14_run0 := by decide +kernel

private theorem box27020_13_gram14_run : box27020_13_gram2_right.bind (run row27020Orientation.signs 6 0xb375925396a7b5979375a753) = box27020_13_gram14_run0 :=
  box27020_13_gram14_run0_eq

private def box27020_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram14_run0 0 0 1 7 (-76323150964827) false).map Grid.toRows)
private def box27020_13_gram14_left : Option (Grid 12) := box27020_13_gram14_leftRows.map Grid.ofRows
private theorem box27020_13_gram14_left_eq : splitChild? row27020Orientation.signs box27020_13_gram14_run0 0 0 1 7 (-76323150964827) false = box27020_13_gram14_left := by decide +kernel

private def box27020_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram14_run0 0 0 1 7 (-76323150964827) true).map Grid.toRows)
private def box27020_13_gram14_right : Option (Grid 12) := box27020_13_gram14_rightRows.map Grid.ofRows
private theorem box27020_13_gram14_right_eq : splitChild? row27020Orientation.signs box27020_13_gram14_run0 0 0 1 7 (-76323150964827) true = box27020_13_gram14_right := by decide +kernel

private def box27020_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram14_left.bind (run row27020Orientation.signs 27 0x97429732927197217421732142302130321092b69753b2539253b3729321732153212130321092a6b2862173a2534253827132717431))).map Grid.toRows)
private def box27020_13_gram15_run0 : Option (Grid 12) := box27020_13_gram15_run0Rows.map Grid.ofRows
private theorem box27020_13_gram15_run0_eq : (box27020_13_gram14_left.bind (run row27020Orientation.signs 27 0x97429732927197217421732142302130321092b69753b2539253b3729321732153212130321092a6b2862173a2534253827132717431)) = box27020_13_gram15_run0 := by decide +kernel

private theorem box27020_13_gram15_run : box27020_13_gram14_left.bind (run row27020Orientation.signs 27 0x97429732927197217421732142302130321092b69753b2539253b3729321732153212130321092a6b2862173a2534253827132717431) = box27020_13_gram15_run0 :=
  box27020_13_gram15_run0_eq

def box27020_13_gram15 : Tree 12 := .close 27 0x97429732927197217421732142302130321092b69753b2539253b3729321732153212130321092a6b2862173a2534253827132717431
private theorem box27020_13_gram15_checked : box27020_13_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram15_run (by decide +kernel)

private def box27020_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram14_right.bind (run row27020Orientation.signs 8 0xb375b1755041b5975491975193419175))).map Grid.toRows)
private def box27020_13_gram16_run0 : Option (Grid 12) := box27020_13_gram16_run0Rows.map Grid.ofRows
private theorem box27020_13_gram16_run0_eq : (box27020_13_gram14_right.bind (run row27020Orientation.signs 8 0xb375b1755041b5975491975193419175)) = box27020_13_gram16_run0 := by decide +kernel

private theorem box27020_13_gram16_run : box27020_13_gram14_right.bind (run row27020Orientation.signs 8 0xb375b1755041b5975491975193419175) = box27020_13_gram16_run0 :=
  box27020_13_gram16_run0_eq

private def box27020_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram16_run0 0 0 3 7 (131712891055374) false).map Grid.toRows)
private def box27020_13_gram16_left : Option (Grid 12) := box27020_13_gram16_leftRows.map Grid.ofRows
private theorem box27020_13_gram16_left_eq : splitChild? row27020Orientation.signs box27020_13_gram16_run0 0 0 3 7 (131712891055374) false = box27020_13_gram16_left := by decide +kernel

private def box27020_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_13_gram16_run0 0 0 3 7 (131712891055374) true).map Grid.toRows)
private def box27020_13_gram16_right : Option (Grid 12) := box27020_13_gram16_rightRows.map Grid.ofRows
private theorem box27020_13_gram16_right_eq : splitChild? row27020Orientation.signs box27020_13_gram16_run0 0 0 3 7 (131712891055374) true = box27020_13_gram16_right := by decide +kernel

private def box27020_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram16_left.bind (run row27020Orientation.signs 16 0x32103297219797539253914393525210321021b792b6b253b182b372b2818273))).map Grid.toRows)
private def box27020_13_gram17_run0 : Option (Grid 12) := box27020_13_gram17_run0Rows.map Grid.ofRows
private theorem box27020_13_gram17_run0_eq : (box27020_13_gram16_left.bind (run row27020Orientation.signs 16 0x32103297219797539253914393525210321021b792b6b253b182b372b2818273)) = box27020_13_gram17_run0 := by decide +kernel

private theorem box27020_13_gram17_run : box27020_13_gram16_left.bind (run row27020Orientation.signs 16 0x32103297219797539253914393525210321021b792b6b253b182b372b2818273) = box27020_13_gram17_run0 :=
  box27020_13_gram17_run0_eq

def box27020_13_gram17 : Tree 12 := .close 16 0x32103297219797539253914393525210321021b792b6b253b182b372b2818273
private theorem box27020_13_gram17_checked : box27020_13_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_13_gram17_run (by decide +kernel)

private def box27020_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_13_gram16_right.bind (run row27020Orientation.signs 8 0x3120329792a69375a275a75397533271))).map Grid.toRows)
private def box27020_13_gram18_run0 : Option (Grid 12) := box27020_13_gram18_run0Rows.map Grid.ofRows
private theorem box27020_13_gram18_run0_eq : (box27020_13_gram16_right.bind (run row27020Orientation.signs 8 0x3120329792a69375a275a75397533271)) = box27020_13_gram18_run0 := by decide +kernel

private theorem box27020_13_gram18_run : box27020_13_gram16_right.bind (run row27020Orientation.signs 8 0x3120329792a69375a275a75397533271) = box27020_13_gram18_run0 :=
  box27020_13_gram18_run0_eq

def box27020_13_gram18 : Tree 12 := .close 8 0x3120329792a69375a275a75397533271
private theorem box27020_13_gram18_checked : box27020_13_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_13_gram18_run (by decide +kernel)

def box27020_13_gram16 : Tree 12 := .split 8 0xb375b1755041b5975491975193419175 3 7 (131712891055374) box27020_13_gram17 box27020_13_gram18
private theorem box27020_13_gram16_checked : box27020_13_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_13_gram16_run box27020_13_gram16_left_eq box27020_13_gram16_right_eq box27020_13_gram17_checked box27020_13_gram18_checked

def box27020_13_gram14 : Tree 12 := .split 6 0xb375925396a7b5979375a753 1 7 (-76323150964827) box27020_13_gram15 box27020_13_gram16
private theorem box27020_13_gram14_checked : box27020_13_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_13_gram14_run box27020_13_gram14_left_eq box27020_13_gram14_right_eq box27020_13_gram15_checked box27020_13_gram16_checked

def box27020_13_gram2 : Tree 12 := .split 6 0x421032107495915421505410 3 7 (97036024737692) box27020_13_gram3 box27020_13_gram14
private theorem box27020_13_gram2_checked : box27020_13_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_13_gram2_run box27020_13_gram2_left_eq box27020_13_gram2_right_eq box27020_13_gram3_checked box27020_13_gram14_checked

def box27020_13_gram0 : Tree 12 := .split 15 0x5021215070525491504196a791545491a7817395b195719592759154a152 1 7 (-115490922158807) box27020_13_gram1 box27020_13_gram2
private theorem box27020_13_gram0_checked : box27020_13_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_13_start = true :=
  Tree.checkToFrom_split_eq box27020_13_gram0_run box27020_13_gram0_left_eq box27020_13_gram0_right_eq box27020_13_gram1_checked box27020_13_gram2_checked

def box27020_13 : CoherenceTree 12 := .box box27020_13_gram0

theorem box27020_13_checked : box27020_13.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27020_13_gram0)
    box27020_13_start_eq box27020_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
