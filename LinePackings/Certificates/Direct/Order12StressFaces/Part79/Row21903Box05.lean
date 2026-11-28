module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21903 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21903_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21903Pattern row21903Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box21903_5_start : Option (Grid 12) := box21903_5_startRows.map Grid.ofRows
private theorem box21903_5_start_eq : (some (angleStart row21903Pattern row21903Cuts (208221114021707, 208959985835573))) = box21903_5_start := by decide +kernel

private def box21903_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_start.bind (run row21903Orientation.signs 24 0xb0815371805150317385b1758175a15421535371321054bab4a550212130321054ba73857185218554b1537182717351))).map Grid.toRows)
private def box21903_5_gram0_run0 : Option (Grid 12) := box21903_5_gram0_run0Rows.map Grid.ofRows
private theorem box21903_5_gram0_run0_eq : (box21903_5_start.bind (run row21903Orientation.signs 24 0xb0815371805150317385b1758175a15421535371321054bab4a550212130321054ba73857185218554b1537182717351)) = box21903_5_gram0_run0 := by decide +kernel

private theorem box21903_5_gram0_run : box21903_5_start.bind (run row21903Orientation.signs 24 0xb0815371805150317385b1758175a15421535371321054bab4a550212130321054ba73857185218554b1537182717351) = box21903_5_gram0_run0 :=
  box21903_5_gram0_run0_eq

private def box21903_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram0_run0 0 0 2 4 (-92440657205546) false).map Grid.toRows)
private def box21903_5_gram0_left : Option (Grid 12) := box21903_5_gram0_leftRows.map Grid.ofRows
private theorem box21903_5_gram0_left_eq : splitChild? row21903Orientation.signs box21903_5_gram0_run0 0 0 2 4 (-92440657205546) false = box21903_5_gram0_left := by decide +kernel

private def box21903_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram0_run0 0 0 2 4 (-92440657205546) true).map Grid.toRows)
private def box21903_5_gram0_right : Option (Grid 12) := box21903_5_gram0_rightRows.map Grid.ofRows
private theorem box21903_5_gram0_right_eq : splitChild? row21903Orientation.signs box21903_5_gram0_run0 0 0 2 4 (-92440657205546) true = box21903_5_gram0_right := by decide +kernel

private def box21903_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram0_left.bind (run row21903Orientation.signs 32 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296b4a58475b1752153753254b1b78194a092a02130321054bab4a5b1752153a042753254b1b781a0512130321054baa1b5b4a5b1752153753254b1b78121303210))).map Grid.toRows)
private def box21903_5_gram1_run0 : Option (Grid 12) := box21903_5_gram1_run0Rows.map Grid.ofRows
private theorem box21903_5_gram1_run0_eq : (box21903_5_gram0_left.bind (run row21903Orientation.signs 32 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296b4a58475b1752153753254b1b78194a092a02130321054bab4a5b1752153a042753254b1b781a0512130321054baa1b5b4a5b1752153753254b1b78121303210)) = box21903_5_gram1_run0 := by decide +kernel

private def box21903_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram1_run0.bind (run row21903Orientation.signs 31 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296))).map Grid.toRows)
private def box21903_5_gram1_run32 : Option (Grid 12) := box21903_5_gram1_run32Rows.map Grid.ofRows
private theorem box21903_5_gram1_run32_eq : (box21903_5_gram1_run0.bind (run row21903Orientation.signs 31 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296)) = box21903_5_gram1_run32 := by decide +kernel

private theorem box21903_5_gram1_run : box21903_5_gram0_left.bind (run row21903Orientation.signs 63 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296b4a58475b1752153753254b1b78194a092a02130321054bab4a5b1752153a042753254b1b781a0512130321054baa1b5b4a5b1752153753254b1b78121303210) = box21903_5_gram1_run32 :=
  run_from_eq row21903Orientation.signs 32 31 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296b4a58475b1752153753254b1b78194a092a02130321054bab4a5b1752153a042753254b1b781a0512130321054baa1b5b4a5b1752153753254b1b78121303210 box21903_5_gram1_run0_eq (box21903_5_gram1_run32_eq)

private def box21903_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram1_run32 0 0 1 2 (87230943679912) false).map Grid.toRows)
private def box21903_5_gram1_left : Option (Grid 12) := box21903_5_gram1_leftRows.map Grid.ofRows
private theorem box21903_5_gram1_left_eq : splitChild? row21903Orientation.signs box21903_5_gram1_run32 0 0 1 2 (87230943679912) false = box21903_5_gram1_left := by decide +kernel

private def box21903_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram1_run32 0 0 1 2 (87230943679912) true).map Grid.toRows)
private def box21903_5_gram1_right : Option (Grid 12) := box21903_5_gram1_rightRows.map Grid.ofRows
private theorem box21903_5_gram1_right_eq : splitChild? row21903Orientation.signs box21903_5_gram1_run32 0 0 1 2 (87230943679912) true = box21903_5_gram1_right := by decide +kernel

private def box21903_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram1_left.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b3527642a042a73254b140b1b7818271b251b051a051a321502194a04296a2b5a1b5b3a5b17592a3b2832153b3527532703240b1b271b2513251b051a32150213210))).map Grid.toRows)
private def box21903_5_gram2_run0 : Option (Grid 12) := box21903_5_gram2_run0Rows.map Grid.ofRows
private theorem box21903_5_gram2_run0_eq : (box21903_5_gram1_left.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b3527642a042a73254b140b1b7818271b251b051a051a321502194a04296a2b5a1b5b3a5b17592a3b2832153b3527532703240b1b271b2513251b051a32150213210)) = box21903_5_gram2_run0 := by decide +kernel

private def box21903_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram2_run0.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b352))).map Grid.toRows)
private def box21903_5_gram2_run32 : Option (Grid 12) := box21903_5_gram2_run32Rows.map Grid.ofRows
private theorem box21903_5_gram2_run32_eq : (box21903_5_gram2_run0.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b352)) = box21903_5_gram2_run32 := by decide +kernel

private def box21903_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram2_run32.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296))).map Grid.toRows)
private def box21903_5_gram2_run64 : Option (Grid 12) := box21903_5_gram2_run64Rows.map Grid.ofRows
private theorem box21903_5_gram2_run64_eq : (box21903_5_gram2_run32.bind (run row21903Orientation.signs 32 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296)) = box21903_5_gram2_run64 := by decide +kernel

private def box21903_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram2_run64.bind (run row21903Orientation.signs 4 0x312032a992a6a296))).map Grid.toRows)
private def box21903_5_gram2_run96 : Option (Grid 12) := box21903_5_gram2_run96Rows.map Grid.ofRows
private theorem box21903_5_gram2_run96_eq : (box21903_5_gram2_run64.bind (run row21903Orientation.signs 4 0x312032a992a6a296)) = box21903_5_gram2_run96 := by decide +kernel

private theorem box21903_5_gram2_run : box21903_5_gram1_left.bind (run row21903Orientation.signs 100 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b3527642a042a73254b140b1b7818271b251b051a051a321502194a04296a2b5a1b5b3a5b17592a3b2832153b3527532703240b1b271b2513251b051a32150213210) = box21903_5_gram2_run96 :=
  run_from_eq row21903Orientation.signs 32 68 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b3527642a042a73254b140b1b7818271b251b051a051a321502194a04296a2b5a1b5b3a5b17592a3b2832153b3527532703240b1b271b2513251b051a32150213210 box21903_5_gram2_run0_eq (run_from_eq row21903Orientation.signs 32 36 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b352 box21903_5_gram2_run32_eq (run_from_eq row21903Orientation.signs 32 4 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296 box21903_5_gram2_run64_eq (box21903_5_gram2_run96_eq)))

def box21903_5_gram2 : Tree 12 := .close 100 0x312032a992a6a296a67492a3a2532153a3927642a7325371a321a94032a992a690a6a396429671a4a094a67492a3a25363726072946276427042a73240b1a05194a092a6a3964296a2b5a1b5b4a5b175a67492a3b2836372b3527642a042a73254b140b1b781b251b051a05194a054baa3964296a2b5a1b5b4a5b3a5b175a67492a3b2836372b3527642a042a73254b140b1b7818271b251b051a051a321502194a04296a2b5a1b5b3a5b17592a3b2832153b3527532703240b1b271b2513251b051a32150213210
private theorem box21903_5_gram2_checked : box21903_5_gram2.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21903_5_gram2_run (by decide +kernel)

private def box21903_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram1_right.bind (run row21903Orientation.signs 30 0x32a992a6a396a296a67492a3a753a25363727642a732753253714231a321732121303210a396a674637243727642a73271324231a321732121303210))).map Grid.toRows)
private def box21903_5_gram3_run0 : Option (Grid 12) := box21903_5_gram3_run0Rows.map Grid.ofRows
private theorem box21903_5_gram3_run0_eq : (box21903_5_gram1_right.bind (run row21903Orientation.signs 30 0x32a992a6a396a296a67492a3a753a25363727642a732753253714231a321732121303210a396a674637243727642a73271324231a321732121303210)) = box21903_5_gram3_run0 := by decide +kernel

private theorem box21903_5_gram3_run : box21903_5_gram1_right.bind (run row21903Orientation.signs 30 0x32a992a6a396a296a67492a3a753a25363727642a732753253714231a321732121303210a396a674637243727642a73271324231a321732121303210) = box21903_5_gram3_run0 :=
  box21903_5_gram3_run0_eq

def box21903_5_gram3 : Tree 12 := .close 30 0x32a992a6a396a296a67492a3a753a25363727642a732753253714231a321732121303210a396a674637243727642a73271324231a321732121303210
private theorem box21903_5_gram3_checked : box21903_5_gram3.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box21903_5_gram3_run (by decide +kernel)

def box21903_5_gram1 : Tree 12 := .split 63 0xa042429694a092a0a042429694a092a0a0424296b4a5b05454bab4a5a05194a092a054baa1b5b4a5b1752153a042753254b1b78143818271321054ba4296b4a58475b1752153753254b1b78194a092a02130321054bab4a5b1752153a042753254b1b781a0512130321054baa1b5b4a5b1752153753254b1b78121303210 1 2 (87230943679912) box21903_5_gram2 box21903_5_gram3
private theorem box21903_5_gram1_checked : box21903_5_gram1.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21903_5_gram1_run box21903_5_gram1_left_eq box21903_5_gram1_right_eq box21903_5_gram2_checked box21903_5_gram3_checked

private def box21903_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram0_right.bind (run row21903Orientation.signs 32 0x2130321054bab4a5215343722130321054baa1b5b4a5b285b1752153753254b1b78121303210b17521537532b7812130321021303210b175215376427532b78121303210))).map Grid.toRows)
private def box21903_5_gram4_run0 : Option (Grid 12) := box21903_5_gram4_run0Rows.map Grid.ofRows
private theorem box21903_5_gram4_run0_eq : (box21903_5_gram0_right.bind (run row21903Orientation.signs 32 0x2130321054bab4a5215343722130321054baa1b5b4a5b285b1752153753254b1b78121303210b17521537532b7812130321021303210b175215376427532b78121303210)) = box21903_5_gram4_run0 := by decide +kernel

private def box21903_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram4_run0.bind (run row21903Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box21903_5_gram4_run32 : Option (Grid 12) := box21903_5_gram4_run32Rows.map Grid.ofRows
private theorem box21903_5_gram4_run32_eq : (box21903_5_gram4_run0.bind (run row21903Orientation.signs 2 0x21303210)) = box21903_5_gram4_run32 := by decide +kernel

private theorem box21903_5_gram4_run : box21903_5_gram0_right.bind (run row21903Orientation.signs 34 0x2130321054bab4a5215343722130321054baa1b5b4a5b285b1752153753254b1b78121303210b17521537532b7812130321021303210b175215376427532b78121303210) = box21903_5_gram4_run32 :=
  run_from_eq row21903Orientation.signs 32 2 0x2130321054bab4a5215343722130321054baa1b5b4a5b285b1752153753254b1b78121303210b17521537532b7812130321021303210b175215376427532b78121303210 box21903_5_gram4_run0_eq (box21903_5_gram4_run32_eq)

private def box21903_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram4_run32 0 0 1 2 (87230943679912) false).map Grid.toRows)
private def box21903_5_gram4_left : Option (Grid 12) := box21903_5_gram4_leftRows.map Grid.ofRows
private theorem box21903_5_gram4_left_eq : splitChild? row21903Orientation.signs box21903_5_gram4_run32 0 0 1 2 (87230943679912) false = box21903_5_gram4_left := by decide +kernel

private def box21903_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_5_gram4_run32 0 0 1 2 (87230943679912) true).map Grid.toRows)
private def box21903_5_gram4_right : Option (Grid 12) := box21903_5_gram4_rightRows.map Grid.ofRows
private theorem box21903_5_gram4_right_eq : splitChild? row21903Orientation.signs box21903_5_gram4_run32 0 0 1 2 (87230943679912) true = box21903_5_gram4_right := by decide +kernel

private def box21903_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram4_left.bind (run row21903Orientation.signs 32 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732a7b142b1b781b751b251a321a2b5a1b571b521b5b4a5b1a5b175b274a14242b1b78154baa2b5b4a5b27442b154bab4a5b1757532b271b2513251543143213210))).map Grid.toRows)
private def box21903_5_gram5_run0 : Option (Grid 12) := box21903_5_gram5_run0Rows.map Grid.ofRows
private theorem box21903_5_gram5_run0_eq : (box21903_5_gram4_left.bind (run row21903Orientation.signs 32 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732a7b142b1b781b751b251a321a2b5a1b571b521b5b4a5b1a5b175b274a14242b1b78154baa2b5b4a5b27442b154bab4a5b1757532b271b2513251543143213210)) = box21903_5_gram5_run0 := by decide +kernel

private def box21903_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram5_run0.bind (run row21903Orientation.signs 13 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732))).map Grid.toRows)
private def box21903_5_gram5_run32 : Option (Grid 12) := box21903_5_gram5_run32Rows.map Grid.ofRows
private theorem box21903_5_gram5_run32_eq : (box21903_5_gram5_run0.bind (run row21903Orientation.signs 13 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732)) = box21903_5_gram5_run32 := by decide +kernel

private theorem box21903_5_gram5_run : box21903_5_gram4_left.bind (run row21903Orientation.signs 45 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732a7b142b1b781b751b251a321a2b5a1b571b521b5b4a5b1a5b175b274a14242b1b78154baa2b5b4a5b27442b154bab4a5b1757532b271b2513251543143213210) = box21903_5_gram5_run32 :=
  run_from_eq row21903Orientation.signs 32 13 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732a7b142b1b781b751b251a321a2b5a1b571b521b5b4a5b1a5b175b274a14242b1b78154baa2b5b4a5b27442b154bab4a5b1757532b271b2513251543143213210 box21903_5_gram5_run0_eq (box21903_5_gram5_run32_eq)

def box21903_5_gram5 : Tree 12 := .close 45 0x312032a992a6a396a2b521b5b1a5a674b27492a36372a142a732a7b142b1b781b751b251a321a2b5a1b571b521b5b4a5b1a5b175b274a14242b1b78154baa2b5b4a5b27442b154bab4a5b1757532b271b2513251543143213210
private theorem box21903_5_gram5_checked : box21903_5_gram5.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21903_5_gram5_run (by decide +kernel)

private def box21903_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram4_right.bind (run row21903Orientation.signs 32 0x312032a992a6a396a296a67492a3a753a2536372a73275325371a321732121303210a396a2b5a674b2836372b352a7327132b2718271b251b321a321732121303210))).map Grid.toRows)
private def box21903_5_gram6_run0 : Option (Grid 12) := box21903_5_gram6_run0Rows.map Grid.ofRows
private theorem box21903_5_gram6_run0_eq : (box21903_5_gram4_right.bind (run row21903Orientation.signs 32 0x312032a992a6a396a296a67492a3a753a2536372a73275325371a321732121303210a396a2b5a674b2836372b352a7327132b2718271b251b321a321732121303210)) = box21903_5_gram6_run0 := by decide +kernel

private def box21903_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_5_gram6_run0.bind (run row21903Orientation.signs 1 0x3120))).map Grid.toRows)
private def box21903_5_gram6_run32 : Option (Grid 12) := box21903_5_gram6_run32Rows.map Grid.ofRows
private theorem box21903_5_gram6_run32_eq : (box21903_5_gram6_run0.bind (run row21903Orientation.signs 1 0x3120)) = box21903_5_gram6_run32 := by decide +kernel

private theorem box21903_5_gram6_run : box21903_5_gram4_right.bind (run row21903Orientation.signs 33 0x312032a992a6a396a296a67492a3a753a2536372a73275325371a321732121303210a396a2b5a674b2836372b352a7327132b2718271b251b321a321732121303210) = box21903_5_gram6_run32 :=
  run_from_eq row21903Orientation.signs 32 1 0x312032a992a6a396a296a67492a3a753a2536372a73275325371a321732121303210a396a2b5a674b2836372b352a7327132b2718271b251b321a321732121303210 box21903_5_gram6_run0_eq (box21903_5_gram6_run32_eq)

def box21903_5_gram6 : Tree 12 := .close 33 0x312032a992a6a396a296a67492a3a753a2536372a73275325371a321732121303210a396a2b5a674b2836372b352a7327132b2718271b251b321a321732121303210
private theorem box21903_5_gram6_checked : box21903_5_gram6.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21903_5_gram6_run (by decide +kernel)

def box21903_5_gram4 : Tree 12 := .split 34 0x2130321054bab4a5215343722130321054baa1b5b4a5b285b1752153753254b1b78121303210b17521537532b7812130321021303210b175215376427532b78121303210 1 2 (87230943679912) box21903_5_gram5 box21903_5_gram6
private theorem box21903_5_gram4_checked : box21903_5_gram4.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21903_5_gram4_run box21903_5_gram4_left_eq box21903_5_gram4_right_eq box21903_5_gram5_checked box21903_5_gram6_checked

def box21903_5_gram0 : Tree 12 := .split 24 0xb0815371805150317385b1758175a15421535371321054bab4a550212130321054ba73857185218554b1537182717351 2 4 (-92440657205546) box21903_5_gram1 box21903_5_gram4
private theorem box21903_5_gram0_checked : box21903_5_gram0.checkToFrom row21903Orientation.signs (fun _ => false) box21903_5_start = true :=
  Tree.checkToFrom_split_eq box21903_5_gram0_run box21903_5_gram0_left_eq box21903_5_gram0_right_eq box21903_5_gram1_checked box21903_5_gram4_checked

def box21903_5 : CoherenceTree 12 := .box box21903_5_gram0

theorem box21903_5_checked : box21903_5.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21903Pattern) (s := row21903Orientation.signs) (cuts := row21903Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box21903_5_gram0)
    box21903_5_start_eq box21903_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
