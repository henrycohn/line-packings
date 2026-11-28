module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5617_7_start : Option (Grid 12) := box5617_7_startRows.map Grid.ofRows
private theorem box5617_7_start_eq : (some (angleStart row5617Pattern row5617Cuts (207112806300908, 207482242207841))) = box5617_7_start := by decide +kernel

private def box5617_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_start.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032326121303210a0734371326121303210))).map Grid.toRows)
private def box5617_7_gram0_run0 : Option (Grid 12) := box5617_7_gram0_run0Rows.map Grid.ofRows
private theorem box5617_7_gram0_run0_eq : (box5617_7_start.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032326121303210a0734371326121303210)) = box5617_7_gram0_run0 := by decide +kernel

private def box5617_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram0_run0.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032))).map Grid.toRows)
private def box5617_7_gram0_run8 : Option (Grid 12) := box5617_7_gram0_run8Rows.map Grid.ofRows
private theorem box5617_7_gram0_run8_eq : (box5617_7_gram0_run0.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032)) = box5617_7_gram0_run8 := by decide +kernel

private def box5617_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram0_run8.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a1203210))).map Grid.toRows)
private def box5617_7_gram0_run16 : Option (Grid 12) := box5617_7_gram0_run16Rows.map Grid.ofRows
private theorem box5617_7_gram0_run16_eq : (box5617_7_gram0_run8.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132326172302130321032612130a1203210)) = box5617_7_gram0_run16 := by decide +kernel

private def box5617_7_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram0_run16.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132))).map Grid.toRows)
private def box5617_7_gram0_run24 : Option (Grid 12) := box5617_7_gram0_run24Rows.map Grid.ofRows
private theorem box5617_7_gram0_run24_eq : (box5617_7_gram0_run16.bind (run row5617Orientation.signs 8 0x2130321093b7b3878743814371439132)) = box5617_7_gram0_run24 := by decide +kernel

private theorem box5617_7_gram0_run : box5617_7_start.bind (run row5617Orientation.signs 32 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032326121303210a0734371326121303210) = box5617_7_gram0_run24 :=
  run_from_eq row5617Orientation.signs 8 24 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032326121303210a0734371326121303210 box5617_7_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 16 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032 box5617_7_gram0_run8_eq (run_from_eq row5617Orientation.signs 8 8 0x2130321093b7b3878743814371439132326172302130321032612130a1203210 box5617_7_gram0_run16_eq (box5617_7_gram0_run24_eq)))

private def box5617_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram0_run24 0 0 1 9 (106866800766351) false).map Grid.toRows)
private def box5617_7_gram0_left : Option (Grid 12) := box5617_7_gram0_leftRows.map Grid.ofRows
private theorem box5617_7_gram0_left_eq : splitChild? row5617Orientation.signs box5617_7_gram0_run24 0 0 1 9 (106866800766351) false = box5617_7_gram0_left := by decide +kernel

private def box5617_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram0_run24 0 0 1 9 (106866800766351) true).map Grid.toRows)
private def box5617_7_gram0_right : Option (Grid 12) := box5617_7_gram0_rightRows.map Grid.ofRows
private theorem box5617_7_gram0_right_eq : splitChild? row5617Orientation.signs box5617_7_gram0_run24 0 0 1 9 (106866800766351) true = box5617_7_gram0_right := by decide +kernel

private def box5617_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram0_left.bind (run row5617Orientation.signs 8 0x726332617621213072633261762121303210))).map Grid.toRows)
private def box5617_7_gram1_run0 : Option (Grid 12) := box5617_7_gram1_run0Rows.map Grid.ofRows
private theorem box5617_7_gram1_run0_eq : (box5617_7_gram0_left.bind (run row5617Orientation.signs 8 0x726332617621213072633261762121303210)) = box5617_7_gram1_run0 := by decide +kernel

private def box5617_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram1_run0.bind (run row5617Orientation.signs 1 0x7263))).map Grid.toRows)
private def box5617_7_gram1_run8 : Option (Grid 12) := box5617_7_gram1_run8Rows.map Grid.ofRows
private theorem box5617_7_gram1_run8_eq : (box5617_7_gram1_run0.bind (run row5617Orientation.signs 1 0x7263)) = box5617_7_gram1_run8 := by decide +kernel

private theorem box5617_7_gram1_run : box5617_7_gram0_left.bind (run row5617Orientation.signs 9 0x726332617621213072633261762121303210) = box5617_7_gram1_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x726332617621213072633261762121303210 box5617_7_gram1_run0_eq (box5617_7_gram1_run8_eq)

private def box5617_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram1_run8 0 0 3 9 (-136896830367343) false).map Grid.toRows)
private def box5617_7_gram1_left : Option (Grid 12) := box5617_7_gram1_leftRows.map Grid.ofRows
private theorem box5617_7_gram1_left_eq : splitChild? row5617Orientation.signs box5617_7_gram1_run8 0 0 3 9 (-136896830367343) false = box5617_7_gram1_left := by decide +kernel

private def box5617_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram1_run8 0 0 3 9 (-136896830367343) true).map Grid.toRows)
private def box5617_7_gram1_right : Option (Grid 12) := box5617_7_gram1_rightRows.map Grid.ofRows
private theorem box5617_7_gram1_right_eq : splitChild? row5617Orientation.signs box5617_7_gram1_run8 0 0 3 9 (-136896830367343) true = box5617_7_gram1_right := by decide +kernel

private def box5617_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram1_left.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a0636032726176212130a397329776939843))).map Grid.toRows)
private def box5617_7_gram2_run0 : Option (Grid 12) := box5617_7_gram2_run0Rows.map Grid.ofRows
private theorem box5617_7_gram2_run0_eq : (box5617_7_gram1_left.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a0636032726176212130a397329776939843)) = box5617_7_gram2_run0 := by decide +kernel

private def box5617_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run0.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a063))).map Grid.toRows)
private def box5617_7_gram2_run8 : Option (Grid 12) := box5617_7_gram2_run8Rows.map Grid.ofRows
private theorem box5617_7_gram2_run8_eq : (box5617_7_gram2_run0.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a063)) = box5617_7_gram2_run8 := by decide +kernel

private def box5617_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run8.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210))).map Grid.toRows)
private def box5617_7_gram2_run16 : Option (Grid 12) := box5617_7_gram2_run16Rows.map Grid.ofRows
private theorem box5617_7_gram2_run16_eq : (box5617_7_gram2_run8.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210)) = box5617_7_gram2_run16 := by decide +kernel

private def box5617_7_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run16.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a2603282717290213032103297))).map Grid.toRows)
private def box5617_7_gram2_run24 : Option (Grid 12) := box5617_7_gram2_run24Rows.map Grid.ofRows
private theorem box5617_7_gram2_run24_eq : (box5617_7_gram2_run16.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a2603282717290213032103297)) = box5617_7_gram2_run24 := by decide +kernel

private def box5617_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run24.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293))).map Grid.toRows)
private def box5617_7_gram2_run32 : Option (Grid 12) := box5617_7_gram2_run32Rows.map Grid.ofRows
private theorem box5617_7_gram2_run32_eq : (box5617_7_gram2_run24.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293)) = box5617_7_gram2_run32 := by decide +kernel

private def box5617_7_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run32.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2))).map Grid.toRows)
private def box5617_7_gram2_run40 : Option (Grid 12) := box5617_7_gram2_run40Rows.map Grid.ofRows
private theorem box5617_7_gram2_run40_eq : (box5617_7_gram2_run32.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2)) = box5617_7_gram2_run40 := by decide +kernel

private def box5617_7_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run40.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290))).map Grid.toRows)
private def box5617_7_gram2_run48 : Option (Grid 12) := box5617_7_gram2_run48Rows.map Grid.ofRows
private theorem box5617_7_gram2_run48_eq : (box5617_7_gram2_run40.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290)) = box5617_7_gram2_run48 := by decide +kernel

private def box5617_7_gram2_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run48.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130))).map Grid.toRows)
private def box5617_7_gram2_run56 : Option (Grid 12) := box5617_7_gram2_run56Rows.map Grid.ofRows
private theorem box5617_7_gram2_run56_eq : (box5617_7_gram2_run48.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130)) = box5617_7_gram2_run56 := by decide +kernel

private def box5617_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run56.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a1328271932121303210))).map Grid.toRows)
private def box5617_7_gram2_run64 : Option (Grid 12) := box5617_7_gram2_run64Rows.map Grid.ofRows
private theorem box5617_7_gram2_run64_eq : (box5617_7_gram2_run56.bind (run row5617Orientation.signs 8 0x2130321051a9a297329791848162a1328271932121303210)) = box5617_7_gram2_run64 := by decide +kernel

private def box5617_7_gram2_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_run64.bind (run row5617Orientation.signs 4 0x2130321051a9a297))).map Grid.toRows)
private def box5617_7_gram2_run72 : Option (Grid 12) := box5617_7_gram2_run72Rows.map Grid.ofRows
private theorem box5617_7_gram2_run72_eq : (box5617_7_gram2_run64.bind (run row5617Orientation.signs 4 0x2130321051a9a297)) = box5617_7_gram2_run72 := by decide +kernel

private theorem box5617_7_gram2_run : box5617_7_gram1_left.bind (run row5617Orientation.signs 76 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a0636032726176212130a397329776939843) = box5617_7_gram2_run72 :=
  run_from_eq row5617Orientation.signs 8 68 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a0636032726176212130a397329776939843 box5617_7_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 60 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a063 box5617_7_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 52 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210 box5617_7_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 44 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a2603282717290213032103297 box5617_7_gram2_run24_eq (run_from_eq row5617Orientation.signs 8 36 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293 box5617_7_gram2_run32_eq (run_from_eq row5617Orientation.signs 8 28 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2 box5617_7_gram2_run40_eq (run_from_eq row5617Orientation.signs 8 20 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290 box5617_7_gram2_run48_eq (run_from_eq row5617Orientation.signs 8 12 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130 box5617_7_gram2_run56_eq (run_from_eq row5617Orientation.signs 8 4 0x2130321051a9a297329791848162a1328271932121303210 box5617_7_gram2_run64_eq (box5617_7_gram2_run72_eq)))))))))

private def box5617_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram2_run72 0 0 1 9 (58437798406254) false).map Grid.toRows)
private def box5617_7_gram2_left : Option (Grid 12) := box5617_7_gram2_leftRows.map Grid.ofRows
private theorem box5617_7_gram2_left_eq : splitChild? row5617Orientation.signs box5617_7_gram2_run72 0 0 1 9 (58437798406254) false = box5617_7_gram2_left := by decide +kernel

private def box5617_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_7_gram2_run72 0 0 1 9 (58437798406254) true).map Grid.toRows)
private def box5617_7_gram2_right : Option (Grid 12) := box5617_7_gram2_rightRows.map Grid.ofRows
private theorem box5617_7_gram2_right_eq : splitChild? row5617Orientation.signs box5617_7_gram2_run72 0 0 1 9 (58437798406254) true = box5617_7_gram2_right := by decide +kernel

private def box5617_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_left.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592a1326032926195219321213051203210))).map Grid.toRows)
private def box5617_7_gram3_run0 : Option (Grid 12) := box5617_7_gram3_run0Rows.map Grid.ofRows
private theorem box5617_7_gram3_run0_eq : (box5617_7_gram2_left.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592a1326032926195219321213051203210)) = box5617_7_gram3_run0 := by decide +kernel

private def box5617_7_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram3_run0.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592))).map Grid.toRows)
private def box5617_7_gram3_run8 : Option (Grid 12) := box5617_7_gram3_run8Rows.map Grid.ofRows
private theorem box5617_7_gram3_run8_eq : (box5617_7_gram3_run0.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592)) = box5617_7_gram3_run8 := by decide +kernel

private def box5617_7_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram3_run8.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120))).map Grid.toRows)
private def box5617_7_gram3_run16 : Option (Grid 12) := box5617_7_gram3_run16Rows.map Grid.ofRows
private theorem box5617_7_gram3_run16_eq : (box5617_7_gram3_run8.bind (run row5617Orientation.signs 8 0x90a5a06390635062603295216521502121305120)) = box5617_7_gram3_run16 := by decide +kernel

private def box5617_7_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram3_run16.bind (run row5617Orientation.signs 2 0x90a5a063))).map Grid.toRows)
private def box5617_7_gram3_run24 : Option (Grid 12) := box5617_7_gram3_run24Rows.map Grid.ofRows
private theorem box5617_7_gram3_run24_eq : (box5617_7_gram3_run16.bind (run row5617Orientation.signs 2 0x90a5a063)) = box5617_7_gram3_run24 := by decide +kernel

private theorem box5617_7_gram3_run : box5617_7_gram2_left.bind (run row5617Orientation.signs 26 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592a1326032926195219321213051203210) = box5617_7_gram3_run24 :=
  run_from_eq row5617Orientation.signs 8 18 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592a1326032926195219321213051203210 box5617_7_gram3_run0_eq (run_from_eq row5617Orientation.signs 8 10 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592 box5617_7_gram3_run8_eq (run_from_eq row5617Orientation.signs 8 2 0x90a5a06390635062603295216521502121305120 box5617_7_gram3_run16_eq (box5617_7_gram3_run24_eq)))

def box5617_7_gram3 : Tree 12 := .close 26 0x90a5a06390635062603295216521502121305120321051a9a3973297a09790a590636592a1326032926195219321213051203210
private theorem box5617_7_gram3_checked : box5617_7_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box5617_7_gram3_run (by decide +kernel)

private def box5617_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram2_right.bind (run row5617Orientation.signs 8 0x87212130329792868194729398419321))).map Grid.toRows)
private def box5617_7_gram4_run0 : Option (Grid 12) := box5617_7_gram4_run0Rows.map Grid.ofRows
private theorem box5617_7_gram4_run0_eq : (box5617_7_gram2_right.bind (run row5617Orientation.signs 8 0x87212130329792868194729398419321)) = box5617_7_gram4_run0 := by decide +kernel

private theorem box5617_7_gram4_run : box5617_7_gram2_right.bind (run row5617Orientation.signs 8 0x87212130329792868194729398419321) = box5617_7_gram4_run0 :=
  box5617_7_gram4_run0_eq

def box5617_7_gram4 : Tree 12 := .close 8 0x87212130329792868194729398419321
private theorem box5617_7_gram4_checked : box5617_7_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box5617_7_gram4_run (by decide +kernel)

def box5617_7_gram2 : Tree 12 := .split 76 0x2130321051a9a297329791848162a132827193212130321072a93297a2959184718395a281622130321072a9a2973297a29595a282717290213072a9a2973297a2957183906395a2816260327290321072a9a297a2957293906395a260328271729021303210329790a5a263726390635062603221303210329772637621213032103297a163a0636032726176212130a397329776939843 1 9 (58437798406254) box5617_7_gram3 box5617_7_gram4
private theorem box5617_7_gram2_checked : box5617_7_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5617_7_gram2_run box5617_7_gram2_left_eq box5617_7_gram2_right_eq box5617_7_gram3_checked box5617_7_gram4_checked

private def box5617_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_7_gram5_run0 : Option (Grid 12) := box5617_7_gram5_run0Rows.map Grid.ofRows
private theorem box5617_7_gram5_run0_eq : (box5617_7_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_7_gram5_run0 := by decide +kernel

private theorem box5617_7_gram5_run : box5617_7_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_7_gram5_run0 :=
  box5617_7_gram5_run0_eq

def box5617_7_gram5 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_7_gram5_checked : box5617_7_gram5.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_7_gram5_run (by decide +kernel)

def box5617_7_gram1 : Tree 12 := .split 9 0x726332617621213072633261762121303210 3 9 (-136896830367343) box5617_7_gram2 box5617_7_gram5
private theorem box5617_7_gram1_checked : box5617_7_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_7_gram1_run box5617_7_gram1_left_eq box5617_7_gram1_right_eq box5617_7_gram2_checked box5617_7_gram5_checked

private def box5617_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987398328271932121303210))).map Grid.toRows)
private def box5617_7_gram6_run0 : Option (Grid 12) := box5617_7_gram6_run0Rows.map Grid.ofRows
private theorem box5617_7_gram6_run0_eq : (box5617_7_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987398328271932121303210)) = box5617_7_gram6_run0 := by decide +kernel

private def box5617_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_7_gram6_run0.bind (run row5617Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5617_7_gram6_run8 : Option (Grid 12) := box5617_7_gram6_run8Rows.map Grid.ofRows
private theorem box5617_7_gram6_run8_eq : (box5617_7_gram6_run0.bind (run row5617Orientation.signs 1 0x2186)) = box5617_7_gram6_run8 := by decide +kernel

private theorem box5617_7_gram6_run : box5617_7_gram0_right.bind (run row5617Orientation.signs 9 0x218681948293987398328271932121303210) = box5617_7_gram6_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x218681948293987398328271932121303210 box5617_7_gram6_run0_eq (box5617_7_gram6_run8_eq)

def box5617_7_gram6 : Tree 12 := .close 9 0x218681948293987398328271932121303210
private theorem box5617_7_gram6_checked : box5617_7_gram6.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_7_gram6_run (by decide +kernel)

def box5617_7_gram0 : Tree 12 := .split 32 0x2130321093b7b3878743814371439132326172302130321032612130a120321072a993b7b3874387a295a06387436032326121303210a0734371326121303210 1 9 (106866800766351) box5617_7_gram1 box5617_7_gram6
private theorem box5617_7_gram0_checked : box5617_7_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_7_start = true :=
  Tree.checkToFrom_split_eq box5617_7_gram0_run box5617_7_gram0_left_eq box5617_7_gram0_right_eq box5617_7_gram1_checked box5617_7_gram6_checked

def box5617_7 : CoherenceTree 12 := .box box5617_7_gram0

theorem box5617_7_checked : box5617_7.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5617_7_gram0)
    box5617_7_start_eq box5617_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
