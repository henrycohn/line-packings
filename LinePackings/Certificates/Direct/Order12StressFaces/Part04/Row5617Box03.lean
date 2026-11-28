module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5617_3_start : Option (Grid 12) := box5617_3_startRows.map Grid.ofRows
private theorem box5617_3_start_eq : (some (angleStart row5617Pattern row5617Cuts (205635062673177, 206004498580110))) = box5617_3_start := by decide +kernel

private def box5617_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_start.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9b3874387a07387434371326121303210))).map Grid.toRows)
private def box5617_3_gram0_run0 : Option (Grid 12) := box5617_3_gram0_run0Rows.map Grid.ofRows
private theorem box5617_3_gram0_run0_eq : (box5617_3_start.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9b3874387a07387434371326121303210)) = box5617_3_gram0_run0 := by decide +kernel

private def box5617_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram0_run0.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9))).map Grid.toRows)
private def box5617_3_gram0_run8 : Option (Grid 12) := box5617_3_gram0_run8Rows.map Grid.ofRows
private theorem box5617_3_gram0_run8_eq : (box5617_3_gram0_run0.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9)) = box5617_3_gram0_run8 := by decide +kernel

private def box5617_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram0_run8.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a7))).map Grid.toRows)
private def box5617_3_gram0_run16 : Option (Grid 12) := box5617_3_gram0_run16Rows.map Grid.ofRows
private theorem box5617_3_gram0_run16_eq : (box5617_3_gram0_run8.bind (run row5617Orientation.signs 8 0x75b92130321087438143714332612130a120321093b795a7)) = box5617_3_gram0_run16 := by decide +kernel

private def box5617_3_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram0_run16.bind (run row5617Orientation.signs 4 0x75b9213032108743))).map Grid.toRows)
private def box5617_3_gram0_run24 : Option (Grid 12) := box5617_3_gram0_run24Rows.map Grid.ofRows
private theorem box5617_3_gram0_run24_eq : (box5617_3_gram0_run16.bind (run row5617Orientation.signs 4 0x75b9213032108743)) = box5617_3_gram0_run24 := by decide +kernel

private theorem box5617_3_gram0_run : box5617_3_start.bind (run row5617Orientation.signs 28 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9b3874387a07387434371326121303210) = box5617_3_gram0_run24 :=
  run_from_eq row5617Orientation.signs 8 20 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9b3874387a07387434371326121303210 box5617_3_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 12 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9 box5617_3_gram0_run8_eq (run_from_eq row5617Orientation.signs 8 4 0x75b92130321087438143714332612130a120321093b795a7 box5617_3_gram0_run16_eq (box5617_3_gram0_run24_eq)))

private def box5617_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_3_gram0_run24 0 0 1 9 (106011537401228) false).map Grid.toRows)
private def box5617_3_gram0_left : Option (Grid 12) := box5617_3_gram0_leftRows.map Grid.ofRows
private theorem box5617_3_gram0_left_eq : splitChild? row5617Orientation.signs box5617_3_gram0_run24 0 0 1 9 (106011537401228) false = box5617_3_gram0_left := by decide +kernel

private def box5617_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_3_gram0_run24 0 0 1 9 (106011537401228) true).map Grid.toRows)
private def box5617_3_gram0_right : Option (Grid 12) := box5617_3_gram0_rightRows.map Grid.ofRows
private theorem box5617_3_gram0_right_eq : splitChild? row5617Orientation.signs box5617_3_gram0_run24 0 0 1 9 (106011537401228) true = box5617_3_gram0_right := by decide +kernel

private def box5617_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram0_left.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a2957263326176212130321075b972a995a77263326175b995a7a295))).map Grid.toRows)
private def box5617_3_gram1_run0 : Option (Grid 12) := box5617_3_gram1_run0Rows.map Grid.ofRows
private theorem box5617_3_gram1_run0_eq : (box5617_3_gram0_left.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a2957263326176212130321075b972a995a77263326175b995a7a295)) = box5617_3_gram1_run0 := by decide +kernel

private def box5617_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram1_run0.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a29572633261762121303210))).map Grid.toRows)
private def box5617_3_gram1_run8 : Option (Grid 12) := box5617_3_gram1_run8Rows.map Grid.ofRows
private theorem box5617_3_gram1_run8_eq : (box5617_3_gram1_run0.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a29572633261762121303210)) = box5617_3_gram1_run8 := by decide +kernel

private def box5617_3_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram1_run8.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b9))).map Grid.toRows)
private def box5617_3_gram1_run16 : Option (Grid 12) := box5617_3_gram1_run16Rows.map Grid.ofRows
private theorem box5617_3_gram1_run16_eq : (box5617_3_gram1_run8.bind (run row5617Orientation.signs 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b9)) = box5617_3_gram1_run16 := by decide +kernel

private def box5617_3_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram1_run16.bind (run row5617Orientation.signs 8 0x7263321076212130a295726332617621))).map Grid.toRows)
private def box5617_3_gram1_run24 : Option (Grid 12) := box5617_3_gram1_run24Rows.map Grid.ofRows
private theorem box5617_3_gram1_run24_eq : (box5617_3_gram1_run16.bind (run row5617Orientation.signs 8 0x7263321076212130a295726332617621)) = box5617_3_gram1_run24 := by decide +kernel

private theorem box5617_3_gram1_run : box5617_3_gram0_left.bind (run row5617Orientation.signs 32 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a2957263326176212130321075b972a995a77263326175b995a7a295) = box5617_3_gram1_run24 :=
  run_from_eq row5617Orientation.signs 8 24 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a2957263326176212130321075b972a995a77263326175b995a7a295 box5617_3_gram1_run0_eq (run_from_eq row5617Orientation.signs 8 16 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a29572633261762121303210 box5617_3_gram1_run8_eq (run_from_eq row5617Orientation.signs 8 8 0x7263321076212130a2957263326176212130321095a7726376212130321075b9 box5617_3_gram1_run16_eq (box5617_3_gram1_run24_eq)))

private def box5617_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_3_gram1_run24 0 0 3 9 (-132215201493941) false).map Grid.toRows)
private def box5617_3_gram1_left : Option (Grid 12) := box5617_3_gram1_leftRows.map Grid.ofRows
private theorem box5617_3_gram1_left_eq : splitChild? row5617Orientation.signs box5617_3_gram1_run24 0 0 3 9 (-132215201493941) false = box5617_3_gram1_left := by decide +kernel

private def box5617_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_3_gram1_run24 0 0 3 9 (-132215201493941) true).map Grid.toRows)
private def box5617_3_gram1_right : Option (Grid 12) := box5617_3_gram1_rightRows.map Grid.ofRows
private theorem box5617_3_gram1_right_eq : splitChild? row5617Orientation.signs box5617_3_gram1_run24 0 0 3 9 (-132215201493941) true = box5617_3_gram1_right := by decide +kernel

private def box5617_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram1_left.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a06390638162506260328271726176212130a397329776939843))).map Grid.toRows)
private def box5617_3_gram2_run0 : Option (Grid 12) := box5617_3_gram2_run0Rows.map Grid.ofRows
private theorem box5617_3_gram2_run0_eq : (box5617_3_gram1_left.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a06390638162506260328271726176212130a397329776939843)) = box5617_3_gram2_run0 := by decide +kernel

private def box5617_3_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run0.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a0639063816250626032))).map Grid.toRows)
private def box5617_3_gram2_run8 : Option (Grid 12) := box5617_3_gram2_run8Rows.map Grid.ofRows
private theorem box5617_3_gram2_run8_eq : (box5617_3_gram2_run0.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a0639063816250626032)) = box5617_3_gram2_run8 := by decide +kernel

private def box5617_3_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run8.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183))).map Grid.toRows)
private def box5617_3_gram2_run16 : Option (Grid 12) := box5617_3_gram2_run16Rows.map Grid.ofRows
private theorem box5617_3_gram2_run16_eq : (box5617_3_gram2_run8.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183)) = box5617_3_gram2_run16 := by decide +kernel

private def box5617_3_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run16.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a1329132))).map Grid.toRows)
private def box5617_3_gram2_run24 : Option (Grid 12) := box5617_3_gram2_run24Rows.map Grid.ofRows
private theorem box5617_3_gram2_run24_eq : (box5617_3_gram2_run16.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a1329132)) = box5617_3_gram2_run24 := by decide +kernel

private def box5617_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run24.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a297))).map Grid.toRows)
private def box5617_3_gram2_run32 : Option (Grid 12) := box5617_3_gram2_run32Rows.map Grid.ofRows
private theorem box5617_3_gram2_run32_eq : (box5617_3_gram2_run24.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a297)) = box5617_3_gram2_run32 := by decide +kernel

private def box5617_3_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run32.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a1326032))).map Grid.toRows)
private def box5617_3_gram2_run40 : Option (Grid 12) := box5617_3_gram2_run40Rows.map Grid.ofRows
private theorem box5617_3_gram2_run40_eq : (box5617_3_gram2_run32.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a1326032)) = box5617_3_gram2_run40 := by decide +kernel

private def box5617_3_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run40.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a297))).map Grid.toRows)
private def box5617_3_gram2_run48 : Option (Grid 12) := box5617_3_gram2_run48Rows.map Grid.ofRows
private theorem box5617_3_gram2_run48_eq : (box5617_3_gram2_run40.bind (run row5617Orientation.signs 8 0x72a992a5a29595a29521729021305120321051a9a297)) = box5617_3_gram2_run48 := by decide +kernel

private def box5617_3_gram2_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram2_run48.bind (run row5617Orientation.signs 3 0x72a992a5a295))).map Grid.toRows)
private def box5617_3_gram2_run56 : Option (Grid 12) := box5617_3_gram2_run56Rows.map Grid.ofRows
private theorem box5617_3_gram2_run56_eq : (box5617_3_gram2_run48.bind (run row5617Orientation.signs 3 0x72a992a5a295)) = box5617_3_gram2_run56 := by decide +kernel

private theorem box5617_3_gram2_run : box5617_3_gram1_left.bind (run row5617Orientation.signs 59 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a06390638162506260328271726176212130a397329776939843) = box5617_3_gram2_run56 :=
  run_from_eq row5617Orientation.signs 8 51 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a06390638162506260328271726176212130a397329776939843 box5617_3_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 43 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a0639063816250626032 box5617_3_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 35 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183 box5617_3_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 27 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a1329132 box5617_3_gram2_run24_eq (run_from_eq row5617Orientation.signs 8 19 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a297 box5617_3_gram2_run32_eq (run_from_eq row5617Orientation.signs 8 11 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a1326032 box5617_3_gram2_run40_eq (run_from_eq row5617Orientation.signs 8 3 0x72a992a5a29595a29521729021305120321051a9a297 box5617_3_gram2_run48_eq (box5617_3_gram2_run56_eq)))))))

def box5617_3_gram2 : Tree 12 := .close 59 0x72a992a5a29595a29521729021305120321051a9a29790a5a2959184906395a28162a132603282719521729021305120321051a9a29790a572937183906381625062a132913260328271729021303210329790a57183a2637263a163a06390638162506260328271726176212130a397329776939843
private theorem box5617_3_gram2_checked : box5617_3_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_3_gram2_run (by decide +kernel)

private def box5617_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_3_gram3_run0 : Option (Grid 12) := box5617_3_gram3_run0Rows.map Grid.ofRows
private theorem box5617_3_gram3_run0_eq : (box5617_3_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_3_gram3_run0 := by decide +kernel

private theorem box5617_3_gram3_run : box5617_3_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_3_gram3_run0 :=
  box5617_3_gram3_run0_eq

def box5617_3_gram3 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_3_gram3_checked : box5617_3_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_3_gram3_run (by decide +kernel)

def box5617_3_gram1 : Tree 12 := .split 32 0x7263321076212130a2957263326176212130321095a7726376212130321075b972a995a7a2957263326176212130321075b972a995a77263326175b995a7a295 3 9 (-132215201493941) box5617_3_gram2 box5617_3_gram3
private theorem box5617_3_gram1_checked : box5617_3_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_3_gram1_run box5617_3_gram1_left_eq box5617_3_gram1_right_eq box5617_3_gram2_checked box5617_3_gram3_checked

private def box5617_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987391629832932121303210))).map Grid.toRows)
private def box5617_3_gram4_run0 : Option (Grid 12) := box5617_3_gram4_run0Rows.map Grid.ofRows
private theorem box5617_3_gram4_run0_eq : (box5617_3_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987391629832932121303210)) = box5617_3_gram4_run0 := by decide +kernel

private def box5617_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_3_gram4_run0.bind (run row5617Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5617_3_gram4_run8 : Option (Grid 12) := box5617_3_gram4_run8Rows.map Grid.ofRows
private theorem box5617_3_gram4_run8_eq : (box5617_3_gram4_run0.bind (run row5617Orientation.signs 1 0x2186)) = box5617_3_gram4_run8 := by decide +kernel

private theorem box5617_3_gram4_run : box5617_3_gram0_right.bind (run row5617Orientation.signs 9 0x218681948293987391629832932121303210) = box5617_3_gram4_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x218681948293987391629832932121303210 box5617_3_gram4_run0_eq (box5617_3_gram4_run8_eq)

def box5617_3_gram4 : Tree 12 := .close 9 0x218681948293987391629832932121303210
private theorem box5617_3_gram4_checked : box5617_3_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_3_gram4_run (by decide +kernel)

def box5617_3_gram0 : Tree 12 := .split 28 0x75b92130321087438143714332612130a120321093b795a74387a0638743603232612130321075b9b3874387a07387434371326121303210 1 9 (106011537401228) box5617_3_gram1 box5617_3_gram4
private theorem box5617_3_gram0_checked : box5617_3_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_3_start = true :=
  Tree.checkToFrom_split_eq box5617_3_gram0_run box5617_3_gram0_left_eq box5617_3_gram0_right_eq box5617_3_gram1_checked box5617_3_gram4_checked

def box5617_3 : CoherenceTree 12 := .box box5617_3_gram0

theorem box5617_3_checked : box5617_3.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5617_3_gram0)
    box5617_3_start_eq box5617_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
