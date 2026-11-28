module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5617_4_start : Option (Grid 12) := box5617_4_startRows.map Grid.ofRows
private theorem box5617_4_start_eq : (some (angleStart row5617Pattern row5617Cuts (206004498580110, 206373934487043))) = box5617_4_start := by decide +kernel

private def box5617_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_start.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210b3874387a07387434371326121303210))).map Grid.toRows)
private def box5617_4_gram0_run0 : Option (Grid 12) := box5617_4_gram0_run0Rows.map Grid.ofRows
private theorem box5617_4_gram0_run0_eq : (box5617_4_start.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210b3874387a07387434371326121303210)) = box5617_4_gram0_run0 := by decide +kernel

private def box5617_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_run0.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210))).map Grid.toRows)
private def box5617_4_gram0_run8 : Option (Grid 12) := box5617_4_gram0_run8Rows.map Grid.ofRows
private theorem box5617_4_gram0_run8_eq : (box5617_4_gram0_run0.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210)) = box5617_4_gram0_run8 := by decide +kernel

private def box5617_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_run8.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b9))).map Grid.toRows)
private def box5617_4_gram0_run16 : Option (Grid 12) := box5617_4_gram0_run16Rows.map Grid.ofRows
private theorem box5617_4_gram0_run16_eq : (box5617_4_gram0_run8.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b9)) = box5617_4_gram0_run16 := by decide +kernel

private def box5617_4_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_run16.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a7))).map Grid.toRows)
private def box5617_4_gram0_run24 : Option (Grid 12) := box5617_4_gram0_run24Rows.map Grid.ofRows
private theorem box5617_4_gram0_run24_eq : (box5617_4_gram0_run16.bind (run row5617Orientation.signs 8 0x75b995a77263814371433261762172302130321075b972a993b795a7)) = box5617_4_gram0_run24 := by decide +kernel

private def box5617_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_run24.bind (run row5617Orientation.signs 6 0x75b995a77263814371433261))).map Grid.toRows)
private def box5617_4_gram0_run32 : Option (Grid 12) := box5617_4_gram0_run32Rows.map Grid.ofRows
private theorem box5617_4_gram0_run32_eq : (box5617_4_gram0_run24.bind (run row5617Orientation.signs 6 0x75b995a77263814371433261)) = box5617_4_gram0_run32 := by decide +kernel

private theorem box5617_4_gram0_run : box5617_4_start.bind (run row5617Orientation.signs 38 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210b3874387a07387434371326121303210) = box5617_4_gram0_run32 :=
  run_from_eq row5617Orientation.signs 8 30 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210b3874387a07387434371326121303210 box5617_4_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 22 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210 box5617_4_gram0_run8_eq (run_from_eq row5617Orientation.signs 8 14 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b9 box5617_4_gram0_run16_eq (run_from_eq row5617Orientation.signs 8 6 0x75b995a77263814371433261762172302130321075b972a993b795a7 box5617_4_gram0_run24_eq (box5617_4_gram0_run32_eq))))

private def box5617_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_4_gram0_run32 0 0 1 9 (106375736557148) false).map Grid.toRows)
private def box5617_4_gram0_left : Option (Grid 12) := box5617_4_gram0_leftRows.map Grid.ofRows
private theorem box5617_4_gram0_left_eq : splitChild? row5617Orientation.signs box5617_4_gram0_run32 0 0 1 9 (106375736557148) false = box5617_4_gram0_left := by decide +kernel

private def box5617_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_4_gram0_run32 0 0 1 9 (106375736557148) true).map Grid.toRows)
private def box5617_4_gram0_right : Option (Grid 12) := box5617_4_gram0_rightRows.map Grid.ofRows
private theorem box5617_4_gram0_right_eq : splitChild? row5617Orientation.signs box5617_4_gram0_run32 0 0 1 9 (106375736557148) true = box5617_4_gram0_right := by decide +kernel

private def box5617_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_left.bind (run row5617Orientation.signs 8 0x321021303210a29532612130321072a995a7a29532612130321075b995a732612130321075b995a7))).map Grid.toRows)
private def box5617_4_gram1_run0 : Option (Grid 12) := box5617_4_gram1_run0Rows.map Grid.ofRows
private theorem box5617_4_gram1_run0_eq : (box5617_4_gram0_left.bind (run row5617Orientation.signs 8 0x321021303210a29532612130321072a995a7a29532612130321075b995a732612130321075b995a7)) = box5617_4_gram1_run0 := by decide +kernel

private def box5617_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram1_run0.bind (run row5617Orientation.signs 8 0x321021303210a29532612130321072a995a7a29532612130))).map Grid.toRows)
private def box5617_4_gram1_run8 : Option (Grid 12) := box5617_4_gram1_run8Rows.map Grid.ofRows
private theorem box5617_4_gram1_run8_eq : (box5617_4_gram1_run0.bind (run row5617Orientation.signs 8 0x321021303210a29532612130321072a995a7a29532612130)) = box5617_4_gram1_run8 := by decide +kernel

private def box5617_4_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram1_run8.bind (run row5617Orientation.signs 4 0x321021303210a295))).map Grid.toRows)
private def box5617_4_gram1_run16 : Option (Grid 12) := box5617_4_gram1_run16Rows.map Grid.ofRows
private theorem box5617_4_gram1_run16_eq : (box5617_4_gram1_run8.bind (run row5617Orientation.signs 4 0x321021303210a295)) = box5617_4_gram1_run16 := by decide +kernel

private theorem box5617_4_gram1_run : box5617_4_gram0_left.bind (run row5617Orientation.signs 20 0x321021303210a29532612130321072a995a7a29532612130321075b995a732612130321075b995a7) = box5617_4_gram1_run16 :=
  run_from_eq row5617Orientation.signs 8 12 0x321021303210a29532612130321072a995a7a29532612130321075b995a732612130321075b995a7 box5617_4_gram1_run0_eq (run_from_eq row5617Orientation.signs 8 4 0x321021303210a29532612130321072a995a7a29532612130 box5617_4_gram1_run8_eq (box5617_4_gram1_run16_eq))

private def box5617_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_4_gram1_run16 0 0 3 9 (-133351947927355) false).map Grid.toRows)
private def box5617_4_gram1_left : Option (Grid 12) := box5617_4_gram1_leftRows.map Grid.ofRows
private theorem box5617_4_gram1_left_eq : splitChild? row5617Orientation.signs box5617_4_gram1_run16 0 0 3 9 (-133351947927355) false = box5617_4_gram1_left := by decide +kernel

private def box5617_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_4_gram1_run16 0 0 3 9 (-133351947927355) true).map Grid.toRows)
private def box5617_4_gram1_right : Option (Grid 12) := box5617_4_gram1_rightRows.map Grid.ofRows
private theorem box5617_4_gram1_right_eq : splitChild? row5617Orientation.signs box5617_4_gram1_run16 0 0 3 9 (-133351947927355) true = box5617_4_gram1_right := by decide +kernel

private def box5617_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram1_left.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a063816260328271726176212130a397329776939843))).map Grid.toRows)
private def box5617_4_gram2_run0 : Option (Grid 12) := box5617_4_gram2_run0Rows.map Grid.ofRows
private theorem box5617_4_gram2_run0_eq : (box5617_4_gram1_left.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a063816260328271726176212130a397329776939843)) = box5617_4_gram2_run0 := by decide +kernel

private def box5617_4_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run0.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a06381626032))).map Grid.toRows)
private def box5617_4_gram2_run8 : Option (Grid 12) := box5617_4_gram2_run8Rows.map Grid.ofRows
private theorem box5617_4_gram2_run8_eq : (box5617_4_gram2_run0.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a06381626032)) = box5617_4_gram2_run8 := by decide +kernel

private def box5617_4_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run8.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a2637263906381625062603282712130))).map Grid.toRows)
private def box5617_4_gram2_run16 : Option (Grid 12) := box5617_4_gram2_run16Rows.map Grid.ofRows
private theorem box5617_4_gram2_run16_eq : (box5617_4_gram2_run8.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a2637263906381625062603282712130)) = box5617_4_gram2_run16 := by decide +kernel

private def box5617_4_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run16.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183))).map Grid.toRows)
private def box5617_4_gram2_run24 : Option (Grid 12) := box5617_4_gram2_run24Rows.map Grid.ofRows
private theorem box5617_4_gram2_run24_eq : (box5617_4_gram2_run16.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183)) = box5617_4_gram2_run24 := by decide +kernel

private def box5617_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run24.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162))).map Grid.toRows)
private def box5617_4_gram2_run32 : Option (Grid 12) := box5617_4_gram2_run32Rows.map Grid.ofRows
private theorem box5617_4_gram2_run32_eq : (box5617_4_gram2_run24.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162)) = box5617_4_gram2_run32 := by decide +kernel

private def box5617_4_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run32.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a132603282719521213051203210))).map Grid.toRows)
private def box5617_4_gram2_run40 : Option (Grid 12) := box5617_4_gram2_run40Rows.map Grid.ofRows
private theorem box5617_4_gram2_run40_eq : (box5617_4_gram2_run32.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a132603282719521213051203210)) = box5617_4_gram2_run40 := by decide +kernel

private def box5617_4_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run40.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a2))).map Grid.toRows)
private def box5617_4_gram2_run48 : Option (Grid 12) := box5617_4_gram2_run48Rows.map Grid.ofRows
private theorem box5617_4_gram2_run48_eq : (box5617_4_gram2_run40.bind (run row5617Orientation.signs 8 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a2)) = box5617_4_gram2_run48 := by decide +kernel

private def box5617_4_gram2_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run48.bind (run row5617Orientation.signs 8 0x90a59063a09250626032952165215021213051203210))).map Grid.toRows)
private def box5617_4_gram2_run56 : Option (Grid 12) := box5617_4_gram2_run56Rows.map Grid.ofRows
private theorem box5617_4_gram2_run56_eq : (box5617_4_gram2_run48.bind (run row5617Orientation.signs 8 0x90a59063a09250626032952165215021213051203210)) = box5617_4_gram2_run56 := by decide +kernel

private def box5617_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram2_run56.bind (run row5617Orientation.signs 3 0x90a59063a092))).map Grid.toRows)
private def box5617_4_gram2_run64 : Option (Grid 12) := box5617_4_gram2_run64Rows.map Grid.ofRows
private theorem box5617_4_gram2_run64_eq : (box5617_4_gram2_run56.bind (run row5617Orientation.signs 3 0x90a59063a092)) = box5617_4_gram2_run64 := by decide +kernel

private theorem box5617_4_gram2_run : box5617_4_gram1_left.bind (run row5617Orientation.signs 67 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a063816260328271726176212130a397329776939843) = box5617_4_gram2_run64 :=
  run_from_eq row5617Orientation.signs 8 59 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a063816260328271726176212130a397329776939843 box5617_4_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 51 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a06381626032 box5617_4_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 43 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a2637263906381625062603282712130 box5617_4_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 35 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183 box5617_4_gram2_run24_eq (run_from_eq row5617Orientation.signs 8 27 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162 box5617_4_gram2_run32_eq (run_from_eq row5617Orientation.signs 8 19 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a132603282719521213051203210 box5617_4_gram2_run40_eq (run_from_eq row5617Orientation.signs 8 11 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a2 box5617_4_gram2_run48_eq (run_from_eq row5617Orientation.signs 8 3 0x90a59063a09250626032952165215021213051203210 box5617_4_gram2_run56_eq (box5617_4_gram2_run64_eq))))))))

def box5617_4_gram2 : Tree 12 := .close 67 0x90a59063a0925062603295216521502121305120321051a93297a09790a5a2959184906395a28162a13260328271952121305120321072a951a9a297a2959184718395a28162a1328271729021303210329790a57183a26372639063816250626032827121303210329771837263a163a063816260328271726176212130a397329776939843
private theorem box5617_4_gram2_checked : box5617_4_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_4_gram2_run (by decide +kernel)

private def box5617_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_4_gram3_run0 : Option (Grid 12) := box5617_4_gram3_run0Rows.map Grid.ofRows
private theorem box5617_4_gram3_run0_eq : (box5617_4_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_4_gram3_run0 := by decide +kernel

private theorem box5617_4_gram3_run : box5617_4_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_4_gram3_run0 :=
  box5617_4_gram3_run0_eq

def box5617_4_gram3 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_4_gram3_checked : box5617_4_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_4_gram3_run (by decide +kernel)

def box5617_4_gram1 : Tree 12 := .split 20 0x321021303210a29532612130321072a995a7a29532612130321075b995a732612130321075b995a7 3 9 (-133351947927355) box5617_4_gram2 box5617_4_gram3
private theorem box5617_4_gram1_checked : box5617_4_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_4_gram1_run box5617_4_gram1_left_eq box5617_4_gram1_right_eq box5617_4_gram2_checked box5617_4_gram3_checked

private def box5617_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987391629832932121303210))).map Grid.toRows)
private def box5617_4_gram4_run0 : Option (Grid 12) := box5617_4_gram4_run0Rows.map Grid.ofRows
private theorem box5617_4_gram4_run0_eq : (box5617_4_gram0_right.bind (run row5617Orientation.signs 8 0x218681948293987391629832932121303210)) = box5617_4_gram4_run0 := by decide +kernel

private def box5617_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_4_gram4_run0.bind (run row5617Orientation.signs 1 0x2186))).map Grid.toRows)
private def box5617_4_gram4_run8 : Option (Grid 12) := box5617_4_gram4_run8Rows.map Grid.ofRows
private theorem box5617_4_gram4_run8_eq : (box5617_4_gram4_run0.bind (run row5617Orientation.signs 1 0x2186)) = box5617_4_gram4_run8 := by decide +kernel

private theorem box5617_4_gram4_run : box5617_4_gram0_right.bind (run row5617Orientation.signs 9 0x218681948293987391629832932121303210) = box5617_4_gram4_run8 :=
  run_from_eq row5617Orientation.signs 8 1 0x218681948293987391629832932121303210 box5617_4_gram4_run0_eq (box5617_4_gram4_run8_eq)

def box5617_4_gram4 : Tree 12 := .close 9 0x218681948293987391629832932121303210
private theorem box5617_4_gram4_checked : box5617_4_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_4_gram4_run (by decide +kernel)

def box5617_4_gram0 : Tree 12 := .split 38 0x75b995a77263814371433261762172302130321075b972a993b795a74387a295874332612130a120321075b94387a063874371436032326121303210b3874387a07387434371326121303210 1 9 (106375736557148) box5617_4_gram1 box5617_4_gram4
private theorem box5617_4_gram0_checked : box5617_4_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_4_start = true :=
  Tree.checkToFrom_split_eq box5617_4_gram0_run box5617_4_gram0_left_eq box5617_4_gram0_right_eq box5617_4_gram1_checked box5617_4_gram4_checked

def box5617_4 : CoherenceTree 12 := .box box5617_4_gram0

theorem box5617_4_checked : box5617_4.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5617_4_gram0)
    box5617_4_start_eq box5617_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
