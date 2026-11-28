module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5617Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5617 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5617_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5617Pattern row5617Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box5617_1_start : Option (Grid 12) := box5617_1_startRows.map Grid.ofRows
private theorem box5617_1_start_eq : (some (angleStart row5617Pattern row5617Cuts (204526754952379, 205265626766245))) = box5617_1_start := by decide +kernel

private def box5617_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_start.bind (run row5617Orientation.signs 8 0x326172302130a1203210a063603232612130321093b7b387a0734371326121303210))).map Grid.toRows)
private def box5617_1_gram0_run0 : Option (Grid 12) := box5617_1_gram0_run0Rows.map Grid.ofRows
private theorem box5617_1_gram0_run0_eq : (box5617_1_start.bind (run row5617Orientation.signs 8 0x326172302130a1203210a063603232612130321093b7b387a0734371326121303210)) = box5617_1_gram0_run0 := by decide +kernel

private def box5617_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram0_run0.bind (run row5617Orientation.signs 8 0x326172302130a1203210a063603232612130))).map Grid.toRows)
private def box5617_1_gram0_run8 : Option (Grid 12) := box5617_1_gram0_run8Rows.map Grid.ofRows
private theorem box5617_1_gram0_run8_eq : (box5617_1_gram0_run0.bind (run row5617Orientation.signs 8 0x326172302130a1203210a063603232612130)) = box5617_1_gram0_run8 := by decide +kernel

private def box5617_1_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram0_run8.bind (run row5617Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5617_1_gram0_run16 : Option (Grid 12) := box5617_1_gram0_run16Rows.map Grid.ofRows
private theorem box5617_1_gram0_run16_eq : (box5617_1_gram0_run8.bind (run row5617Orientation.signs 1 0x3261)) = box5617_1_gram0_run16 := by decide +kernel

private theorem box5617_1_gram0_run : box5617_1_start.bind (run row5617Orientation.signs 17 0x326172302130a1203210a063603232612130321093b7b387a0734371326121303210) = box5617_1_gram0_run16 :=
  run_from_eq row5617Orientation.signs 8 9 0x326172302130a1203210a063603232612130321093b7b387a0734371326121303210 box5617_1_gram0_run0_eq (run_from_eq row5617Orientation.signs 8 1 0x326172302130a1203210a063603232612130 box5617_1_gram0_run8_eq (box5617_1_gram0_run16_eq))

private def box5617_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_1_gram0_run16 0 0 1 9 (109973667137872) false).map Grid.toRows)
private def box5617_1_gram0_left : Option (Grid 12) := box5617_1_gram0_leftRows.map Grid.ofRows
private theorem box5617_1_gram0_left_eq : splitChild? row5617Orientation.signs box5617_1_gram0_run16 0 0 1 9 (109973667137872) false = box5617_1_gram0_left := by decide +kernel

private def box5617_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_1_gram0_run16 0 0 1 9 (109973667137872) true).map Grid.toRows)
private def box5617_1_gram0_right : Option (Grid 12) := box5617_1_gram0_rightRows.map Grid.ofRows
private theorem box5617_1_gram0_right_eq : splitChild? row5617Orientation.signs box5617_1_gram0_run16 0 0 1 9 (109973667137872) true = box5617_1_gram0_right := by decide +kernel

private def box5617_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram0_left.bind (run row5617Orientation.signs 8 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a995a7a295213075b97143326121303210))).map Grid.toRows)
private def box5617_1_gram1_run0 : Option (Grid 12) := box5617_1_gram1_run0Rows.map Grid.ofRows
private theorem box5617_1_gram1_run0_eq : (box5617_1_gram0_left.bind (run row5617Orientation.signs 8 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a995a7a295213075b97143326121303210)) = box5617_1_gram1_run0 := by decide +kernel

private def box5617_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram1_run0.bind (run row5617Orientation.signs 8 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a9))).map Grid.toRows)
private def box5617_1_gram1_run8 : Option (Grid 12) := box5617_1_gram1_run8Rows.map Grid.ofRows
private theorem box5617_1_gram1_run8_eq : (box5617_1_gram1_run0.bind (run row5617Orientation.signs 8 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a9)) = box5617_1_gram1_run8 := by decide +kernel

private def box5617_1_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram1_run8.bind (run row5617Orientation.signs 8 0x726376212130321072a9a29572633261762121303210))).map Grid.toRows)
private def box5617_1_gram1_run16 : Option (Grid 12) := box5617_1_gram1_run16Rows.map Grid.ofRows
private theorem box5617_1_gram1_run16_eq : (box5617_1_gram1_run8.bind (run row5617Orientation.signs 8 0x726376212130321072a9a29572633261762121303210)) = box5617_1_gram1_run16 := by decide +kernel

private def box5617_1_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram1_run16.bind (run row5617Orientation.signs 3 0x726376212130))).map Grid.toRows)
private def box5617_1_gram1_run24 : Option (Grid 12) := box5617_1_gram1_run24Rows.map Grid.ofRows
private theorem box5617_1_gram1_run24_eq : (box5617_1_gram1_run16.bind (run row5617Orientation.signs 3 0x726376212130)) = box5617_1_gram1_run24 := by decide +kernel

private theorem box5617_1_gram1_run : box5617_1_gram0_left.bind (run row5617Orientation.signs 27 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a995a7a295213075b97143326121303210) = box5617_1_gram1_run24 :=
  run_from_eq row5617Orientation.signs 8 19 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a995a7a295213075b97143326121303210 box5617_1_gram1_run0_eq (run_from_eq row5617Orientation.signs 8 11 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a9 box5617_1_gram1_run8_eq (run_from_eq row5617Orientation.signs 8 3 0x726376212130321072a9a29572633261762121303210 box5617_1_gram1_run16_eq (box5617_1_gram1_run24_eq)))

private def box5617_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_1_gram1_run24 0 0 3 9 (-128253408701526) false).map Grid.toRows)
private def box5617_1_gram1_left : Option (Grid 12) := box5617_1_gram1_leftRows.map Grid.ofRows
private theorem box5617_1_gram1_left_eq : splitChild? row5617Orientation.signs box5617_1_gram1_run24 0 0 3 9 (-128253408701526) false = box5617_1_gram1_left := by decide +kernel

private def box5617_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5617Orientation.signs box5617_1_gram1_run24 0 0 3 9 (-128253408701526) true).map Grid.toRows)
private def box5617_1_gram1_right : Option (Grid 12) := box5617_1_gram1_rightRows.map Grid.ofRows
private theorem box5617_1_gram1_right_eq : splitChild? row5617Orientation.signs box5617_1_gram1_run24 0 0 3 9 (-128253408701526) true = box5617_1_gram1_right := by decide +kernel

private def box5617_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram1_left.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a06390635062603276212130321032977263a163714376212130a39743973297))).map Grid.toRows)
private def box5617_1_gram2_run0 : Option (Grid 12) := box5617_1_gram2_run0Rows.map Grid.ofRows
private theorem box5617_1_gram2_run0_eq : (box5617_1_gram1_left.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a06390635062603276212130321032977263a163714376212130a39743973297)) = box5617_1_gram2_run0 := by decide +kernel

private def box5617_1_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run0.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a0639063506260327621213032103297))).map Grid.toRows)
private def box5617_1_gram2_run8 : Option (Grid 12) := box5617_1_gram2_run8Rows.map Grid.ofRows
private theorem box5617_1_gram2_run8_eq : (box5617_1_gram2_run0.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a0639063506260327621213032103297)) = box5617_1_gram2_run8 := by decide +kernel

private def box5617_1_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run8.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263))).map Grid.toRows)
private def box5617_1_gram2_run16 : Option (Grid 12) := box5617_1_gram2_run16Rows.map Grid.ofRows
private theorem box5617_1_gram2_run16_eq : (box5617_1_gram2_run8.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263)) = box5617_1_gram2_run16 := by decide +kernel

private def box5617_1_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run16.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a25062))).map Grid.toRows)
private def box5617_1_gram2_run24 : Option (Grid 12) := box5617_1_gram2_run24Rows.map Grid.ofRows
private theorem box5617_1_gram2_run24_eq : (box5617_1_gram2_run16.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a25062)) = box5617_1_gram2_run24 := by decide +kernel

private def box5617_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run24.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130))).map Grid.toRows)
private def box5617_1_gram2_run32 : Option (Grid 12) := box5617_1_gram2_run32Rows.map Grid.ofRows
private theorem box5617_1_gram2_run32_eq : (box5617_1_gram2_run24.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130)) = box5617_1_gram2_run32 := by decide +kernel

private def box5617_1_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run32.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a297))).map Grid.toRows)
private def box5617_1_gram2_run40 : Option (Grid 12) := box5617_1_gram2_run40Rows.map Grid.ofRows
private theorem box5617_1_gram2_run40_eq : (box5617_1_gram2_run32.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a297)) = box5617_1_gram2_run40 := by decide +kernel

private def box5617_1_gram2_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run40.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a1326032))).map Grid.toRows)
private def box5617_1_gram2_run48 : Option (Grid 12) := box5617_1_gram2_run48Rows.map Grid.ofRows
private theorem box5617_1_gram2_run48_eq : (box5617_1_gram2_run40.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a1326032)) = box5617_1_gram2_run48 := by decide +kernel

private def box5617_1_gram2_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run48.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a9))).map Grid.toRows)
private def box5617_1_gram2_run56 : Option (Grid 12) := box5617_1_gram2_run56Rows.map Grid.ofRows
private theorem box5617_1_gram2_run56_eq : (box5617_1_gram2_run48.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a9)) = box5617_1_gram2_run56 := by decide +kernel

private def box5617_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run56.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297))).map Grid.toRows)
private def box5617_1_gram2_run64 : Option (Grid 12) := box5617_1_gram2_run64Rows.map Grid.ofRows
private theorem box5617_1_gram2_run64_eq : (box5617_1_gram2_run56.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297)) = box5617_1_gram2_run64 := by decide +kernel

private def box5617_1_gram2_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run64.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a13295212130))).map Grid.toRows)
private def box5617_1_gram2_run72 : Option (Grid 12) := box5617_1_gram2_run72Rows.map Grid.ofRows
private theorem box5617_1_gram2_run72_eq : (box5617_1_gram2_run64.bind (run row5617Orientation.signs 8 0x937272a9a295952121305120321051a995a73297a13295212130)) = box5617_1_gram2_run72 := by decide +kernel

private def box5617_1_gram2_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram2_run72.bind (run row5617Orientation.signs 5 0x937272a9a29595212130))).map Grid.toRows)
private def box5617_1_gram2_run80 : Option (Grid 12) := box5617_1_gram2_run80Rows.map Grid.ofRows
private theorem box5617_1_gram2_run80_eq : (box5617_1_gram2_run72.bind (run row5617Orientation.signs 5 0x937272a9a29595212130)) = box5617_1_gram2_run80 := by decide +kernel

private theorem box5617_1_gram2_run : box5617_1_gram1_left.bind (run row5617Orientation.signs 85 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a06390635062603276212130321032977263a163714376212130a39743973297) = box5617_1_gram2_run80 :=
  run_from_eq row5617Orientation.signs 8 77 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a06390635062603276212130321032977263a163714376212130a39743973297 box5617_1_gram2_run0_eq (run_from_eq row5617Orientation.signs 8 69 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a0639063506260327621213032103297 box5617_1_gram2_run8_eq (run_from_eq row5617Orientation.signs 8 61 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263 box5617_1_gram2_run16_eq (run_from_eq row5617Orientation.signs 8 53 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a25062 box5617_1_gram2_run24_eq (run_from_eq row5617Orientation.signs 8 45 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130 box5617_1_gram2_run32_eq (run_from_eq row5617Orientation.signs 8 37 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a297 box5617_1_gram2_run40_eq (run_from_eq row5617Orientation.signs 8 29 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a1326032 box5617_1_gram2_run48_eq (run_from_eq row5617Orientation.signs 8 21 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a9 box5617_1_gram2_run56_eq (run_from_eq row5617Orientation.signs 8 13 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297 box5617_1_gram2_run64_eq (run_from_eq row5617Orientation.signs 8 5 0x937272a9a295952121305120321051a995a73297a13295212130 box5617_1_gram2_run72_eq (box5617_1_gram2_run80_eq))))))))))

def box5617_1_gram2 : Tree 12 := .close 85 0x937272a9a295952121305120321051a995a73297a132952121305120321075b975a972a951a9a2973297a29595a29521729021305120321072a951a9a2973297a295906395a2a13260329521729021305120321072a951a9a2973297a295906395a2a132603272902130321072a9a297a2957293906395a250626032729021303210329790a5a2637263a06390635062603276212130321032977263a163714376212130a39743973297
private theorem box5617_1_gram2_checked : box5617_1_gram2.checkToFrom row5617Orientation.signs (fun _ => false) box5617_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box5617_1_gram2_run (by decide +kernel)

private def box5617_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293))).map Grid.toRows)
private def box5617_1_gram3_run0 : Option (Grid 12) := box5617_1_gram3_run0Rows.map Grid.ofRows
private theorem box5617_1_gram3_run0_eq : (box5617_1_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293)) = box5617_1_gram3_run0 := by decide +kernel

private theorem box5617_1_gram3_run : box5617_1_gram1_right.bind (run row5617Orientation.signs 4 0x32a9a2b5ba93b293) = box5617_1_gram3_run0 :=
  box5617_1_gram3_run0_eq

def box5617_1_gram3 : Tree 12 := .close 4 0x32a9a2b5ba93b293
private theorem box5617_1_gram3_checked : box5617_1_gram3.checkToFrom row5617Orientation.signs (fun _ => false) box5617_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box5617_1_gram3_run (by decide +kernel)

def box5617_1_gram1 : Tree 12 := .split 27 0x726376212130321072a9a2957263326176212130321095a77263326176212130321075b972a995a7a295213075b97143326121303210 3 9 (-128253408701526) box5617_1_gram2 box5617_1_gram3
private theorem box5617_1_gram1_checked : box5617_1_gram1.checkToFrom row5617Orientation.signs (fun _ => false) box5617_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5617_1_gram1_run box5617_1_gram1_left_eq box5617_1_gram1_right_eq box5617_1_gram2_checked box5617_1_gram3_checked

private def box5617_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram0_right.bind (run row5617Orientation.signs 8 0x8261823121303210819498323261932121303210))).map Grid.toRows)
private def box5617_1_gram4_run0 : Option (Grid 12) := box5617_1_gram4_run0Rows.map Grid.ofRows
private theorem box5617_1_gram4_run0_eq : (box5617_1_gram0_right.bind (run row5617Orientation.signs 8 0x8261823121303210819498323261932121303210)) = box5617_1_gram4_run0 := by decide +kernel

private def box5617_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5617_1_gram4_run0.bind (run row5617Orientation.signs 2 0x82618231))).map Grid.toRows)
private def box5617_1_gram4_run8 : Option (Grid 12) := box5617_1_gram4_run8Rows.map Grid.ofRows
private theorem box5617_1_gram4_run8_eq : (box5617_1_gram4_run0.bind (run row5617Orientation.signs 2 0x82618231)) = box5617_1_gram4_run8 := by decide +kernel

private theorem box5617_1_gram4_run : box5617_1_gram0_right.bind (run row5617Orientation.signs 10 0x8261823121303210819498323261932121303210) = box5617_1_gram4_run8 :=
  run_from_eq row5617Orientation.signs 8 2 0x8261823121303210819498323261932121303210 box5617_1_gram4_run0_eq (box5617_1_gram4_run8_eq)

def box5617_1_gram4 : Tree 12 := .close 10 0x8261823121303210819498323261932121303210
private theorem box5617_1_gram4_checked : box5617_1_gram4.checkToFrom row5617Orientation.signs (fun _ => false) box5617_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box5617_1_gram4_run (by decide +kernel)

def box5617_1_gram0 : Tree 12 := .split 17 0x326172302130a1203210a063603232612130321093b7b387a0734371326121303210 1 9 (109973667137872) box5617_1_gram1 box5617_1_gram4
private theorem box5617_1_gram0_checked : box5617_1_gram0.checkToFrom row5617Orientation.signs (fun _ => false) box5617_1_start = true :=
  Tree.checkToFrom_split_eq box5617_1_gram0_run box5617_1_gram0_left_eq box5617_1_gram0_right_eq box5617_1_gram1_checked box5617_1_gram4_checked

def box5617_1 : CoherenceTree 12 := .box box5617_1_gram0

theorem box5617_1_checked : box5617_1.withAngles row5617Pattern row5617Orientation.signs row5617Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5617Pattern) (s := row5617Orientation.signs) (cuts := row5617Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box5617_1_gram0)
    box5617_1_start_eq box5617_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
