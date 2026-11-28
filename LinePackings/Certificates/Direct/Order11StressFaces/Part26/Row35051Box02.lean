module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box35051_2_start : Option (Grid 11) := box35051_2_startRows.map Grid.ofRows
private theorem box35051_2_start_eq : (some (angleStart row35051Pattern row35051Cuts (195077464062342, 195507329128337))) = box35051_2_start := by decide +kernel

private def box35051_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_start.bind (run row35051Orientation.signs 8 0x32105263213032102130321095636153914021303210))).map Grid.toRows)
private def box35051_2_gram0_run0 : Option (Grid 11) := box35051_2_gram0_run0Rows.map Grid.ofRows
private theorem box35051_2_gram0_run0_eq : (box35051_2_start.bind (run row35051Orientation.signs 8 0x32105263213032102130321095636153914021303210)) = box35051_2_gram0_run0 := by decide +kernel

private def box35051_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram0_run0.bind (run row35051Orientation.signs 3 0x321052632130))).map Grid.toRows)
private def box35051_2_gram0_run8 : Option (Grid 11) := box35051_2_gram0_run8Rows.map Grid.ofRows
private theorem box35051_2_gram0_run8_eq : (box35051_2_gram0_run0.bind (run row35051Orientation.signs 3 0x321052632130)) = box35051_2_gram0_run8 := by decide +kernel

private theorem box35051_2_gram0_run : box35051_2_start.bind (run row35051Orientation.signs 11 0x32105263213032102130321095636153914021303210) = box35051_2_gram0_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x32105263213032102130321095636153914021303210 box35051_2_gram0_run0_eq (box35051_2_gram0_run8_eq)

private def box35051_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_run8 0 0 5 9 (-100878046623140) false).map Grid.toRows)
private def box35051_2_gram0_left : Option (Grid 11) := box35051_2_gram0_leftRows.map Grid.ofRows
private theorem box35051_2_gram0_left_eq : splitChild? row35051Orientation.signs box35051_2_gram0_run8 0 0 5 9 (-100878046623140) false = box35051_2_gram0_left := by decide +kernel

private def box35051_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_run8 0 0 5 9 (-100878046623140) true).map Grid.toRows)
private def box35051_2_gram0_right : Option (Grid 11) := box35051_2_gram0_rightRows.map Grid.ofRows
private theorem box35051_2_gram0_right_eq : splitChild? row35051Orientation.signs box35051_2_gram0_run8 0 0 5 9 (-100878046623140) true = box35051_2_gram0_right := by decide +kernel

private theorem box35051_2_gram1_run : box35051_2_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_2_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_2_gram0_left

private def box35051_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_left 0 0 1 9 (88416756785926) false).map Grid.toRows)
private def box35051_2_gram1_left : Option (Grid 11) := box35051_2_gram1_leftRows.map Grid.ofRows
private theorem box35051_2_gram1_left_eq : splitChild? row35051Orientation.signs box35051_2_gram0_left 0 0 1 9 (88416756785926) false = box35051_2_gram1_left := by decide +kernel

private def box35051_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_left 0 0 1 9 (88416756785926) true).map Grid.toRows)
private def box35051_2_gram1_right : Option (Grid 11) := box35051_2_gram1_rightRows.map Grid.ofRows
private theorem box35051_2_gram1_right_eq : splitChild? row35051Orientation.signs box35051_2_gram0_left 0 0 1 9 (88416756785926) true = box35051_2_gram1_right := by decide +kernel

private def box35051_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram1_left.bind (run row35051Orientation.signs 2 0x85314391))).map Grid.toRows)
private def box35051_2_gram2_run0 : Option (Grid 11) := box35051_2_gram2_run0Rows.map Grid.ofRows
private theorem box35051_2_gram2_run0_eq : (box35051_2_gram1_left.bind (run row35051Orientation.signs 2 0x85314391)) = box35051_2_gram2_run0 := by decide +kernel

private theorem box35051_2_gram2_run : box35051_2_gram1_left.bind (run row35051Orientation.signs 2 0x85314391) = box35051_2_gram2_run0 :=
  box35051_2_gram2_run0_eq

private def box35051_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram2_run0 0 0 5 9 (-148192687875739) false).map Grid.toRows)
private def box35051_2_gram2_left : Option (Grid 11) := box35051_2_gram2_leftRows.map Grid.ofRows
private theorem box35051_2_gram2_left_eq : splitChild? row35051Orientation.signs box35051_2_gram2_run0 0 0 5 9 (-148192687875739) false = box35051_2_gram2_left := by decide +kernel

private def box35051_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram2_run0 0 0 5 9 (-148192687875739) true).map Grid.toRows)
private def box35051_2_gram2_right : Option (Grid 11) := box35051_2_gram2_rightRows.map Grid.ofRows
private theorem box35051_2_gram2_right_eq : splitChild? row35051Orientation.signs box35051_2_gram2_run0 0 0 5 9 (-148192687875739) true = box35051_2_gram2_right := by decide +kernel

private def box35051_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram2_left.bind (run row35051Orientation.signs 8 0x4321213032102184325482a742a7a263a653a4535490a398a98350415490a398a965))).map Grid.toRows)
private def box35051_2_gram3_run0 : Option (Grid 11) := box35051_2_gram3_run0Rows.map Grid.ofRows
private theorem box35051_2_gram3_run0_eq : (box35051_2_gram2_left.bind (run row35051Orientation.signs 8 0x4321213032102184325482a742a7a263a653a4535490a398a98350415490a398a965)) = box35051_2_gram3_run0 := by decide +kernel

private def box35051_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram3_run0.bind (run row35051Orientation.signs 8 0x4321213032102184325482a742a7a263a653))).map Grid.toRows)
private def box35051_2_gram3_run8 : Option (Grid 11) := box35051_2_gram3_run8Rows.map Grid.ofRows
private theorem box35051_2_gram3_run8_eq : (box35051_2_gram3_run0.bind (run row35051Orientation.signs 8 0x4321213032102184325482a742a7a263a653)) = box35051_2_gram3_run8 := by decide +kernel

private def box35051_2_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram3_run8.bind (run row35051Orientation.signs 1 0x4321))).map Grid.toRows)
private def box35051_2_gram3_run16 : Option (Grid 11) := box35051_2_gram3_run16Rows.map Grid.ofRows
private theorem box35051_2_gram3_run16_eq : (box35051_2_gram3_run8.bind (run row35051Orientation.signs 1 0x4321)) = box35051_2_gram3_run16 := by decide +kernel

private theorem box35051_2_gram3_run : box35051_2_gram2_left.bind (run row35051Orientation.signs 17 0x4321213032102184325482a742a7a263a653a4535490a398a98350415490a398a965) = box35051_2_gram3_run16 :=
  run_from_eq row35051Orientation.signs 8 9 0x4321213032102184325482a742a7a263a653a4535490a398a98350415490a398a965 box35051_2_gram3_run0_eq (run_from_eq row35051Orientation.signs 8 1 0x4321213032102184325482a742a7a263a653 box35051_2_gram3_run8_eq (box35051_2_gram3_run16_eq))

def box35051_2_gram3 : Tree 11 := .close 17 0x4321213032102184325482a742a7a263a653a4535490a398a98350415490a398a965
private theorem box35051_2_gram3_checked : box35051_2_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram3_run (by decide +kernel)

private def box35051_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593))).map Grid.toRows)
private def box35051_2_gram4_run0 : Option (Grid 11) := box35051_2_gram4_run0Rows.map Grid.ofRows
private theorem box35051_2_gram4_run0_eq : (box35051_2_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593)) = box35051_2_gram4_run0 := by decide +kernel

private theorem box35051_2_gram4_run : box35051_2_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593) = box35051_2_gram4_run0 :=
  box35051_2_gram4_run0_eq

private def box35051_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram4_run0 0 0 1 9 (55894438840610) false).map Grid.toRows)
private def box35051_2_gram4_left : Option (Grid 11) := box35051_2_gram4_leftRows.map Grid.ofRows
private theorem box35051_2_gram4_left_eq : splitChild? row35051Orientation.signs box35051_2_gram4_run0 0 0 1 9 (55894438840610) false = box35051_2_gram4_left := by decide +kernel

private def box35051_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram4_run0 0 0 1 9 (55894438840610) true).map Grid.toRows)
private def box35051_2_gram4_right : Option (Grid 11) := box35051_2_gram4_rightRows.map Grid.ofRows
private theorem box35051_2_gram4_right_eq : splitChild? row35051Orientation.signs box35051_2_gram4_run0 0 0 1 9 (55894438840610) true = box35051_2_gram4_right := by decide +kernel

private def box35051_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram4_left.bind (run row35051Orientation.signs 8 0x90838491809140319184819384914391))).map Grid.toRows)
private def box35051_2_gram5_run0 : Option (Grid 11) := box35051_2_gram5_run0Rows.map Grid.ofRows
private theorem box35051_2_gram5_run0_eq : (box35051_2_gram4_left.bind (run row35051Orientation.signs 8 0x90838491809140319184819384914391)) = box35051_2_gram5_run0 := by decide +kernel

private theorem box35051_2_gram5_run : box35051_2_gram4_left.bind (run row35051Orientation.signs 8 0x90838491809140319184819384914391) = box35051_2_gram5_run0 :=
  box35051_2_gram5_run0_eq

private def box35051_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram5_run0 0 0 5 9 (-124535367249440) false).map Grid.toRows)
private def box35051_2_gram5_left : Option (Grid 11) := box35051_2_gram5_leftRows.map Grid.ofRows
private theorem box35051_2_gram5_left_eq : splitChild? row35051Orientation.signs box35051_2_gram5_run0 0 0 5 9 (-124535367249440) false = box35051_2_gram5_left := by decide +kernel

private def box35051_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram5_run0 0 0 5 9 (-124535367249440) true).map Grid.toRows)
private def box35051_2_gram5_right : Option (Grid 11) := box35051_2_gram5_rightRows.map Grid.ofRows
private theorem box35051_2_gram5_right_eq : splitChild? row35051Orientation.signs box35051_2_gram5_run0 0 0 5 9 (-124535367249440) true = box35051_2_gram5_right := by decide +kernel

private def box35051_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram5_left.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041a386a6958695a9859083859154918091))).map Grid.toRows)
private def box35051_2_gram6_run0 : Option (Grid 11) := box35051_2_gram6_run0Rows.map Grid.ofRows
private theorem box35051_2_gram6_run0_eq : (box35051_2_gram5_left.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041a386a6958695a9859083859154918091)) = box35051_2_gram6_run0 := by decide +kernel

private def box35051_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram6_run0.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041))).map Grid.toRows)
private def box35051_2_gram6_run8 : Option (Grid 11) := box35051_2_gram6_run8Rows.map Grid.ofRows
private theorem box35051_2_gram6_run8_eq : (box35051_2_gram6_run0.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041)) = box35051_2_gram6_run8 := by decide +kernel

private def box35051_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram6_run8.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7))).map Grid.toRows)
private def box35051_2_gram6_run16 : Option (Grid 11) := box35051_2_gram6_run16Rows.map Grid.ofRows
private theorem box35051_2_gram6_run16_eq : (box35051_2_gram6_run8.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7)) = box35051_2_gram6_run16 := by decide +kernel

private def box35051_2_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram6_run16.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496))).map Grid.toRows)
private def box35051_2_gram6_run24 : Option (Grid 11) := box35051_2_gram6_run24Rows.map Grid.ofRows
private theorem box35051_2_gram6_run24_eq : (box35051_2_gram6_run16.bind (run row35051Orientation.signs 8 0x50425432509142315021216052406120321042a75496)) = box35051_2_gram6_run24 := by decide +kernel

private def box35051_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram6_run24.bind (run row35051Orientation.signs 3 0x504254325091))).map Grid.toRows)
private def box35051_2_gram6_run32 : Option (Grid 11) := box35051_2_gram6_run32Rows.map Grid.ofRows
private theorem box35051_2_gram6_run32_eq : (box35051_2_gram6_run24.bind (run row35051Orientation.signs 3 0x504254325091)) = box35051_2_gram6_run32 := by decide +kernel

private theorem box35051_2_gram6_run : box35051_2_gram5_left.bind (run row35051Orientation.signs 35 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041a386a6958695a9859083859154918091) = box35051_2_gram6_run32 :=
  run_from_eq row35051Orientation.signs 8 27 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041a386a6958695a9859083859154918091 box35051_2_gram6_run0_eq (run_from_eq row35051Orientation.signs 8 19 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041 box35051_2_gram6_run8_eq (run_from_eq row35051Orientation.signs 8 11 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7 box35051_2_gram6_run16_eq (run_from_eq row35051Orientation.signs 8 3 0x50425432509142315021216052406120321042a75496 box35051_2_gram6_run24_eq (box35051_2_gram6_run32_eq))))

def box35051_2_gram6 : Tree 11 := .close 35 0x50425432509142315021216052406120321042a75496609461842184a263a6535042642042a7a486a38690836083a263a65380915041a386a6958695a9859083859154918091
private theorem box35051_2_gram6_checked : box35051_2_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram6_run (by decide +kernel)

private def box35051_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a48192504250a695a195a985859150915490))).map Grid.toRows)
private def box35051_2_gram7_run0 : Option (Grid 11) := box35051_2_gram7_run0Rows.map Grid.ofRows
private theorem box35051_2_gram7_run0_eq : (box35051_2_gram5_right.bind (run row35051Orientation.signs 8 0x42a7a296a48192504250a695a195a985859150915490)) = box35051_2_gram7_run0 := by decide +kernel

private def box35051_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram7_run0.bind (run row35051Orientation.signs 3 0x42a7a296a481))).map Grid.toRows)
private def box35051_2_gram7_run8 : Option (Grid 11) := box35051_2_gram7_run8Rows.map Grid.ofRows
private theorem box35051_2_gram7_run8_eq : (box35051_2_gram7_run0.bind (run row35051Orientation.signs 3 0x42a7a296a481)) = box35051_2_gram7_run8 := by decide +kernel

private theorem box35051_2_gram7_run : box35051_2_gram5_right.bind (run row35051Orientation.signs 11 0x42a7a296a48192504250a695a195a985859150915490) = box35051_2_gram7_run8 :=
  run_from_eq row35051Orientation.signs 8 3 0x42a7a296a48192504250a695a195a985859150915490 box35051_2_gram7_run0_eq (box35051_2_gram7_run8_eq)

def box35051_2_gram7 : Tree 11 := .close 11 0x42a7a296a48192504250a695a195a985859150915490
private theorem box35051_2_gram7_checked : box35051_2_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram7_run (by decide +kernel)

def box35051_2_gram5 : Tree 11 := .split 8 0x90838491809140319184819384914391 5 9 (-124535367249440) box35051_2_gram6 box35051_2_gram7
private theorem box35051_2_gram5_checked : box35051_2_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram5_run box35051_2_gram5_left_eq box35051_2_gram5_right_eq box35051_2_gram6_checked box35051_2_gram7_checked

private def box35051_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031))).map Grid.toRows)
private def box35051_2_gram8_run0 : Option (Grid 11) := box35051_2_gram8_run0Rows.map Grid.ofRows
private theorem box35051_2_gram8_run0_eq : (box35051_2_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031)) = box35051_2_gram8_run0 := by decide +kernel

private theorem box35051_2_gram8_run : box35051_2_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031) = box35051_2_gram8_run0 :=
  box35051_2_gram8_run0_eq

private def box35051_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram8_run0 0 0 5 9 (-124535367249440) false).map Grid.toRows)
private def box35051_2_gram8_left : Option (Grid 11) := box35051_2_gram8_leftRows.map Grid.ofRows
private theorem box35051_2_gram8_left_eq : splitChild? row35051Orientation.signs box35051_2_gram8_run0 0 0 5 9 (-124535367249440) false = box35051_2_gram8_left := by decide +kernel

private def box35051_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram8_run0 0 0 5 9 (-124535367249440) true).map Grid.toRows)
private def box35051_2_gram8_right : Option (Grid 11) := box35051_2_gram8_rightRows.map Grid.ofRows
private theorem box35051_2_gram8_right_eq : splitChild? row35051Orientation.signs box35051_2_gram8_run0 0 0 5 9 (-124535367249440) true = box35051_2_gram8_right := by decide +kernel

private def box35051_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram8_left.bind (run row35051Orientation.signs 8 0xa386a263a653a386a653a386a6958695a9858593))).map Grid.toRows)
private def box35051_2_gram9_run0 : Option (Grid 11) := box35051_2_gram9_run0Rows.map Grid.ofRows
private theorem box35051_2_gram9_run0_eq : (box35051_2_gram8_left.bind (run row35051Orientation.signs 8 0xa386a263a653a386a653a386a6958695a9858593)) = box35051_2_gram9_run0 := by decide +kernel

private def box35051_2_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram9_run0.bind (run row35051Orientation.signs 2 0xa386a263))).map Grid.toRows)
private def box35051_2_gram9_run8 : Option (Grid 11) := box35051_2_gram9_run8Rows.map Grid.ofRows
private theorem box35051_2_gram9_run8_eq : (box35051_2_gram9_run0.bind (run row35051Orientation.signs 2 0xa386a263)) = box35051_2_gram9_run8 := by decide +kernel

private theorem box35051_2_gram9_run : box35051_2_gram8_left.bind (run row35051Orientation.signs 10 0xa386a263a653a386a653a386a6958695a9858593) = box35051_2_gram9_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0xa386a263a653a386a653a386a6958695a9858593 box35051_2_gram9_run0_eq (box35051_2_gram9_run8_eq)

private def box35051_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram9_run8 0 0 1 9 (72155597813268) false).map Grid.toRows)
private def box35051_2_gram9_left : Option (Grid 11) := box35051_2_gram9_leftRows.map Grid.ofRows
private theorem box35051_2_gram9_left_eq : splitChild? row35051Orientation.signs box35051_2_gram9_run8 0 0 1 9 (72155597813268) false = box35051_2_gram9_left := by decide +kernel

private def box35051_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram9_run8 0 0 1 9 (72155597813268) true).map Grid.toRows)
private def box35051_2_gram9_right : Option (Grid 11) := box35051_2_gram9_rightRows.map Grid.ofRows
private theorem box35051_2_gram9_right_eq : splitChild? row35051Orientation.signs box35051_2_gram9_run8 0 0 1 9 (72155597813268) true = box35051_2_gram9_right := by decide +kernel

private def box35051_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram9_left.bind (run row35051Orientation.signs 8 0x52435462435253426490329092405240642042a76083a4534253549143918091509140919031))).map Grid.toRows)
private def box35051_2_gram10_run0 : Option (Grid 11) := box35051_2_gram10_run0Rows.map Grid.ofRows
private theorem box35051_2_gram10_run0_eq : (box35051_2_gram9_left.bind (run row35051Orientation.signs 8 0x52435462435253426490329092405240642042a76083a4534253549143918091509140919031)) = box35051_2_gram10_run0 := by decide +kernel

private def box35051_2_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram10_run0.bind (run row35051Orientation.signs 8 0x52435462435253426490329092405240642042a76083))).map Grid.toRows)
private def box35051_2_gram10_run8 : Option (Grid 11) := box35051_2_gram10_run8Rows.map Grid.ofRows
private theorem box35051_2_gram10_run8_eq : (box35051_2_gram10_run0.bind (run row35051Orientation.signs 8 0x52435462435253426490329092405240642042a76083)) = box35051_2_gram10_run8 := by decide +kernel

private def box35051_2_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram10_run8.bind (run row35051Orientation.signs 3 0x524354624352))).map Grid.toRows)
private def box35051_2_gram10_run16 : Option (Grid 11) := box35051_2_gram10_run16Rows.map Grid.ofRows
private theorem box35051_2_gram10_run16_eq : (box35051_2_gram10_run8.bind (run row35051Orientation.signs 3 0x524354624352)) = box35051_2_gram10_run16 := by decide +kernel

private theorem box35051_2_gram10_run : box35051_2_gram9_left.bind (run row35051Orientation.signs 19 0x52435462435253426490329092405240642042a76083a4534253549143918091509140919031) = box35051_2_gram10_run16 :=
  run_from_eq row35051Orientation.signs 8 11 0x52435462435253426490329092405240642042a76083a4534253549143918091509140919031 box35051_2_gram10_run0_eq (run_from_eq row35051Orientation.signs 8 3 0x52435462435253426490329092405240642042a76083 box35051_2_gram10_run8_eq (box35051_2_gram10_run16_eq))

def box35051_2_gram10 : Tree 11 := .close 19 0x52435462435253426490329092405240642042a76083a4534253549143918091509140919031
private theorem box35051_2_gram10_checked : box35051_2_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram10_run (by decide +kernel)

private def box35051_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram9_right.bind (run row35051Orientation.signs 8 0x4321216032406140642042a76094a45364534253549143919031))).map Grid.toRows)
private def box35051_2_gram11_run0 : Option (Grid 11) := box35051_2_gram11_run0Rows.map Grid.ofRows
private theorem box35051_2_gram11_run0_eq : (box35051_2_gram9_right.bind (run row35051Orientation.signs 8 0x4321216032406140642042a76094a45364534253549143919031)) = box35051_2_gram11_run0 := by decide +kernel

private def box35051_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram11_run0.bind (run row35051Orientation.signs 5 0x43212160324061406420))).map Grid.toRows)
private def box35051_2_gram11_run8 : Option (Grid 11) := box35051_2_gram11_run8Rows.map Grid.ofRows
private theorem box35051_2_gram11_run8_eq : (box35051_2_gram11_run0.bind (run row35051Orientation.signs 5 0x43212160324061406420)) = box35051_2_gram11_run8 := by decide +kernel

private theorem box35051_2_gram11_run : box35051_2_gram9_right.bind (run row35051Orientation.signs 13 0x4321216032406140642042a76094a45364534253549143919031) = box35051_2_gram11_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x4321216032406140642042a76094a45364534253549143919031 box35051_2_gram11_run0_eq (box35051_2_gram11_run8_eq)

def box35051_2_gram11 : Tree 11 := .close 13 0x4321216032406140642042a76094a45364534253549143919031
private theorem box35051_2_gram11_checked : box35051_2_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram11_run (by decide +kernel)

def box35051_2_gram9 : Tree 11 := .split 10 0xa386a263a653a386a653a386a6958695a9858593 1 9 (72155597813268) box35051_2_gram10 box35051_2_gram11
private theorem box35051_2_gram9_checked : box35051_2_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram9_run box35051_2_gram9_left_eq box35051_2_gram9_right_eq box35051_2_gram10_checked box35051_2_gram11_checked

private def box35051_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram8_right.bind (run row35051Orientation.signs 7 0xa263a490a386a6958695a9858593))).map Grid.toRows)
private def box35051_2_gram12_run0 : Option (Grid 11) := box35051_2_gram12_run0Rows.map Grid.ofRows
private theorem box35051_2_gram12_run0_eq : (box35051_2_gram8_right.bind (run row35051Orientation.signs 7 0xa263a490a386a6958695a9858593)) = box35051_2_gram12_run0 := by decide +kernel

private theorem box35051_2_gram12_run : box35051_2_gram8_right.bind (run row35051Orientation.signs 7 0xa263a490a386a6958695a9858593) = box35051_2_gram12_run0 :=
  box35051_2_gram12_run0_eq

private def box35051_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram12_run0 0 0 1 9 (72155597813268) false).map Grid.toRows)
private def box35051_2_gram12_left : Option (Grid 11) := box35051_2_gram12_leftRows.map Grid.ofRows
private theorem box35051_2_gram12_left_eq : splitChild? row35051Orientation.signs box35051_2_gram12_run0 0 0 1 9 (72155597813268) false = box35051_2_gram12_left := by decide +kernel

private def box35051_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram12_run0 0 0 1 9 (72155597813268) true).map Grid.toRows)
private def box35051_2_gram12_right : Option (Grid 11) := box35051_2_gram12_rightRows.map Grid.ofRows
private theorem box35051_2_gram12_right_eq : splitChild? row35051Orientation.signs box35051_2_gram12_run0 0 0 1 9 (72155597813268) true = box35051_2_gram12_right := by decide +kernel

private def box35051_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram12_left.bind (run row35051Orientation.signs 8 0x542042a7a48584935493a2635263a65385915491539143915091))).map Grid.toRows)
private def box35051_2_gram13_run0 : Option (Grid 11) := box35051_2_gram13_run0Rows.map Grid.ofRows
private theorem box35051_2_gram13_run0_eq : (box35051_2_gram12_left.bind (run row35051Orientation.signs 8 0x542042a7a48584935493a2635263a65385915491539143915091)) = box35051_2_gram13_run0 := by decide +kernel

private def box35051_2_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram13_run0.bind (run row35051Orientation.signs 5 0x542042a7a48584935493))).map Grid.toRows)
private def box35051_2_gram13_run8 : Option (Grid 11) := box35051_2_gram13_run8Rows.map Grid.ofRows
private theorem box35051_2_gram13_run8_eq : (box35051_2_gram13_run0.bind (run row35051Orientation.signs 5 0x542042a7a48584935493)) = box35051_2_gram13_run8 := by decide +kernel

private theorem box35051_2_gram13_run : box35051_2_gram12_left.bind (run row35051Orientation.signs 13 0x542042a7a48584935493a2635263a65385915491539143915091) = box35051_2_gram13_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a48584935493a2635263a65385915491539143915091 box35051_2_gram13_run0_eq (box35051_2_gram13_run8_eq)

def box35051_2_gram13 : Tree 11 := .close 13 0x542042a7a48584935493a2635263a65385915491539143915091
private theorem box35051_2_gram13_checked : box35051_2_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram13_run (by decide +kernel)

private def box35051_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram12_right.bind (run row35051Orientation.signs 8 0x3120219492643254425354816490642042a7a4856094849354938193645392534253859154915391439140919031))).map Grid.toRows)
private def box35051_2_gram14_run0 : Option (Grid 11) := box35051_2_gram14_run0Rows.map Grid.ofRows
private theorem box35051_2_gram14_run0_eq : (box35051_2_gram12_right.bind (run row35051Orientation.signs 8 0x3120219492643254425354816490642042a7a4856094849354938193645392534253859154915391439140919031)) = box35051_2_gram14_run0 := by decide +kernel

private def box35051_2_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram14_run0.bind (run row35051Orientation.signs 8 0x3120219492643254425354816490642042a7a48560948493549381936453))).map Grid.toRows)
private def box35051_2_gram14_run8 : Option (Grid 11) := box35051_2_gram14_run8Rows.map Grid.ofRows
private theorem box35051_2_gram14_run8_eq : (box35051_2_gram14_run0.bind (run row35051Orientation.signs 8 0x3120219492643254425354816490642042a7a48560948493549381936453)) = box35051_2_gram14_run8 := by decide +kernel

private def box35051_2_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram14_run8.bind (run row35051Orientation.signs 7 0x3120219492643254425354816490))).map Grid.toRows)
private def box35051_2_gram14_run16 : Option (Grid 11) := box35051_2_gram14_run16Rows.map Grid.ofRows
private theorem box35051_2_gram14_run16_eq : (box35051_2_gram14_run8.bind (run row35051Orientation.signs 7 0x3120219492643254425354816490)) = box35051_2_gram14_run16 := by decide +kernel

private theorem box35051_2_gram14_run : box35051_2_gram12_right.bind (run row35051Orientation.signs 23 0x3120219492643254425354816490642042a7a4856094849354938193645392534253859154915391439140919031) = box35051_2_gram14_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x3120219492643254425354816490642042a7a4856094849354938193645392534253859154915391439140919031 box35051_2_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x3120219492643254425354816490642042a7a48560948493549381936453 box35051_2_gram14_run8_eq (box35051_2_gram14_run16_eq))

def box35051_2_gram14 : Tree 11 := .close 23 0x3120219492643254425354816490642042a7a4856094849354938193645392534253859154915391439140919031
private theorem box35051_2_gram14_checked : box35051_2_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram14_run (by decide +kernel)

def box35051_2_gram12 : Tree 11 := .split 7 0xa263a490a386a6958695a9858593 1 9 (72155597813268) box35051_2_gram13 box35051_2_gram14
private theorem box35051_2_gram12_checked : box35051_2_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram12_run box35051_2_gram12_left_eq box35051_2_gram12_right_eq box35051_2_gram13_checked box35051_2_gram14_checked

def box35051_2_gram8 : Tree 11 := .split 4 0x4031819343919031 5 9 (-124535367249440) box35051_2_gram9 box35051_2_gram12
private theorem box35051_2_gram8_checked : box35051_2_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram8_run box35051_2_gram8_left_eq box35051_2_gram8_right_eq box35051_2_gram9_checked box35051_2_gram12_checked

def box35051_2_gram4 : Tree 11 := .split 2 0xa3988593 1 9 (55894438840610) box35051_2_gram5 box35051_2_gram8
private theorem box35051_2_gram4_checked : box35051_2_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram4_run box35051_2_gram4_left_eq box35051_2_gram4_right_eq box35051_2_gram5_checked box35051_2_gram8_checked

def box35051_2_gram2 : Tree 11 := .split 2 0x85314391 5 9 (-148192687875739) box35051_2_gram3 box35051_2_gram4
private theorem box35051_2_gram2_checked : box35051_2_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram2_run box35051_2_gram2_left_eq box35051_2_gram2_right_eq box35051_2_gram3_checked box35051_2_gram4_checked

private theorem box35051_2_gram15_run : box35051_2_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_2_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_2_gram1_right

private def box35051_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram1_right 0 0 5 9 (-137477435040174) false).map Grid.toRows)
private def box35051_2_gram15_left : Option (Grid 11) := box35051_2_gram15_leftRows.map Grid.ofRows
private theorem box35051_2_gram15_left_eq : splitChild? row35051Orientation.signs box35051_2_gram1_right 0 0 5 9 (-137477435040174) false = box35051_2_gram15_left := by decide +kernel

private def box35051_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram1_right 0 0 5 9 (-137477435040174) true).map Grid.toRows)
private def box35051_2_gram15_right : Option (Grid 11) := box35051_2_gram15_rightRows.map Grid.ofRows
private theorem box35051_2_gram15_right_eq : splitChild? row35051Orientation.signs box35051_2_gram1_right 0 0 5 9 (-137477435040174) true = box35051_2_gram15_right := by decide +kernel

private def box35051_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram15_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_2_gram16_run0 : Option (Grid 11) := box35051_2_gram16_run0Rows.map Grid.ofRows
private theorem box35051_2_gram16_run0_eq : (box35051_2_gram15_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_2_gram16_run0 := by decide +kernel

private theorem box35051_2_gram16_run : box35051_2_gram15_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_2_gram16_run0 :=
  box35051_2_gram16_run0_eq

def box35051_2_gram16 : Tree 11 := .close 1 0x9051
private theorem box35051_2_gram16_checked : box35051_2_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram16_run (by decide +kernel)

private def box35051_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram15_right.bind (run row35051Orientation.signs 5 0xa398a6958695a9858593))).map Grid.toRows)
private def box35051_2_gram17_run0 : Option (Grid 11) := box35051_2_gram17_run0Rows.map Grid.ofRows
private theorem box35051_2_gram17_run0_eq : (box35051_2_gram15_right.bind (run row35051Orientation.signs 5 0xa398a6958695a9858593)) = box35051_2_gram17_run0 := by decide +kernel

private theorem box35051_2_gram17_run : box35051_2_gram15_right.bind (run row35051Orientation.signs 5 0xa398a6958695a9858593) = box35051_2_gram17_run0 :=
  box35051_2_gram17_run0_eq

private def box35051_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram17_run0 0 0 1 9 (120939074731241) false).map Grid.toRows)
private def box35051_2_gram17_left : Option (Grid 11) := box35051_2_gram17_leftRows.map Grid.ofRows
private theorem box35051_2_gram17_left_eq : splitChild? row35051Orientation.signs box35051_2_gram17_run0 0 0 1 9 (120939074731241) false = box35051_2_gram17_left := by decide +kernel

private def box35051_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram17_run0 0 0 1 9 (120939074731241) true).map Grid.toRows)
private def box35051_2_gram17_right : Option (Grid 11) := box35051_2_gram17_rightRows.map Grid.ofRows
private theorem box35051_2_gram17_right_eq : splitChild? row35051Orientation.signs box35051_2_gram17_run0 0 0 1 9 (120939074731241) true = box35051_2_gram17_right := by decide +kernel

private def box35051_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram17_left.bind (run row35051Orientation.signs 8 0x874070626094645342535481a0518490a186809154314031619881935491439150919031))).map Grid.toRows)
private def box35051_2_gram18_run0 : Option (Grid 11) := box35051_2_gram18_run0Rows.map Grid.ofRows
private theorem box35051_2_gram18_run0_eq : (box35051_2_gram17_left.bind (run row35051Orientation.signs 8 0x874070626094645342535481a0518490a186809154314031619881935491439150919031)) = box35051_2_gram18_run0 := by decide +kernel

private def box35051_2_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram18_run0.bind (run row35051Orientation.signs 8 0x874070626094645342535481a0518490a1868091))).map Grid.toRows)
private def box35051_2_gram18_run8 : Option (Grid 11) := box35051_2_gram18_run8Rows.map Grid.ofRows
private theorem box35051_2_gram18_run8_eq : (box35051_2_gram18_run0.bind (run row35051Orientation.signs 8 0x874070626094645342535481a0518490a1868091)) = box35051_2_gram18_run8 := by decide +kernel

private def box35051_2_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram18_run8.bind (run row35051Orientation.signs 2 0x87407062))).map Grid.toRows)
private def box35051_2_gram18_run16 : Option (Grid 11) := box35051_2_gram18_run16Rows.map Grid.ofRows
private theorem box35051_2_gram18_run16_eq : (box35051_2_gram18_run8.bind (run row35051Orientation.signs 2 0x87407062)) = box35051_2_gram18_run16 := by decide +kernel

private theorem box35051_2_gram18_run : box35051_2_gram17_left.bind (run row35051Orientation.signs 18 0x874070626094645342535481a0518490a186809154314031619881935491439150919031) = box35051_2_gram18_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x874070626094645342535481a0518490a186809154314031619881935491439150919031 box35051_2_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x874070626094645342535481a0518490a1868091 box35051_2_gram18_run8_eq (box35051_2_gram18_run16_eq))

private def box35051_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram18_run16 0 0 5 9 (-119177740831657) false).map Grid.toRows)
private def box35051_2_gram18_left : Option (Grid 11) := box35051_2_gram18_leftRows.map Grid.ofRows
private theorem box35051_2_gram18_left_eq : splitChild? row35051Orientation.signs box35051_2_gram18_run16 0 0 5 9 (-119177740831657) false = box35051_2_gram18_left := by decide +kernel

private def box35051_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram18_run16 0 0 5 9 (-119177740831657) true).map Grid.toRows)
private def box35051_2_gram18_right : Option (Grid 11) := box35051_2_gram18_rightRows.map Grid.ofRows
private theorem box35051_2_gram18_right_eq : splitChild? row35051Orientation.signs box35051_2_gram18_run16 0 0 5 9 (-119177740831657) true = box35051_2_gram18_right := by decide +kernel

private def box35051_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram18_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a453a386a6958695a98542535491))).map Grid.toRows)
private def box35051_2_gram19_run0 : Option (Grid 11) := box35051_2_gram19_run0Rows.map Grid.ofRows
private theorem box35051_2_gram19_run0_eq : (box35051_2_gram18_left.bind (run row35051Orientation.signs 8 0x42a7a263a653a453a386a6958695a98542535491)) = box35051_2_gram19_run0 := by decide +kernel

private def box35051_2_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram19_run0.bind (run row35051Orientation.signs 2 0x42a7a263))).map Grid.toRows)
private def box35051_2_gram19_run8 : Option (Grid 11) := box35051_2_gram19_run8Rows.map Grid.ofRows
private theorem box35051_2_gram19_run8_eq : (box35051_2_gram19_run0.bind (run row35051Orientation.signs 2 0x42a7a263)) = box35051_2_gram19_run8 := by decide +kernel

private theorem box35051_2_gram19_run : box35051_2_gram18_left.bind (run row35051Orientation.signs 10 0x42a7a263a653a453a386a6958695a98542535491) = box35051_2_gram19_run8 :=
  run_from_eq row35051Orientation.signs 8 2 0x42a7a263a653a453a386a6958695a98542535491 box35051_2_gram19_run0_eq (box35051_2_gram19_run8_eq)

def box35051_2_gram19 : Tree 11 := .close 10 0x42a7a263a653a453a386a6958695a98542535491
private theorem box35051_2_gram19_checked : box35051_2_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram19_run (by decide +kernel)

private def box35051_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram18_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a253a490a386a6958695a095a9858593))).map Grid.toRows)
private def box35051_2_gram20_run0 : Option (Grid 11) := box35051_2_gram20_run0Rows.map Grid.ofRows
private theorem box35051_2_gram20_run0_eq : (box35051_2_gram18_right.bind (run row35051Orientation.signs 8 0x32808240324082a742a7a253a490a386a6958695a095a9858593)) = box35051_2_gram20_run0 := by decide +kernel

private def box35051_2_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram20_run0.bind (run row35051Orientation.signs 5 0x32808240324082a742a7))).map Grid.toRows)
private def box35051_2_gram20_run8 : Option (Grid 11) := box35051_2_gram20_run8Rows.map Grid.ofRows
private theorem box35051_2_gram20_run8_eq : (box35051_2_gram20_run0.bind (run row35051Orientation.signs 5 0x32808240324082a742a7)) = box35051_2_gram20_run8 := by decide +kernel

private theorem box35051_2_gram20_run : box35051_2_gram18_right.bind (run row35051Orientation.signs 13 0x32808240324082a742a7a253a490a386a6958695a095a9858593) = box35051_2_gram20_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x32808240324082a742a7a253a490a386a6958695a095a9858593 box35051_2_gram20_run0_eq (box35051_2_gram20_run8_eq)

def box35051_2_gram20 : Tree 11 := .close 13 0x32808240324082a742a7a253a490a386a6958695a095a9858593
private theorem box35051_2_gram20_checked : box35051_2_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram20_run (by decide +kernel)

def box35051_2_gram18 : Tree 11 := .split 18 0x874070626094645342535481a0518490a186809154314031619881935491439150919031 5 9 (-119177740831657) box35051_2_gram19 box35051_2_gram20
private theorem box35051_2_gram18_checked : box35051_2_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram18_run box35051_2_gram18_left_eq box35051_2_gram18_right_eq box35051_2_gram19_checked box35051_2_gram20_checked

private def box35051_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram17_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_2_gram21_run0 : Option (Grid 11) := box35051_2_gram21_run0Rows.map Grid.ofRows
private theorem box35051_2_gram21_run0_eq : (box35051_2_gram17_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_2_gram21_run0 := by decide +kernel

private theorem box35051_2_gram21_run : box35051_2_gram17_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_2_gram21_run0 :=
  box35051_2_gram21_run0_eq

def box35051_2_gram21 : Tree 11 := .close 1 0x9051
private theorem box35051_2_gram21_checked : box35051_2_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram21_run (by decide +kernel)

def box35051_2_gram17 : Tree 11 := .split 5 0xa398a6958695a9858593 1 9 (120939074731241) box35051_2_gram18 box35051_2_gram21
private theorem box35051_2_gram17_checked : box35051_2_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram17_run box35051_2_gram17_left_eq box35051_2_gram17_right_eq box35051_2_gram18_checked box35051_2_gram21_checked

def box35051_2_gram15 : Tree 11 := .split 0 0x0 5 9 (-137477435040174) box35051_2_gram16 box35051_2_gram17
private theorem box35051_2_gram15_checked : box35051_2_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram15_run box35051_2_gram15_left_eq box35051_2_gram15_right_eq box35051_2_gram16_checked box35051_2_gram17_checked

def box35051_2_gram1 : Tree 11 := .split 0 0x0 1 9 (88416756785926) box35051_2_gram2 box35051_2_gram15
private theorem box35051_2_gram1_checked : box35051_2_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram1_run box35051_2_gram1_left_eq box35051_2_gram1_right_eq box35051_2_gram2_checked box35051_2_gram15_checked

private theorem box35051_2_gram22_run : box35051_2_gram0_right.bind (run row35051Orientation.signs 0 0x0) = box35051_2_gram0_right :=
  run_from_zero row35051Orientation.signs 0 box35051_2_gram0_right

private def box35051_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_right 0 0 1 9 (109439725011816) false).map Grid.toRows)
private def box35051_2_gram22_left : Option (Grid 11) := box35051_2_gram22_leftRows.map Grid.ofRows
private theorem box35051_2_gram22_left_eq : splitChild? row35051Orientation.signs box35051_2_gram0_right 0 0 1 9 (109439725011816) false = box35051_2_gram22_left := by decide +kernel

private def box35051_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram0_right 0 0 1 9 (109439725011816) true).map Grid.toRows)
private def box35051_2_gram22_right : Option (Grid 11) := box35051_2_gram22_rightRows.map Grid.ofRows
private theorem box35051_2_gram22_right_eq : splitChild? row35051Orientation.signs box35051_2_gram0_right 0 0 1 9 (109439725011816) true = box35051_2_gram22_right := by decide +kernel

private theorem box35051_2_gram23_run : box35051_2_gram22_left.bind (run row35051Orientation.signs 0 0x0) = box35051_2_gram22_left :=
  run_from_zero row35051Orientation.signs 0 box35051_2_gram22_left

private def box35051_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram22_left 0 0 5 9 (-53563405370542) false).map Grid.toRows)
private def box35051_2_gram23_left : Option (Grid 11) := box35051_2_gram23_leftRows.map Grid.ofRows
private theorem box35051_2_gram23_left_eq : splitChild? row35051Orientation.signs box35051_2_gram22_left 0 0 5 9 (-53563405370542) false = box35051_2_gram23_left := by decide +kernel

private def box35051_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram22_left 0 0 5 9 (-53563405370542) true).map Grid.toRows)
private def box35051_2_gram23_right : Option (Grid 11) := box35051_2_gram23_rightRows.map Grid.ofRows
private theorem box35051_2_gram23_right_eq : splitChild? row35051Orientation.signs box35051_2_gram22_left 0 0 5 9 (-53563405370542) true = box35051_2_gram23_right := by decide +kernel

private def box35051_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram23_left.bind (run row35051Orientation.signs 4 0xa398a395a9858593))).map Grid.toRows)
private def box35051_2_gram24_run0 : Option (Grid 11) := box35051_2_gram24_run0Rows.map Grid.ofRows
private theorem box35051_2_gram24_run0_eq : (box35051_2_gram23_left.bind (run row35051Orientation.signs 4 0xa398a395a9858593)) = box35051_2_gram24_run0 := by decide +kernel

private theorem box35051_2_gram24_run : box35051_2_gram23_left.bind (run row35051Orientation.signs 4 0xa398a395a9858593) = box35051_2_gram24_run0 :=
  box35051_2_gram24_run0_eq

private def box35051_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram24_run0 0 0 1 9 (66405922953555) false).map Grid.toRows)
private def box35051_2_gram24_left : Option (Grid 11) := box35051_2_gram24_leftRows.map Grid.ofRows
private theorem box35051_2_gram24_left_eq : splitChild? row35051Orientation.signs box35051_2_gram24_run0 0 0 1 9 (66405922953555) false = box35051_2_gram24_left := by decide +kernel

private def box35051_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram24_run0 0 0 1 9 (66405922953555) true).map Grid.toRows)
private def box35051_2_gram24_right : Option (Grid 11) := box35051_2_gram24_rightRows.map Grid.ofRows
private theorem box35051_2_gram24_right_eq : splitChild? row35051Orientation.signs box35051_2_gram24_run0 0 0 1 9 (66405922953555) true = box35051_2_gram24_right := by decide +kernel

private def box35051_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram24_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65353414031a49054903250a983a0834391809150919031))).map Grid.toRows)
private def box35051_2_gram25_run0 : Option (Grid 11) := box35051_2_gram25_run0Rows.map Grid.ofRows
private theorem box35051_2_gram25_run0_eq : (box35051_2_gram24_left.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65353414031a49054903250a983a0834391809150919031)) = box35051_2_gram25_run0 := by decide +kernel

private def box35051_2_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram25_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65353414031a490))).map Grid.toRows)
private def box35051_2_gram25_run8 : Option (Grid 11) := box35051_2_gram25_run8Rows.map Grid.ofRows
private theorem box35051_2_gram25_run8_eq : (box35051_2_gram25_run0.bind (run row35051Orientation.signs 8 0x542042a7a2635263a65353414031a490)) = box35051_2_gram25_run8 := by decide +kernel

private theorem box35051_2_gram25_run : box35051_2_gram24_left.bind (run row35051Orientation.signs 16 0x542042a7a2635263a65353414031a49054903250a983a0834391809150919031) = box35051_2_gram25_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0x542042a7a2635263a65353414031a49054903250a983a0834391809150919031 box35051_2_gram25_run0_eq (box35051_2_gram25_run8_eq)

def box35051_2_gram25 : Tree 11 := .close 16 0x542042a7a2635263a65353414031a49054903250a983a0834391809150919031
private theorem box35051_2_gram25_checked : box35051_2_gram25.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram25_run (by decide +kernel)

private def box35051_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram24_right.bind (run row35051Orientation.signs 5 0x40318193a08343918091))).map Grid.toRows)
private def box35051_2_gram26_run0 : Option (Grid 11) := box35051_2_gram26_run0Rows.map Grid.ofRows
private theorem box35051_2_gram26_run0_eq : (box35051_2_gram24_right.bind (run row35051Orientation.signs 5 0x40318193a08343918091)) = box35051_2_gram26_run0 := by decide +kernel

private theorem box35051_2_gram26_run : box35051_2_gram24_right.bind (run row35051Orientation.signs 5 0x40318193a08343918091) = box35051_2_gram26_run0 :=
  box35051_2_gram26_run0_eq

private def box35051_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram26_run0 0 0 5 9 (-77220725996841) false).map Grid.toRows)
private def box35051_2_gram26_left : Option (Grid 11) := box35051_2_gram26_leftRows.map Grid.ofRows
private theorem box35051_2_gram26_left_eq : splitChild? row35051Orientation.signs box35051_2_gram26_run0 0 0 5 9 (-77220725996841) false = box35051_2_gram26_left := by decide +kernel

private def box35051_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram26_run0 0 0 5 9 (-77220725996841) true).map Grid.toRows)
private def box35051_2_gram26_right : Option (Grid 11) := box35051_2_gram26_rightRows.map Grid.ofRows
private theorem box35051_2_gram26_right_eq : splitChild? row35051Orientation.signs box35051_2_gram26_run0 0 0 5 9 (-77220725996841) true = box35051_2_gram26_right := by decide +kernel

private def box35051_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram26_left.bind (run row35051Orientation.signs 8 0x43212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593))).map Grid.toRows)
private def box35051_2_gram27_run0 : Option (Grid 11) := box35051_2_gram27_run0Rows.map Grid.ofRows
private theorem box35051_2_gram27_run0_eq : (box35051_2_gram26_left.bind (run row35051Orientation.signs 8 0x43212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593)) = box35051_2_gram27_run0 := by decide +kernel

private def box35051_2_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram27_run0.bind (run row35051Orientation.signs 8 0x43212130321042a7a29621848291924042a7a263))).map Grid.toRows)
private def box35051_2_gram27_run8 : Option (Grid 11) := box35051_2_gram27_run8Rows.map Grid.ofRows
private theorem box35051_2_gram27_run8_eq : (box35051_2_gram27_run0.bind (run row35051Orientation.signs 8 0x43212130321042a7a29621848291924042a7a263)) = box35051_2_gram27_run8 := by decide +kernel

private def box35051_2_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram27_run8.bind (run row35051Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box35051_2_gram27_run16 : Option (Grid 11) := box35051_2_gram27_run16Rows.map Grid.ofRows
private theorem box35051_2_gram27_run16_eq : (box35051_2_gram27_run8.bind (run row35051Orientation.signs 2 0x43212130)) = box35051_2_gram27_run16 := by decide +kernel

private theorem box35051_2_gram27_run : box35051_2_gram26_left.bind (run row35051Orientation.signs 18 0x43212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593) = box35051_2_gram27_run16 :=
  run_from_eq row35051Orientation.signs 8 10 0x43212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593 box35051_2_gram27_run0_eq (run_from_eq row35051Orientation.signs 8 2 0x43212130321042a7a29621848291924042a7a263 box35051_2_gram27_run8_eq (box35051_2_gram27_run16_eq))

def box35051_2_gram27 : Tree 11 := .close 18 0x43212130321042a7a29621848291924042a7a263a490a3988296a6958695a095a9858593
private theorem box35051_2_gram27_checked : box35051_2_gram27.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram27_run (by decide +kernel)

private def box35051_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram26_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a6535341a49054903250a095a98585935091))).map Grid.toRows)
private def box35051_2_gram28_run0 : Option (Grid 11) := box35051_2_gram28_run0Rows.map Grid.ofRows
private theorem box35051_2_gram28_run0_eq : (box35051_2_gram26_right.bind (run row35051Orientation.signs 8 0x542042a7a2635263a6535341a49054903250a095a98585935091)) = box35051_2_gram28_run0 := by decide +kernel

private def box35051_2_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram28_run0.bind (run row35051Orientation.signs 5 0x542042a7a2635263a653))).map Grid.toRows)
private def box35051_2_gram28_run8 : Option (Grid 11) := box35051_2_gram28_run8Rows.map Grid.ofRows
private theorem box35051_2_gram28_run8_eq : (box35051_2_gram28_run0.bind (run row35051Orientation.signs 5 0x542042a7a2635263a653)) = box35051_2_gram28_run8 := by decide +kernel

private theorem box35051_2_gram28_run : box35051_2_gram26_right.bind (run row35051Orientation.signs 13 0x542042a7a2635263a6535341a49054903250a095a98585935091) = box35051_2_gram28_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a2635263a6535341a49054903250a095a98585935091 box35051_2_gram28_run0_eq (box35051_2_gram28_run8_eq)

def box35051_2_gram28 : Tree 11 := .close 13 0x542042a7a2635263a6535341a49054903250a095a98585935091
private theorem box35051_2_gram28_checked : box35051_2_gram28.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram28_run (by decide +kernel)

def box35051_2_gram26 : Tree 11 := .split 5 0x40318193a08343918091 5 9 (-77220725996841) box35051_2_gram27 box35051_2_gram28
private theorem box35051_2_gram26_checked : box35051_2_gram26.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram26_run box35051_2_gram26_left_eq box35051_2_gram26_right_eq box35051_2_gram27_checked box35051_2_gram28_checked

def box35051_2_gram24 : Tree 11 := .split 4 0xa398a395a9858593 1 9 (66405922953555) box35051_2_gram25 box35051_2_gram26
private theorem box35051_2_gram24_checked : box35051_2_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram24_run box35051_2_gram24_left_eq box35051_2_gram24_right_eq box35051_2_gram25_checked box35051_2_gram26_checked

private def box35051_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram23_right.bind (run row35051Orientation.signs 8 0x604264514251542152402130542042a7a296a493a9835263a6536053439192503250a398a695a395a98585935091))).map Grid.toRows)
private def box35051_2_gram29_run0 : Option (Grid 11) := box35051_2_gram29_run0Rows.map Grid.ofRows
private theorem box35051_2_gram29_run0_eq : (box35051_2_gram23_right.bind (run row35051Orientation.signs 8 0x604264514251542152402130542042a7a296a493a9835263a6536053439192503250a398a695a395a98585935091)) = box35051_2_gram29_run0 := by decide +kernel

private def box35051_2_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram29_run0.bind (run row35051Orientation.signs 8 0x604264514251542152402130542042a7a296a493a9835263a65360534391))).map Grid.toRows)
private def box35051_2_gram29_run8 : Option (Grid 11) := box35051_2_gram29_run8Rows.map Grid.ofRows
private theorem box35051_2_gram29_run8_eq : (box35051_2_gram29_run0.bind (run row35051Orientation.signs 8 0x604264514251542152402130542042a7a296a493a9835263a65360534391)) = box35051_2_gram29_run8 := by decide +kernel

private def box35051_2_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram29_run8.bind (run row35051Orientation.signs 7 0x6042645142515421524021305420))).map Grid.toRows)
private def box35051_2_gram29_run16 : Option (Grid 11) := box35051_2_gram29_run16Rows.map Grid.ofRows
private theorem box35051_2_gram29_run16_eq : (box35051_2_gram29_run8.bind (run row35051Orientation.signs 7 0x6042645142515421524021305420)) = box35051_2_gram29_run16 := by decide +kernel

private theorem box35051_2_gram29_run : box35051_2_gram23_right.bind (run row35051Orientation.signs 23 0x604264514251542152402130542042a7a296a493a9835263a6536053439192503250a398a695a395a98585935091) = box35051_2_gram29_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x604264514251542152402130542042a7a296a493a9835263a6536053439192503250a398a695a395a98585935091 box35051_2_gram29_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x604264514251542152402130542042a7a296a493a9835263a65360534391 box35051_2_gram29_run8_eq (box35051_2_gram29_run16_eq))

def box35051_2_gram29 : Tree 11 := .close 23 0x604264514251542152402130542042a7a296a493a9835263a6536053439192503250a398a695a395a98585935091
private theorem box35051_2_gram29_checked : box35051_2_gram29.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram29_run (by decide +kernel)

def box35051_2_gram23 : Tree 11 := .split 0 0x0 5 9 (-53563405370542) box35051_2_gram24 box35051_2_gram29
private theorem box35051_2_gram23_checked : box35051_2_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram23_run box35051_2_gram23_left_eq box35051_2_gram23_right_eq box35051_2_gram24_checked box35051_2_gram29_checked

private theorem box35051_2_gram30_run : box35051_2_gram22_right.bind (run row35051Orientation.signs 0 0x0) = box35051_2_gram22_right :=
  run_from_zero row35051Orientation.signs 0 box35051_2_gram22_right

private def box35051_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram22_right 0 0 5 9 (-53563405370542) false).map Grid.toRows)
private def box35051_2_gram30_left : Option (Grid 11) := box35051_2_gram30_leftRows.map Grid.ofRows
private theorem box35051_2_gram30_left_eq : splitChild? row35051Orientation.signs box35051_2_gram22_right 0 0 5 9 (-53563405370542) false = box35051_2_gram30_left := by decide +kernel

private def box35051_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram22_right 0 0 5 9 (-53563405370542) true).map Grid.toRows)
private def box35051_2_gram30_right : Option (Grid 11) := box35051_2_gram30_rightRows.map Grid.ofRows
private theorem box35051_2_gram30_right_eq : splitChild? row35051Orientation.signs box35051_2_gram22_right 0 0 5 9 (-53563405370542) true = box35051_2_gram30_right := by decide +kernel

private def box35051_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram30_left.bind (run row35051Orientation.signs 8 0xa398a983a263a653a398a983a398a3956195a985859381939153))).map Grid.toRows)
private def box35051_2_gram31_run0 : Option (Grid 11) := box35051_2_gram31_run0Rows.map Grid.ofRows
private theorem box35051_2_gram31_run0_eq : (box35051_2_gram30_left.bind (run row35051Orientation.signs 8 0xa398a983a263a653a398a983a398a3956195a985859381939153)) = box35051_2_gram31_run0 := by decide +kernel

private def box35051_2_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram31_run0.bind (run row35051Orientation.signs 5 0xa398a983a263a653a398))).map Grid.toRows)
private def box35051_2_gram31_run8 : Option (Grid 11) := box35051_2_gram31_run8Rows.map Grid.ofRows
private theorem box35051_2_gram31_run8_eq : (box35051_2_gram31_run0.bind (run row35051Orientation.signs 5 0xa398a983a263a653a398)) = box35051_2_gram31_run8 := by decide +kernel

private theorem box35051_2_gram31_run : box35051_2_gram30_left.bind (run row35051Orientation.signs 13 0xa398a983a263a653a398a983a398a3956195a985859381939153) = box35051_2_gram31_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0xa398a983a263a653a398a983a398a3956195a985859381939153 box35051_2_gram31_run0_eq (box35051_2_gram31_run8_eq)

private def box35051_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram31_run8 0 0 1 9 (149433978739398) false).map Grid.toRows)
private def box35051_2_gram31_left : Option (Grid 11) := box35051_2_gram31_leftRows.map Grid.ofRows
private theorem box35051_2_gram31_left_eq : splitChild? row35051Orientation.signs box35051_2_gram31_run8 0 0 1 9 (149433978739398) false = box35051_2_gram31_left := by decide +kernel

private def box35051_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_2_gram31_run8 0 0 1 9 (149433978739398) true).map Grid.toRows)
private def box35051_2_gram31_right : Option (Grid 11) := box35051_2_gram31_rightRows.map Grid.ofRows
private theorem box35051_2_gram31_right_eq : splitChild? row35051Orientation.signs box35051_2_gram31_run8 0 0 1 9 (149433978739398) true = box35051_2_gram31_right := by decide +kernel

private def box35051_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram31_left.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381a051a1938193a983a263439150919031))).map Grid.toRows)
private def box35051_2_gram32_run0 : Option (Grid 11) := box35051_2_gram32_run0Rows.map Grid.ofRows
private theorem box35051_2_gram32_run0_eq : (box35051_2_gram31_left.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381a051a1938193a983a263439150919031)) = box35051_2_gram32_run0 := by decide +kernel

private def box35051_2_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram32_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381))).map Grid.toRows)
private def box35051_2_gram32_run8 : Option (Grid 11) := box35051_2_gram32_run8Rows.map Grid.ofRows
private theorem box35051_2_gram32_run8_eq : (box35051_2_gram32_run0.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381)) = box35051_2_gram32_run8 := by decide +kernel

private def box35051_2_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram32_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a7))).map Grid.toRows)
private def box35051_2_gram32_run16 : Option (Grid 11) := box35051_2_gram32_run16Rows.map Grid.ofRows
private theorem box35051_2_gram32_run16_eq : (box35051_2_gram32_run8.bind (run row35051Orientation.signs 8 0x42a7a274a2634263645342535432324042a7)) = box35051_2_gram32_run16 := by decide +kernel

private def box35051_2_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram32_run16.bind (run row35051Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box35051_2_gram32_run24 : Option (Grid 11) := box35051_2_gram32_run24Rows.map Grid.ofRows
private theorem box35051_2_gram32_run24_eq : (box35051_2_gram32_run16.bind (run row35051Orientation.signs 1 0x42a7)) = box35051_2_gram32_run24 := by decide +kernel

private theorem box35051_2_gram32_run : box35051_2_gram31_left.bind (run row35051Orientation.signs 25 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381a051a1938193a983a263439150919031) = box35051_2_gram32_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381a051a1938193a983a263439150919031 box35051_2_gram32_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381 box35051_2_gram32_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x42a7a274a2634263645342535432324042a7 box35051_2_gram32_run16_eq (box35051_2_gram32_run24_eq)))

def box35051_2_gram32 : Tree 11 := .close 25 0x42a7a274a2634263645342535432324042a74253a4905490a0814031a09580434381a051a1938193a983a263439150919031
private theorem box35051_2_gram32_checked : box35051_2_gram32.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box35051_2_gram32_run (by decide +kernel)

private def box35051_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram31_right.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180823082966195a09581938093925342538043a072869154914391509195319031))).map Grid.toRows)
private def box35051_2_gram33_run0 : Option (Grid 11) := box35051_2_gram33_run0Rows.map Grid.ofRows
private theorem box35051_2_gram33_run0_eq : (box35051_2_gram31_right.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180823082966195a09581938093925342538043a072869154914391509195319031)) = box35051_2_gram33_run0 := by decide +kernel

private def box35051_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram33_run0.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180823082966195a0958193809392534253))).map Grid.toRows)
private def box35051_2_gram33_run8 : Option (Grid 11) := box35051_2_gram33_run8Rows.map Grid.ofRows
private theorem box35051_2_gram33_run8_eq : (box35051_2_gram33_run0.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180823082966195a0958193809392534253)) = box35051_2_gram33_run8 := by decide +kernel

private def box35051_2_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram33_run8.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180))).map Grid.toRows)
private def box35051_2_gram33_run16 : Option (Grid 11) := box35051_2_gram33_run16Rows.map Grid.ofRows
private theorem box35051_2_gram33_run16_eq : (box35051_2_gram33_run8.bind (run row35051Orientation.signs 8 0x4320321042a7438140813261a4908490a9802180)) = box35051_2_gram33_run16 := by decide +kernel

private def box35051_2_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram33_run16.bind (run row35051Orientation.signs 2 0x43203210))).map Grid.toRows)
private def box35051_2_gram33_run24 : Option (Grid 11) := box35051_2_gram33_run24Rows.map Grid.ofRows
private theorem box35051_2_gram33_run24_eq : (box35051_2_gram33_run16.bind (run row35051Orientation.signs 2 0x43203210)) = box35051_2_gram33_run24 := by decide +kernel

private theorem box35051_2_gram33_run : box35051_2_gram31_right.bind (run row35051Orientation.signs 26 0x4320321042a7438140813261a4908490a9802180823082966195a09581938093925342538043a072869154914391509195319031) = box35051_2_gram33_run24 :=
  run_from_eq row35051Orientation.signs 8 18 0x4320321042a7438140813261a4908490a9802180823082966195a09581938093925342538043a072869154914391509195319031 box35051_2_gram33_run0_eq (run_from_eq row35051Orientation.signs 8 10 0x4320321042a7438140813261a4908490a9802180823082966195a0958193809392534253 box35051_2_gram33_run8_eq (run_from_eq row35051Orientation.signs 8 2 0x4320321042a7438140813261a4908490a9802180 box35051_2_gram33_run16_eq (box35051_2_gram33_run24_eq)))

def box35051_2_gram33 : Tree 11 := .close 26 0x4320321042a7438140813261a4908490a9802180823082966195a09581938093925342538043a072869154914391509195319031
private theorem box35051_2_gram33_checked : box35051_2_gram33.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram33_run (by decide +kernel)

def box35051_2_gram31 : Tree 11 := .split 13 0xa398a983a263a653a398a983a398a3956195a985859381939153 1 9 (149433978739398) box35051_2_gram32 box35051_2_gram33
private theorem box35051_2_gram31_checked : box35051_2_gram31.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box35051_2_gram31_run box35051_2_gram31_left_eq box35051_2_gram31_right_eq box35051_2_gram32_checked box35051_2_gram33_checked

private def box35051_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram30_right.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a0834281a39882968695a395a98585939253))).map Grid.toRows)
private def box35051_2_gram34_run0 : Option (Grid 11) := box35051_2_gram34_run0Rows.map Grid.ofRows
private theorem box35051_2_gram34_run0_eq : (box35051_2_gram30_right.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a0834281a39882968695a395a98585939253)) = box35051_2_gram34_run0 := by decide +kernel

private def box35051_2_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram34_run0.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a083))).map Grid.toRows)
private def box35051_2_gram34_run8 : Option (Grid 11) := box35051_2_gram34_run8Rows.map Grid.ofRows
private theorem box35051_2_gram34_run8_eq : (box35051_2_gram34_run0.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a083)) = box35051_2_gram34_run8 := by decide +kernel

private def box35051_2_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram34_run8.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a653))).map Grid.toRows)
private def box35051_2_gram34_run16 : Option (Grid 11) := box35051_2_gram34_run16Rows.map Grid.ofRows
private theorem box35051_2_gram34_run16_eq : (box35051_2_gram34_run8.bind (run row35051Orientation.signs 8 0x407270627642642060a942a7a296a983a653)) = box35051_2_gram34_run16 := by decide +kernel

private def box35051_2_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_2_gram34_run16.bind (run row35051Orientation.signs 1 0x4072))).map Grid.toRows)
private def box35051_2_gram34_run24 : Option (Grid 11) := box35051_2_gram34_run24Rows.map Grid.ofRows
private theorem box35051_2_gram34_run24_eq : (box35051_2_gram34_run16.bind (run row35051Orientation.signs 1 0x4072)) = box35051_2_gram34_run24 := by decide +kernel

private theorem box35051_2_gram34_run : box35051_2_gram30_right.bind (run row35051Orientation.signs 25 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a0834281a39882968695a395a98585939253) = box35051_2_gram34_run24 :=
  run_from_eq row35051Orientation.signs 8 17 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a0834281a39882968695a395a98585939253 box35051_2_gram34_run0_eq (run_from_eq row35051Orientation.signs 8 9 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a083 box35051_2_gram34_run8_eq (run_from_eq row35051Orientation.signs 8 1 0x407270627642642060a942a7a296a983a653 box35051_2_gram34_run16_eq (box35051_2_gram34_run24_eq)))

def box35051_2_gram34 : Tree 11 := .close 25 0x407270627642642060a942a7a296a983a6539253a49053a9a398a395a095a983a0834281a39882968695a395a98585939253
private theorem box35051_2_gram34_checked : box35051_2_gram34.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box35051_2_gram34_run (by decide +kernel)

def box35051_2_gram30 : Tree 11 := .split 0 0x0 5 9 (-53563405370542) box35051_2_gram31 box35051_2_gram34
private theorem box35051_2_gram30_checked : box35051_2_gram30.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram30_run box35051_2_gram30_left_eq box35051_2_gram30_right_eq box35051_2_gram31_checked box35051_2_gram34_checked

def box35051_2_gram22 : Tree 11 := .split 0 0x0 1 9 (109439725011816) box35051_2_gram23 box35051_2_gram30
private theorem box35051_2_gram22_checked : box35051_2_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_2_gram22_run box35051_2_gram22_left_eq box35051_2_gram22_right_eq box35051_2_gram23_checked box35051_2_gram30_checked

def box35051_2_gram0 : Tree 11 := .split 11 0x32105263213032102130321095636153914021303210 5 9 (-100878046623140) box35051_2_gram1 box35051_2_gram22
private theorem box35051_2_gram0_checked : box35051_2_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_2_start = true :=
  Tree.checkToFrom_split_eq box35051_2_gram0_run box35051_2_gram0_left_eq box35051_2_gram0_right_eq box35051_2_gram1_checked box35051_2_gram22_checked

def box35051_2 : CoherenceTree 11 := .box box35051_2_gram0

theorem box35051_2_checked : box35051_2.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box35051_2_gram0)
    box35051_2_start_eq box35051_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
