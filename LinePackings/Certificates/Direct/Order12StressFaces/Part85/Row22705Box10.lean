module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22705_10_start : Option (Grid 12) := box22705_10_startRows.map Grid.ofRows
private theorem box22705_10_start_eq : (some (angleStart row22705Pattern row22705Cuts (208590549928640, 208959985835573))) = box22705_10_start := by decide +kernel

private def box22705_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_start.bind (run row22705Orientation.signs 10 0x80515031502121303210b3872185817553717351))).map Grid.toRows)
private def box22705_10_gram0_run0 : Option (Grid 12) := box22705_10_gram0_run0Rows.map Grid.ofRows
private theorem box22705_10_gram0_run0_eq : (box22705_10_start.bind (run row22705Orientation.signs 10 0x80515031502121303210b3872185817553717351)) = box22705_10_gram0_run0 := by decide +kernel

private theorem box22705_10_gram0_run : box22705_10_start.bind (run row22705Orientation.signs 10 0x80515031502121303210b3872185817553717351) = box22705_10_gram0_run0 :=
  box22705_10_gram0_run0_eq

private def box22705_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram0_run0 0 0 4 8 (-120337603515151) false).map Grid.toRows)
private def box22705_10_gram0_left : Option (Grid 12) := box22705_10_gram0_leftRows.map Grid.ofRows
private theorem box22705_10_gram0_left_eq : splitChild? row22705Orientation.signs box22705_10_gram0_run0 0 0 4 8 (-120337603515151) false = box22705_10_gram0_left := by decide +kernel

private def box22705_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram0_run0 0 0 4 8 (-120337603515151) true).map Grid.toRows)
private def box22705_10_gram0_right : Option (Grid 12) := box22705_10_gram0_rightRows.map Grid.ofRows
private theorem box22705_10_gram0_right_eq : splitChild? row22705Orientation.signs box22705_10_gram0_run0 0 0 4 8 (-120337603515151) true = box22705_10_gram0_right := by decide +kernel

private def box22705_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram0_left.bind (run row22705Orientation.signs 12 0x825382713210215321303210215321303210215321303210))).map Grid.toRows)
private def box22705_10_gram1_run0 : Option (Grid 12) := box22705_10_gram1_run0Rows.map Grid.ofRows
private theorem box22705_10_gram1_run0_eq : (box22705_10_gram0_left.bind (run row22705Orientation.signs 12 0x825382713210215321303210215321303210215321303210)) = box22705_10_gram1_run0 := by decide +kernel

private theorem box22705_10_gram1_run : box22705_10_gram0_left.bind (run row22705Orientation.signs 12 0x825382713210215321303210215321303210215321303210) = box22705_10_gram1_run0 :=
  box22705_10_gram1_run0_eq

private def box22705_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram1_run0 0 0 3 4 (84774928757398) false).map Grid.toRows)
private def box22705_10_gram1_left : Option (Grid 12) := box22705_10_gram1_leftRows.map Grid.ofRows
private theorem box22705_10_gram1_left_eq : splitChild? row22705Orientation.signs box22705_10_gram1_run0 0 0 3 4 (84774928757398) false = box22705_10_gram1_left := by decide +kernel

private def box22705_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram1_run0 0 0 3 4 (84774928757398) true).map Grid.toRows)
private def box22705_10_gram1_right : Option (Grid 12) := box22705_10_gram1_rightRows.map Grid.ofRows
private theorem box22705_10_gram1_right_eq : splitChild? row22705Orientation.signs box22705_10_gram1_run0 0 0 3 4 (84774928757398) true = box22705_10_gram1_right := by decide +kernel

private def box22705_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram1_left.bind (run row22705Orientation.signs 13 0x6490439090434390b4a89043439084304093b283904354314390))).map Grid.toRows)
private def box22705_10_gram2_run0 : Option (Grid 12) := box22705_10_gram2_run0Rows.map Grid.ofRows
private theorem box22705_10_gram2_run0_eq : (box22705_10_gram1_left.bind (run row22705Orientation.signs 13 0x6490439090434390b4a89043439084304093b283904354314390)) = box22705_10_gram2_run0 := by decide +kernel

private theorem box22705_10_gram2_run : box22705_10_gram1_left.bind (run row22705Orientation.signs 13 0x6490439090434390b4a89043439084304093b283904354314390) = box22705_10_gram2_run0 :=
  box22705_10_gram2_run0_eq

private def box22705_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram2_run0 0 0 4 8 (-143579067117230) false).map Grid.toRows)
private def box22705_10_gram2_left : Option (Grid 12) := box22705_10_gram2_leftRows.map Grid.ofRows
private theorem box22705_10_gram2_left_eq : splitChild? row22705Orientation.signs box22705_10_gram2_run0 0 0 4 8 (-143579067117230) false = box22705_10_gram2_left := by decide +kernel

private def box22705_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram2_run0 0 0 4 8 (-143579067117230) true).map Grid.toRows)
private def box22705_10_gram2_right : Option (Grid 12) := box22705_10_gram2_rightRows.map Grid.ofRows
private theorem box22705_10_gram2_right_eq : splitChild? row22705Orientation.signs box22705_10_gram2_run0 0 0 4 8 (-143579067117230) true = box22705_10_gram2_right := by decide +kernel

private def box22705_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram2_left.bind (run row22705Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22705_10_gram3_run0 : Option (Grid 12) := box22705_10_gram3_run0Rows.map Grid.ofRows
private theorem box22705_10_gram3_run0_eq : (box22705_10_gram2_left.bind (run row22705Orientation.signs 1 0x8043)) = box22705_10_gram3_run0 := by decide +kernel

private theorem box22705_10_gram3_run : box22705_10_gram2_left.bind (run row22705Orientation.signs 1 0x8043) = box22705_10_gram3_run0 :=
  box22705_10_gram3_run0_eq

def box22705_10_gram3 : Tree 12 := .close 1 0x8043
private theorem box22705_10_gram3_checked : box22705_10_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box22705_10_gram3_run (by decide +kernel)

private def box22705_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram2_right.bind (run row22705Orientation.signs 28 0x312032b721b7738571b4b264b193914364b0b960b940b340642042b760b4b264b0644253b0434051b340b7a8b4a854874287a784b064b043))).map Grid.toRows)
private def box22705_10_gram4_run0 : Option (Grid 12) := box22705_10_gram4_run0Rows.map Grid.ofRows
private theorem box22705_10_gram4_run0_eq : (box22705_10_gram2_right.bind (run row22705Orientation.signs 28 0x312032b721b7738571b4b264b193914364b0b960b940b340642042b760b4b264b0644253b0434051b340b7a8b4a854874287a784b064b043)) = box22705_10_gram4_run0 := by decide +kernel

private theorem box22705_10_gram4_run : box22705_10_gram2_right.bind (run row22705Orientation.signs 28 0x312032b721b7738571b4b264b193914364b0b960b940b340642042b760b4b264b0644253b0434051b340b7a8b4a854874287a784b064b043) = box22705_10_gram4_run0 :=
  box22705_10_gram4_run0_eq

def box22705_10_gram4 : Tree 12 := .close 28 0x312032b721b7738571b4b264b193914364b0b960b940b340642042b760b4b264b0644253b0434051b340b7a8b4a854874287a784b064b043
private theorem box22705_10_gram4_checked : box22705_10_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box22705_10_gram4_run (by decide +kernel)

def box22705_10_gram2 : Tree 12 := .split 13 0x6490439090434390b4a89043439084304093b283904354314390 4 8 (-143579067117230) box22705_10_gram3 box22705_10_gram4
private theorem box22705_10_gram2_checked : box22705_10_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box22705_10_gram2_run box22705_10_gram2_left_eq box22705_10_gram2_right_eq box22705_10_gram3_checked box22705_10_gram4_checked

private def box22705_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram1_right.bind (run row22705Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22705_10_gram5_run0 : Option (Grid 12) := box22705_10_gram5_run0Rows.map Grid.ofRows
private theorem box22705_10_gram5_run0_eq : (box22705_10_gram1_right.bind (run row22705Orientation.signs 1 0x8043)) = box22705_10_gram5_run0 := by decide +kernel

private theorem box22705_10_gram5_run : box22705_10_gram1_right.bind (run row22705Orientation.signs 1 0x8043) = box22705_10_gram5_run0 :=
  box22705_10_gram5_run0_eq

def box22705_10_gram5 : Tree 12 := .close 1 0x8043
private theorem box22705_10_gram5_checked : box22705_10_gram5.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box22705_10_gram5_run (by decide +kernel)

def box22705_10_gram1 : Tree 12 := .split 12 0x825382713210215321303210215321303210215321303210 3 4 (84774928757398) box22705_10_gram2 box22705_10_gram5
private theorem box22705_10_gram1_checked : box22705_10_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22705_10_gram1_run box22705_10_gram1_left_eq box22705_10_gram1_right_eq box22705_10_gram2_checked box22705_10_gram5_checked

private def box22705_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram0_right.bind (run row22705Orientation.signs 32 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153857153717385a185a17571a4a78475328571a75121303210847571a454a3215353717385a185a175a7847532857121303210847554a321534351213032105487))).map Grid.toRows)
private def box22705_10_gram6_run0 : Option (Grid 12) := box22705_10_gram6_run0Rows.map Grid.ofRows
private theorem box22705_10_gram6_run0_eq : (box22705_10_gram0_right.bind (run row22705Orientation.signs 32 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153857153717385a185a17571a4a78475328571a75121303210847571a454a3215353717385a185a175a7847532857121303210847554a321534351213032105487)) = box22705_10_gram6_run0 := by decide +kernel

private def box22705_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram6_run0.bind (run row22705Orientation.signs 32 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153))).map Grid.toRows)
private def box22705_10_gram6_run32 : Option (Grid 12) := box22705_10_gram6_run32Rows.map Grid.ofRows
private theorem box22705_10_gram6_run32_eq : (box22705_10_gram6_run0.bind (run row22705Orientation.signs 32 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153)) = box22705_10_gram6_run32 := by decide +kernel

private def box22705_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram6_run32.bind (run row22705Orientation.signs 27 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371))).map Grid.toRows)
private def box22705_10_gram6_run64 : Option (Grid 12) := box22705_10_gram6_run64Rows.map Grid.ofRows
private theorem box22705_10_gram6_run64_eq : (box22705_10_gram6_run32.bind (run row22705Orientation.signs 27 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371)) = box22705_10_gram6_run64 := by decide +kernel

private theorem box22705_10_gram6_run : box22705_10_gram0_right.bind (run row22705Orientation.signs 91 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153857153717385a185a17571a4a78475328571a75121303210847571a454a3215353717385a185a175a7847532857121303210847554a321534351213032105487) = box22705_10_gram6_run64 :=
  run_from_eq row22705Orientation.signs 32 59 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153857153717385a185a17571a4a78475328571a75121303210847571a454a3215353717385a185a175a7847532857121303210847554a321534351213032105487 box22705_10_gram6_run0_eq (run_from_eq row22705Orientation.signs 32 27 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153 box22705_10_gram6_run32_eq (box22705_10_gram6_run64_eq))

private def box22705_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram6_run64 0 0 3 4 (111026106989098) false).map Grid.toRows)
private def box22705_10_gram6_left : Option (Grid 12) := box22705_10_gram6_leftRows.map Grid.ofRows
private theorem box22705_10_gram6_left_eq : splitChild? row22705Orientation.signs box22705_10_gram6_run64 0 0 3 4 (111026106989098) false = box22705_10_gram6_left := by decide +kernel

private def box22705_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram6_run64 0 0 3 4 (111026106989098) true).map Grid.toRows)
private def box22705_10_gram6_right : Option (Grid 12) := box22705_10_gram6_rightRows.map Grid.ofRows
private theorem box22705_10_gram6_right_eq : splitChild? row22705Orientation.signs box22705_10_gram6_run64 0 0 3 4 (111026106989098) true = box22705_10_gram6_right := by decide +kernel

private def box22705_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram6_left.bind (run row22705Orientation.signs 9 0xa784b2839541b4a8b3878475827140515431))).map Grid.toRows)
private def box22705_10_gram7_run0 : Option (Grid 12) := box22705_10_gram7_run0Rows.map Grid.ofRows
private theorem box22705_10_gram7_run0_eq : (box22705_10_gram6_left.bind (run row22705Orientation.signs 9 0xa784b2839541b4a8b3878475827140515431)) = box22705_10_gram7_run0 := by decide +kernel

private theorem box22705_10_gram7_run : box22705_10_gram6_left.bind (run row22705Orientation.signs 9 0xa784b2839541b4a8b3878475827140515431) = box22705_10_gram7_run0 :=
  box22705_10_gram7_run0_eq

private def box22705_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram7_run0 0 0 3 4 (87446367814276) false).map Grid.toRows)
private def box22705_10_gram7_left : Option (Grid 12) := box22705_10_gram7_leftRows.map Grid.ofRows
private theorem box22705_10_gram7_left_eq : splitChild? row22705Orientation.signs box22705_10_gram7_run0 0 0 3 4 (87446367814276) false = box22705_10_gram7_left := by decide +kernel

private def box22705_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram7_run0 0 0 3 4 (87446367814276) true).map Grid.toRows)
private def box22705_10_gram7_right : Option (Grid 12) := box22705_10_gram7_rightRows.map Grid.ofRows
private theorem box22705_10_gram7_right_eq : splitChild? row22705Orientation.signs box22705_10_gram7_run0 0 0 3 4 (87446367814276) true = box22705_10_gram7_right := by decide +kernel

private def box22705_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram7_left.bind (run row22705Orientation.signs 32 0x312032b721b7b296b193b960b940b3409240b7a842b74287b264b06482534253b0439043a751405150316490b3403210b7a8b4a8847571a4b064a754a1549143b0435341543140316490))).map Grid.toRows)
private def box22705_10_gram8_run0 : Option (Grid 12) := box22705_10_gram8_run0Rows.map Grid.ofRows
private theorem box22705_10_gram8_run0_eq : (box22705_10_gram7_left.bind (run row22705Orientation.signs 32 0x312032b721b7b296b193b960b940b3409240b7a842b74287b264b06482534253b0439043a751405150316490b3403210b7a8b4a8847571a4b064a754a1549143b0435341543140316490)) = box22705_10_gram8_run0 := by decide +kernel

private def box22705_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram8_run0.bind (run row22705Orientation.signs 5 0x312032b721b7b296b193))).map Grid.toRows)
private def box22705_10_gram8_run32 : Option (Grid 12) := box22705_10_gram8_run32Rows.map Grid.ofRows
private theorem box22705_10_gram8_run32_eq : (box22705_10_gram8_run0.bind (run row22705Orientation.signs 5 0x312032b721b7b296b193)) = box22705_10_gram8_run32 := by decide +kernel

private theorem box22705_10_gram8_run : box22705_10_gram7_left.bind (run row22705Orientation.signs 37 0x312032b721b7b296b193b960b940b3409240b7a842b74287b264b06482534253b0439043a751405150316490b3403210b7a8b4a8847571a4b064a754a1549143b0435341543140316490) = box22705_10_gram8_run32 :=
  run_from_eq row22705Orientation.signs 32 5 0x312032b721b7b296b193b960b940b3409240b7a842b74287b264b06482534253b0439043a751405150316490b3403210b7a8b4a8847571a4b064a754a1549143b0435341543140316490 box22705_10_gram8_run0_eq (box22705_10_gram8_run32_eq)

def box22705_10_gram8 : Tree 12 := .close 37 0x312032b721b7b296b193b960b940b3409240b7a842b74287b264b06482534253b0439043a751405150316490b3403210b7a8b4a8847571a4b064a754a1549143b0435341543140316490
private theorem box22705_10_gram8_checked : box22705_10_gram8.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box22705_10_gram8_run (by decide +kernel)

private def box22705_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram7_right.bind (run row22705Orientation.signs 32 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296738571a4b064a75192a06490b940a940b34021303210b7a84287a095a185a17571a4b06495a342a3b083a253825321539543a04385715371a751503140316490))).map Grid.toRows)
private def box22705_10_gram9_run0 : Option (Grid 12) := box22705_10_gram9_run0Rows.map Grid.ofRows
private theorem box22705_10_gram9_run0_eq : (box22705_10_gram7_right.bind (run row22705Orientation.signs 32 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296738571a4b064a75192a06490b940a940b34021303210b7a84287a095a185a17571a4b06495a342a3b083a253825321539543a04385715371a751503140316490)) = box22705_10_gram9_run0 := by decide +kernel

private def box22705_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram9_run0.bind (run row22705Orientation.signs 16 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296))).map Grid.toRows)
private def box22705_10_gram9_run32 : Option (Grid 12) := box22705_10_gram9_run32Rows.map Grid.ofRows
private theorem box22705_10_gram9_run32_eq : (box22705_10_gram9_run0.bind (run row22705Orientation.signs 16 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296)) = box22705_10_gram9_run32 := by decide +kernel

private theorem box22705_10_gram9_run : box22705_10_gram7_right.bind (run row22705Orientation.signs 48 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296738571a4b064a75192a06490b940a940b34021303210b7a84287a095a185a17571a4b06495a342a3b083a253825321539543a04385715371a751503140316490) = box22705_10_gram9_run32 :=
  run_from_eq row22705Orientation.signs 32 16 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296738571a4b064a75192a06490b940a940b34021303210b7a84287a095a185a17571a4b06495a342a3b083a253825321539543a04385715371a751503140316490 box22705_10_gram9_run0_eq (box22705_10_gram9_run32_eq)

private def box22705_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram9_run32 0 0 4 8 (-97114884074264) false).map Grid.toRows)
private def box22705_10_gram9_left : Option (Grid 12) := box22705_10_gram9_leftRows.map Grid.ofRows
private theorem box22705_10_gram9_left_eq : splitChild? row22705Orientation.signs box22705_10_gram9_run32 0 0 4 8 (-97114884074264) false = box22705_10_gram9_left := by decide +kernel

private def box22705_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_10_gram9_run32 0 0 4 8 (-97114884074264) true).map Grid.toRows)
private def box22705_10_gram9_right : Option (Grid 12) := box22705_10_gram9_rightRows.map Grid.ofRows
private theorem box22705_10_gram9_right_eq : splitChild? row22705Orientation.signs box22705_10_gram9_run32 0 0 4 8 (-97114884074264) true = box22705_10_gram9_right := by decide +kernel

private def box22705_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram9_left.bind (run row22705Orientation.signs 32 0x312032b832b7b296218582b4b264427382538571537164b06490b960b940b3409240324042b74287738560b471a4b264b064b08382535371a751b3403210b7a8b4a842b77385a17571a4a784a184b26421535371))).map Grid.toRows)
private def box22705_10_gram10_run0 : Option (Grid 12) := box22705_10_gram10_run0Rows.map Grid.ofRows
private theorem box22705_10_gram10_run0_eq : (box22705_10_gram9_left.bind (run row22705Orientation.signs 32 0x312032b832b7b296218582b4b264427382538571537164b06490b960b940b3409240324042b74287738560b471a4b264b064b08382535371a751b3403210b7a8b4a842b77385a17571a4a784a184b26421535371)) = box22705_10_gram10_run0 := by decide +kernel

private def box22705_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram10_run0.bind (run row22705Orientation.signs 10 0x312032b832b7b296218582b4b264427382538571))).map Grid.toRows)
private def box22705_10_gram10_run32 : Option (Grid 12) := box22705_10_gram10_run32Rows.map Grid.ofRows
private theorem box22705_10_gram10_run32_eq : (box22705_10_gram10_run0.bind (run row22705Orientation.signs 10 0x312032b832b7b296218582b4b264427382538571)) = box22705_10_gram10_run32 := by decide +kernel

private theorem box22705_10_gram10_run : box22705_10_gram9_left.bind (run row22705Orientation.signs 42 0x312032b832b7b296218582b4b264427382538571537164b06490b960b940b3409240324042b74287738560b471a4b264b064b08382535371a751b3403210b7a8b4a842b77385a17571a4a784a184b26421535371) = box22705_10_gram10_run32 :=
  run_from_eq row22705Orientation.signs 32 10 0x312032b832b7b296218582b4b264427382538571537164b06490b960b940b3409240324042b74287738560b471a4b264b064b08382535371a751b3403210b7a8b4a842b77385a17571a4a784a184b26421535371 box22705_10_gram10_run0_eq (box22705_10_gram10_run32_eq)

def box22705_10_gram10 : Tree 12 := .close 42 0x312032b832b7b296218582b4b264427382538571537164b06490b960b940b3409240324042b74287738560b471a4b264b064b08382535371a751b3403210b7a8b4a842b77385a17571a4a784a184b26421535371
private theorem box22705_10_gram10_checked : box22705_10_gram10.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box22705_10_gram10_run (by decide +kernel)

private def box22705_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784))).map Grid.toRows)
private def box22705_10_gram11_run0 : Option (Grid 12) := box22705_10_gram11_run0Rows.map Grid.ofRows
private theorem box22705_10_gram11_run0_eq : (box22705_10_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784)) = box22705_10_gram11_run0 := by decide +kernel

private theorem box22705_10_gram11_run : box22705_10_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784) = box22705_10_gram11_run0 :=
  box22705_10_gram11_run0_eq

def box22705_10_gram11 : Tree 12 := .close 2 0xa075a784
private theorem box22705_10_gram11_checked : box22705_10_gram11.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box22705_10_gram11_run (by decide +kernel)

def box22705_10_gram9 : Tree 12 := .split 48 0x2130321042b74287b264b08382532153b7a842b780b471a4b2645371a751b296738571a4b064a75192a06490b940a940b34021303210b7a84287a095a185a17571a4b06495a342a3b083a253825321539543a04385715371a751503140316490 4 8 (-97114884074264) box22705_10_gram10 box22705_10_gram11
private theorem box22705_10_gram9_checked : box22705_10_gram9.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box22705_10_gram9_run box22705_10_gram9_left_eq box22705_10_gram9_right_eq box22705_10_gram10_checked box22705_10_gram11_checked

def box22705_10_gram7 : Tree 12 := .split 9 0xa784b2839541b4a8b3878475827140515431 3 4 (87446367814276) box22705_10_gram8 box22705_10_gram9
private theorem box22705_10_gram7_checked : box22705_10_gram7.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box22705_10_gram7_run box22705_10_gram7_left_eq box22705_10_gram7_right_eq box22705_10_gram8_checked box22705_10_gram9_checked

private def box22705_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram6_right.bind (run row22705Orientation.signs 32 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a7439543914385715371735143519541a34153415431a94021303210b7a8b4a8738584754375a175217575a471a4a754a154a05495a354a3a743a043537154315031403121303210))).map Grid.toRows)
private def box22705_10_gram12_run0 : Option (Grid 12) := box22705_10_gram12_run0Rows.map Grid.ofRows
private theorem box22705_10_gram12_run0_eq : (box22705_10_gram6_right.bind (run row22705Orientation.signs 32 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a7439543914385715371735143519541a34153415431a94021303210b7a8b4a8738584754375a175217575a471a4a754a154a05495a354a3a743a043537154315031403121303210)) = box22705_10_gram12_run0 := by decide +kernel

private def box22705_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_10_gram12_run0.bind (run row22705Orientation.signs 23 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a743954391438571))).map Grid.toRows)
private def box22705_10_gram12_run32 : Option (Grid 12) := box22705_10_gram12_run32Rows.map Grid.ofRows
private theorem box22705_10_gram12_run32_eq : (box22705_10_gram12_run0.bind (run row22705Orientation.signs 23 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a743954391438571)) = box22705_10_gram12_run32 := by decide +kernel

private theorem box22705_10_gram12_run : box22705_10_gram6_right.bind (run row22705Orientation.signs 55 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a7439543914385715371735143519541a34153415431a94021303210b7a8b4a8738584754375a175217575a471a4a754a154a05495a354a3a743a043537154315031403121303210) = box22705_10_gram12_run32 :=
  run_from_eq row22705Orientation.signs 32 23 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a7439543914385715371735143519541a34153415431a94021303210b7a8b4a8738584754375a175217575a471a4a754a154a05495a354a3a743a043537154315031403121303210 box22705_10_gram12_run0_eq (box22705_10_gram12_run32_eq)

def box22705_10_gram12 : Tree 12 := .close 55 0x321032b721b7b387b187b296b1a57385a17571a4b584b974b374a75454a3a193975384539253a7439543914385715371735143519541a34153415431a94021303210b7a8b4a8738584754375a175217575a471a4a754a154a05495a354a3a743a043537154315031403121303210
private theorem box22705_10_gram12_checked : box22705_10_gram12.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box22705_10_gram12_run (by decide +kernel)

def box22705_10_gram6 : Tree 12 := .split 91 0x738571a45371a7517385a185a17571a4a7842153753285715371a7512130321084b743a57385a185a17571a4a7842153753285715371a75121303210b7a884b77385a185a17571a42153753285715371a75121303210b7a87385a185a17571a42153753285715371a751213032107385a18571a42153857153717385a185a17571a4a78475328571a75121303210847571a454a3215353717385a185a175a7847532857121303210847554a321534351213032105487 3 4 (111026106989098) box22705_10_gram7 box22705_10_gram12
private theorem box22705_10_gram6_checked : box22705_10_gram6.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_10_gram6_run box22705_10_gram6_left_eq box22705_10_gram6_right_eq box22705_10_gram7_checked box22705_10_gram12_checked

def box22705_10_gram0 : Tree 12 := .split 10 0x80515031502121303210b3872185817553717351 4 8 (-120337603515151) box22705_10_gram1 box22705_10_gram6
private theorem box22705_10_gram0_checked : box22705_10_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_10_start = true :=
  Tree.checkToFrom_split_eq box22705_10_gram0_run box22705_10_gram0_left_eq box22705_10_gram0_right_eq box22705_10_gram1_checked box22705_10_gram6_checked

def box22705_10 : CoherenceTree 12 := .box box22705_10_gram0

theorem box22705_10_checked : box22705_10.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22705_10_gram0)
    box22705_10_start_eq box22705_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
