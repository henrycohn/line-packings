module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13175_11_start : Option (Grid 12) := box13175_11_startRows.map Grid.ofRows
private theorem box13175_11_start_eq : (some (angleStart row13175Pattern row13175Cuts (207851678114774, 208221114021707))) = box13175_11_start := by decide +kernel

private def box13175_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_start.bind (run row13175Orientation.signs 8 0x21309083327043b993b853b842a6a276))).map Grid.toRows)
private def box13175_11_gram0_run0 : Option (Grid 12) := box13175_11_gram0_run0Rows.map Grid.ofRows
private theorem box13175_11_gram0_run0_eq : (box13175_11_start.bind (run row13175Orientation.signs 8 0x21309083327043b993b853b842a6a276)) = box13175_11_gram0_run0 := by decide +kernel

private theorem box13175_11_gram0_run : box13175_11_start.bind (run row13175Orientation.signs 8 0x21309083327043b993b853b842a6a276) = box13175_11_gram0_run0 :=
  box13175_11_gram0_run0_eq

private def box13175_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram0_run0 0 0 4 7 (-118987669205990) false).map Grid.toRows)
private def box13175_11_gram0_left : Option (Grid 12) := box13175_11_gram0_leftRows.map Grid.ofRows
private theorem box13175_11_gram0_left_eq : splitChild? row13175Orientation.signs box13175_11_gram0_run0 0 0 4 7 (-118987669205990) false = box13175_11_gram0_left := by decide +kernel

private def box13175_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram0_run0 0 0 4 7 (-118987669205990) true).map Grid.toRows)
private def box13175_11_gram0_right : Option (Grid 12) := box13175_11_gram0_rightRows.map Grid.ofRows
private theorem box13175_11_gram0_right_eq : splitChild? row13175Orientation.signs box13175_11_gram0_run0 0 0 4 7 (-118987669205990) true = box13175_11_gram0_right := by decide +kernel

private def box13175_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_11_gram1_run0 : Option (Grid 12) := box13175_11_gram1_run0Rows.map Grid.ofRows
private theorem box13175_11_gram1_run0_eq : (box13175_11_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_11_gram1_run0 := by decide +kernel

private theorem box13175_11_gram1_run : box13175_11_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_11_gram1_run0 :=
  box13175_11_gram1_run0_eq

def box13175_11_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_11_gram1_checked : box13175_11_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram1_run (by decide +kernel)

private def box13175_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram0_right.bind (run row13175Orientation.signs 7 0x74a554b774a5ba7454b774a554b7))).map Grid.toRows)
private def box13175_11_gram2_run0 : Option (Grid 12) := box13175_11_gram2_run0Rows.map Grid.ofRows
private theorem box13175_11_gram2_run0_eq : (box13175_11_gram0_right.bind (run row13175Orientation.signs 7 0x74a554b774a5ba7454b774a554b7)) = box13175_11_gram2_run0 := by decide +kernel

private theorem box13175_11_gram2_run : box13175_11_gram0_right.bind (run row13175Orientation.signs 7 0x74a554b774a5ba7454b774a554b7) = box13175_11_gram2_run0 :=
  box13175_11_gram2_run0_eq

private def box13175_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram2_run0 0 0 3 4 (93530767853282) false).map Grid.toRows)
private def box13175_11_gram2_left : Option (Grid 12) := box13175_11_gram2_leftRows.map Grid.ofRows
private theorem box13175_11_gram2_left_eq : splitChild? row13175Orientation.signs box13175_11_gram2_run0 0 0 3 4 (93530767853282) false = box13175_11_gram2_left := by decide +kernel

private def box13175_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram2_run0 0 0 3 4 (93530767853282) true).map Grid.toRows)
private def box13175_11_gram2_right : Option (Grid 12) := box13175_11_gram2_rightRows.map Grid.ofRows
private theorem box13175_11_gram2_right_eq : splitChild? row13175Orientation.signs box13175_11_gram2_run0 0 0 3 4 (93530767853282) true = box13175_11_gram2_right := by decide +kernel

private def box13175_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_11_gram3_run0 : Option (Grid 12) := box13175_11_gram3_run0Rows.map Grid.ofRows
private theorem box13175_11_gram3_run0_eq : (box13175_11_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_11_gram3_run0 := by decide +kernel

private theorem box13175_11_gram3_run : box13175_11_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_11_gram3_run0 :=
  box13175_11_gram3_run0_eq

private def box13175_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram3_run0 0 0 4 7 (-81767808874633) false).map Grid.toRows)
private def box13175_11_gram3_left : Option (Grid 12) := box13175_11_gram3_leftRows.map Grid.ofRows
private theorem box13175_11_gram3_left_eq : splitChild? row13175Orientation.signs box13175_11_gram3_run0 0 0 4 7 (-81767808874633) false = box13175_11_gram3_left := by decide +kernel

private def box13175_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram3_run0 0 0 4 7 (-81767808874633) true).map Grid.toRows)
private def box13175_11_gram3_right : Option (Grid 12) := box13175_11_gram3_rightRows.map Grid.ofRows
private theorem box13175_11_gram3_right_eq : splitChild? row13175Orientation.signs box13175_11_gram3_run0 0 0 4 7 (-81767808874633) true = box13175_11_gram3_right := by decide +kernel

private def box13175_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7))).map Grid.toRows)
private def box13175_11_gram4_run0 : Option (Grid 12) := box13175_11_gram4_run0Rows.map Grid.ofRows
private theorem box13175_11_gram4_run0_eq : (box13175_11_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7)) = box13175_11_gram4_run0 := by decide +kernel

private theorem box13175_11_gram4_run : box13175_11_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7) = box13175_11_gram4_run0 :=
  box13175_11_gram4_run0_eq

private def box13175_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram4_run0 0 0 3 4 (59513369129190) false).map Grid.toRows)
private def box13175_11_gram4_left : Option (Grid 12) := box13175_11_gram4_leftRows.map Grid.ofRows
private theorem box13175_11_gram4_left_eq : splitChild? row13175Orientation.signs box13175_11_gram4_run0 0 0 3 4 (59513369129190) false = box13175_11_gram4_left := by decide +kernel

private def box13175_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram4_run0 0 0 3 4 (59513369129190) true).map Grid.toRows)
private def box13175_11_gram4_right : Option (Grid 12) := box13175_11_gram4_rightRows.map Grid.ofRows
private theorem box13175_11_gram4_right_eq : splitChild? row13175Orientation.signs box13175_11_gram4_run0 0 0 3 4 (59513369129190) true = box13175_11_gram4_right := by decide +kernel

private def box13175_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031))).map Grid.toRows)
private def box13175_11_gram5_run0 : Option (Grid 12) := box13175_11_gram5_run0Rows.map Grid.ofRows
private theorem box13175_11_gram5_run0_eq : (box13175_11_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031)) = box13175_11_gram5_run0 := by decide +kernel

private theorem box13175_11_gram5_run : box13175_11_gram4_left.bind (run row13175Orientation.signs 4 0xb183814384b34031) = box13175_11_gram5_run0 :=
  box13175_11_gram5_run0_eq

private def box13175_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram5_run0 0 0 4 7 (-100377739040312) false).map Grid.toRows)
private def box13175_11_gram5_left : Option (Grid 12) := box13175_11_gram5_leftRows.map Grid.ofRows
private theorem box13175_11_gram5_left_eq : splitChild? row13175Orientation.signs box13175_11_gram5_run0 0 0 4 7 (-100377739040312) false = box13175_11_gram5_left := by decide +kernel

private def box13175_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram5_run0 0 0 4 7 (-100377739040312) true).map Grid.toRows)
private def box13175_11_gram5_right : Option (Grid 12) := box13175_11_gram5_rightRows.map Grid.ofRows
private theorem box13175_11_gram5_right_eq : splitChild? row13175Orientation.signs box13175_11_gram5_run0 0 0 4 7 (-100377739040312) true = box13175_11_gram5_right := by decide +kernel

private def box13175_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram5_left.bind (run row13175Orientation.signs 32 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74a9745374b1745174a354a9b387539743704393b8a5b754b7b3a774b5a3b4ba74537454b774b5b94354b7b3a774b5a3b451b497a47054a9b354b7b3a7a3b4ba74))).map Grid.toRows)
private def box13175_11_gram6_run0 : Option (Grid 12) := box13175_11_gram6_run0Rows.map Grid.ofRows
private theorem box13175_11_gram6_run0_eq : (box13175_11_gram5_left.bind (run row13175Orientation.signs 32 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74a9745374b1745174a354a9b387539743704393b8a5b754b7b3a774b5a3b4ba74537454b774b5b94354b7b3a774b5a3b451b497a47054a9b354b7b3a7a3b4ba74)) = box13175_11_gram6_run0 := by decide +kernel

private def box13175_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram6_run0.bind (run row13175Orientation.signs 32 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74))).map Grid.toRows)
private def box13175_11_gram6_run32 : Option (Grid 12) := box13175_11_gram6_run32Rows.map Grid.ofRows
private theorem box13175_11_gram6_run32_eq : (box13175_11_gram6_run0.bind (run row13175Orientation.signs 32 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74)) = box13175_11_gram6_run32 := by decide +kernel

private def box13175_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram6_run32.bind (run row13175Orientation.signs 29 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093))).map Grid.toRows)
private def box13175_11_gram6_run64 : Option (Grid 12) := box13175_11_gram6_run64Rows.map Grid.ofRows
private theorem box13175_11_gram6_run64_eq : (box13175_11_gram6_run32.bind (run row13175Orientation.signs 29 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093)) = box13175_11_gram6_run64 := by decide +kernel

private theorem box13175_11_gram6_run : box13175_11_gram5_left.bind (run row13175Orientation.signs 93 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74a9745374b1745174a354a9b387539743704393b8a5b754b7b3a774b5a3b4ba74537454b774b5b94354b7b3a774b5a3b451b497a47054a9b354b7b3a7a3b4ba74) = box13175_11_gram6_run64 :=
  run_from_eq row13175Orientation.signs 32 61 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74a9745374b1745174a354a9b387539743704393b8a5b754b7b3a774b5a3b4ba74537454b774b5b94354b7b3a774b5a3b451b497a47054a9b354b7b3a7a3b4ba74 box13175_11_gram6_run0_eq (run_from_eq row13175Orientation.signs 32 29 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74 box13175_11_gram6_run32_eq (box13175_11_gram6_run64_eq))

def box13175_11_gram6 : Tree 12 := .close 93 0x9432425192414321329092709170423021309720321093b854b74297219792a672b542b532b5b875b9a4ba74a97453745174b25442b3b2937093875397439143904390524071a25142512130b3a7329792a674b5a97453745174974392435043a25142513270217093b8a5b754b774b5b875a1b4b9a495a4ba74a9745374b1745174a354a9b387539743704393b8a5b754b7b3a774b5a3b4ba74537454b774b5b94354b7b3a774b5a3b451b497a47054a9b354b7b3a7a3b4ba74
private theorem box13175_11_gram6_checked : box13175_11_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram6_run (by decide +kernel)

private def box13175_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram5_right.bind (run row13175Orientation.signs 23 0x93b853b8b3a79785b875a3548753b943954393b853b8b3a742a5b8755174a35470548753a5b754b751b4ba745374))).map Grid.toRows)
private def box13175_11_gram7_run0 : Option (Grid 12) := box13175_11_gram7_run0Rows.map Grid.ofRows
private theorem box13175_11_gram7_run0_eq : (box13175_11_gram5_right.bind (run row13175Orientation.signs 23 0x93b853b8b3a79785b875a3548753b943954393b853b8b3a742a5b8755174a35470548753a5b754b751b4ba745374)) = box13175_11_gram7_run0 := by decide +kernel

private theorem box13175_11_gram7_run : box13175_11_gram5_right.bind (run row13175Orientation.signs 23 0x93b853b8b3a79785b875a3548753b943954393b853b8b3a742a5b8755174a35470548753a5b754b751b4ba745374) = box13175_11_gram7_run0 :=
  box13175_11_gram7_run0_eq

private def box13175_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram7_run0 0 0 3 4 (42504669767144) false).map Grid.toRows)
private def box13175_11_gram7_left : Option (Grid 12) := box13175_11_gram7_leftRows.map Grid.ofRows
private theorem box13175_11_gram7_left_eq : splitChild? row13175Orientation.signs box13175_11_gram7_run0 0 0 3 4 (42504669767144) false = box13175_11_gram7_left := by decide +kernel

private def box13175_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram7_run0 0 0 3 4 (42504669767144) true).map Grid.toRows)
private def box13175_11_gram7_right : Option (Grid 12) := box13175_11_gram7_rightRows.map Grid.ofRows
private theorem box13175_11_gram7_right_eq : splitChild? row13175Orientation.signs box13175_11_gram7_run0 0 0 3 4 (42504669767144) true = box13175_11_gram7_right := by decide +kernel

private def box13175_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram7_left.bind (run row13175Orientation.signs 32 0xa5212130512032103297219792a6a296a9859785a875a154a8738753974395439143514350434071a2519270217093b8b3a797855374a354a154b943974395435143904370434031))).map Grid.toRows)
private def box13175_11_gram8_run0 : Option (Grid 12) := box13175_11_gram8_run0Rows.map Grid.ofRows
private theorem box13175_11_gram8_run0_eq : (box13175_11_gram7_left.bind (run row13175Orientation.signs 32 0xa5212130512032103297219792a6a296a9859785a875a154a8738753974395439143514350434071a2519270217093b8b3a797855374a354a154b943974395435143904370434031)) = box13175_11_gram8_run0 := by decide +kernel

private def box13175_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram8_run0.bind (run row13175Orientation.signs 4 0xa521213051203210))).map Grid.toRows)
private def box13175_11_gram8_run32 : Option (Grid 12) := box13175_11_gram8_run32Rows.map Grid.ofRows
private theorem box13175_11_gram8_run32_eq : (box13175_11_gram8_run0.bind (run row13175Orientation.signs 4 0xa521213051203210)) = box13175_11_gram8_run32 := by decide +kernel

private theorem box13175_11_gram8_run : box13175_11_gram7_left.bind (run row13175Orientation.signs 36 0xa5212130512032103297219792a6a296a9859785a875a154a8738753974395439143514350434071a2519270217093b8b3a797855374a354a154b943974395435143904370434031) = box13175_11_gram8_run32 :=
  run_from_eq row13175Orientation.signs 32 4 0xa5212130512032103297219792a6a296a9859785a875a154a8738753974395439143514350434071a2519270217093b8b3a797855374a354a154b943974395435143904370434031 box13175_11_gram8_run0_eq (box13175_11_gram8_run32_eq)

def box13175_11_gram8 : Tree 12 := .close 36 0xa5212130512032103297219792a6a296a9859785a875a154a8738753974395439143514350434071a2519270217093b8b3a797855374a354a154b943974395435143904370434031
private theorem box13175_11_gram8_checked : box13175_11_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram8_run (by decide +kernel)

private def box13175_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram7_right.bind (run row13175Orientation.signs 24 0x312032b993b8219792a6b254b9439743a25142702170a940b3a7a354a154a054914371435143904370435043a0414031))).map Grid.toRows)
private def box13175_11_gram9_run0 : Option (Grid 12) := box13175_11_gram9_run0Rows.map Grid.ofRows
private theorem box13175_11_gram9_run0_eq : (box13175_11_gram7_right.bind (run row13175Orientation.signs 24 0x312032b993b8219792a6b254b9439743a25142702170a940b3a7a354a154a054914371435143904370435043a0414031)) = box13175_11_gram9_run0 := by decide +kernel

private theorem box13175_11_gram9_run : box13175_11_gram7_right.bind (run row13175Orientation.signs 24 0x312032b993b8219792a6b254b9439743a25142702170a940b3a7a354a154a054914371435143904370435043a0414031) = box13175_11_gram9_run0 :=
  box13175_11_gram9_run0_eq

def box13175_11_gram9 : Tree 12 := .close 24 0x312032b993b8219792a6b254b9439743a25142702170a940b3a7a354a154a054914371435143904370435043a0414031
private theorem box13175_11_gram9_checked : box13175_11_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box13175_11_gram9_run (by decide +kernel)

def box13175_11_gram7 : Tree 12 := .split 23 0x93b853b8b3a79785b875a3548753b943954393b853b8b3a742a5b8755174a35470548753a5b754b751b4ba745374 3 4 (42504669767144) box13175_11_gram8 box13175_11_gram9
private theorem box13175_11_gram7_checked : box13175_11_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram7_run box13175_11_gram7_left_eq box13175_11_gram7_right_eq box13175_11_gram8_checked box13175_11_gram9_checked

def box13175_11_gram5 : Tree 12 := .split 4 0xb183814384b34031 4 7 (-100377739040312) box13175_11_gram6 box13175_11_gram7
private theorem box13175_11_gram5_checked : box13175_11_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_11_gram5_run box13175_11_gram5_left_eq box13175_11_gram5_right_eq box13175_11_gram6_checked box13175_11_gram7_checked

private def box13175_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram4_right.bind (run row13175Orientation.signs 3 0x9043a0414031))).map Grid.toRows)
private def box13175_11_gram10_run0 : Option (Grid 12) := box13175_11_gram10_run0Rows.map Grid.ofRows
private theorem box13175_11_gram10_run0_eq : (box13175_11_gram4_right.bind (run row13175Orientation.signs 3 0x9043a0414031)) = box13175_11_gram10_run0 := by decide +kernel

private theorem box13175_11_gram10_run : box13175_11_gram4_right.bind (run row13175Orientation.signs 3 0x9043a0414031) = box13175_11_gram10_run0 :=
  box13175_11_gram10_run0_eq

private def box13175_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram10_run0 0 0 4 7 (-100377739040312) false).map Grid.toRows)
private def box13175_11_gram10_left : Option (Grid 12) := box13175_11_gram10_leftRows.map Grid.ofRows
private theorem box13175_11_gram10_left_eq : splitChild? row13175Orientation.signs box13175_11_gram10_run0 0 0 4 7 (-100377739040312) false = box13175_11_gram10_left := by decide +kernel

private def box13175_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram10_run0 0 0 4 7 (-100377739040312) true).map Grid.toRows)
private def box13175_11_gram10_right : Option (Grid 12) := box13175_11_gram10_rightRows.map Grid.ofRows
private theorem box13175_11_gram10_right_eq : splitChild? row13175Orientation.signs box13175_11_gram10_run0 0 0 4 7 (-100377739040312) true = box13175_11_gram10_right := by decide +kernel

private def box13175_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram10_left.bind (run row13175Orientation.signs 24 0xa296a254429392434231213042103210219792a697a4a9749743914393b874b5b9a497a4a9b7a5b754b797a4ba749743))).map Grid.toRows)
private def box13175_11_gram11_run0 : Option (Grid 12) := box13175_11_gram11_run0Rows.map Grid.ofRows
private theorem box13175_11_gram11_run0_eq : (box13175_11_gram10_left.bind (run row13175Orientation.signs 24 0xa296a254429392434231213042103210219792a697a4a9749743914393b874b5b9a497a4a9b7a5b754b797a4ba749743)) = box13175_11_gram11_run0 := by decide +kernel

private theorem box13175_11_gram11_run : box13175_11_gram10_left.bind (run row13175Orientation.signs 24 0xa296a254429392434231213042103210219792a697a4a9749743914393b874b5b9a497a4a9b7a5b754b797a4ba749743) = box13175_11_gram11_run0 :=
  box13175_11_gram11_run0_eq

def box13175_11_gram11 : Tree 12 := .close 24 0xa296a254429392434231213042103210219792a697a4a9749743914393b874b5b9a497a4a9b7a5b754b797a4ba749743
private theorem box13175_11_gram11_checked : box13175_11_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram11_run (by decide +kernel)

private def box13175_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram10_right.bind (run row13175Orientation.signs 8 0x97a4a940a05450435374a5b754b7ba74))).map Grid.toRows)
private def box13175_11_gram12_run0 : Option (Grid 12) := box13175_11_gram12_run0Rows.map Grid.ofRows
private theorem box13175_11_gram12_run0_eq : (box13175_11_gram10_right.bind (run row13175Orientation.signs 8 0x97a4a940a05450435374a5b754b7ba74)) = box13175_11_gram12_run0 := by decide +kernel

private theorem box13175_11_gram12_run : box13175_11_gram10_right.bind (run row13175Orientation.signs 8 0x97a4a940a05450435374a5b754b7ba74) = box13175_11_gram12_run0 :=
  box13175_11_gram12_run0_eq

private def box13175_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram12_run0 0 0 3 4 (76522068491236) false).map Grid.toRows)
private def box13175_11_gram12_left : Option (Grid 12) := box13175_11_gram12_leftRows.map Grid.ofRows
private theorem box13175_11_gram12_left_eq : splitChild? row13175Orientation.signs box13175_11_gram12_run0 0 0 3 4 (76522068491236) false = box13175_11_gram12_left := by decide +kernel

private def box13175_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram12_run0 0 0 3 4 (76522068491236) true).map Grid.toRows)
private def box13175_11_gram12_right : Option (Grid 12) := box13175_11_gram12_rightRows.map Grid.ofRows
private theorem box13175_11_gram12_right_eq : splitChild? row13175Orientation.signs box13175_11_gram12_run0 0 0 3 4 (76522068491236) true = box13175_11_gram12_right := by decide +kernel

private def box13175_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram12_left.bind (run row13175Orientation.signs 28 0x312032b9219792a6a254b25342533240b3a742a7a296a354b2549271427142702170a94042105374a0549743914371439043704350434031))).map Grid.toRows)
private def box13175_11_gram13_run0 : Option (Grid 12) := box13175_11_gram13_run0Rows.map Grid.ofRows
private theorem box13175_11_gram13_run0_eq : (box13175_11_gram12_left.bind (run row13175Orientation.signs 28 0x312032b9219792a6a254b25342533240b3a742a7a296a354b2549271427142702170a94042105374a0549743914371439043704350434031)) = box13175_11_gram13_run0 := by decide +kernel

private theorem box13175_11_gram13_run : box13175_11_gram12_left.bind (run row13175Orientation.signs 28 0x312032b9219792a6a254b25342533240b3a742a7a296a354b2549271427142702170a94042105374a0549743914371439043704350434031) = box13175_11_gram13_run0 :=
  box13175_11_gram13_run0_eq

def box13175_11_gram13 : Tree 12 := .close 28 0x312032b9219792a6a254b25342533240b3a742a7a296a354b2549271427142702170a94042105374a0549743914371439043704350434031
private theorem box13175_11_gram13_checked : box13175_11_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram13_run (by decide +kernel)

private def box13175_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram12_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97497439231a94032404210a0b442739143b04390434031))).map Grid.toRows)
private def box13175_11_gram14_run0 : Option (Grid 12) := box13175_11_gram14_run0Rows.map Grid.ofRows
private theorem box13175_11_gram14_run0_eq : (box13175_11_gram12_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97497439231a94032404210a0b442739143b04390434031)) = box13175_11_gram14_run0 := by decide +kernel

private theorem box13175_11_gram14_run : box13175_11_gram12_right.bind (run row13175Orientation.signs 22 0xa296a2544293924342313240213042a792a6a296a97497439231a94032404210a0b442739143b04390434031) = box13175_11_gram14_run0 :=
  box13175_11_gram14_run0_eq

def box13175_11_gram14 : Tree 12 := .close 22 0xa296a2544293924342313240213042a792a6a296a97497439231a94032404210a0b442739143b04390434031
private theorem box13175_11_gram14_checked : box13175_11_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box13175_11_gram14_run (by decide +kernel)

def box13175_11_gram12 : Tree 12 := .split 8 0x97a4a940a05450435374a5b754b7ba74 3 4 (76522068491236) box13175_11_gram13 box13175_11_gram14
private theorem box13175_11_gram12_checked : box13175_11_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram12_run box13175_11_gram12_left_eq box13175_11_gram12_right_eq box13175_11_gram13_checked box13175_11_gram14_checked

def box13175_11_gram10 : Tree 12 := .split 3 0x9043a0414031 4 7 (-100377739040312) box13175_11_gram11 box13175_11_gram12
private theorem box13175_11_gram10_checked : box13175_11_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram10_run box13175_11_gram10_left_eq box13175_11_gram10_right_eq box13175_11_gram11_checked box13175_11_gram12_checked

def box13175_11_gram4 : Tree 12 := .split 2 0xb05454b7 3 4 (59513369129190) box13175_11_gram5 box13175_11_gram10
private theorem box13175_11_gram4_checked : box13175_11_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_11_gram4_run box13175_11_gram4_left_eq box13175_11_gram4_right_eq box13175_11_gram5_checked box13175_11_gram10_checked

private def box13175_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram3_right.bind (run row13175Orientation.signs 15 0x4271a1547054a5b7ba74517451a774a542a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_11_gram15_run0 : Option (Grid 12) := box13175_11_gram15_run0Rows.map Grid.ofRows
private theorem box13175_11_gram15_run0_eq : (box13175_11_gram3_right.bind (run row13175Orientation.signs 15 0x4271a1547054a5b7ba74517451a774a542a551b4a5b754a7b1a797b4ba74)) = box13175_11_gram15_run0 := by decide +kernel

private theorem box13175_11_gram15_run : box13175_11_gram3_right.bind (run row13175Orientation.signs 15 0x4271a1547054a5b7ba74517451a774a542a551b4a5b754a7b1a797b4ba74) = box13175_11_gram15_run0 :=
  box13175_11_gram15_run0_eq

private def box13175_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram15_run0 0 0 3 4 (59513369129190) false).map Grid.toRows)
private def box13175_11_gram15_left : Option (Grid 12) := box13175_11_gram15_leftRows.map Grid.ofRows
private theorem box13175_11_gram15_left_eq : splitChild? row13175Orientation.signs box13175_11_gram15_run0 0 0 3 4 (59513369129190) false = box13175_11_gram15_left := by decide +kernel

private def box13175_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram15_run0 0 0 3 4 (59513369129190) true).map Grid.toRows)
private def box13175_11_gram15_right : Option (Grid 12) := box13175_11_gram15_rightRows.map Grid.ofRows
private theorem box13175_11_gram15_right_eq : splitChild? row13175Orientation.signs box13175_11_gram15_run0 0 0 3 4 (59513369129190) true = box13175_11_gram15_right := by decide +kernel

private def box13175_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram15_left.bind (run row13175Orientation.signs 31 0x90529270972097b895b892a6a9859785b875a875a873875395439243904370435043927142714071a2513270217093b8b3855374a3549743914370434031))).map Grid.toRows)
private def box13175_11_gram16_run0 : Option (Grid 12) := box13175_11_gram16_run0Rows.map Grid.ofRows
private theorem box13175_11_gram16_run0_eq : (box13175_11_gram15_left.bind (run row13175Orientation.signs 31 0x90529270972097b895b892a6a9859785b875a875a873875395439243904370435043927142714071a2513270217093b8b3855374a3549743914370434031)) = box13175_11_gram16_run0 := by decide +kernel

private theorem box13175_11_gram16_run : box13175_11_gram15_left.bind (run row13175Orientation.signs 31 0x90529270972097b895b892a6a9859785b875a875a873875395439243904370435043927142714071a2513270217093b8b3855374a3549743914370434031) = box13175_11_gram16_run0 :=
  box13175_11_gram16_run0_eq

def box13175_11_gram16 : Tree 12 := .close 31 0x90529270972097b895b892a6a9859785b875a875a873875395439243904370435043927142714071a2513270217093b8b3855374a3549743914370434031
private theorem box13175_11_gram16_checked : box13175_11_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram16_run (by decide +kernel)

private def box13175_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram15_right.bind (run row13175Orientation.signs 11 0xa9402130a05450433270534090437043b041a0414031))).map Grid.toRows)
private def box13175_11_gram17_run0 : Option (Grid 12) := box13175_11_gram17_run0Rows.map Grid.ofRows
private theorem box13175_11_gram17_run0_eq : (box13175_11_gram15_right.bind (run row13175Orientation.signs 11 0xa9402130a05450433270534090437043b041a0414031)) = box13175_11_gram17_run0 := by decide +kernel

private theorem box13175_11_gram17_run : box13175_11_gram15_right.bind (run row13175Orientation.signs 11 0xa9402130a05450433270534090437043b041a0414031) = box13175_11_gram17_run0 :=
  box13175_11_gram17_run0_eq

private def box13175_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram17_run0 0 0 3 4 (76522068491236) false).map Grid.toRows)
private def box13175_11_gram17_left : Option (Grid 12) := box13175_11_gram17_leftRows.map Grid.ofRows
private theorem box13175_11_gram17_left_eq : splitChild? row13175Orientation.signs box13175_11_gram17_run0 0 0 3 4 (76522068491236) false = box13175_11_gram17_left := by decide +kernel

private def box13175_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_11_gram17_run0 0 0 3 4 (76522068491236) true).map Grid.toRows)
private def box13175_11_gram17_right : Option (Grid 12) := box13175_11_gram17_rightRows.map Grid.ofRows
private theorem box13175_11_gram17_right_eq : splitChild? row13175Orientation.signs box13175_11_gram17_run0 0 0 3 4 (76522068491236) true = box13175_11_gram17_right := by decide +kernel

private def box13175_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram17_left.bind (run row13175Orientation.signs 21 0x321032b9b3a7219792a6a354b254a25142702170a94053745174a0549743914371439043704350434031))).map Grid.toRows)
private def box13175_11_gram18_run0 : Option (Grid 12) := box13175_11_gram18_run0Rows.map Grid.ofRows
private theorem box13175_11_gram18_run0_eq : (box13175_11_gram17_left.bind (run row13175Orientation.signs 21 0x321032b9b3a7219792a6a354b254a25142702170a94053745174a0549743914371439043704350434031)) = box13175_11_gram18_run0 := by decide +kernel

private theorem box13175_11_gram18_run : box13175_11_gram17_left.bind (run row13175Orientation.signs 21 0x321032b9b3a7219792a6a354b254a25142702170a94053745174a0549743914371439043704350434031) = box13175_11_gram18_run0 :=
  box13175_11_gram18_run0_eq

def box13175_11_gram18 : Tree 12 := .close 21 0x321032b9b3a7219792a6a354b254a25142702170a94053745174a0549743914371439043704350434031
private theorem box13175_11_gram18_checked : box13175_11_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box13175_11_gram18_run (by decide +kernel)

private def box13175_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram17_right.bind (run row13175Orientation.signs 23 0xa352a2513240213042a7a296a35492714270a940324053a7a0b4a3945374517442b3974391437143b04390434031))).map Grid.toRows)
private def box13175_11_gram19_run0 : Option (Grid 12) := box13175_11_gram19_run0Rows.map Grid.ofRows
private theorem box13175_11_gram19_run0_eq : (box13175_11_gram17_right.bind (run row13175Orientation.signs 23 0xa352a2513240213042a7a296a35492714270a940324053a7a0b4a3945374517442b3974391437143b04390434031)) = box13175_11_gram19_run0 := by decide +kernel

private theorem box13175_11_gram19_run : box13175_11_gram17_right.bind (run row13175Orientation.signs 23 0xa352a2513240213042a7a296a35492714270a940324053a7a0b4a3945374517442b3974391437143b04390434031) = box13175_11_gram19_run0 :=
  box13175_11_gram19_run0_eq

def box13175_11_gram19 : Tree 12 := .close 23 0xa352a2513240213042a7a296a35492714270a940324053a7a0b4a3945374517442b3974391437143b04390434031
private theorem box13175_11_gram19_checked : box13175_11_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box13175_11_gram19_run (by decide +kernel)

def box13175_11_gram17 : Tree 12 := .split 11 0xa9402130a05450433270534090437043b041a0414031 3 4 (76522068491236) box13175_11_gram18 box13175_11_gram19
private theorem box13175_11_gram17_checked : box13175_11_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram17_run box13175_11_gram17_left_eq box13175_11_gram17_right_eq box13175_11_gram18_checked box13175_11_gram19_checked

def box13175_11_gram15 : Tree 12 := .split 15 0x4271a1547054a5b7ba74517451a774a542a551b4a5b754a7b1a797b4ba74 3 4 (59513369129190) box13175_11_gram16 box13175_11_gram17
private theorem box13175_11_gram15_checked : box13175_11_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram15_run box13175_11_gram15_left_eq box13175_11_gram15_right_eq box13175_11_gram16_checked box13175_11_gram17_checked

def box13175_11_gram3 : Tree 12 := .split 1 0x4031 4 7 (-81767808874633) box13175_11_gram4 box13175_11_gram15
private theorem box13175_11_gram3_checked : box13175_11_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_11_gram3_run box13175_11_gram3_left_eq box13175_11_gram3_right_eq box13175_11_gram4_checked box13175_11_gram15_checked

private def box13175_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram2_right.bind (run row13175Orientation.signs 32 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a792a6a296a0b4a39497439143b04390436072923142314031a9403240213043104210a0b4b194b0949143b0439043704340313240431042104031431042b34031))).map Grid.toRows)
private def box13175_11_gram20_run0 : Option (Grid 12) := box13175_11_gram20_run0Rows.map Grid.ofRows
private theorem box13175_11_gram20_run0_eq : (box13175_11_gram2_right.bind (run row13175Orientation.signs 32 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a792a6a296a0b4a39497439143b04390436072923142314031a9403240213043104210a0b4b194b0949143b0439043704340313240431042104031431042b34031)) = box13175_11_gram20_run0 := by decide +kernel

private def box13175_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_11_gram20_run0.bind (run row13175Orientation.signs 28 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a7))).map Grid.toRows)
private def box13175_11_gram20_run32 : Option (Grid 12) := box13175_11_gram20_run32Rows.map Grid.ofRows
private theorem box13175_11_gram20_run32_eq : (box13175_11_gram20_run0.bind (run row13175Orientation.signs 28 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a7)) = box13175_11_gram20_run32 := by decide +kernel

private theorem box13175_11_gram20_run : box13175_11_gram2_right.bind (run row13175Orientation.signs 60 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a792a6a296a0b4a39497439143b04390436072923142314031a9403240213043104210a0b4b194b0949143b0439043704340313240431042104031431042b34031) = box13175_11_gram20_run32 :=
  run_from_eq row13175Orientation.signs 32 28 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a792a6a296a0b4a39497439143b04390436072923142314031a9403240213043104210a0b4b194b0949143b0439043704340313240431042104031431042b34031 box13175_11_gram20_run0_eq (box13175_11_gram20_run32_eq)

def box13175_11_gram20 : Tree 12 := .close 60 0xa3203210219792a6a296a09672b597b4b9a4a394b243904374a260a2a962906292314231403142b021b0a9403240a23021304310b2a742a792a6a296a0b4a39497439143b04390436072923142314031a9403240213043104210a0b4b194b0949143b0439043704340313240431042104031431042b34031
private theorem box13175_11_gram20_checked : box13175_11_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_11_gram20_run (by decide +kernel)

def box13175_11_gram2 : Tree 12 := .split 7 0x74a554b774a5ba7454b774a554b7 3 4 (93530767853282) box13175_11_gram3 box13175_11_gram20
private theorem box13175_11_gram2_checked : box13175_11_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_11_gram2_run box13175_11_gram2_left_eq box13175_11_gram2_right_eq box13175_11_gram3_checked box13175_11_gram20_checked

def box13175_11_gram0 : Tree 12 := .split 8 0x21309083327043b993b853b842a6a276 4 7 (-118987669205990) box13175_11_gram1 box13175_11_gram2
private theorem box13175_11_gram0_checked : box13175_11_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_11_start = true :=
  Tree.checkToFrom_split_eq box13175_11_gram0_run box13175_11_gram0_left_eq box13175_11_gram0_right_eq box13175_11_gram1_checked box13175_11_gram2_checked

def box13175_11 : CoherenceTree 12 := .box box13175_11_gram0

theorem box13175_11_checked : box13175_11.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13175_11_gram0)
    box13175_11_start_eq box13175_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
