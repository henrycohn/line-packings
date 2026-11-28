module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13175_9_start : Option (Grid 12) := box13175_9_startRows.map Grid.ofRows
private theorem box13175_9_start_eq : (some (angleStart row13175Pattern row13175Cuts (207112806300908, 207482242207841))) = box13175_9_start := by decide +kernel

private def box13175_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270))).map Grid.toRows)
private def box13175_9_gram0_run0 : Option (Grid 12) := box13175_9_gram0_run0Rows.map Grid.ofRows
private theorem box13175_9_gram0_run0_eq : (box13175_9_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270)) = box13175_9_gram0_run0 := by decide +kernel

private theorem box13175_9_gram0_run : box13175_9_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270) = box13175_9_gram0_run0 :=
  box13175_9_gram0_run0_eq

private def box13175_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram0_run0 0 0 4 7 (-118495073442121) false).map Grid.toRows)
private def box13175_9_gram0_left : Option (Grid 12) := box13175_9_gram0_leftRows.map Grid.ofRows
private theorem box13175_9_gram0_left_eq : splitChild? row13175Orientation.signs box13175_9_gram0_run0 0 0 4 7 (-118495073442121) false = box13175_9_gram0_left := by decide +kernel

private def box13175_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram0_run0 0 0 4 7 (-118495073442121) true).map Grid.toRows)
private def box13175_9_gram0_right : Option (Grid 12) := box13175_9_gram0_rightRows.map Grid.ofRows
private theorem box13175_9_gram0_right_eq : splitChild? row13175Orientation.signs box13175_9_gram0_run0 0 0 4 7 (-118495073442121) true = box13175_9_gram0_right := by decide +kernel

private def box13175_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_9_gram1_run0 : Option (Grid 12) := box13175_9_gram1_run0Rows.map Grid.ofRows
private theorem box13175_9_gram1_run0_eq : (box13175_9_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_9_gram1_run0 := by decide +kernel

private theorem box13175_9_gram1_run : box13175_9_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_9_gram1_run0 :=
  box13175_9_gram1_run0_eq

def box13175_9_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_9_gram1_checked : box13175_9_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram1_run (by decide +kernel)

private def box13175_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram0_right.bind (run row13175Orientation.signs 4 0x54b774a554b774a5))).map Grid.toRows)
private def box13175_9_gram2_run0 : Option (Grid 12) := box13175_9_gram2_run0Rows.map Grid.ofRows
private theorem box13175_9_gram2_run0_eq : (box13175_9_gram0_right.bind (run row13175Orientation.signs 4 0x54b774a554b774a5)) = box13175_9_gram2_run0 := by decide +kernel

private theorem box13175_9_gram2_run : box13175_9_gram0_right.bind (run row13175Orientation.signs 4 0x54b774a554b774a5) = box13175_9_gram2_run0 :=
  box13175_9_gram2_run0_eq

private def box13175_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram2_run0 0 0 3 4 (91369262272683) false).map Grid.toRows)
private def box13175_9_gram2_left : Option (Grid 12) := box13175_9_gram2_leftRows.map Grid.ofRows
private theorem box13175_9_gram2_left_eq : splitChild? row13175Orientation.signs box13175_9_gram2_run0 0 0 3 4 (91369262272683) false = box13175_9_gram2_left := by decide +kernel

private def box13175_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram2_run0 0 0 3 4 (91369262272683) true).map Grid.toRows)
private def box13175_9_gram2_right : Option (Grid 12) := box13175_9_gram2_rightRows.map Grid.ofRows
private theorem box13175_9_gram2_right_eq : splitChild? row13175Orientation.signs box13175_9_gram2_run0 0 0 3 4 (91369262272683) true = box13175_9_gram2_right := by decide +kernel

private def box13175_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_9_gram3_run0 : Option (Grid 12) := box13175_9_gram3_run0Rows.map Grid.ofRows
private theorem box13175_9_gram3_run0_eq : (box13175_9_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_9_gram3_run0 := by decide +kernel

private theorem box13175_9_gram3_run : box13175_9_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_9_gram3_run0 :=
  box13175_9_gram3_run0_eq

private def box13175_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram3_run0 0 0 4 7 (-80816087769659) false).map Grid.toRows)
private def box13175_9_gram3_left : Option (Grid 12) := box13175_9_gram3_leftRows.map Grid.ofRows
private theorem box13175_9_gram3_left_eq : splitChild? row13175Orientation.signs box13175_9_gram3_run0 0 0 4 7 (-80816087769659) false = box13175_9_gram3_left := by decide +kernel

private def box13175_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram3_run0 0 0 4 7 (-80816087769659) true).map Grid.toRows)
private def box13175_9_gram3_right : Option (Grid 12) := box13175_9_gram3_rightRows.map Grid.ofRows
private theorem box13175_9_gram3_right_eq : splitChild? row13175Orientation.signs box13175_9_gram3_run0 0 0 4 7 (-80816087769659) true = box13175_9_gram3_right := by decide +kernel

private def box13175_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7))).map Grid.toRows)
private def box13175_9_gram4_run0 : Option (Grid 12) := box13175_9_gram4_run0Rows.map Grid.ofRows
private theorem box13175_9_gram4_run0_eq : (box13175_9_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7)) = box13175_9_gram4_run0 := by decide +kernel

private theorem box13175_9_gram4_run : box13175_9_gram3_left.bind (run row13175Orientation.signs 2 0xb05454b7) = box13175_9_gram4_run0 :=
  box13175_9_gram4_run0_eq

private def box13175_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram4_run0 0 0 3 4 (57343334567298) false).map Grid.toRows)
private def box13175_9_gram4_left : Option (Grid 12) := box13175_9_gram4_leftRows.map Grid.ofRows
private theorem box13175_9_gram4_left_eq : splitChild? row13175Orientation.signs box13175_9_gram4_run0 0 0 3 4 (57343334567298) false = box13175_9_gram4_left := by decide +kernel

private def box13175_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram4_run0 0 0 3 4 (57343334567298) true).map Grid.toRows)
private def box13175_9_gram4_right : Option (Grid 12) := box13175_9_gram4_rightRows.map Grid.ofRows
private theorem box13175_9_gram4_right_eq : splitChild? row13175Orientation.signs box13175_9_gram4_run0 0 0 3 4 (57343334567298) true = box13175_9_gram4_right := by decide +kernel

private def box13175_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031))).map Grid.toRows)
private def box13175_9_gram5_run0 : Option (Grid 12) := box13175_9_gram5_run0Rows.map Grid.ofRows
private theorem box13175_9_gram5_run0_eq : (box13175_9_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031)) = box13175_9_gram5_run0 := by decide +kernel

private theorem box13175_9_gram5_run : box13175_9_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031) = box13175_9_gram5_run0 :=
  box13175_9_gram5_run0_eq

private def box13175_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram5_run0 0 0 4 7 (-99655580605890) false).map Grid.toRows)
private def box13175_9_gram5_left : Option (Grid 12) := box13175_9_gram5_leftRows.map Grid.ofRows
private theorem box13175_9_gram5_left_eq : splitChild? row13175Orientation.signs box13175_9_gram5_run0 0 0 4 7 (-99655580605890) false = box13175_9_gram5_left := by decide +kernel

private def box13175_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram5_run0 0 0 4 7 (-99655580605890) true).map Grid.toRows)
private def box13175_9_gram5_right : Option (Grid 12) := box13175_9_gram5_rightRows.map Grid.ofRows
private theorem box13175_9_gram5_right_eq : splitChild? row13175Orientation.signs box13175_9_gram5_run0 0 0 4 7 (-99655580605890) true = box13175_9_gram5_right := by decide +kernel

private def box13175_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram5_left.bind (run row13175Orientation.signs 32 0x4392927142512130321093b83297219792a6a9745174a9b3b94397439143a251217093b8a5b754b7b3a774b5a1b451b4ba74b1745174b183b943704393b854b7b3a774b59754a3547054b94395435043a5b754b7b3a7a3b4ba745374))).map Grid.toRows)
private def box13175_9_gram6_run0 : Option (Grid 12) := box13175_9_gram6_run0Rows.map Grid.ofRows
private theorem box13175_9_gram6_run0_eq : (box13175_9_gram5_left.bind (run row13175Orientation.signs 32 0x4392927142512130321093b83297219792a6a9745174a9b3b94397439143a251217093b8a5b754b7b3a774b5a1b451b4ba74b1745174b183b943704393b854b7b3a774b59754a3547054b94395435043a5b754b7b3a7a3b4ba745374)) = box13175_9_gram6_run0 := by decide +kernel

private def box13175_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram6_run0.bind (run row13175Orientation.signs 14 0x4392927142512130321093b83297219792a6a9745174a9b3b9439743))).map Grid.toRows)
private def box13175_9_gram6_run32 : Option (Grid 12) := box13175_9_gram6_run32Rows.map Grid.ofRows
private theorem box13175_9_gram6_run32_eq : (box13175_9_gram6_run0.bind (run row13175Orientation.signs 14 0x4392927142512130321093b83297219792a6a9745174a9b3b9439743)) = box13175_9_gram6_run32 := by decide +kernel

private theorem box13175_9_gram6_run : box13175_9_gram5_left.bind (run row13175Orientation.signs 46 0x4392927142512130321093b83297219792a6a9745174a9b3b94397439143a251217093b8a5b754b7b3a774b5a1b451b4ba74b1745174b183b943704393b854b7b3a774b59754a3547054b94395435043a5b754b7b3a7a3b4ba745374) = box13175_9_gram6_run32 :=
  run_from_eq row13175Orientation.signs 32 14 0x4392927142512130321093b83297219792a6a9745174a9b3b94397439143a251217093b8a5b754b7b3a774b5a1b451b4ba74b1745174b183b943704393b854b7b3a774b59754a3547054b94395435043a5b754b7b3a7a3b4ba745374 box13175_9_gram6_run0_eq (box13175_9_gram6_run32_eq)

def box13175_9_gram6 : Tree 12 := .close 46 0x4392927142512130321093b83297219792a6a9745174a9b3b94397439143a251217093b8a5b754b7b3a774b5a1b451b4ba74b1745174b183b943704393b854b7b3a774b59754a3547054b94395435043a5b754b7b3a7a3b4ba745374
private theorem box13175_9_gram6_checked : box13175_9_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram6_run (by decide +kernel)

private def box13175_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram5_right.bind (run row13175Orientation.signs 32 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b94395439043704350434071704392714071a251217093b8b3a7a875a354a154a8738753b94397439143704393b853b8b3a79785b8755174a3547054875395435043a5b754b7ba745374))).map Grid.toRows)
private def box13175_9_gram7_run0 : Option (Grid 12) := box13175_9_gram7_run0Rows.map Grid.ofRows
private theorem box13175_9_gram7_run0_eq : (box13175_9_gram5_right.bind (run row13175Orientation.signs 32 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b94395439043704350434071704392714071a251217093b8b3a7a875a354a154a8738753b94397439143704393b853b8b3a79785b8755174a3547054875395435043a5b754b7ba745374)) = box13175_9_gram7_run0 := by decide +kernel

private def box13175_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram7_run0.bind (run row13175Orientation.signs 19 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b9439543904370435043))).map Grid.toRows)
private def box13175_9_gram7_run32 : Option (Grid 12) := box13175_9_gram7_run32Rows.map Grid.ofRows
private theorem box13175_9_gram7_run32_eq : (box13175_9_gram7_run0.bind (run row13175Orientation.signs 19 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b9439543904370435043)) = box13175_9_gram7_run32 := by decide +kernel

private theorem box13175_9_gram7_run : box13175_9_gram5_right.bind (run row13175Orientation.signs 51 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b94395439043704350434071704392714071a251217093b8b3a7a875a354a154a8738753b94397439143704393b853b8b3a79785b8755174a3547054875395435043a5b754b7ba745374) = box13175_9_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 19 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b94395439043704350434071704392714071a251217093b8b3a7a875a354a154a8738753b94397439143704393b853b8b3a79785b8755174a3547054875395435043a5b754b7ba745374 box13175_9_gram7_run0_eq (box13175_9_gram7_run32_eq)

private def box13175_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram7_run32 0 0 3 4 (40330370714606) false).map Grid.toRows)
private def box13175_9_gram7_left : Option (Grid 12) := box13175_9_gram7_leftRows.map Grid.ofRows
private theorem box13175_9_gram7_left_eq : splitChild? row13175Orientation.signs box13175_9_gram7_run32 0 0 3 4 (40330370714606) false = box13175_9_gram7_left := by decide +kernel

private def box13175_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram7_run32 0 0 3 4 (40330370714606) true).map Grid.toRows)
private def box13175_9_gram7_right : Option (Grid 12) := box13175_9_gram7_rightRows.map Grid.ofRows
private theorem box13175_9_gram7_right_eq : splitChild? row13175Orientation.signs box13175_9_gram7_run32 0 0 3 4 (40330370714606) true = box13175_9_gram7_right := by decide +kernel

private def box13175_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram7_left.bind (run row13175Orientation.signs 13 0xa296a25192702170a9b79785b943974395435143904370434031))).map Grid.toRows)
private def box13175_9_gram8_run0 : Option (Grid 12) := box13175_9_gram8_run0Rows.map Grid.ofRows
private theorem box13175_9_gram8_run0_eq : (box13175_9_gram7_left.bind (run row13175Orientation.signs 13 0xa296a25192702170a9b79785b943974395435143904370434031)) = box13175_9_gram8_run0 := by decide +kernel

private theorem box13175_9_gram8_run : box13175_9_gram7_left.bind (run row13175Orientation.signs 13 0xa296a25192702170a9b79785b943974395435143904370434031) = box13175_9_gram8_run0 :=
  box13175_9_gram8_run0_eq

def box13175_9_gram8 : Tree 12 := .close 13 0xa296a25192702170a9b79785b943974395435143904370434031
private theorem box13175_9_gram8_checked : box13175_9_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram8_run (by decide +kernel)

private def box13175_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram7_right.bind (run row13175Orientation.signs 22 0x9532957192709170974093409720952051203210219792a6a985537497439543914371439043704350434031))).map Grid.toRows)
private def box13175_9_gram9_run0 : Option (Grid 12) := box13175_9_gram9_run0Rows.map Grid.ofRows
private theorem box13175_9_gram9_run0_eq : (box13175_9_gram7_right.bind (run row13175Orientation.signs 22 0x9532957192709170974093409720952051203210219792a6a985537497439543914371439043704350434031)) = box13175_9_gram9_run0 := by decide +kernel

private theorem box13175_9_gram9_run : box13175_9_gram7_right.bind (run row13175Orientation.signs 22 0x9532957192709170974093409720952051203210219792a6a985537497439543914371439043704350434031) = box13175_9_gram9_run0 :=
  box13175_9_gram9_run0_eq

def box13175_9_gram9 : Tree 12 := .close 22 0x9532957192709170974093409720952051203210219792a6a985537497439543914371439043704350434031
private theorem box13175_9_gram9_checked : box13175_9_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box13175_9_gram9_run (by decide +kernel)

def box13175_9_gram7 : Tree 12 := .split 51 0x9052927093b892a6a9859785b94395439052a251217093b892a6a985b94395439043704350434071704392714071a251217093b8b3a7a875a354a154a8738753b94397439143704393b853b8b3a79785b8755174a3547054875395435043a5b754b7ba745374 3 4 (40330370714606) box13175_9_gram8 box13175_9_gram9
private theorem box13175_9_gram7_checked : box13175_9_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram7_run box13175_9_gram7_left_eq box13175_9_gram7_right_eq box13175_9_gram8_checked box13175_9_gram9_checked

def box13175_9_gram5 : Tree 12 := .split 5 0x51b4b183814384b34031 4 7 (-99655580605890) box13175_9_gram6 box13175_9_gram7
private theorem box13175_9_gram5_checked : box13175_9_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_9_gram5_run box13175_9_gram5_left_eq box13175_9_gram5_right_eq box13175_9_gram6_checked box13175_9_gram7_checked

private def box13175_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421091434031))).map Grid.toRows)
private def box13175_9_gram10_run0 : Option (Grid 12) := box13175_9_gram10_run0Rows.map Grid.ofRows
private theorem box13175_9_gram10_run0_eq : (box13175_9_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421091434031)) = box13175_9_gram10_run0 := by decide +kernel

private theorem box13175_9_gram10_run : box13175_9_gram4_right.bind (run row13175Orientation.signs 5 0x53405140421091434031) = box13175_9_gram10_run0 :=
  box13175_9_gram10_run0_eq

private def box13175_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram10_run0 0 0 4 7 (-99655580605890) false).map Grid.toRows)
private def box13175_9_gram10_left : Option (Grid 12) := box13175_9_gram10_leftRows.map Grid.ofRows
private theorem box13175_9_gram10_left_eq : splitChild? row13175Orientation.signs box13175_9_gram10_run0 0 0 4 7 (-99655580605890) false = box13175_9_gram10_left := by decide +kernel

private def box13175_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram10_run0 0 0 4 7 (-99655580605890) true).map Grid.toRows)
private def box13175_9_gram10_right : Option (Grid 12) := box13175_9_gram10_rightRows.map Grid.ofRows
private theorem box13175_9_gram10_right_eq : splitChild? row13175Orientation.signs box13175_9_gram10_run0 0 0 4 7 (-99655580605890) true = box13175_9_gram10_right := by decide +kernel

private def box13175_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram10_left.bind (run row13175Orientation.signs 25 0x934242312130321042a7219792a6a29697a4a974974391439271213093b874b5b9a497a43240a9b754b797a4ba7442739743))).map Grid.toRows)
private def box13175_9_gram11_run0 : Option (Grid 12) := box13175_9_gram11_run0Rows.map Grid.ofRows
private theorem box13175_9_gram11_run0_eq : (box13175_9_gram10_left.bind (run row13175Orientation.signs 25 0x934242312130321042a7219792a6a29697a4a974974391439271213093b874b5b9a497a43240a9b754b797a4ba7442739743)) = box13175_9_gram11_run0 := by decide +kernel

private theorem box13175_9_gram11_run : box13175_9_gram10_left.bind (run row13175Orientation.signs 25 0x934242312130321042a7219792a6a29697a4a974974391439271213093b874b5b9a497a43240a9b754b797a4ba7442739743) = box13175_9_gram11_run0 :=
  box13175_9_gram11_run0_eq

def box13175_9_gram11 : Tree 12 := .close 25 0x934242312130321042a7219792a6a29697a4a974974391439271213093b874b5b9a497a43240a9b754b797a4ba7442739743
private theorem box13175_9_gram11_checked : box13175_9_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram11_run (by decide +kernel)

private def box13175_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram10_right.bind (run row13175Orientation.signs 11 0x97a4a9409043a1545174a0545043a5b754b7a0b4ba74))).map Grid.toRows)
private def box13175_9_gram12_run0 : Option (Grid 12) := box13175_9_gram12_run0Rows.map Grid.ofRows
private theorem box13175_9_gram12_run0_eq : (box13175_9_gram10_right.bind (run row13175Orientation.signs 11 0x97a4a9409043a1545174a0545043a5b754b7a0b4ba74)) = box13175_9_gram12_run0 := by decide +kernel

private theorem box13175_9_gram12_run : box13175_9_gram10_right.bind (run row13175Orientation.signs 11 0x97a4a9409043a1545174a0545043a5b754b7a0b4ba74) = box13175_9_gram12_run0 :=
  box13175_9_gram12_run0_eq

private def box13175_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram12_run0 0 0 3 4 (74356298419990) false).map Grid.toRows)
private def box13175_9_gram12_left : Option (Grid 12) := box13175_9_gram12_leftRows.map Grid.ofRows
private theorem box13175_9_gram12_left_eq : splitChild? row13175Orientation.signs box13175_9_gram12_run0 0 0 3 4 (74356298419990) false = box13175_9_gram12_left := by decide +kernel

private def box13175_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram12_run0 0 0 3 4 (74356298419990) true).map Grid.toRows)
private def box13175_9_gram12_right : Option (Grid 12) := box13175_9_gram12_rightRows.map Grid.ofRows
private theorem box13175_9_gram12_right_eq : splitChild? row13175Orientation.signs box13175_9_gram12_run0 0 0 3 4 (74356298419990) true = box13175_9_gram12_right := by decide +kernel

private def box13175_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram12_left.bind (run row13175Orientation.signs 23 0x312032b993b8b3a7219792a6a394b254b943a9714271a25142702170b3a7a3745174a35497439143714370434031))).map Grid.toRows)
private def box13175_9_gram13_run0 : Option (Grid 12) := box13175_9_gram13_run0Rows.map Grid.ofRows
private theorem box13175_9_gram13_run0_eq : (box13175_9_gram12_left.bind (run row13175Orientation.signs 23 0x312032b993b8b3a7219792a6a394b254b943a9714271a25142702170b3a7a3745174a35497439143714370434031)) = box13175_9_gram13_run0 := by decide +kernel

private theorem box13175_9_gram13_run : box13175_9_gram12_left.bind (run row13175Orientation.signs 23 0x312032b993b8b3a7219792a6a394b254b943a9714271a25142702170b3a7a3745174a35497439143714370434031) = box13175_9_gram13_run0 :=
  box13175_9_gram13_run0_eq

def box13175_9_gram13 : Tree 12 := .close 23 0x312032b993b8b3a7219792a6a394b254b943a9714271a25142702170b3a7a3745174a35497439143714370434031
private theorem box13175_9_gram13_checked : box13175_9_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram13_run (by decide +kernel)

private def box13175_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram12_right.bind (run row13175Orientation.signs 20 0x9342324142312130321042a7219792a6a29697a4a9749271a940a0b4974391437143b04390434031))).map Grid.toRows)
private def box13175_9_gram14_run0 : Option (Grid 12) := box13175_9_gram14_run0Rows.map Grid.ofRows
private theorem box13175_9_gram14_run0_eq : (box13175_9_gram12_right.bind (run row13175Orientation.signs 20 0x9342324142312130321042a7219792a6a29697a4a9749271a940a0b4974391437143b04390434031)) = box13175_9_gram14_run0 := by decide +kernel

private theorem box13175_9_gram14_run : box13175_9_gram12_right.bind (run row13175Orientation.signs 20 0x9342324142312130321042a7219792a6a29697a4a9749271a940a0b4974391437143b04390434031) = box13175_9_gram14_run0 :=
  box13175_9_gram14_run0_eq

def box13175_9_gram14 : Tree 12 := .close 20 0x9342324142312130321042a7219792a6a29697a4a9749271a940a0b4974391437143b04390434031
private theorem box13175_9_gram14_checked : box13175_9_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box13175_9_gram14_run (by decide +kernel)

def box13175_9_gram12 : Tree 12 := .split 11 0x97a4a9409043a1545174a0545043a5b754b7a0b4ba74 3 4 (74356298419990) box13175_9_gram13 box13175_9_gram14
private theorem box13175_9_gram12_checked : box13175_9_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram12_run box13175_9_gram12_left_eq box13175_9_gram12_right_eq box13175_9_gram13_checked box13175_9_gram14_checked

def box13175_9_gram10 : Tree 12 := .split 5 0x53405140421091434031 4 7 (-99655580605890) box13175_9_gram11 box13175_9_gram12
private theorem box13175_9_gram10_checked : box13175_9_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram10_run box13175_9_gram10_left_eq box13175_9_gram10_right_eq box13175_9_gram11_checked box13175_9_gram12_checked

def box13175_9_gram4 : Tree 12 := .split 2 0xb05454b7 3 4 (57343334567298) box13175_9_gram5 box13175_9_gram10
private theorem box13175_9_gram4_checked : box13175_9_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_9_gram4_run box13175_9_gram4_left_eq box13175_9_gram4_right_eq box13175_9_gram5_checked box13175_9_gram10_checked

private def box13175_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram3_right.bind (run row13175Orientation.signs 12 0xa5b7ba745174705451a774a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_9_gram15_run0 : Option (Grid 12) := box13175_9_gram15_run0Rows.map Grid.ofRows
private theorem box13175_9_gram15_run0_eq : (box13175_9_gram3_right.bind (run row13175Orientation.signs 12 0xa5b7ba745174705451a774a551b4a5b754a7b1a797b4ba74)) = box13175_9_gram15_run0 := by decide +kernel

private theorem box13175_9_gram15_run : box13175_9_gram3_right.bind (run row13175Orientation.signs 12 0xa5b7ba745174705451a774a551b4a5b754a7b1a797b4ba74) = box13175_9_gram15_run0 :=
  box13175_9_gram15_run0_eq

private def box13175_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram15_run0 0 0 3 4 (57343334567298) false).map Grid.toRows)
private def box13175_9_gram15_left : Option (Grid 12) := box13175_9_gram15_leftRows.map Grid.ofRows
private theorem box13175_9_gram15_left_eq : splitChild? row13175Orientation.signs box13175_9_gram15_run0 0 0 3 4 (57343334567298) false = box13175_9_gram15_left := by decide +kernel

private def box13175_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram15_run0 0 0 3 4 (57343334567298) true).map Grid.toRows)
private def box13175_9_gram15_right : Option (Grid 12) := box13175_9_gram15_rightRows.map Grid.ofRows
private theorem box13175_9_gram15_right_eq : splitChild? row13175Orientation.signs box13175_9_gram15_run0 0 0 3 4 (57343334567298) true = box13175_9_gram15_right := by decide +kernel

private def box13175_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram15_left.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a87387539543924392714271a25142513270217093b86497b385a37553749743914370434031))).map Grid.toRows)
private def box13175_9_gram16_run0 : Option (Grid 12) := box13175_9_gram16_run0Rows.map Grid.ofRows
private theorem box13175_9_gram16_run0_eq : (box13175_9_gram15_left.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a87387539543924392714271a25142513270217093b86497b385a37553749743914370434031)) = box13175_9_gram16_run0 := by decide +kernel

private theorem box13175_9_gram16_run : box13175_9_gram15_left.bind (run row13175Orientation.signs 26 0x429792a642a6a296a9859785a875a87387539543924392714271a25142513270217093b86497b385a37553749743914370434031) = box13175_9_gram16_run0 :=
  box13175_9_gram16_run0_eq

def box13175_9_gram16 : Tree 12 := .close 26 0x429792a642a6a296a9859785a875a87387539543924392714271a25142513270217093b86497b385a37553749743914370434031
private theorem box13175_9_gram16_checked : box13175_9_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram16_run (by decide +kernel)

private def box13175_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram15_right.bind (run row13175Orientation.signs 18 0x875393b8b3a7a296a35492712170a9405374a05497439143904370435341b041a0414031))).map Grid.toRows)
private def box13175_9_gram17_run0 : Option (Grid 12) := box13175_9_gram17_run0Rows.map Grid.ofRows
private theorem box13175_9_gram17_run0_eq : (box13175_9_gram15_right.bind (run row13175Orientation.signs 18 0x875393b8b3a7a296a35492712170a9405374a05497439143904370435341b041a0414031)) = box13175_9_gram17_run0 := by decide +kernel

private theorem box13175_9_gram17_run : box13175_9_gram15_right.bind (run row13175Orientation.signs 18 0x875393b8b3a7a296a35492712170a9405374a05497439143904370435341b041a0414031) = box13175_9_gram17_run0 :=
  box13175_9_gram17_run0_eq

private def box13175_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram17_run0 0 0 3 4 (74356298419990) false).map Grid.toRows)
private def box13175_9_gram17_left : Option (Grid 12) := box13175_9_gram17_leftRows.map Grid.ofRows
private theorem box13175_9_gram17_left_eq : splitChild? row13175Orientation.signs box13175_9_gram17_run0 0 0 3 4 (74356298419990) false = box13175_9_gram17_left := by decide +kernel

private def box13175_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_9_gram17_run0 0 0 3 4 (74356298419990) true).map Grid.toRows)
private def box13175_9_gram17_right : Option (Grid 12) := box13175_9_gram17_rightRows.map Grid.ofRows
private theorem box13175_9_gram17_right_eq : splitChild? row13175Orientation.signs box13175_9_gram17_run0 0 0 3 4 (74356298419990) true = box13175_9_gram17_right := by decide +kernel

private def box13175_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram17_left.bind (run row13175Orientation.signs 17 0xa296a9629271a2512170a94097855174a05497439543914371439043704350434031))).map Grid.toRows)
private def box13175_9_gram18_run0 : Option (Grid 12) := box13175_9_gram18_run0Rows.map Grid.ofRows
private theorem box13175_9_gram18_run0_eq : (box13175_9_gram17_left.bind (run row13175Orientation.signs 17 0xa296a9629271a2512170a94097855174a05497439543914371439043704350434031)) = box13175_9_gram18_run0 := by decide +kernel

private theorem box13175_9_gram18_run : box13175_9_gram17_left.bind (run row13175Orientation.signs 17 0xa296a9629271a2512170a94097855174a05497439543914371439043704350434031) = box13175_9_gram18_run0 :=
  box13175_9_gram18_run0_eq

def box13175_9_gram18 : Tree 12 := .close 17 0xa296a9629271a2512170a94097855174a05497439543914371439043704350434031
private theorem box13175_9_gram18_checked : box13175_9_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box13175_9_gram18_run (by decide +kernel)

private def box13175_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram17_right.bind (run row13175Orientation.signs 18 0x3120219792a6a2512170a940a1b4a0b4b1749743b143914371435143b043904370434031))).map Grid.toRows)
private def box13175_9_gram19_run0 : Option (Grid 12) := box13175_9_gram19_run0Rows.map Grid.ofRows
private theorem box13175_9_gram19_run0_eq : (box13175_9_gram17_right.bind (run row13175Orientation.signs 18 0x3120219792a6a2512170a940a1b4a0b4b1749743b143914371435143b043904370434031)) = box13175_9_gram19_run0 := by decide +kernel

private theorem box13175_9_gram19_run : box13175_9_gram17_right.bind (run row13175Orientation.signs 18 0x3120219792a6a2512170a940a1b4a0b4b1749743b143914371435143b043904370434031) = box13175_9_gram19_run0 :=
  box13175_9_gram19_run0_eq

def box13175_9_gram19 : Tree 12 := .close 18 0x3120219792a6a2512170a940a1b4a0b4b1749743b143914371435143b043904370434031
private theorem box13175_9_gram19_checked : box13175_9_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box13175_9_gram19_run (by decide +kernel)

def box13175_9_gram17 : Tree 12 := .split 18 0x875393b8b3a7a296a35492712170a9405374a05497439143904370435341b041a0414031 3 4 (74356298419990) box13175_9_gram18 box13175_9_gram19
private theorem box13175_9_gram17_checked : box13175_9_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram17_run box13175_9_gram17_left_eq box13175_9_gram17_right_eq box13175_9_gram18_checked box13175_9_gram19_checked

def box13175_9_gram15 : Tree 12 := .split 12 0xa5b7ba745174705451a774a551b4a5b754a7b1a797b4ba74 3 4 (57343334567298) box13175_9_gram16 box13175_9_gram17
private theorem box13175_9_gram15_checked : box13175_9_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram15_run box13175_9_gram15_left_eq box13175_9_gram15_right_eq box13175_9_gram16_checked box13175_9_gram17_checked

def box13175_9_gram3 : Tree 12 := .split 1 0x4031 4 7 (-80816087769659) box13175_9_gram4 box13175_9_gram15
private theorem box13175_9_gram3_checked : box13175_9_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_9_gram3_run box13175_9_gram3_left_eq box13175_9_gram3_right_eq box13175_9_gram4_checked box13175_9_gram15_checked

private def box13175_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a2423142b03240a2302130b2a7a296a0b4a394b043923142314031a9403240213043104210a0b49143b04390434031324043104210b094904340314310ba7442b34031))).map Grid.toRows)
private def box13175_9_gram20_run0 : Option (Grid 12) := box13175_9_gram20_run0Rows.map Grid.ofRows
private theorem box13175_9_gram20_run0_eq : (box13175_9_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a2423142b03240a2302130b2a7a296a0b4a394b043923142314031a9403240213043104210a0b49143b04390434031324043104210b094904340314310ba7442b34031)) = box13175_9_gram20_run0 := by decide +kernel

private def box13175_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_9_gram20_run0.bind (run row13175Orientation.signs 4 0x42b542a554a24231))).map Grid.toRows)
private def box13175_9_gram20_run32 : Option (Grid 12) := box13175_9_gram20_run32Rows.map Grid.ofRows
private theorem box13175_9_gram20_run32_eq : (box13175_9_gram20_run0.bind (run row13175Orientation.signs 4 0x42b542a554a24231)) = box13175_9_gram20_run32 := by decide +kernel

private theorem box13175_9_gram20_run : box13175_9_gram2_right.bind (run row13175Orientation.signs 36 0x42b542a554a2423142b03240a2302130b2a7a296a0b4a394b043923142314031a9403240213043104210a0b49143b04390434031324043104210b094904340314310ba7442b34031) = box13175_9_gram20_run32 :=
  run_from_eq row13175Orientation.signs 32 4 0x42b542a554a2423142b03240a2302130b2a7a296a0b4a394b043923142314031a9403240213043104210a0b49143b04390434031324043104210b094904340314310ba7442b34031 box13175_9_gram20_run0_eq (box13175_9_gram20_run32_eq)

def box13175_9_gram20 : Tree 12 := .close 36 0x42b542a554a2423142b03240a2302130b2a7a296a0b4a394b043923142314031a9403240213043104210a0b49143b04390434031324043104210b094904340314310ba7442b34031
private theorem box13175_9_gram20_checked : box13175_9_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_9_gram20_run (by decide +kernel)

def box13175_9_gram2 : Tree 12 := .split 4 0x54b774a554b774a5 3 4 (91369262272683) box13175_9_gram3 box13175_9_gram20
private theorem box13175_9_gram2_checked : box13175_9_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_9_gram2_run box13175_9_gram2_left_eq box13175_9_gram2_right_eq box13175_9_gram3_checked box13175_9_gram20_checked

def box13175_9_gram0 : Tree 12 := .split 6 0x9083213043b993b853b83270 4 7 (-118495073442121) box13175_9_gram1 box13175_9_gram2
private theorem box13175_9_gram0_checked : box13175_9_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_9_start = true :=
  Tree.checkToFrom_split_eq box13175_9_gram0_run box13175_9_gram0_left_eq box13175_9_gram0_right_eq box13175_9_gram1_checked box13175_9_gram2_checked

def box13175_9 : CoherenceTree 12 := .box box13175_9_gram0

theorem box13175_9_checked : box13175_9.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13175_9_gram0)
    box13175_9_start_eq box13175_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
