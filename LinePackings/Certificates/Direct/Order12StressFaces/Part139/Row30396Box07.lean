module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30396_7_start : Option (Grid 12) := box30396_7_startRows.map Grid.ofRows
private theorem box30396_7_start_eq : (some (angleStart row30396Pattern row30396Cuts (207112806300908, 207482242207841))) = box30396_7_start := by decide +kernel

private def box30396_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063))).map Grid.toRows)
private def box30396_7_gram0_run0 : Option (Grid 12) := box30396_7_gram0_run0Rows.map Grid.ofRows
private theorem box30396_7_gram0_run0_eq : (box30396_7_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063)) = box30396_7_gram0_run0 := by decide +kernel

private theorem box30396_7_gram0_run : box30396_7_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a3847263a0637063) = box30396_7_gram0_run0 :=
  box30396_7_gram0_run0_eq

private def box30396_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram0_run0 0 0 0 6 (69109507392352) false).map Grid.toRows)
private def box30396_7_gram0_left : Option (Grid 12) := box30396_7_gram0_leftRows.map Grid.ofRows
private theorem box30396_7_gram0_left_eq : splitChild? row30396Orientation.signs box30396_7_gram0_run0 0 0 0 6 (69109507392352) false = box30396_7_gram0_left := by decide +kernel

private def box30396_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram0_run0 0 0 0 6 (69109507392352) true).map Grid.toRows)
private def box30396_7_gram0_right : Option (Grid 12) := box30396_7_gram0_rightRows.map Grid.ofRows
private theorem box30396_7_gram0_right_eq : splitChild? row30396Orientation.signs box30396_7_gram0_run0 0 0 0 6 (69109507392352) true = box30396_7_gram0_right := by decide +kernel

private def box30396_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram0_left.bind (run row30396Orientation.signs 6 0x914090634081908680636120))).map Grid.toRows)
private def box30396_7_gram1_run0 : Option (Grid 12) := box30396_7_gram1_run0Rows.map Grid.ofRows
private theorem box30396_7_gram1_run0_eq : (box30396_7_gram0_left.bind (run row30396Orientation.signs 6 0x914090634081908680636120)) = box30396_7_gram1_run0 := by decide +kernel

private theorem box30396_7_gram1_run : box30396_7_gram0_left.bind (run row30396Orientation.signs 6 0x914090634081908680636120) = box30396_7_gram1_run0 :=
  box30396_7_gram1_run0_eq

private def box30396_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram1_run0 0 0 0 6 (46213457127133) false).map Grid.toRows)
private def box30396_7_gram1_left : Option (Grid 12) := box30396_7_gram1_leftRows.map Grid.ofRows
private theorem box30396_7_gram1_left_eq : splitChild? row30396Orientation.signs box30396_7_gram1_run0 0 0 0 6 (46213457127133) false = box30396_7_gram1_left := by decide +kernel

private def box30396_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram1_run0 0 0 0 6 (46213457127133) true).map Grid.toRows)
private def box30396_7_gram1_right : Option (Grid 12) := box30396_7_gram1_rightRows.map Grid.ofRows
private theorem box30396_7_gram1_right_eq : splitChild? row30396Orientation.signs box30396_7_gram1_run0 0 0 0 6 (46213457127133) true = box30396_7_gram1_right := by decide +kernel

private def box30396_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram1_left.bind (run row30396Orientation.signs 16 0xb04142a63180a2603160439671b5b195a0844081648091806180809340939063))).map Grid.toRows)
private def box30396_7_gram2_run0 : Option (Grid 12) := box30396_7_gram2_run0Rows.map Grid.ofRows
private theorem box30396_7_gram2_run0_eq : (box30396_7_gram1_left.bind (run row30396Orientation.signs 16 0xb04142a63180a2603160439671b5b195a0844081648091806180809340939063)) = box30396_7_gram2_run0 := by decide +kernel

private theorem box30396_7_gram2_run : box30396_7_gram1_left.bind (run row30396Orientation.signs 16 0xb04142a63180a2603160439671b5b195a0844081648091806180809340939063) = box30396_7_gram2_run0 :=
  box30396_7_gram2_run0_eq

private def box30396_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram2_run0 0 0 0 6 (34765431994523) false).map Grid.toRows)
private def box30396_7_gram2_left : Option (Grid 12) := box30396_7_gram2_leftRows.map Grid.ofRows
private theorem box30396_7_gram2_left_eq : splitChild? row30396Orientation.signs box30396_7_gram2_run0 0 0 0 6 (34765431994523) false = box30396_7_gram2_left := by decide +kernel

private def box30396_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram2_run0 0 0 0 6 (34765431994523) true).map Grid.toRows)
private def box30396_7_gram2_right : Option (Grid 12) := box30396_7_gram2_rightRows.map Grid.ofRows
private theorem box30396_7_gram2_right_eq : splitChild? row30396Orientation.signs box30396_7_gram2_run0 0 0 0 6 (34765431994523) true = box30396_7_gram2_right := by decide +kernel

private def box30396_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram2_left.bind (run row30396Orientation.signs 32 0x63a7763070b9b097706376a1a361b041b1907160316071b570634063b092b13276a1438091806180218082607160216064307130b3a74396ba9476a38093a96390634063a3616480618032603160))).map Grid.toRows)
private def box30396_7_gram3_run0 : Option (Grid 12) := box30396_7_gram3_run0Rows.map Grid.ofRows
private theorem box30396_7_gram3_run0_eq : (box30396_7_gram2_left.bind (run row30396Orientation.signs 32 0x63a7763070b9b097706376a1a361b041b1907160316071b570634063b092b13276a1438091806180218082607160216064307130b3a74396ba9476a38093a96390634063a3616480618032603160)) = box30396_7_gram3_run0 := by decide +kernel

private def box30396_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram3_run0.bind (run row30396Orientation.signs 7 0x63a7763070b9b097706376a1a361))).map Grid.toRows)
private def box30396_7_gram3_run32 : Option (Grid 12) := box30396_7_gram3_run32Rows.map Grid.ofRows
private theorem box30396_7_gram3_run32_eq : (box30396_7_gram3_run0.bind (run row30396Orientation.signs 7 0x63a7763070b9b097706376a1a361)) = box30396_7_gram3_run32 := by decide +kernel

private theorem box30396_7_gram3_run : box30396_7_gram2_left.bind (run row30396Orientation.signs 39 0x63a7763070b9b097706376a1a361b041b1907160316071b570634063b092b13276a1438091806180218082607160216064307130b3a74396ba9476a38093a96390634063a3616480618032603160) = box30396_7_gram3_run32 :=
  run_from_eq row30396Orientation.signs 32 7 0x63a7763070b9b097706376a1a361b041b1907160316071b570634063b092b13276a1438091806180218082607160216064307130b3a74396ba9476a38093a96390634063a3616480618032603160 box30396_7_gram3_run0_eq (box30396_7_gram3_run32_eq)

def box30396_7_gram3 : Tree 12 := .close 39 0x63a7763070b9b097706376a1a361b041b1907160316071b570634063b092b13276a1438091806180218082607160216064307130b3a74396ba9476a38093a96390634063a3616480618032603160
private theorem box30396_7_gram3_checked : box30396_7_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30396_7_gram3_run (by decide +kernel)

private def box30396_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram2_right.bind (run row30396Orientation.signs 32 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a361648071603160a3b7b3a771b5b6a47063ba43b39276a14081a361b1906480918061807160316071309286729576a380939263826390638243b092a361618032603160))).map Grid.toRows)
private def box30396_7_gram4_run0 : Option (Grid 12) := box30396_7_gram4_run0Rows.map Grid.ofRows
private theorem box30396_7_gram4_run0_eq : (box30396_7_gram2_right.bind (run row30396Orientation.signs 32 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a361648071603160a3b7b3a771b5b6a47063ba43b39276a14081a361b1906480918061807160316071309286729576a380939263826390638243b092a361618032603160)) = box30396_7_gram4_run0 := by decide +kernel

private def box30396_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram4_run0.bind (run row30396Orientation.signs 27 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a3616480))).map Grid.toRows)
private def box30396_7_gram4_run32 : Option (Grid 12) := box30396_7_gram4_run32Rows.map Grid.ofRows
private theorem box30396_7_gram4_run32_eq : (box30396_7_gram4_run0.bind (run row30396Orientation.signs 27 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a3616480)) = box30396_7_gram4_run32 := by decide +kernel

private theorem box30396_7_gram4_run : box30396_7_gram2_right.bind (run row30396Orientation.signs 59 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a361648071603160a3b7b3a771b5b6a47063ba43b39276a14081a361b1906480918061807160316071309286729576a380939263826390638243b092a361618032603160) = box30396_7_gram4_run32 :=
  run_from_eq row30396Orientation.signs 32 27 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a361648071603160a3b7b3a771b5b6a47063ba43b39276a14081a361b1906480918061807160316071309286729576a380939263826390638243b092a361618032603160 box30396_7_gram4_run0_eq (box30396_7_gram4_run32_eq)

def box30396_7_gram4 : Tree 12 := .close 59 0xb285b873b27387637263b39276a171b6b896b376b285b873b673876387a176a1716071b671b5b6a4ba73b1637063b63276a1a361648071603160a3b7b3a771b5b6a47063ba43b39276a14081a361b1906480918061807160316071309286729576a380939263826390638243b092a361618032603160
private theorem box30396_7_gram4_checked : box30396_7_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30396_7_gram4_run (by decide +kernel)

def box30396_7_gram2 : Tree 12 := .split 16 0xb04142a63180a2603160439671b5b195a0844081648091806180809340939063 0 6 (34765431994523) box30396_7_gram3 box30396_7_gram4
private theorem box30396_7_gram2_checked : box30396_7_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_7_gram2_run box30396_7_gram2_left_eq box30396_7_gram2_right_eq box30396_7_gram3_checked box30396_7_gram4_checked

private def box30396_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram1_right.bind (run row30396Orientation.signs 14 0x72b9928671b5b1959180618082608293809382639063706332607630))).map Grid.toRows)
private def box30396_7_gram5_run0 : Option (Grid 12) := box30396_7_gram5_run0Rows.map Grid.ofRows
private theorem box30396_7_gram5_run0_eq : (box30396_7_gram1_right.bind (run row30396Orientation.signs 14 0x72b9928671b5b1959180618082608293809382639063706332607630)) = box30396_7_gram5_run0 := by decide +kernel

private theorem box30396_7_gram5_run : box30396_7_gram1_right.bind (run row30396Orientation.signs 14 0x72b9928671b5b1959180618082608293809382639063706332607630) = box30396_7_gram5_run0 :=
  box30396_7_gram5_run0_eq

private def box30396_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram5_run0 0 0 0 6 (57661482259742) false).map Grid.toRows)
private def box30396_7_gram5_left : Option (Grid 12) := box30396_7_gram5_leftRows.map Grid.ofRows
private theorem box30396_7_gram5_left_eq : splitChild? row30396Orientation.signs box30396_7_gram5_run0 0 0 0 6 (57661482259742) false = box30396_7_gram5_left := by decide +kernel

private def box30396_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram5_run0 0 0 0 6 (57661482259742) true).map Grid.toRows)
private def box30396_7_gram5_right : Option (Grid 12) := box30396_7_gram5_rightRows.map Grid.ofRows
private theorem box30396_7_gram5_right_eq : splitChild? row30396Orientation.signs box30396_7_gram5_run0 0 0 0 6 (57661482259742) true = box30396_7_gram5_right := by decide +kernel

private def box30396_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram5_left.bind (run row30396Orientation.signs 32 0x63a7763272b9b285b8a4ba737263ba43b39276a1a36171603160a3b771b5b285b8a476a3ba737063ba43b892b392b13276a1a36161807160216071302130a3b7b3a7928676a3809382639063ba43b392a361618032603160))).map Grid.toRows)
private def box30396_7_gram6_run0 : Option (Grid 12) := box30396_7_gram6_run0Rows.map Grid.ofRows
private theorem box30396_7_gram6_run0_eq : (box30396_7_gram5_left.bind (run row30396Orientation.signs 32 0x63a7763272b9b285b8a4ba737263ba43b39276a1a36171603160a3b771b5b285b8a476a3ba737063ba43b892b392b13276a1a36161807160216071302130a3b7b3a7928676a3809382639063ba43b392a361618032603160)) = box30396_7_gram6_run0 := by decide +kernel

private def box30396_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram6_run0.bind (run row30396Orientation.signs 12 0x63a7763272b9b285b8a4ba737263ba43b39276a1a3617160))).map Grid.toRows)
private def box30396_7_gram6_run32 : Option (Grid 12) := box30396_7_gram6_run32Rows.map Grid.ofRows
private theorem box30396_7_gram6_run32_eq : (box30396_7_gram6_run0.bind (run row30396Orientation.signs 12 0x63a7763272b9b285b8a4ba737263ba43b39276a1a3617160)) = box30396_7_gram6_run32 := by decide +kernel

private theorem box30396_7_gram6_run : box30396_7_gram5_left.bind (run row30396Orientation.signs 44 0x63a7763272b9b285b8a4ba737263ba43b39276a1a36171603160a3b771b5b285b8a476a3ba737063ba43b892b392b13276a1a36161807160216071302130a3b7b3a7928676a3809382639063ba43b392a361618032603160) = box30396_7_gram6_run32 :=
  run_from_eq row30396Orientation.signs 32 12 0x63a7763272b9b285b8a4ba737263ba43b39276a1a36171603160a3b771b5b285b8a476a3ba737063ba43b892b392b13276a1a36161807160216071302130a3b7b3a7928676a3809382639063ba43b392a361618032603160 box30396_7_gram6_run0_eq (box30396_7_gram6_run32_eq)

def box30396_7_gram6 : Tree 12 := .close 44 0x63a7763272b9b285b8a4ba737263ba43b39276a1a36171603160a3b771b5b285b8a476a3ba737063ba43b892b392b13276a1a36161807160216071302130a3b7b3a7928676a3809382639063ba43b392a361618032603160
private theorem box30396_7_gram6_checked : box30396_7_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30396_7_gram6_run (by decide +kernel)

private def box30396_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram5_right.bind (run row30396Orientation.signs 31 0x63a7763272b9b285b8a47263973276a1716072637063ba43b892b392713276a1a361618031602160713072b9928621868093826390637032618032603160))).map Grid.toRows)
private def box30396_7_gram7_run0 : Option (Grid 12) := box30396_7_gram7_run0Rows.map Grid.ofRows
private theorem box30396_7_gram7_run0_eq : (box30396_7_gram5_right.bind (run row30396Orientation.signs 31 0x63a7763272b9b285b8a47263973276a1716072637063ba43b892b392713276a1a361618031602160713072b9928621868093826390637032618032603160)) = box30396_7_gram7_run0 := by decide +kernel

private theorem box30396_7_gram7_run : box30396_7_gram5_right.bind (run row30396Orientation.signs 31 0x63a7763272b9b285b8a47263973276a1716072637063ba43b892b392713276a1a361618031602160713072b9928621868093826390637032618032603160) = box30396_7_gram7_run0 :=
  box30396_7_gram7_run0_eq

def box30396_7_gram7 : Tree 12 := .close 31 0x63a7763272b9b285b8a47263973276a1716072637063ba43b892b392713276a1a361618031602160713072b9928621868093826390637032618032603160
private theorem box30396_7_gram7_checked : box30396_7_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30396_7_gram7_run (by decide +kernel)

def box30396_7_gram5 : Tree 12 := .split 14 0x72b9928671b5b1959180618082608293809382639063706332607630 0 6 (57661482259742) box30396_7_gram6 box30396_7_gram7
private theorem box30396_7_gram5_checked : box30396_7_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_7_gram5_run box30396_7_gram5_left_eq box30396_7_gram5_right_eq box30396_7_gram6_checked box30396_7_gram7_checked

def box30396_7_gram1 : Tree 12 := .split 6 0x914090634081908680636120 0 6 (46213457127133) box30396_7_gram2 box30396_7_gram5
private theorem box30396_7_gram1_checked : box30396_7_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_7_gram1_run box30396_7_gram1_left_eq box30396_7_gram1_right_eq box30396_7_gram2_checked box30396_7_gram5_checked

private def box30396_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram0_right.bind (run row30396Orientation.signs 21 0x65926032a0816180326072b9928621868093826390636032326061209086829380637063603261803260))).map Grid.toRows)
private def box30396_7_gram8_run0 : Option (Grid 12) := box30396_7_gram8_run0Rows.map Grid.ofRows
private theorem box30396_7_gram8_run0_eq : (box30396_7_gram0_right.bind (run row30396Orientation.signs 21 0x65926032a0816180326072b9928621868093826390636032326061209086829380637063603261803260)) = box30396_7_gram8_run0 := by decide +kernel

private theorem box30396_7_gram8_run : box30396_7_gram0_right.bind (run row30396Orientation.signs 21 0x65926032a0816180326072b9928621868093826390636032326061209086829380637063603261803260) = box30396_7_gram8_run0 :=
  box30396_7_gram8_run0_eq

private def box30396_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram8_run0 0 0 0 6 (85946636903451) false).map Grid.toRows)
private def box30396_7_gram8_left : Option (Grid 12) := box30396_7_gram8_leftRows.map Grid.ofRows
private theorem box30396_7_gram8_left_eq : splitChild? row30396Orientation.signs box30396_7_gram8_run0 0 0 0 6 (85946636903451) false = box30396_7_gram8_left := by decide +kernel

private def box30396_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_7_gram8_run0 0 0 0 6 (85946636903451) true).map Grid.toRows)
private def box30396_7_gram8_right : Option (Grid 12) := box30396_7_gram8_rightRows.map Grid.ofRows
private theorem box30396_7_gram8_right_eq : splitChild? row30396Orientation.signs box30396_7_gram8_run0 0 0 0 6 (85946636903451) true = box30396_7_gram8_right := by decide +kernel

private def box30396_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram8_left.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b971b5b295b19572637063759253929732763276a1316075b99586726365926582713276a191806180713072b99286809382639063713232603160216076306120))).map Grid.toRows)
private def box30396_7_gram9_run0 : Option (Grid 12) := box30396_7_gram9_run0Rows.map Grid.ofRows
private theorem box30396_7_gram9_run0_eq : (box30396_7_gram8_left.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b971b5b295b19572637063759253929732763276a1316075b99586726365926582713276a191806180713072b99286809382639063713232603160216076306120)) = box30396_7_gram9_run0 := by decide +kernel

private def box30396_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram9_run0.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b9))).map Grid.toRows)
private def box30396_7_gram9_run32 : Option (Grid 12) := box30396_7_gram9_run32Rows.map Grid.ofRows
private theorem box30396_7_gram9_run32_eq : (box30396_7_gram9_run0.bind (run row30396Orientation.signs 32 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b9)) = box30396_7_gram9_run32 := by decide +kernel

private def box30396_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram9_run32.bind (run row30396Orientation.signs 8 0xb297b285b87597837583b87387637263))).map Grid.toRows)
private def box30396_7_gram9_run64 : Option (Grid 12) := box30396_7_gram9_run64Rows.map Grid.ofRows
private theorem box30396_7_gram9_run64_eq : (box30396_7_gram9_run32.bind (run row30396Orientation.signs 8 0xb297b285b87597837583b87387637263)) = box30396_7_gram9_run64 := by decide +kernel

private theorem box30396_7_gram9_run : box30396_7_gram8_left.bind (run row30396Orientation.signs 72 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b971b5b295b19572637063759253929732763276a1316075b99586726365926582713276a191806180713072b99286809382639063713232603160216076306120) = box30396_7_gram9_run64 :=
  run_from_eq row30396Orientation.signs 32 40 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b971b5b295b19572637063759253929732763276a1316075b99586726365926582713276a191806180713072b99286809382639063713232603160216076306120 box30396_7_gram9_run0_eq (run_from_eq row30396Orientation.signs 32 8 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b9 box30396_7_gram9_run32_eq (box30396_7_gram9_run64_eq))

def box30396_7_gram9 : Tree 12 := .close 72 0xb297b285b87597837583b87387637263763287a176a1716075b972b9958671b5726370637592b3929732763276a16580716075b972b971b57263706375927092509250629732763276a1713075b972b971b5b295b19572637063759253929732763276a1316075b99586726365926582713276a191806180713072b99286809382639063713232603160216076306120
private theorem box30396_7_gram9_checked : box30396_7_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box30396_7_gram9_run (by decide +kernel)

private def box30396_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram8_right.bind (run row30396Orientation.signs 32 0x32b7b285b8a482637263b392ba3276a1a861a361a26032603160b8507630713061203120b09792862186b0957095b073826390638063b892b39250626032a061506161808260326031606120))).map Grid.toRows)
private def box30396_7_gram10_run0 : Option (Grid 12) := box30396_7_gram10_run0Rows.map Grid.ofRows
private theorem box30396_7_gram10_run0_eq : (box30396_7_gram8_right.bind (run row30396Orientation.signs 32 0x32b7b285b8a482637263b392ba3276a1a861a361a26032603160b8507630713061203120b09792862186b0957095b073826390638063b892b39250626032a061506161808260326031606120)) = box30396_7_gram10_run0 := by decide +kernel

private def box30396_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_7_gram10_run0.bind (run row30396Orientation.signs 6 0x32b7b285b8a482637263b392))).map Grid.toRows)
private def box30396_7_gram10_run32 : Option (Grid 12) := box30396_7_gram10_run32Rows.map Grid.ofRows
private theorem box30396_7_gram10_run32_eq : (box30396_7_gram10_run0.bind (run row30396Orientation.signs 6 0x32b7b285b8a482637263b392)) = box30396_7_gram10_run32 := by decide +kernel

private theorem box30396_7_gram10_run : box30396_7_gram8_right.bind (run row30396Orientation.signs 38 0x32b7b285b8a482637263b392ba3276a1a861a361a26032603160b8507630713061203120b09792862186b0957095b073826390638063b892b39250626032a061506161808260326031606120) = box30396_7_gram10_run32 :=
  run_from_eq row30396Orientation.signs 32 6 0x32b7b285b8a482637263b392ba3276a1a861a361a26032603160b8507630713061203120b09792862186b0957095b073826390638063b892b39250626032a061506161808260326031606120 box30396_7_gram10_run0_eq (box30396_7_gram10_run32_eq)

def box30396_7_gram10 : Tree 12 := .close 38 0x32b7b285b8a482637263b392ba3276a1a861a361a26032603160b8507630713061203120b09792862186b0957095b073826390638063b892b39250626032a061506161808260326031606120
private theorem box30396_7_gram10_checked : box30396_7_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30396_7_gram10_run (by decide +kernel)

def box30396_7_gram8 : Tree 12 := .split 21 0x65926032a0816180326072b9928621868093826390636032326061209086829380637063603261803260 0 6 (85946636903451) box30396_7_gram9 box30396_7_gram10
private theorem box30396_7_gram8_checked : box30396_7_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_7_gram8_run box30396_7_gram8_left_eq box30396_7_gram8_right_eq box30396_7_gram9_checked box30396_7_gram10_checked

def box30396_7_gram0 : Tree 12 := .split 8 0x6032326075b943a8a3847263a0637063 0 6 (69109507392352) box30396_7_gram1 box30396_7_gram8
private theorem box30396_7_gram0_checked : box30396_7_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_7_start = true :=
  Tree.checkToFrom_split_eq box30396_7_gram0_run box30396_7_gram0_left_eq box30396_7_gram0_right_eq box30396_7_gram1_checked box30396_7_gram8_checked

def box30396_7 : CoherenceTree 12 := .box box30396_7_gram0

theorem box30396_7_checked : box30396_7.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30396_7_gram0)
    box30396_7_start_eq box30396_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
