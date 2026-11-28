module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13175_7_start : Option (Grid 12) := box13175_7_startRows.map Grid.ofRows
private theorem box13175_7_start_eq : (some (angleStart row13175Pattern row13175Cuts (206373934487043, 206743370393976))) = box13175_7_start := by decide +kernel

private def box13175_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270))).map Grid.toRows)
private def box13175_7_gram0_run0 : Option (Grid 12) := box13175_7_gram0_run0Rows.map Grid.ofRows
private theorem box13175_7_gram0_run0_eq : (box13175_7_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270)) = box13175_7_gram0_run0 := by decide +kernel

private theorem box13175_7_gram0_run : box13175_7_start.bind (run row13175Orientation.signs 6 0x9083213043b993b853b83270) = box13175_7_gram0_run0 :=
  box13175_7_gram0_run0_eq

private def box13175_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram0_run0 0 0 4 7 (-117875591131236) false).map Grid.toRows)
private def box13175_7_gram0_left : Option (Grid 12) := box13175_7_gram0_leftRows.map Grid.ofRows
private theorem box13175_7_gram0_left_eq : splitChild? row13175Orientation.signs box13175_7_gram0_run0 0 0 4 7 (-117875591131236) false = box13175_7_gram0_left := by decide +kernel

private def box13175_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram0_run0 0 0 4 7 (-117875591131236) true).map Grid.toRows)
private def box13175_7_gram0_right : Option (Grid 12) := box13175_7_gram0_rightRows.map Grid.ofRows
private theorem box13175_7_gram0_right_eq : splitChild? row13175Orientation.signs box13175_7_gram0_run0 0 0 4 7 (-117875591131236) true = box13175_7_gram0_right := by decide +kernel

private def box13175_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_7_gram1_run0 : Option (Grid 12) := box13175_7_gram1_run0Rows.map Grid.ofRows
private theorem box13175_7_gram1_run0_eq : (box13175_7_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_7_gram1_run0 := by decide +kernel

private theorem box13175_7_gram1_run : box13175_7_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_7_gram1_run0 :=
  box13175_7_gram1_run0_eq

def box13175_7_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_7_gram1_checked : box13175_7_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_7_gram1_run (by decide +kernel)

private def box13175_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram0_right.bind (run row13175Orientation.signs 6 0x54b774a554b774a5ba7454b7))).map Grid.toRows)
private def box13175_7_gram2_run0 : Option (Grid 12) := box13175_7_gram2_run0Rows.map Grid.ofRows
private theorem box13175_7_gram2_run0_eq : (box13175_7_gram0_right.bind (run row13175Orientation.signs 6 0x54b774a554b774a5ba7454b7)) = box13175_7_gram2_run0 := by decide +kernel

private theorem box13175_7_gram2_run : box13175_7_gram0_right.bind (run row13175Orientation.signs 6 0x54b774a554b774a5ba7454b7) = box13175_7_gram2_run0 :=
  box13175_7_gram2_run0_eq

private def box13175_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram2_run0 0 0 3 4 (89251574789509) false).map Grid.toRows)
private def box13175_7_gram2_left : Option (Grid 12) := box13175_7_gram2_leftRows.map Grid.ofRows
private theorem box13175_7_gram2_left_eq : splitChild? row13175Orientation.signs box13175_7_gram2_run0 0 0 3 4 (89251574789509) false = box13175_7_gram2_left := by decide +kernel

private def box13175_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram2_run0 0 0 3 4 (89251574789509) true).map Grid.toRows)
private def box13175_7_gram2_right : Option (Grid 12) := box13175_7_gram2_rightRows.map Grid.ofRows
private theorem box13175_7_gram2_right_eq : splitChild? row13175Orientation.signs box13175_7_gram2_run0 0 0 3 4 (89251574789509) true = box13175_7_gram2_right := by decide +kernel

private def box13175_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_7_gram3_run0 : Option (Grid 12) := box13175_7_gram3_run0Rows.map Grid.ofRows
private theorem box13175_7_gram3_run0_eq : (box13175_7_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_7_gram3_run0 := by decide +kernel

private theorem box13175_7_gram3_run : box13175_7_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_7_gram3_run0 :=
  box13175_7_gram3_run0_eq

private def box13175_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram3_run0 0 0 4 7 (-79813922380292) false).map Grid.toRows)
private def box13175_7_gram3_left : Option (Grid 12) := box13175_7_gram3_leftRows.map Grid.ofRows
private theorem box13175_7_gram3_left_eq : splitChild? row13175Orientation.signs box13175_7_gram3_run0 0 0 4 7 (-79813922380292) false = box13175_7_gram3_left := by decide +kernel

private def box13175_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram3_run0 0 0 4 7 (-79813922380292) true).map Grid.toRows)
private def box13175_7_gram3_right : Option (Grid 12) := box13175_7_gram3_rightRows.map Grid.ofRows
private theorem box13175_7_gram3_right_eq : splitChild? row13175Orientation.signs box13175_7_gram3_run0 0 0 4 7 (-79813922380292) true = box13175_7_gram3_right := by decide +kernel

private def box13175_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram3_left.bind (run row13175Orientation.signs 2 0x54b7ba74))).map Grid.toRows)
private def box13175_7_gram4_run0 : Option (Grid 12) := box13175_7_gram4_run0Rows.map Grid.ofRows
private theorem box13175_7_gram4_run0_eq : (box13175_7_gram3_left.bind (run row13175Orientation.signs 2 0x54b7ba74)) = box13175_7_gram4_run0 := by decide +kernel

private theorem box13175_7_gram4_run : box13175_7_gram3_left.bind (run row13175Orientation.signs 2 0x54b7ba74) = box13175_7_gram4_run0 :=
  box13175_7_gram4_run0_eq

private def box13175_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram4_run0 0 0 3 4 (55199088131144) false).map Grid.toRows)
private def box13175_7_gram4_left : Option (Grid 12) := box13175_7_gram4_leftRows.map Grid.ofRows
private theorem box13175_7_gram4_left_eq : splitChild? row13175Orientation.signs box13175_7_gram4_run0 0 0 3 4 (55199088131144) false = box13175_7_gram4_left := by decide +kernel

private def box13175_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram4_run0 0 0 3 4 (55199088131144) true).map Grid.toRows)
private def box13175_7_gram4_right : Option (Grid 12) := box13175_7_gram4_rightRows.map Grid.ofRows
private theorem box13175_7_gram4_right_eq : splitChild? row13175Orientation.signs box13175_7_gram4_run0 0 0 3 4 (55199088131144) true = box13175_7_gram4_right := by decide +kernel

private def box13175_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram4_left.bind (run row13175Orientation.signs 6 0x51b4b1838143a3b484b34031))).map Grid.toRows)
private def box13175_7_gram5_run0 : Option (Grid 12) := box13175_7_gram5_run0Rows.map Grid.ofRows
private theorem box13175_7_gram5_run0_eq : (box13175_7_gram4_left.bind (run row13175Orientation.signs 6 0x51b4b1838143a3b484b34031)) = box13175_7_gram5_run0 := by decide +kernel

private theorem box13175_7_gram5_run : box13175_7_gram4_left.bind (run row13175Orientation.signs 6 0x51b4b1838143a3b484b34031) = box13175_7_gram5_run0 :=
  box13175_7_gram5_run0_eq

private def box13175_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram5_run0 0 0 4 7 (-98844756755764) false).map Grid.toRows)
private def box13175_7_gram5_left : Option (Grid 12) := box13175_7_gram5_leftRows.map Grid.ofRows
private theorem box13175_7_gram5_left_eq : splitChild? row13175Orientation.signs box13175_7_gram5_run0 0 0 4 7 (-98844756755764) false = box13175_7_gram5_left := by decide +kernel

private def box13175_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram5_run0 0 0 4 7 (-98844756755764) true).map Grid.toRows)
private def box13175_7_gram5_right : Option (Grid 12) := box13175_7_gram5_rightRows.map Grid.ofRows
private theorem box13175_7_gram5_right_eq : splitChild? row13175Orientation.signs box13175_7_gram5_run0 0 0 4 7 (-98844756755764) true = box13175_7_gram5_right := by decide +kernel

private def box13175_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram5_left.bind (run row13175Orientation.signs 32 0x32103297219792a6a97497439143a251217093b8a5b7a9b3b943704393b8b3a774b5a3b4a1b451b497a47054a9b3b183b943504354b7b3a7a3b4ba74a37453745174))).map Grid.toRows)
private def box13175_7_gram6_run0 : Option (Grid 12) := box13175_7_gram6_run0Rows.map Grid.ofRows
private theorem box13175_7_gram6_run0_eq : (box13175_7_gram5_left.bind (run row13175Orientation.signs 32 0x32103297219792a6a97497439143a251217093b8a5b7a9b3b943704393b8b3a774b5a3b4a1b451b497a47054a9b3b183b943504354b7b3a7a3b4ba74a37453745174)) = box13175_7_gram6_run0 := by decide +kernel

private def box13175_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram6_run0.bind (run row13175Orientation.signs 1 0x3210))).map Grid.toRows)
private def box13175_7_gram6_run32 : Option (Grid 12) := box13175_7_gram6_run32Rows.map Grid.ofRows
private theorem box13175_7_gram6_run32_eq : (box13175_7_gram6_run0.bind (run row13175Orientation.signs 1 0x3210)) = box13175_7_gram6_run32 := by decide +kernel

private theorem box13175_7_gram6_run : box13175_7_gram5_left.bind (run row13175Orientation.signs 33 0x32103297219792a6a97497439143a251217093b8a5b7a9b3b943704393b8b3a774b5a3b4a1b451b497a47054a9b3b183b943504354b7b3a7a3b4ba74a37453745174) = box13175_7_gram6_run32 :=
  run_from_eq row13175Orientation.signs 32 1 0x32103297219792a6a97497439143a251217093b8a5b7a9b3b943704393b8b3a774b5a3b4a1b451b497a47054a9b3b183b943504354b7b3a7a3b4ba74a37453745174 box13175_7_gram6_run0_eq (box13175_7_gram6_run32_eq)

def box13175_7_gram6 : Tree 12 := .close 33 0x32103297219792a6a97497439143a251217093b8a5b7a9b3b943704393b8b3a774b5a3b4a1b451b497a47054a9b3b183b943504354b7b3a7a3b4ba74a37453745174
private theorem box13175_7_gram6_checked : box13175_7_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_7_gram6_run (by decide +kernel)

private def box13175_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram5_right.bind (run row13175Orientation.signs 32 0xa1929172a9629271a251a9219270213032103297219792a6a296a985978597439543914390437043905292714071a251217093b8a875a154a8738753b943974391437043407193b853b8b3a79785b8755174a35470548753b94395435043a5b754b7b3a7ba74a3745374))).map Grid.toRows)
private def box13175_7_gram7_run0 : Option (Grid 12) := box13175_7_gram7_run0Rows.map Grid.ofRows
private theorem box13175_7_gram7_run0_eq : (box13175_7_gram5_right.bind (run row13175Orientation.signs 32 0xa1929172a9629271a251a9219270213032103297219792a6a296a985978597439543914390437043905292714071a251217093b8a875a154a8738753b943974391437043407193b853b8b3a79785b8755174a35470548753b94395435043a5b754b7b3a7ba74a3745374)) = box13175_7_gram7_run0 := by decide +kernel

private def box13175_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram7_run0.bind (run row13175Orientation.signs 21 0xa1929172a9629271a251a9219270213032103297219792a6a296a9859785974395439143904370439052))).map Grid.toRows)
private def box13175_7_gram7_run32 : Option (Grid 12) := box13175_7_gram7_run32Rows.map Grid.ofRows
private theorem box13175_7_gram7_run32_eq : (box13175_7_gram7_run0.bind (run row13175Orientation.signs 21 0xa1929172a9629271a251a9219270213032103297219792a6a296a9859785974395439143904370439052)) = box13175_7_gram7_run32 := by decide +kernel

private theorem box13175_7_gram7_run : box13175_7_gram5_right.bind (run row13175Orientation.signs 53 0xa1929172a9629271a251a9219270213032103297219792a6a296a985978597439543914390437043905292714071a251217093b8a875a154a8738753b943974391437043407193b853b8b3a79785b8755174a35470548753b94395435043a5b754b7b3a7ba74a3745374) = box13175_7_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 21 0xa1929172a9629271a251a9219270213032103297219792a6a296a985978597439543914390437043905292714071a251217093b8a875a154a8738753b943974391437043407193b853b8b3a79785b8755174a35470548753b94395435043a5b754b7b3a7ba74a3745374 box13175_7_gram7_run0_eq (box13175_7_gram7_run32_eq)

def box13175_7_gram7 : Tree 12 := .close 53 0xa1929172a9629271a251a9219270213032103297219792a6a296a985978597439543914390437043905292714071a251217093b8a875a154a8738753b943974391437043407193b853b8b3a79785b8755174a35470548753b94395435043a5b754b7b3a7ba74a3745374
private theorem box13175_7_gram7_checked : box13175_7_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_7_gram7_run (by decide +kernel)

def box13175_7_gram5 : Tree 12 := .split 6 0x51b4b1838143a3b484b34031 4 7 (-98844756755764) box13175_7_gram6 box13175_7_gram7
private theorem box13175_7_gram5_checked : box13175_7_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_7_gram5_run box13175_7_gram5_left_eq box13175_7_gram5_right_eq box13175_7_gram6_checked box13175_7_gram7_checked

private def box13175_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram4_right.bind (run row13175Orientation.signs 13 0xa94051402130a0545043327053404210705491439043a0414031))).map Grid.toRows)
private def box13175_7_gram8_run0 : Option (Grid 12) := box13175_7_gram8_run0Rows.map Grid.ofRows
private theorem box13175_7_gram8_run0_eq : (box13175_7_gram4_right.bind (run row13175Orientation.signs 13 0xa94051402130a0545043327053404210705491439043a0414031)) = box13175_7_gram8_run0 := by decide +kernel

private theorem box13175_7_gram8_run : box13175_7_gram4_right.bind (run row13175Orientation.signs 13 0xa94051402130a0545043327053404210705491439043a0414031) = box13175_7_gram8_run0 :=
  box13175_7_gram8_run0_eq

private def box13175_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram8_run0 0 0 4 7 (-98844756755764) false).map Grid.toRows)
private def box13175_7_gram8_left : Option (Grid 12) := box13175_7_gram8_leftRows.map Grid.ofRows
private theorem box13175_7_gram8_left_eq : splitChild? row13175Orientation.signs box13175_7_gram8_run0 0 0 4 7 (-98844756755764) false = box13175_7_gram8_left := by decide +kernel

private def box13175_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram8_run0 0 0 4 7 (-98844756755764) true).map Grid.toRows)
private def box13175_7_gram8_right : Option (Grid 12) := box13175_7_gram8_rightRows.map Grid.ofRows
private theorem box13175_7_gram8_right_eq : splitChild? row13175Orientation.signs box13175_7_gram8_run0 0 0 4 7 (-98844756755764) true = box13175_7_gram8_right := by decide +kernel

private def box13175_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram8_left.bind (run row13175Orientation.signs 32 0x92a6a974a254429397439271427132402130321093b854b7b3a742a7219792a6a29674b5b9a497a4a394a97497439143927193b8a9b7a5b754b7b9a497a4ba749743))).map Grid.toRows)
private def box13175_7_gram9_run0 : Option (Grid 12) := box13175_7_gram9_run0Rows.map Grid.ofRows
private theorem box13175_7_gram9_run0_eq : (box13175_7_gram8_left.bind (run row13175Orientation.signs 32 0x92a6a974a254429397439271427132402130321093b854b7b3a742a7219792a6a29674b5b9a497a4a394a97497439143927193b8a9b7a5b754b7b9a497a4ba749743)) = box13175_7_gram9_run0 := by decide +kernel

private def box13175_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram9_run0.bind (run row13175Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box13175_7_gram9_run32 : Option (Grid 12) := box13175_7_gram9_run32Rows.map Grid.ofRows
private theorem box13175_7_gram9_run32_eq : (box13175_7_gram9_run0.bind (run row13175Orientation.signs 1 0x92a6)) = box13175_7_gram9_run32 := by decide +kernel

private theorem box13175_7_gram9_run : box13175_7_gram8_left.bind (run row13175Orientation.signs 33 0x92a6a974a254429397439271427132402130321093b854b7b3a742a7219792a6a29674b5b9a497a4a394a97497439143927193b8a9b7a5b754b7b9a497a4ba749743) = box13175_7_gram9_run32 :=
  run_from_eq row13175Orientation.signs 32 1 0x92a6a974a254429397439271427132402130321093b854b7b3a742a7219792a6a29674b5b9a497a4a394a97497439143927193b8a9b7a5b754b7b9a497a4ba749743 box13175_7_gram9_run0_eq (box13175_7_gram9_run32_eq)

def box13175_7_gram9 : Tree 12 := .close 33 0x92a6a974a254429397439271427132402130321093b854b7b3a742a7219792a6a29674b5b9a497a4a394a97497439143927193b8a9b7a5b754b7b9a497a4ba749743
private theorem box13175_7_gram9_checked : box13175_7_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_7_gram9_run (by decide +kernel)

private def box13175_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram8_right.bind (run row13175Orientation.signs 14 0x97a4a94093b8b3a7a394a1545174a354a0545043a5b754b7ba745374))).map Grid.toRows)
private def box13175_7_gram10_run0 : Option (Grid 12) := box13175_7_gram10_run0Rows.map Grid.ofRows
private theorem box13175_7_gram10_run0_eq : (box13175_7_gram8_right.bind (run row13175Orientation.signs 14 0x97a4a94093b8b3a7a394a1545174a354a0545043a5b754b7ba745374)) = box13175_7_gram10_run0 := by decide +kernel

private theorem box13175_7_gram10_run : box13175_7_gram8_right.bind (run row13175Orientation.signs 14 0x97a4a94093b8b3a7a394a1545174a354a0545043a5b754b7ba745374) = box13175_7_gram10_run0 :=
  box13175_7_gram10_run0_eq

private def box13175_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram10_run0 0 0 3 4 (72225331460326) false).map Grid.toRows)
private def box13175_7_gram10_left : Option (Grid 12) := box13175_7_gram10_leftRows.map Grid.ofRows
private theorem box13175_7_gram10_left_eq : splitChild? row13175Orientation.signs box13175_7_gram10_run0 0 0 3 4 (72225331460326) false = box13175_7_gram10_left := by decide +kernel

private def box13175_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram10_run0 0 0 3 4 (72225331460326) true).map Grid.toRows)
private def box13175_7_gram10_right : Option (Grid 12) := box13175_7_gram10_rightRows.map Grid.ofRows
private theorem box13175_7_gram10_right_eq : splitChild? row13175Orientation.signs box13175_7_gram10_run0 0 0 3 4 (72225331460326) true = box13175_7_gram10_right := by decide +kernel

private def box13175_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram10_left.bind (run row13175Orientation.signs 13 0xa296a962a9719271a2512170a296517497439143714370439271))).map Grid.toRows)
private def box13175_7_gram11_run0 : Option (Grid 12) := box13175_7_gram11_run0Rows.map Grid.ofRows
private theorem box13175_7_gram11_run0_eq : (box13175_7_gram10_left.bind (run row13175Orientation.signs 13 0xa296a962a9719271a2512170a296517497439143714370439271)) = box13175_7_gram11_run0 := by decide +kernel

private theorem box13175_7_gram11_run : box13175_7_gram10_left.bind (run row13175Orientation.signs 13 0xa296a962a9719271a2512170a296517497439143714370439271) = box13175_7_gram11_run0 :=
  box13175_7_gram11_run0_eq

def box13175_7_gram11 : Tree 12 := .close 13 0xa296a962a9719271a2512170a296517497439143714370439271
private theorem box13175_7_gram11_checked : box13175_7_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box13175_7_gram11_run (by decide +kernel)

private def box13175_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram10_right.bind (run row13175Orientation.signs 19 0x219792a697a4a97497439143a971a2512130321093b8b3a72197a394a3745174974391437143))).map Grid.toRows)
private def box13175_7_gram12_run0 : Option (Grid 12) := box13175_7_gram12_run0Rows.map Grid.ofRows
private theorem box13175_7_gram12_run0_eq : (box13175_7_gram10_right.bind (run row13175Orientation.signs 19 0x219792a697a4a97497439143a971a2512130321093b8b3a72197a394a3745174974391437143)) = box13175_7_gram12_run0 := by decide +kernel

private theorem box13175_7_gram12_run : box13175_7_gram10_right.bind (run row13175Orientation.signs 19 0x219792a697a4a97497439143a971a2512130321093b8b3a72197a394a3745174974391437143) = box13175_7_gram12_run0 :=
  box13175_7_gram12_run0_eq

def box13175_7_gram12 : Tree 12 := .close 19 0x219792a697a4a97497439143a971a2512130321093b8b3a72197a394a3745174974391437143
private theorem box13175_7_gram12_checked : box13175_7_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box13175_7_gram12_run (by decide +kernel)

def box13175_7_gram10 : Tree 12 := .split 14 0x97a4a94093b8b3a7a394a1545174a354a0545043a5b754b7ba745374 3 4 (72225331460326) box13175_7_gram11 box13175_7_gram12
private theorem box13175_7_gram10_checked : box13175_7_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box13175_7_gram10_run box13175_7_gram10_left_eq box13175_7_gram10_right_eq box13175_7_gram11_checked box13175_7_gram12_checked

def box13175_7_gram8 : Tree 12 := .split 13 0xa94051402130a0545043327053404210705491439043a0414031 4 7 (-98844756755764) box13175_7_gram9 box13175_7_gram10
private theorem box13175_7_gram8_checked : box13175_7_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_7_gram8_run box13175_7_gram8_left_eq box13175_7_gram8_right_eq box13175_7_gram9_checked box13175_7_gram10_checked

def box13175_7_gram4 : Tree 12 := .split 2 0x54b7ba74 3 4 (55199088131144) box13175_7_gram5 box13175_7_gram8
private theorem box13175_7_gram4_checked : box13175_7_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_7_gram4_run box13175_7_gram4_left_eq box13175_7_gram4_right_eq box13175_7_gram5_checked box13175_7_gram8_checked

private def box13175_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram3_right.bind (run row13175Orientation.signs 13 0x70544251a1b4b174517451a774a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_7_gram13_run0 : Option (Grid 12) := box13175_7_gram13_run0Rows.map Grid.ofRows
private theorem box13175_7_gram13_run0_eq : (box13175_7_gram3_right.bind (run row13175Orientation.signs 13 0x70544251a1b4b174517451a774a551b4a5b754a7b1a797b4ba74)) = box13175_7_gram13_run0 := by decide +kernel

private theorem box13175_7_gram13_run : box13175_7_gram3_right.bind (run row13175Orientation.signs 13 0x70544251a1b4b174517451a774a551b4a5b754a7b1a797b4ba74) = box13175_7_gram13_run0 :=
  box13175_7_gram13_run0_eq

private def box13175_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram13_run0 0 0 3 4 (55199088131144) false).map Grid.toRows)
private def box13175_7_gram13_left : Option (Grid 12) := box13175_7_gram13_leftRows.map Grid.ofRows
private theorem box13175_7_gram13_left_eq : splitChild? row13175Orientation.signs box13175_7_gram13_run0 0 0 3 4 (55199088131144) false = box13175_7_gram13_left := by decide +kernel

private def box13175_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_7_gram13_run0 0 0 3 4 (55199088131144) true).map Grid.toRows)
private def box13175_7_gram13_right : Option (Grid 12) := box13175_7_gram13_rightRows.map Grid.ofRows
private theorem box13175_7_gram13_right_eq : splitChild? row13175Orientation.signs box13175_7_gram13_run0 0 0 3 4 (55199088131144) true = box13175_7_gram13_right := by decide +kernel

private def box13175_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram13_left.bind (run row13175Orientation.signs 20 0xa296a9859285a875a974825495b3a87384738753b94397434271a2512170b3855374a35470434031))).map Grid.toRows)
private def box13175_7_gram14_run0 : Option (Grid 12) := box13175_7_gram14_run0Rows.map Grid.ofRows
private theorem box13175_7_gram14_run0_eq : (box13175_7_gram13_left.bind (run row13175Orientation.signs 20 0xa296a9859285a875a974825495b3a87384738753b94397434271a2512170b3855374a35470434031)) = box13175_7_gram14_run0 := by decide +kernel

private theorem box13175_7_gram14_run : box13175_7_gram13_left.bind (run row13175Orientation.signs 20 0xa296a9859285a875a974825495b3a87384738753b94397434271a2512170b3855374a35470434031) = box13175_7_gram14_run0 :=
  box13175_7_gram14_run0_eq

def box13175_7_gram14 : Tree 12 := .close 20 0xa296a9859285a875a974825495b3a87384738753b94397434271a2512170b3855374a35470434031
private theorem box13175_7_gram14_checked : box13175_7_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box13175_7_gram14_run (by decide +kernel)

private def box13175_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram13_right.bind (run row13175Orientation.signs 32 0xa372a352a2512130321053b8a29621a59243a940324093b8b3a792a642a6a296b875a354a054875350439271a25142702170a9405374a05497439143904370435043a0414031))).map Grid.toRows)
private def box13175_7_gram15_run0 : Option (Grid 12) := box13175_7_gram15_run0Rows.map Grid.ofRows
private theorem box13175_7_gram15_run0_eq : (box13175_7_gram13_right.bind (run row13175Orientation.signs 32 0xa372a352a2512130321053b8a29621a59243a940324093b8b3a792a642a6a296b875a354a054875350439271a25142702170a9405374a05497439143904370435043a0414031)) = box13175_7_gram15_run0 := by decide +kernel

private def box13175_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram15_run0.bind (run row13175Orientation.signs 3 0xa372a352a251))).map Grid.toRows)
private def box13175_7_gram15_run32 : Option (Grid 12) := box13175_7_gram15_run32Rows.map Grid.ofRows
private theorem box13175_7_gram15_run32_eq : (box13175_7_gram15_run0.bind (run row13175Orientation.signs 3 0xa372a352a251)) = box13175_7_gram15_run32 := by decide +kernel

private theorem box13175_7_gram15_run : box13175_7_gram13_right.bind (run row13175Orientation.signs 35 0xa372a352a2512130321053b8a29621a59243a940324093b8b3a792a642a6a296b875a354a054875350439271a25142702170a9405374a05497439143904370435043a0414031) = box13175_7_gram15_run32 :=
  run_from_eq row13175Orientation.signs 32 3 0xa372a352a2512130321053b8a29621a59243a940324093b8b3a792a642a6a296b875a354a054875350439271a25142702170a9405374a05497439143904370435043a0414031 box13175_7_gram15_run0_eq (box13175_7_gram15_run32_eq)

def box13175_7_gram15 : Tree 12 := .close 35 0xa372a352a2512130321053b8a29621a59243a940324093b8b3a792a642a6a296b875a354a054875350439271a25142702170a9405374a05497439143904370435043a0414031
private theorem box13175_7_gram15_checked : box13175_7_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box13175_7_gram15_run (by decide +kernel)

def box13175_7_gram13 : Tree 12 := .split 13 0x70544251a1b4b174517451a774a551b4a5b754a7b1a797b4ba74 3 4 (55199088131144) box13175_7_gram14 box13175_7_gram15
private theorem box13175_7_gram13_checked : box13175_7_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_7_gram13_run box13175_7_gram13_left_eq box13175_7_gram13_right_eq box13175_7_gram14_checked box13175_7_gram15_checked

def box13175_7_gram3 : Tree 12 := .split 1 0x4031 4 7 (-79813922380292) box13175_7_gram4 box13175_7_gram13
private theorem box13175_7_gram3_checked : box13175_7_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_7_gram3_run box13175_7_gram3_left_eq box13175_7_gram3_right_eq box13175_7_gram4_checked box13175_7_gram13_checked

private def box13175_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a242313240a2302130b2a742a7a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031))).map Grid.toRows)
private def box13175_7_gram16_run0 : Option (Grid 12) := box13175_7_gram16_run0Rows.map Grid.ofRows
private theorem box13175_7_gram16_run0_eq : (box13175_7_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a242313240a2302130b2a742a7a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031)) = box13175_7_gram16_run0 := by decide +kernel

private def box13175_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_7_gram16_run0.bind (run row13175Orientation.signs 2 0x42b542a5))).map Grid.toRows)
private def box13175_7_gram16_run32 : Option (Grid 12) := box13175_7_gram16_run32Rows.map Grid.ofRows
private theorem box13175_7_gram16_run32_eq : (box13175_7_gram16_run0.bind (run row13175Orientation.signs 2 0x42b542a5)) = box13175_7_gram16_run32 := by decide +kernel

private theorem box13175_7_gram16_run : box13175_7_gram2_right.bind (run row13175Orientation.signs 34 0x42b542a554a242313240a2302130b2a742a7a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031) = box13175_7_gram16_run32 :=
  run_from_eq row13175Orientation.signs 32 2 0x42b542a554a242313240a2302130b2a742a7a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031 box13175_7_gram16_run0_eq (box13175_7_gram16_run32_eq)

def box13175_7_gram16 : Tree 12 := .close 34 0x42b542a554a242313240a2302130b2a742a7a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031
private theorem box13175_7_gram16_checked : box13175_7_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_7_gram16_run (by decide +kernel)

def box13175_7_gram2 : Tree 12 := .split 6 0x54b774a554b774a5ba7454b7 3 4 (89251574789509) box13175_7_gram3 box13175_7_gram16
private theorem box13175_7_gram2_checked : box13175_7_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_7_gram2_run box13175_7_gram2_left_eq box13175_7_gram2_right_eq box13175_7_gram3_checked box13175_7_gram16_checked

def box13175_7_gram0 : Tree 12 := .split 6 0x9083213043b993b853b83270 4 7 (-117875591131236) box13175_7_gram1 box13175_7_gram2
private theorem box13175_7_gram0_checked : box13175_7_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_7_start = true :=
  Tree.checkToFrom_split_eq box13175_7_gram0_run box13175_7_gram0_left_eq box13175_7_gram0_right_eq box13175_7_gram1_checked box13175_7_gram2_checked

def box13175_7 : CoherenceTree 12 := .box box13175_7_gram0

theorem box13175_7_checked : box13175_7.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13175_7_gram0)
    box13175_7_start_eq box13175_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
