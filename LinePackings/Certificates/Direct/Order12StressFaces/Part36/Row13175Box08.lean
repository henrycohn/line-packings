module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13175_8_start : Option (Grid 12) := box13175_8_startRows.map Grid.ofRows
private theorem box13175_8_start_eq : (some (angleStart row13175Pattern row13175Cuts (206743370393976, 207112806300908))) = box13175_8_start := by decide +kernel

private def box13175_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_start.bind (run row13175Orientation.signs 6 0x21309083327043b993b853b8))).map Grid.toRows)
private def box13175_8_gram0_run0 : Option (Grid 12) := box13175_8_gram0_run0Rows.map Grid.ofRows
private theorem box13175_8_gram0_run0_eq : (box13175_8_start.bind (run row13175Orientation.signs 6 0x21309083327043b993b853b8)) = box13175_8_gram0_run0 := by decide +kernel

private theorem box13175_8_gram0_run : box13175_8_start.bind (run row13175Orientation.signs 6 0x21309083327043b993b853b8) = box13175_8_gram0_run0 :=
  box13175_8_gram0_run0_eq

private def box13175_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram0_run0 0 0 4 7 (-118197868734204) false).map Grid.toRows)
private def box13175_8_gram0_left : Option (Grid 12) := box13175_8_gram0_leftRows.map Grid.ofRows
private theorem box13175_8_gram0_left_eq : splitChild? row13175Orientation.signs box13175_8_gram0_run0 0 0 4 7 (-118197868734204) false = box13175_8_gram0_left := by decide +kernel

private def box13175_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram0_run0 0 0 4 7 (-118197868734204) true).map Grid.toRows)
private def box13175_8_gram0_right : Option (Grid 12) := box13175_8_gram0_rightRows.map Grid.ofRows
private theorem box13175_8_gram0_right_eq : splitChild? row13175Orientation.signs box13175_8_gram0_run0 0 0 4 7 (-118197868734204) true = box13175_8_gram0_right := by decide +kernel

private def box13175_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_8_gram1_run0 : Option (Grid 12) := box13175_8_gram1_run0Rows.map Grid.ofRows
private theorem box13175_8_gram1_run0_eq : (box13175_8_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_8_gram1_run0 := by decide +kernel

private theorem box13175_8_gram1_run : box13175_8_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_8_gram1_run0 :=
  box13175_8_gram1_run0_eq

def box13175_8_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_8_gram1_checked : box13175_8_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_8_gram1_run (by decide +kernel)

private def box13175_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram0_right.bind (run row13175Orientation.signs 5 0x54b774a554b774a5ba74))).map Grid.toRows)
private def box13175_8_gram2_run0 : Option (Grid 12) := box13175_8_gram2_run0Rows.map Grid.ofRows
private theorem box13175_8_gram2_run0_eq : (box13175_8_gram0_right.bind (run row13175Orientation.signs 5 0x54b774a554b774a5ba74)) = box13175_8_gram2_run0 := by decide +kernel

private theorem box13175_8_gram2_run : box13175_8_gram0_right.bind (run row13175Orientation.signs 5 0x54b774a554b774a5ba74) = box13175_8_gram2_run0 :=
  box13175_8_gram2_run0_eq

private def box13175_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram2_run0 0 0 3 4 (90305315468786) false).map Grid.toRows)
private def box13175_8_gram2_left : Option (Grid 12) := box13175_8_gram2_leftRows.map Grid.ofRows
private theorem box13175_8_gram2_left_eq : splitChild? row13175Orientation.signs box13175_8_gram2_run0 0 0 3 4 (90305315468786) false = box13175_8_gram2_left := by decide +kernel

private def box13175_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram2_run0 0 0 3 4 (90305315468786) true).map Grid.toRows)
private def box13175_8_gram2_right : Option (Grid 12) := box13175_8_gram2_rightRows.map Grid.ofRows
private theorem box13175_8_gram2_right_eq : splitChild? row13175Orientation.signs box13175_8_gram2_run0 0 0 3 4 (90305315468786) true = box13175_8_gram2_right := by decide +kernel

private def box13175_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_8_gram3_run0 : Option (Grid 12) := box13175_8_gram3_run0Rows.map Grid.ofRows
private theorem box13175_8_gram3_run0_eq : (box13175_8_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_8_gram3_run0 := by decide +kernel

private theorem box13175_8_gram3_run : box13175_8_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_8_gram3_run0 :=
  box13175_8_gram3_run0_eq

private def box13175_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram3_run0 0 0 4 7 (-80319933373402) false).map Grid.toRows)
private def box13175_8_gram3_left : Option (Grid 12) := box13175_8_gram3_leftRows.map Grid.ofRows
private theorem box13175_8_gram3_left_eq : splitChild? row13175Orientation.signs box13175_8_gram3_run0 0 0 4 7 (-80319933373402) false = box13175_8_gram3_left := by decide +kernel

private def box13175_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram3_run0 0 0 4 7 (-80319933373402) true).map Grid.toRows)
private def box13175_8_gram3_right : Option (Grid 12) := box13175_8_gram3_rightRows.map Grid.ofRows
private theorem box13175_8_gram3_right_eq : splitChild? row13175Orientation.signs box13175_8_gram3_run0 0 0 4 7 (-80319933373402) true = box13175_8_gram3_right := by decide +kernel

private def box13175_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_8_gram4_run0 : Option (Grid 12) := box13175_8_gram4_run0Rows.map Grid.ofRows
private theorem box13175_8_gram4_run0_eq : (box13175_8_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_8_gram4_run0 := by decide +kernel

private theorem box13175_8_gram4_run : box13175_8_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_8_gram4_run0 :=
  box13175_8_gram4_run0_eq

private def box13175_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram4_run0 0 0 3 4 (56268174933439) false).map Grid.toRows)
private def box13175_8_gram4_left : Option (Grid 12) := box13175_8_gram4_leftRows.map Grid.ofRows
private theorem box13175_8_gram4_left_eq : splitChild? row13175Orientation.signs box13175_8_gram4_run0 0 0 3 4 (56268174933439) false = box13175_8_gram4_left := by decide +kernel

private def box13175_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram4_run0 0 0 3 4 (56268174933439) true).map Grid.toRows)
private def box13175_8_gram4_right : Option (Grid 12) := box13175_8_gram4_rightRows.map Grid.ofRows
private theorem box13175_8_gram4_right_eq : splitChild? row13175Orientation.signs box13175_8_gram4_run0 0 0 3 4 (56268174933439) true = box13175_8_gram4_right := by decide +kernel

private def box13175_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031))).map Grid.toRows)
private def box13175_8_gram5_run0 : Option (Grid 12) := box13175_8_gram5_run0Rows.map Grid.ofRows
private theorem box13175_8_gram5_run0_eq : (box13175_8_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031)) = box13175_8_gram5_run0 := by decide +kernel

private theorem box13175_8_gram5_run : box13175_8_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031) = box13175_8_gram5_run0 :=
  box13175_8_gram5_run0_eq

private def box13175_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram5_run0 0 0 4 7 (-99258901053803) false).map Grid.toRows)
private def box13175_8_gram5_left : Option (Grid 12) := box13175_8_gram5_leftRows.map Grid.ofRows
private theorem box13175_8_gram5_left_eq : splitChild? row13175Orientation.signs box13175_8_gram5_run0 0 0 4 7 (-99258901053803) false = box13175_8_gram5_left := by decide +kernel

private def box13175_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram5_run0 0 0 4 7 (-99258901053803) true).map Grid.toRows)
private def box13175_8_gram5_right : Option (Grid 12) := box13175_8_gram5_rightRows.map Grid.ofRows
private theorem box13175_8_gram5_right_eq : splitChild? row13175Orientation.signs box13175_8_gram5_run0 0 0 4 7 (-99258901053803) true = box13175_8_gram5_right := by decide +kernel

private def box13175_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram5_left.bind (run row13175Orientation.signs 32 0x321032b9b3a7219792a6b9a4ba74a974b254a9b3974391434271a2514251217093b874b5a1b451b4b183b943704354b7b3a774b551749754a354705495435043a5b754b7ba745374b174))).map Grid.toRows)
private def box13175_8_gram6_run0 : Option (Grid 12) := box13175_8_gram6_run0Rows.map Grid.ofRows
private theorem box13175_8_gram6_run0_eq : (box13175_8_gram5_left.bind (run row13175Orientation.signs 32 0x321032b9b3a7219792a6b9a4ba74a974b254a9b3974391434271a2514251217093b874b5a1b451b4b183b943704354b7b3a774b551749754a354705495435043a5b754b7ba745374b174)) = box13175_8_gram6_run0 := by decide +kernel

private def box13175_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram6_run0.bind (run row13175Orientation.signs 5 0x321032b9b3a7219792a6))).map Grid.toRows)
private def box13175_8_gram6_run32 : Option (Grid 12) := box13175_8_gram6_run32Rows.map Grid.ofRows
private theorem box13175_8_gram6_run32_eq : (box13175_8_gram6_run0.bind (run row13175Orientation.signs 5 0x321032b9b3a7219792a6)) = box13175_8_gram6_run32 := by decide +kernel

private theorem box13175_8_gram6_run : box13175_8_gram5_left.bind (run row13175Orientation.signs 37 0x321032b9b3a7219792a6b9a4ba74a974b254a9b3974391434271a2514251217093b874b5a1b451b4b183b943704354b7b3a774b551749754a354705495435043a5b754b7ba745374b174) = box13175_8_gram6_run32 :=
  run_from_eq row13175Orientation.signs 32 5 0x321032b9b3a7219792a6b9a4ba74a974b254a9b3974391434271a2514251217093b874b5a1b451b4b183b943704354b7b3a774b551749754a354705495435043a5b754b7ba745374b174 box13175_8_gram6_run0_eq (box13175_8_gram6_run32_eq)

def box13175_8_gram6 : Tree 12 := .close 37 0x321032b9b3a7219792a6b9a4ba74a974b254a9b3974391434271a2514251217093b874b5a1b451b4b183b943704354b7b3a774b551749754a354705495435043a5b754b7ba745374b174
private theorem box13175_8_gram6_checked : box13175_8_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_8_gram6_run (by decide +kernel)

private def box13175_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram5_right.bind (run row13175Orientation.signs 32 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a9859785b8758753b943974395439143704350434071a251217093b853b89785b875a875a154a8738753b94395437043b3a75174a35470545043a5b754b7ba745374))).map Grid.toRows)
private def box13175_8_gram7_run0 : Option (Grid 12) := box13175_8_gram7_run0Rows.map Grid.ofRows
private theorem box13175_8_gram7_run0_eq : (box13175_8_gram5_right.bind (run row13175Orientation.signs 32 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a9859785b8758753b943974395439143704350434071a251217093b853b89785b875a875a154a8738753b94395437043b3a75174a35470545043a5b754b7ba745374)) = box13175_8_gram7_run0 := by decide +kernel

private def box13175_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram7_run0.bind (run row13175Orientation.signs 25 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a985))).map Grid.toRows)
private def box13175_8_gram7_run32 : Option (Grid 12) := box13175_8_gram7_run32Rows.map Grid.ofRows
private theorem box13175_8_gram7_run32_eq : (box13175_8_gram7_run0.bind (run row13175Orientation.signs 25 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a985)) = box13175_8_gram7_run32 := by decide +kernel

private theorem box13175_8_gram7_run : box13175_8_gram5_right.bind (run row13175Orientation.signs 57 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a9859785b8758753b943974395439143704350434071a251217093b853b89785b875a875a154a8738753b94395437043b3a75174a35470545043a5b754b7ba745374) = box13175_8_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 25 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a9859785b8758753b943974395439143704350434071a251217093b853b89785b875a875a154a8738753b94395437043b3a75174a35470545043a5b754b7ba745374 box13175_8_gram7_run0_eq (box13175_8_gram7_run32_eq)

def box13175_8_gram7 : Tree 12 := .close 57 0xa296a974a2544293a973425132909270972092a6a985a3547093974395439043905292714071a2513270217093b892a6a9859785b8758753b943974395439143704350434071a251217093b853b89785b875a875a154a8738753b94395437043b3a75174a35470545043a5b754b7ba745374
private theorem box13175_8_gram7_checked : box13175_8_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_8_gram7_run (by decide +kernel)

def box13175_8_gram5 : Tree 12 := .split 5 0x51b4b183814384b34031 4 7 (-99258901053803) box13175_8_gram6 box13175_8_gram7
private theorem box13175_8_gram5_checked : box13175_8_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_8_gram5_run box13175_8_gram5_left_eq box13175_8_gram5_right_eq box13175_8_gram6_checked box13175_8_gram7_checked

private def box13175_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram4_right.bind (run row13175Orientation.signs 6 0xa940514091439043a0414031))).map Grid.toRows)
private def box13175_8_gram8_run0 : Option (Grid 12) := box13175_8_gram8_run0Rows.map Grid.ofRows
private theorem box13175_8_gram8_run0_eq : (box13175_8_gram4_right.bind (run row13175Orientation.signs 6 0xa940514091439043a0414031)) = box13175_8_gram8_run0 := by decide +kernel

private theorem box13175_8_gram8_run : box13175_8_gram4_right.bind (run row13175Orientation.signs 6 0xa940514091439043a0414031) = box13175_8_gram8_run0 :=
  box13175_8_gram8_run0_eq

private def box13175_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram8_run0 0 0 4 7 (-99258901053803) false).map Grid.toRows)
private def box13175_8_gram8_left : Option (Grid 12) := box13175_8_gram8_leftRows.map Grid.ofRows
private theorem box13175_8_gram8_left_eq : splitChild? row13175Orientation.signs box13175_8_gram8_run0 0 0 4 7 (-99258901053803) false = box13175_8_gram8_left := by decide +kernel

private def box13175_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram8_run0 0 0 4 7 (-99258901053803) true).map Grid.toRows)
private def box13175_8_gram8_right : Option (Grid 12) := box13175_8_gram8_rightRows.map Grid.ofRows
private theorem box13175_8_gram8_right_eq : splitChild? row13175Orientation.signs box13175_8_gram8_run0 0 0 4 7 (-99258901053803) true = box13175_8_gram8_right := by decide +kernel

private def box13175_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram8_left.bind (run row13175Orientation.signs 20 0x31203297219792a6a29697a4a97497439143927193b8b3a774b5b9a4a394a9b754b797a4ba749743))).map Grid.toRows)
private def box13175_8_gram9_run0 : Option (Grid 12) := box13175_8_gram9_run0Rows.map Grid.ofRows
private theorem box13175_8_gram9_run0_eq : (box13175_8_gram8_left.bind (run row13175Orientation.signs 20 0x31203297219792a6a29697a4a97497439143927193b8b3a774b5b9a4a394a9b754b797a4ba749743)) = box13175_8_gram9_run0 := by decide +kernel

private theorem box13175_8_gram9_run : box13175_8_gram8_left.bind (run row13175Orientation.signs 20 0x31203297219792a6a29697a4a97497439143927193b8b3a774b5b9a4a394a9b754b797a4ba749743) = box13175_8_gram9_run0 :=
  box13175_8_gram9_run0_eq

def box13175_8_gram9 : Tree 12 := .close 20 0x31203297219792a6a29697a4a97497439143927193b8b3a774b5b9a4a394a9b754b797a4ba749743
private theorem box13175_8_gram9_checked : box13175_8_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_8_gram9_run (by decide +kernel)

private def box13175_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram8_right.bind (run row13175Orientation.signs 9 0x97a4a940a154a05450435174a5b754b7ba74))).map Grid.toRows)
private def box13175_8_gram10_run0 : Option (Grid 12) := box13175_8_gram10_run0Rows.map Grid.ofRows
private theorem box13175_8_gram10_run0_eq : (box13175_8_gram8_right.bind (run row13175Orientation.signs 9 0x97a4a940a154a05450435174a5b754b7ba74)) = box13175_8_gram10_run0 := by decide +kernel

private theorem box13175_8_gram10_run : box13175_8_gram8_right.bind (run row13175Orientation.signs 9 0x97a4a940a154a05450435174a5b754b7ba74) = box13175_8_gram10_run0 :=
  box13175_8_gram10_run0_eq

private def box13175_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram10_run0 0 0 3 4 (73286745201112) false).map Grid.toRows)
private def box13175_8_gram10_left : Option (Grid 12) := box13175_8_gram10_leftRows.map Grid.ofRows
private theorem box13175_8_gram10_left_eq : splitChild? row13175Orientation.signs box13175_8_gram10_run0 0 0 3 4 (73286745201112) false = box13175_8_gram10_left := by decide +kernel

private def box13175_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram10_run0 0 0 3 4 (73286745201112) true).map Grid.toRows)
private def box13175_8_gram10_right : Option (Grid 12) := box13175_8_gram10_rightRows.map Grid.ofRows
private theorem box13175_8_gram10_right_eq : splitChild? row13175Orientation.signs box13175_8_gram10_run0 0 0 3 4 (73286745201112) true = box13175_8_gram10_right := by decide +kernel

private def box13175_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram10_left.bind (run row13175Orientation.signs 10 0x92a6a9719271a251217051749743914371437043))).map Grid.toRows)
private def box13175_8_gram11_run0 : Option (Grid 12) := box13175_8_gram11_run0Rows.map Grid.ofRows
private theorem box13175_8_gram11_run0_eq : (box13175_8_gram10_left.bind (run row13175Orientation.signs 10 0x92a6a9719271a251217051749743914371437043)) = box13175_8_gram11_run0 := by decide +kernel

private theorem box13175_8_gram11_run : box13175_8_gram10_left.bind (run row13175Orientation.signs 10 0x92a6a9719271a251217051749743914371437043) = box13175_8_gram11_run0 :=
  box13175_8_gram11_run0_eq

def box13175_8_gram11 : Tree 12 := .close 10 0x92a6a9719271a251217051749743914371437043
private theorem box13175_8_gram11_checked : box13175_8_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box13175_8_gram11_run (by decide +kernel)

private def box13175_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram10_right.bind (run row13175Orientation.signs 9 0x432042a7a296a97192719743914371434031))).map Grid.toRows)
private def box13175_8_gram12_run0 : Option (Grid 12) := box13175_8_gram12_run0Rows.map Grid.ofRows
private theorem box13175_8_gram12_run0_eq : (box13175_8_gram10_right.bind (run row13175Orientation.signs 9 0x432042a7a296a97192719743914371434031)) = box13175_8_gram12_run0 := by decide +kernel

private theorem box13175_8_gram12_run : box13175_8_gram10_right.bind (run row13175Orientation.signs 9 0x432042a7a296a97192719743914371434031) = box13175_8_gram12_run0 :=
  box13175_8_gram12_run0_eq

def box13175_8_gram12 : Tree 12 := .close 9 0x432042a7a296a97192719743914371434031
private theorem box13175_8_gram12_checked : box13175_8_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box13175_8_gram12_run (by decide +kernel)

def box13175_8_gram10 : Tree 12 := .split 9 0x97a4a940a154a05450435174a5b754b7ba74 3 4 (73286745201112) box13175_8_gram11 box13175_8_gram12
private theorem box13175_8_gram10_checked : box13175_8_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box13175_8_gram10_run box13175_8_gram10_left_eq box13175_8_gram10_right_eq box13175_8_gram11_checked box13175_8_gram12_checked

def box13175_8_gram8 : Tree 12 := .split 6 0xa940514091439043a0414031 4 7 (-99258901053803) box13175_8_gram9 box13175_8_gram10
private theorem box13175_8_gram8_checked : box13175_8_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_8_gram8_run box13175_8_gram8_left_eq box13175_8_gram8_right_eq box13175_8_gram9_checked box13175_8_gram10_checked

def box13175_8_gram4 : Tree 12 := .split 1 0x54b7 3 4 (56268174933439) box13175_8_gram5 box13175_8_gram8
private theorem box13175_8_gram4_checked : box13175_8_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_8_gram4_run box13175_8_gram4_left_eq box13175_8_gram4_right_eq box13175_8_gram5_checked box13175_8_gram8_checked

private def box13175_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram3_right.bind (run row13175Orientation.signs 15 0x74a5a15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74))).map Grid.toRows)
private def box13175_8_gram13_run0 : Option (Grid 12) := box13175_8_gram13_run0Rows.map Grid.ofRows
private theorem box13175_8_gram13_run0_eq : (box13175_8_gram3_right.bind (run row13175Orientation.signs 15 0x74a5a15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74)) = box13175_8_gram13_run0 := by decide +kernel

private theorem box13175_8_gram13_run : box13175_8_gram3_right.bind (run row13175Orientation.signs 15 0x74a5a15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74) = box13175_8_gram13_run0 :=
  box13175_8_gram13_run0_eq

private def box13175_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram13_run0 0 0 3 4 (56268174933439) false).map Grid.toRows)
private def box13175_8_gram13_left : Option (Grid 12) := box13175_8_gram13_leftRows.map Grid.ofRows
private theorem box13175_8_gram13_left_eq : splitChild? row13175Orientation.signs box13175_8_gram13_run0 0 0 3 4 (56268174933439) false = box13175_8_gram13_left := by decide +kernel

private def box13175_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_8_gram13_run0 0 0 3 4 (56268174933439) true).map Grid.toRows)
private def box13175_8_gram13_right : Option (Grid 12) := box13175_8_gram13_rightRows.map Grid.ofRows
private theorem box13175_8_gram13_right_eq : splitChild? row13175Orientation.signs box13175_8_gram13_run0 0 0 3 4 (56268174933439) true = box13175_8_gram13_right := by decide +kernel

private def box13175_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram13_left.bind (run row13175Orientation.signs 22 0x429792a642a6a296a98597859285a875825495b3a87384738753b9434271a2512170b385a375537470434031))).map Grid.toRows)
private def box13175_8_gram14_run0 : Option (Grid 12) := box13175_8_gram14_run0Rows.map Grid.ofRows
private theorem box13175_8_gram14_run0_eq : (box13175_8_gram13_left.bind (run row13175Orientation.signs 22 0x429792a642a6a296a98597859285a875825495b3a87384738753b9434271a2512170b385a375537470434031)) = box13175_8_gram14_run0 := by decide +kernel

private theorem box13175_8_gram14_run : box13175_8_gram13_left.bind (run row13175Orientation.signs 22 0x429792a642a6a296a98597859285a875825495b3a87384738753b9434271a2512170b385a375537470434031) = box13175_8_gram14_run0 :=
  box13175_8_gram14_run0_eq

def box13175_8_gram14 : Tree 12 := .close 22 0x429792a642a6a296a98597859285a875825495b3a87384738753b9434271a2512170b385a375537470434031
private theorem box13175_8_gram14_checked : box13175_8_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box13175_8_gram14_run (by decide +kernel)

private def box13175_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram13_right.bind (run row13175Orientation.signs 32 0x105353a251a250a2a372a072a0525042a25132402130321042a7a29692b3b2532130321021a5b25492a642a6a2969271a251a940a054974391439043504393b853b8b3a7b875a354875342702170537450747043a0414031))).map Grid.toRows)
private def box13175_8_gram15_run0 : Option (Grid 12) := box13175_8_gram15_run0Rows.map Grid.ofRows
private theorem box13175_8_gram15_run0_eq : (box13175_8_gram13_right.bind (run row13175Orientation.signs 32 0x105353a251a250a2a372a072a0525042a25132402130321042a7a29692b3b2532130321021a5b25492a642a6a2969271a251a940a054974391439043504393b853b8b3a7b875a354875342702170537450747043a0414031)) = box13175_8_gram15_run0 := by decide +kernel

private def box13175_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram15_run0.bind (run row13175Orientation.signs 12 0x105353a251a250a2a372a072a0525042a251324021303210))).map Grid.toRows)
private def box13175_8_gram15_run32 : Option (Grid 12) := box13175_8_gram15_run32Rows.map Grid.ofRows
private theorem box13175_8_gram15_run32_eq : (box13175_8_gram15_run0.bind (run row13175Orientation.signs 12 0x105353a251a250a2a372a072a0525042a251324021303210)) = box13175_8_gram15_run32 := by decide +kernel

private theorem box13175_8_gram15_run : box13175_8_gram13_right.bind (run row13175Orientation.signs 44 0x105353a251a250a2a372a072a0525042a25132402130321042a7a29692b3b2532130321021a5b25492a642a6a2969271a251a940a054974391439043504393b853b8b3a7b875a354875342702170537450747043a0414031) = box13175_8_gram15_run32 :=
  run_from_eq row13175Orientation.signs 32 12 0x105353a251a250a2a372a072a0525042a25132402130321042a7a29692b3b2532130321021a5b25492a642a6a2969271a251a940a054974391439043504393b853b8b3a7b875a354875342702170537450747043a0414031 box13175_8_gram15_run0_eq (box13175_8_gram15_run32_eq)

def box13175_8_gram15 : Tree 12 := .close 44 0x105353a251a250a2a372a072a0525042a25132402130321042a7a29692b3b2532130321021a5b25492a642a6a2969271a251a940a054974391439043504393b853b8b3a7b875a354875342702170537450747043a0414031
private theorem box13175_8_gram15_checked : box13175_8_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box13175_8_gram15_run (by decide +kernel)

def box13175_8_gram13 : Tree 12 := .split 15 0x74a5a15470544251a5b7ba74517451a774a551b4a5b754a7b1a797b4ba74 3 4 (56268174933439) box13175_8_gram14 box13175_8_gram15
private theorem box13175_8_gram13_checked : box13175_8_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_8_gram13_run box13175_8_gram13_left_eq box13175_8_gram13_right_eq box13175_8_gram14_checked box13175_8_gram15_checked

def box13175_8_gram3 : Tree 12 := .split 1 0x4031 4 7 (-80319933373402) box13175_8_gram4 box13175_8_gram13
private theorem box13175_8_gram3_checked : box13175_8_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_8_gram3_run box13175_8_gram3_left_eq box13175_8_gram3_right_eq box13175_8_gram4_checked box13175_8_gram13_checked

private def box13175_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a2423142b03240a2302130b2a742a6a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031))).map Grid.toRows)
private def box13175_8_gram16_run0 : Option (Grid 12) := box13175_8_gram16_run0Rows.map Grid.ofRows
private theorem box13175_8_gram16_run0_eq : (box13175_8_gram2_right.bind (run row13175Orientation.signs 32 0x42b542a554a2423142b03240a2302130b2a742a6a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031)) = box13175_8_gram16_run0 := by decide +kernel

private def box13175_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_8_gram16_run0.bind (run row13175Orientation.signs 3 0x42b542a554a2))).map Grid.toRows)
private def box13175_8_gram16_run32 : Option (Grid 12) := box13175_8_gram16_run32Rows.map Grid.ofRows
private theorem box13175_8_gram16_run32_eq : (box13175_8_gram16_run0.bind (run row13175Orientation.signs 3 0x42b542a554a2)) = box13175_8_gram16_run32 := by decide +kernel

private theorem box13175_8_gram16_run : box13175_8_gram2_right.bind (run row13175Orientation.signs 35 0x42b542a554a2423142b03240a2302130b2a742a6a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031) = box13175_8_gram16_run32 :=
  run_from_eq row13175Orientation.signs 32 3 0x42b542a554a2423142b03240a2302130b2a742a6a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031 box13175_8_gram16_run0_eq (box13175_8_gram16_run32_eq)

def box13175_8_gram16 : Tree 12 := .close 35 0x42b542a554a2423142b03240a2302130b2a742a6a296a0b4a394b04392314031a9403240213043104210a0b49143b04390434031324043104210b09490434031431042b34031
private theorem box13175_8_gram16_checked : box13175_8_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_8_gram16_run (by decide +kernel)

def box13175_8_gram2 : Tree 12 := .split 5 0x54b774a554b774a5ba74 3 4 (90305315468786) box13175_8_gram3 box13175_8_gram16
private theorem box13175_8_gram2_checked : box13175_8_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_8_gram2_run box13175_8_gram2_left_eq box13175_8_gram2_right_eq box13175_8_gram3_checked box13175_8_gram16_checked

def box13175_8_gram0 : Tree 12 := .split 6 0x21309083327043b993b853b8 4 7 (-118197868734204) box13175_8_gram1 box13175_8_gram2
private theorem box13175_8_gram0_checked : box13175_8_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_8_start = true :=
  Tree.checkToFrom_split_eq box13175_8_gram0_run box13175_8_gram0_left_eq box13175_8_gram0_right_eq box13175_8_gram1_checked box13175_8_gram2_checked

def box13175_8 : CoherenceTree 12 := .box box13175_8_gram0

theorem box13175_8_checked : box13175_8.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13175_8_gram0)
    box13175_8_start_eq box13175_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
