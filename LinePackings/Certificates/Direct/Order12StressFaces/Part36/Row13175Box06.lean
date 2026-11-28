module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13175_6_start : Option (Grid 12) := box13175_6_startRows.map Grid.ofRows
private theorem box13175_6_start_eq : (some (angleStart row13175Pattern row13175Cuts (206004498580110, 206373934487043))) = box13175_6_start := by decide +kernel

private def box13175_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b851a7a2763270))).map Grid.toRows)
private def box13175_6_gram0_run0 : Option (Grid 12) := box13175_6_gram0_run0Rows.map Grid.ofRows
private theorem box13175_6_gram0_run0_eq : (box13175_6_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b851a7a2763270)) = box13175_6_gram0_run0 := by decide +kernel

private theorem box13175_6_gram0_run : box13175_6_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b851a7a2763270) = box13175_6_gram0_run0 :=
  box13175_6_gram0_run0_eq

private def box13175_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram0_run0 0 0 4 7 (-117535844200226) false).map Grid.toRows)
private def box13175_6_gram0_left : Option (Grid 12) := box13175_6_gram0_leftRows.map Grid.ofRows
private theorem box13175_6_gram0_left_eq : splitChild? row13175Orientation.signs box13175_6_gram0_run0 0 0 4 7 (-117535844200226) false = box13175_6_gram0_left := by decide +kernel

private def box13175_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram0_run0 0 0 4 7 (-117535844200226) true).map Grid.toRows)
private def box13175_6_gram0_right : Option (Grid 12) := box13175_6_gram0_rightRows.map Grid.ofRows
private theorem box13175_6_gram0_right_eq : splitChild? row13175Orientation.signs box13175_6_gram0_run0 0 0 4 7 (-117535844200226) true = box13175_6_gram0_right := by decide +kernel

private def box13175_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_6_gram1_run0 : Option (Grid 12) := box13175_6_gram1_run0Rows.map Grid.ofRows
private theorem box13175_6_gram1_run0_eq : (box13175_6_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_6_gram1_run0 := by decide +kernel

private theorem box13175_6_gram1_run : box13175_6_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_6_gram1_run0 :=
  box13175_6_gram1_run0_eq

def box13175_6_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_6_gram1_checked : box13175_6_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_6_gram1_run (by decide +kernel)

private def box13175_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram0_right.bind (run row13175Orientation.signs 13 0x74a554b774a5ba7454b774a554b774a554b774a554b774a554b7))).map Grid.toRows)
private def box13175_6_gram2_run0 : Option (Grid 12) := box13175_6_gram2_run0Rows.map Grid.ofRows
private theorem box13175_6_gram2_run0_eq : (box13175_6_gram0_right.bind (run row13175Orientation.signs 13 0x74a554b774a5ba7454b774a554b774a554b774a554b774a554b7)) = box13175_6_gram2_run0 := by decide +kernel

private theorem box13175_6_gram2_run : box13175_6_gram0_right.bind (run row13175Orientation.signs 13 0x74a554b774a5ba7454b774a554b774a554b774a554b774a554b7) = box13175_6_gram2_run0 :=
  box13175_6_gram2_run0_eq

private def box13175_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram2_run0 0 0 3 4 (88207383108263) false).map Grid.toRows)
private def box13175_6_gram2_left : Option (Grid 12) := box13175_6_gram2_leftRows.map Grid.ofRows
private theorem box13175_6_gram2_left_eq : splitChild? row13175Orientation.signs box13175_6_gram2_run0 0 0 3 4 (88207383108263) false = box13175_6_gram2_left := by decide +kernel

private def box13175_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram2_run0 0 0 3 4 (88207383108263) true).map Grid.toRows)
private def box13175_6_gram2_right : Option (Grid 12) := box13175_6_gram2_rightRows.map Grid.ofRows
private theorem box13175_6_gram2_right_eq : splitChild? row13175Orientation.signs box13175_6_gram2_run0 0 0 3 4 (88207383108263) true = box13175_6_gram2_right := by decide +kernel

private def box13175_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram2_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_6_gram3_run0 : Option (Grid 12) := box13175_6_gram3_run0Rows.map Grid.ofRows
private theorem box13175_6_gram3_run0_eq : (box13175_6_gram2_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_6_gram3_run0 := by decide +kernel

private theorem box13175_6_gram3_run : box13175_6_gram2_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_6_gram3_run0 :=
  box13175_6_gram3_run0_eq

private def box13175_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram3_run0 0 0 4 7 (-79301274180580) false).map Grid.toRows)
private def box13175_6_gram3_left : Option (Grid 12) := box13175_6_gram3_leftRows.map Grid.ofRows
private theorem box13175_6_gram3_left_eq : splitChild? row13175Orientation.signs box13175_6_gram3_run0 0 0 4 7 (-79301274180580) false = box13175_6_gram3_left := by decide +kernel

private def box13175_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram3_run0 0 0 4 7 (-79301274180580) true).map Grid.toRows)
private def box13175_6_gram3_right : Option (Grid 12) := box13175_6_gram3_rightRows.map Grid.ofRows
private theorem box13175_6_gram3_right_eq : splitChild? row13175Orientation.signs box13175_6_gram3_run0 0 0 4 7 (-79301274180580) true = box13175_6_gram3_right := by decide +kernel

private def box13175_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_6_gram4_run0 : Option (Grid 12) := box13175_6_gram4_run0Rows.map Grid.ofRows
private theorem box13175_6_gram4_run0_eq : (box13175_6_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_6_gram4_run0 := by decide +kernel

private theorem box13175_6_gram4_run : box13175_6_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_6_gram4_run0 :=
  box13175_6_gram4_run0_eq

private def box13175_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram4_run0 0 0 3 4 (54135745597120) false).map Grid.toRows)
private def box13175_6_gram4_left : Option (Grid 12) := box13175_6_gram4_leftRows.map Grid.ofRows
private theorem box13175_6_gram4_left_eq : splitChild? row13175Orientation.signs box13175_6_gram4_run0 0 0 3 4 (54135745597120) false = box13175_6_gram4_left := by decide +kernel

private def box13175_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram4_run0 0 0 3 4 (54135745597120) true).map Grid.toRows)
private def box13175_6_gram4_right : Option (Grid 12) := box13175_6_gram4_rightRows.map Grid.ofRows
private theorem box13175_6_gram4_right_eq : splitChild? row13175Orientation.signs box13175_6_gram4_run0 0 0 3 4 (54135745597120) true = box13175_6_gram4_right := by decide +kernel

private def box13175_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031))).map Grid.toRows)
private def box13175_6_gram5_run0 : Option (Grid 12) := box13175_6_gram5_run0Rows.map Grid.ofRows
private theorem box13175_6_gram5_run0_eq : (box13175_6_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031)) = box13175_6_gram5_run0 := by decide +kernel

private theorem box13175_6_gram5_run : box13175_6_gram4_left.bind (run row13175Orientation.signs 5 0x51b4b183814384b34031) = box13175_6_gram5_run0 :=
  box13175_6_gram5_run0_eq

private def box13175_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram5_run0 0 0 4 7 (-98418559190403) false).map Grid.toRows)
private def box13175_6_gram5_left : Option (Grid 12) := box13175_6_gram5_leftRows.map Grid.ofRows
private theorem box13175_6_gram5_left_eq : splitChild? row13175Orientation.signs box13175_6_gram5_run0 0 0 4 7 (-98418559190403) false = box13175_6_gram5_left := by decide +kernel

private def box13175_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram5_run0 0 0 4 7 (-98418559190403) true).map Grid.toRows)
private def box13175_6_gram5_right : Option (Grid 12) := box13175_6_gram5_rightRows.map Grid.ofRows
private theorem box13175_6_gram5_right_eq : splitChild? row13175Orientation.signs box13175_6_gram5_run0 0 0 4 7 (-98418559190403) true = box13175_6_gram5_right := by decide +kernel

private def box13175_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram5_left.bind (run row13175Orientation.signs 32 0xa296a9749743a9629271a251217093b8a5b792a674b5a1b451b4b9a4ba74a974b1745174a9b397439143704393b854b7b3a774b5a3b497a47054a9b3b943504354b7b3a7a3b4ba745374))).map Grid.toRows)
private def box13175_6_gram6_run0 : Option (Grid 12) := box13175_6_gram6_run0Rows.map Grid.ofRows
private theorem box13175_6_gram6_run0_eq : (box13175_6_gram5_left.bind (run row13175Orientation.signs 32 0xa296a9749743a9629271a251217093b8a5b792a674b5a1b451b4b9a4ba74a974b1745174a9b397439143704393b854b7b3a774b5a3b497a47054a9b3b943504354b7b3a7a3b4ba745374)) = box13175_6_gram6_run0 := by decide +kernel

private def box13175_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram6_run0.bind (run row13175Orientation.signs 5 0xa296a9749743a9629271))).map Grid.toRows)
private def box13175_6_gram6_run32 : Option (Grid 12) := box13175_6_gram6_run32Rows.map Grid.ofRows
private theorem box13175_6_gram6_run32_eq : (box13175_6_gram6_run0.bind (run row13175Orientation.signs 5 0xa296a9749743a9629271)) = box13175_6_gram6_run32 := by decide +kernel

private theorem box13175_6_gram6_run : box13175_6_gram5_left.bind (run row13175Orientation.signs 37 0xa296a9749743a9629271a251217093b8a5b792a674b5a1b451b4b9a4ba74a974b1745174a9b397439143704393b854b7b3a774b5a3b497a47054a9b3b943504354b7b3a7a3b4ba745374) = box13175_6_gram6_run32 :=
  run_from_eq row13175Orientation.signs 32 5 0xa296a9749743a9629271a251217093b8a5b792a674b5a1b451b4b9a4ba74a974b1745174a9b397439143704393b854b7b3a774b5a3b497a47054a9b3b943504354b7b3a7a3b4ba745374 box13175_6_gram6_run0_eq (box13175_6_gram6_run32_eq)

def box13175_6_gram6 : Tree 12 := .close 37 0xa296a9749743a9629271a251217093b8a5b792a674b5a1b451b4b9a4ba74a974b1745174a9b397439143704393b854b7b3a774b5a3b497a47054a9b3b943504354b7b3a7a3b4ba745374
private theorem box13175_6_gram6_checked : box13175_6_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box13175_6_gram6_run (by decide +kernel)

private def box13175_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram5_right.bind (run row13175Orientation.signs 32 0x321032b993b8219792a6a9859785b254a8738753b943974395439143a2514251217093b853b8b3a79785b875a875a154a8738753b9439543704342715174a35470545043a5b754b7ba745374))).map Grid.toRows)
private def box13175_6_gram7_run0 : Option (Grid 12) := box13175_6_gram7_run0Rows.map Grid.ofRows
private theorem box13175_6_gram7_run0_eq : (box13175_6_gram5_right.bind (run row13175Orientation.signs 32 0x321032b993b8219792a6a9859785b254a8738753b943974395439143a2514251217093b853b8b3a79785b875a875a154a8738753b9439543704342715174a35470545043a5b754b7ba745374)) = box13175_6_gram7_run0 := by decide +kernel

private def box13175_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram7_run0.bind (run row13175Orientation.signs 6 0x321032b993b8219792a6a985))).map Grid.toRows)
private def box13175_6_gram7_run32 : Option (Grid 12) := box13175_6_gram7_run32Rows.map Grid.ofRows
private theorem box13175_6_gram7_run32_eq : (box13175_6_gram7_run0.bind (run row13175Orientation.signs 6 0x321032b993b8219792a6a985)) = box13175_6_gram7_run32 := by decide +kernel

private theorem box13175_6_gram7_run : box13175_6_gram5_right.bind (run row13175Orientation.signs 38 0x321032b993b8219792a6a9859785b254a8738753b943974395439143a2514251217093b853b8b3a79785b875a875a154a8738753b9439543704342715174a35470545043a5b754b7ba745374) = box13175_6_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 6 0x321032b993b8219792a6a9859785b254a8738753b943974395439143a2514251217093b853b8b3a79785b875a875a154a8738753b9439543704342715174a35470545043a5b754b7ba745374 box13175_6_gram7_run0_eq (box13175_6_gram7_run32_eq)

def box13175_6_gram7 : Tree 12 := .close 38 0x321032b993b8219792a6a9859785b254a8738753b943974395439143a2514251217093b853b8b3a79785b875a875a154a8738753b9439543704342715174a35470545043a5b754b7ba745374
private theorem box13175_6_gram7_checked : box13175_6_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box13175_6_gram7_run (by decide +kernel)

def box13175_6_gram5 : Tree 12 := .split 5 0x51b4b183814384b34031 4 7 (-98418559190403) box13175_6_gram6 box13175_6_gram7
private theorem box13175_6_gram5_checked : box13175_6_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_6_gram5_run box13175_6_gram5_left_eq box13175_6_gram5_right_eq box13175_6_gram6_checked box13175_6_gram7_checked

private def box13175_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram4_right.bind (run row13175Orientation.signs 14 0xa94051404210a05450435340213032707054914390437043a0414031))).map Grid.toRows)
private def box13175_6_gram8_run0 : Option (Grid 12) := box13175_6_gram8_run0Rows.map Grid.ofRows
private theorem box13175_6_gram8_run0_eq : (box13175_6_gram4_right.bind (run row13175Orientation.signs 14 0xa94051404210a05450435340213032707054914390437043a0414031)) = box13175_6_gram8_run0 := by decide +kernel

private theorem box13175_6_gram8_run : box13175_6_gram4_right.bind (run row13175Orientation.signs 14 0xa94051404210a05450435340213032707054914390437043a0414031) = box13175_6_gram8_run0 :=
  box13175_6_gram8_run0_eq

private def box13175_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram8_run0 0 0 4 7 (-98418559190403) false).map Grid.toRows)
private def box13175_6_gram8_left : Option (Grid 12) := box13175_6_gram8_leftRows.map Grid.ofRows
private theorem box13175_6_gram8_left_eq : splitChild? row13175Orientation.signs box13175_6_gram8_run0 0 0 4 7 (-98418559190403) false = box13175_6_gram8_left := by decide +kernel

private def box13175_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram8_run0 0 0 4 7 (-98418559190403) true).map Grid.toRows)
private def box13175_6_gram8_right : Option (Grid 12) := box13175_6_gram8_rightRows.map Grid.ofRows
private theorem box13175_6_gram8_right_eq : splitChild? row13175Orientation.signs box13175_6_gram8_run0 0 0 4 7 (-98418559190403) true = box13175_6_gram8_right := by decide +kernel

private def box13175_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram8_left.bind (run row13175Orientation.signs 32 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a27192714231324021306120321093b854b7b3a742a7219792a6a29674b5a1b451b4b9a497a495a4a3946194a974b1745174974391436072927193b8a9b7a5b754b7b1a7b9a497a4ba7497437043))).map Grid.toRows)
private def box13175_6_gram9_run0 : Option (Grid 12) := box13175_6_gram9_run0Rows.map Grid.ofRows
private theorem box13175_6_gram9_run0_eq : (box13175_6_gram8_left.bind (run row13175Orientation.signs 32 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a27192714231324021306120321093b854b7b3a742a7219792a6a29674b5a1b451b4b9a497a495a4a3946194a974b1745174974391436072927193b8a9b7a5b754b7b1a7b9a497a4ba7497437043)) = box13175_6_gram9_run0 := by decide +kernel

private def box13175_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram9_run0.bind (run row13175Orientation.signs 22 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a271927142313240213061203210))).map Grid.toRows)
private def box13175_6_gram9_run32 : Option (Grid 12) := box13175_6_gram9_run32Rows.map Grid.ofRows
private theorem box13175_6_gram9_run32_eq : (box13175_6_gram9_run0.bind (run row13175Orientation.signs 22 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a271927142313240213061203210)) = box13175_6_gram9_run32 := by decide +kernel

private theorem box13175_6_gram9_run : box13175_6_gram8_left.bind (run row13175Orientation.signs 54 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a27192714231324021306120321093b854b7b3a742a7219792a6a29674b5a1b451b4b9a497a495a4a3946194a974b1745174974391436072927193b8a9b7a5b754b7b1a7b9a497a4ba7497437043) = box13175_6_gram9_run32 :=
  run_from_eq row13175Orientation.signs 32 22 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a27192714231324021306120321093b854b7b3a742a7219792a6a29674b5a1b451b4b9a497a495a4a3946194a974b1745174974391436072927193b8a9b7a5b754b7b1a7b9a497a4ba7497437043 box13175_6_gram9_run0_eq (box13175_6_gram9_run32_eq)

def box13175_6_gram9 : Tree 12 := .close 54 0x20966095908595a465a4a97492436072a9629052a54270425042973265a1a27192714231324021306120321093b854b7b3a742a7219792a6a29674b5a1b451b4b9a497a495a4a3946194a974b1745174974391436072927193b8a9b7a5b754b7b1a7b9a497a4ba7497437043
private theorem box13175_6_gram9_checked : box13175_6_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_6_gram9_run (by decide +kernel)

private def box13175_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram8_right.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4a97192714270324042a6a29697a4a394a1549743914392714271a940213093b8b3a791745174a354a054504342513270a5b754b797a4ba745374517497437043))).map Grid.toRows)
private def box13175_6_gram10_run0 : Option (Grid 12) := box13175_6_gram10_run0Rows.map Grid.ofRows
private theorem box13175_6_gram10_run0_eq : (box13175_6_gram8_right.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4a97192714270324042a6a29697a4a394a1549743914392714271a940213093b8b3a791745174a354a054504342513270a5b754b797a4ba745374517497437043)) = box13175_6_gram10_run0 := by decide +kernel

private def box13175_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram10_run0.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4))).map Grid.toRows)
private def box13175_6_gram10_run32 : Option (Grid 12) := box13175_6_gram10_run32Rows.map Grid.ofRows
private theorem box13175_6_gram10_run32_eq : (box13175_6_gram10_run0.bind (run row13175Orientation.signs 32 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4)) = box13175_6_gram10_run32 := by decide +kernel

private def box13175_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram10_run32.bind (run row13175Orientation.signs 3 0x321032972197))).map Grid.toRows)
private def box13175_6_gram10_run64 : Option (Grid 12) := box13175_6_gram10_run64Rows.map Grid.ofRows
private theorem box13175_6_gram10_run64_eq : (box13175_6_gram10_run32.bind (run row13175Orientation.signs 3 0x321032972197)) = box13175_6_gram10_run64 := by decide +kernel

private theorem box13175_6_gram10_run : box13175_6_gram8_right.bind (run row13175Orientation.signs 67 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4a97192714270324042a6a29697a4a394a1549743914392714271a940213093b8b3a791745174a354a054504342513270a5b754b797a4ba745374517497437043) = box13175_6_gram10_run64 :=
  run_from_eq row13175Orientation.signs 32 35 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4a97192714270324042a6a29697a4a394a1549743914392714271a940213093b8b3a791745174a354a054504342513270a5b754b797a4ba745374517497437043 box13175_6_gram10_run0_eq (run_from_eq row13175Orientation.signs 32 3 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4 box13175_6_gram10_run32_eq (box13175_6_gram10_run64_eq))

def box13175_6_gram10 : Tree 12 := .close 67 0x32103297219792a697a4a9b3a372a96297329271a25132402130321042a7a29621a5a15451a2a971927142312130a29621a59143a97192713240213093b8b3a742a7a29697a4a97192714270324042a6a29697a4a394a1549743914392714271a940213093b8b3a791745174a354a054504342513270a5b754b797a4ba745374517497437043
private theorem box13175_6_gram10_checked : box13175_6_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box13175_6_gram10_run (by decide +kernel)

def box13175_6_gram8 : Tree 12 := .split 14 0xa94051404210a05450435340213032707054914390437043a0414031 4 7 (-98418559190403) box13175_6_gram9 box13175_6_gram10
private theorem box13175_6_gram8_checked : box13175_6_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_6_gram8_run box13175_6_gram8_left_eq box13175_6_gram8_right_eq box13175_6_gram9_checked box13175_6_gram10_checked

def box13175_6_gram4 : Tree 12 := .split 1 0x54b7 3 4 (54135745597120) box13175_6_gram5 box13175_6_gram8
private theorem box13175_6_gram4_checked : box13175_6_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_6_gram4_run box13175_6_gram4_left_eq box13175_6_gram4_right_eq box13175_6_gram5_checked box13175_6_gram8_checked

private def box13175_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram3_right.bind (run row13175Orientation.signs 19 0x93b853b89785b87587539543a1b45374b17470544251534174a5517451b4a5b754a7b1a7ba74))).map Grid.toRows)
private def box13175_6_gram11_run0 : Option (Grid 12) := box13175_6_gram11_run0Rows.map Grid.ofRows
private theorem box13175_6_gram11_run0_eq : (box13175_6_gram3_right.bind (run row13175Orientation.signs 19 0x93b853b89785b87587539543a1b45374b17470544251534174a5517451b4a5b754a7b1a7ba74)) = box13175_6_gram11_run0 := by decide +kernel

private theorem box13175_6_gram11_run : box13175_6_gram3_right.bind (run row13175Orientation.signs 19 0x93b853b89785b87587539543a1b45374b17470544251534174a5517451b4a5b754a7b1a7ba74) = box13175_6_gram11_run0 :=
  box13175_6_gram11_run0_eq

private def box13175_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram11_run0 0 0 3 4 (54135745597120) false).map Grid.toRows)
private def box13175_6_gram11_left : Option (Grid 12) := box13175_6_gram11_leftRows.map Grid.ofRows
private theorem box13175_6_gram11_left_eq : splitChild? row13175Orientation.signs box13175_6_gram11_run0 0 0 3 4 (54135745597120) false = box13175_6_gram11_left := by decide +kernel

private def box13175_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_6_gram11_run0 0 0 3 4 (54135745597120) true).map Grid.toRows)
private def box13175_6_gram11_right : Option (Grid 12) := box13175_6_gram11_rightRows.map Grid.ofRows
private theorem box13175_6_gram11_right_eq : splitChild? row13175Orientation.signs box13175_6_gram11_run0 0 0 3 4 (54135745597120) true = box13175_6_gram11_right := by decide +kernel

private def box13175_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram11_left.bind (run row13175Orientation.signs 16 0xa296a9859285a87595b3a873a853b943a25182702170b385a375537470434031))).map Grid.toRows)
private def box13175_6_gram12_run0 : Option (Grid 12) := box13175_6_gram12_run0Rows.map Grid.ofRows
private theorem box13175_6_gram12_run0_eq : (box13175_6_gram11_left.bind (run row13175Orientation.signs 16 0xa296a9859285a87595b3a873a853b943a25182702170b385a375537470434031)) = box13175_6_gram12_run0 := by decide +kernel

private theorem box13175_6_gram12_run : box13175_6_gram11_left.bind (run row13175Orientation.signs 16 0xa296a9859285a87595b3a873a853b943a25182702170b385a375537470434031) = box13175_6_gram12_run0 :=
  box13175_6_gram12_run0_eq

def box13175_6_gram12 : Tree 12 := .close 16 0xa296a9859285a87595b3a873a853b943a25182702170b385a375537470434031
private theorem box13175_6_gram12_checked : box13175_6_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box13175_6_gram12_run (by decide +kernel)

private def box13175_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram11_right.bind (run row13175Orientation.signs 28 0x9342321042a7219792a6a2969785954391439271a25142702170a94093b8b3a797855374a354a054974395439143904370435043a0414031))).map Grid.toRows)
private def box13175_6_gram13_run0 : Option (Grid 12) := box13175_6_gram13_run0Rows.map Grid.ofRows
private theorem box13175_6_gram13_run0_eq : (box13175_6_gram11_right.bind (run row13175Orientation.signs 28 0x9342321042a7219792a6a2969785954391439271a25142702170a94093b8b3a797855374a354a054974395439143904370435043a0414031)) = box13175_6_gram13_run0 := by decide +kernel

private theorem box13175_6_gram13_run : box13175_6_gram11_right.bind (run row13175Orientation.signs 28 0x9342321042a7219792a6a2969785954391439271a25142702170a94093b8b3a797855374a354a054974395439143904370435043a0414031) = box13175_6_gram13_run0 :=
  box13175_6_gram13_run0_eq

def box13175_6_gram13 : Tree 12 := .close 28 0x9342321042a7219792a6a2969785954391439271a25142702170a94093b8b3a797855374a354a054974395439143904370435043a0414031
private theorem box13175_6_gram13_checked : box13175_6_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box13175_6_gram13_run (by decide +kernel)

def box13175_6_gram11 : Tree 12 := .split 19 0x93b853b89785b87587539543a1b45374b17470544251534174a5517451b4a5b754a7b1a7ba74 3 4 (54135745597120) box13175_6_gram12 box13175_6_gram13
private theorem box13175_6_gram11_checked : box13175_6_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_6_gram11_run box13175_6_gram11_left_eq box13175_6_gram11_right_eq box13175_6_gram12_checked box13175_6_gram13_checked

def box13175_6_gram3 : Tree 12 := .split 1 0x4031 4 7 (-79301274180580) box13175_6_gram4 box13175_6_gram11
private theorem box13175_6_gram3_checked : box13175_6_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_6_gram3_run box13175_6_gram3_left_eq box13175_6_gram3_right_eq box13175_6_gram4_checked box13175_6_gram11_checked

private def box13175_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram2_right.bind (run row13175Orientation.signs 32 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a192314031a9403240b140a23021304310421042a6a296a0b497a4a3949143b043904392314031a940324043104210a0b4b094b1939143b04390434031431042b34031))).map Grid.toRows)
private def box13175_6_gram14_run0 : Option (Grid 12) := box13175_6_gram14_run0Rows.map Grid.ofRows
private theorem box13175_6_gram14_run0_eq : (box13175_6_gram2_right.bind (run row13175Orientation.signs 32 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a192314031a9403240b140a23021304310421042a6a296a0b497a4a3949143b043904392314031a940324043104210a0b4b094b1939143b04390434031431042b34031)) = box13175_6_gram14_run0 := by decide +kernel

private def box13175_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_6_gram14_run0.bind (run row13175Orientation.signs 24 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a19231))).map Grid.toRows)
private def box13175_6_gram14_run32 : Option (Grid 12) := box13175_6_gram14_run32Rows.map Grid.ofRows
private theorem box13175_6_gram14_run32_eq : (box13175_6_gram14_run0.bind (run row13175Orientation.signs 24 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a19231)) = box13175_6_gram14_run32 := by decide +kernel

private theorem box13175_6_gram14_run : box13175_6_gram2_right.bind (run row13175Orientation.signs 56 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a192314031a9403240b140a23021304310421042a6a296a0b497a4a3949143b043904392314031a940324043104210a0b4b094b1939143b04390434031431042b34031) = box13175_6_gram14_run32 :=
  run_from_eq row13175Orientation.signs 32 24 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a192314031a9403240b140a23021304310421042a6a296a0b497a4a3949143b043904392314031a940324043104210a0b4b094b1939143b04390434031431042b34031 box13175_6_gram14_run0_eq (box13175_6_gram14_run32_eq)

def box13175_6_gram14 : Tree 12 := .close 56 0x5174714374a254a251a242315140a23021304310321042a7219792a6a296a1b4a0b4a3949743b1439143b04397a192314031a9403240b140a23021304310421042a6a296a0b497a4a3949143b043904392314031a940324043104210a0b4b094b1939143b04390434031431042b34031
private theorem box13175_6_gram14_checked : box13175_6_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_6_gram14_run (by decide +kernel)

def box13175_6_gram2 : Tree 12 := .split 13 0x74a554b774a5ba7454b774a554b774a554b774a554b774a554b7 3 4 (88207383108263) box13175_6_gram3 box13175_6_gram14
private theorem box13175_6_gram2_checked : box13175_6_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_6_gram2_run box13175_6_gram2_left_eq box13175_6_gram2_right_eq box13175_6_gram3_checked box13175_6_gram14_checked

def box13175_6_gram0 : Tree 12 := .split 8 0x9083213043b993b853b851a7a2763270 4 7 (-117535844200226) box13175_6_gram1 box13175_6_gram2
private theorem box13175_6_gram0_checked : box13175_6_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_6_start = true :=
  Tree.checkToFrom_split_eq box13175_6_gram0_run box13175_6_gram0_left_eq box13175_6_gram0_right_eq box13175_6_gram1_checked box13175_6_gram2_checked

def box13175_6 : CoherenceTree 12 := .box box13175_6_gram0

theorem box13175_6_checked : box13175_6.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13175_6_gram0)
    box13175_6_start_eq box13175_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
