module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13175_14_start : Option (Grid 12) := box13175_14_startRows.map Grid.ofRows
private theorem box13175_14_start_eq : (some (angleStart row13175Pattern row13175Cuts (208959985835573, 209329421742506))) = box13175_14_start := by decide +kernel

private def box13175_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_start.bind (run row13175Orientation.signs 4 0x53b851a7a276a072))).map Grid.toRows)
private def box13175_14_gram0_run0 : Option (Grid 12) := box13175_14_gram0_run0Rows.map Grid.ofRows
private theorem box13175_14_gram0_run0_eq : (box13175_14_start.bind (run row13175Orientation.signs 4 0x53b851a7a276a072)) = box13175_14_gram0_run0 := by decide +kernel

private theorem box13175_14_gram0_run : box13175_14_start.bind (run row13175Orientation.signs 4 0x53b851a7a276a072) = box13175_14_gram0_run0 :=
  box13175_14_gram0_run0_eq

private def box13175_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram0_run0 0 0 4 7 (-120512358498806) false).map Grid.toRows)
private def box13175_14_gram0_left : Option (Grid 12) := box13175_14_gram0_leftRows.map Grid.ofRows
private theorem box13175_14_gram0_left_eq : splitChild? row13175Orientation.signs box13175_14_gram0_run0 0 0 4 7 (-120512358498806) false = box13175_14_gram0_left := by decide +kernel

private def box13175_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram0_run0 0 0 4 7 (-120512358498806) true).map Grid.toRows)
private def box13175_14_gram0_right : Option (Grid 12) := box13175_14_gram0_rightRows.map Grid.ofRows
private theorem box13175_14_gram0_right_eq : splitChild? row13175Orientation.signs box13175_14_gram0_run0 0 0 4 7 (-120512358498806) true = box13175_14_gram0_right := by decide +kernel

private def box13175_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7))).map Grid.toRows)
private def box13175_14_gram1_run0 : Option (Grid 12) := box13175_14_gram1_run0Rows.map Grid.ofRows
private theorem box13175_14_gram1_run0_eq : (box13175_14_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7)) = box13175_14_gram1_run0 := by decide +kernel

private theorem box13175_14_gram1_run : box13175_14_gram0_left.bind (run row13175Orientation.signs 5 0x75b474b554b774b554b7) = box13175_14_gram1_run0 :=
  box13175_14_gram1_run0_eq

def box13175_14_gram1 : Tree 12 := .close 5 0x75b474b554b774b554b7
private theorem box13175_14_gram1_checked : box13175_14_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram1_run (by decide +kernel)

private def box13175_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram0_right.bind (run row13175Orientation.signs 3 0x54b774a554b7))).map Grid.toRows)
private def box13175_14_gram2_run0 : Option (Grid 12) := box13175_14_gram2_run0Rows.map Grid.ofRows
private theorem box13175_14_gram2_run0_eq : (box13175_14_gram0_right.bind (run row13175Orientation.signs 3 0x54b774a554b7)) = box13175_14_gram2_run0 := by decide +kernel

private theorem box13175_14_gram2_run : box13175_14_gram0_right.bind (run row13175Orientation.signs 3 0x54b774a554b7) = box13175_14_gram2_run0 :=
  box13175_14_gram2_run0_eq

private def box13175_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram2_run0 0 0 3 4 (108748038665641) false).map Grid.toRows)
private def box13175_14_gram2_left : Option (Grid 12) := box13175_14_gram2_leftRows.map Grid.ofRows
private theorem box13175_14_gram2_left_eq : splitChild? row13175Orientation.signs box13175_14_gram2_run0 0 0 3 4 (108748038665641) false = box13175_14_gram2_left := by decide +kernel

private def box13175_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram2_run0 0 0 3 4 (108748038665641) true).map Grid.toRows)
private def box13175_14_gram2_right : Option (Grid 12) := box13175_14_gram2_rightRows.map Grid.ofRows
private theorem box13175_14_gram2_right_eq : splitChild? row13175Orientation.signs box13175_14_gram2_run0 0 0 3 4 (108748038665641) true = box13175_14_gram2_right := by decide +kernel

private theorem box13175_14_gram3_run : box13175_14_gram2_left.bind (run row13175Orientation.signs 0 0x0) = box13175_14_gram2_left :=
  run_from_zero row13175Orientation.signs 0 box13175_14_gram2_left

private def box13175_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram2_left 0 0 3 4 (68763200462175) false).map Grid.toRows)
private def box13175_14_gram3_left : Option (Grid 12) := box13175_14_gram3_leftRows.map Grid.ofRows
private theorem box13175_14_gram3_left_eq : splitChild? row13175Orientation.signs box13175_14_gram2_left 0 0 3 4 (68763200462175) false = box13175_14_gram3_left := by decide +kernel

private def box13175_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram2_left 0 0 3 4 (68763200462175) true).map Grid.toRows)
private def box13175_14_gram3_right : Option (Grid 12) := box13175_14_gram3_rightRows.map Grid.ofRows
private theorem box13175_14_gram3_right_eq : splitChild? row13175Orientation.signs box13175_14_gram2_left 0 0 3 4 (68763200462175) true = box13175_14_gram3_right := by decide +kernel

private def box13175_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram3_left.bind (run row13175Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13175_14_gram4_run0 : Option (Grid 12) := box13175_14_gram4_run0Rows.map Grid.ofRows
private theorem box13175_14_gram4_run0_eq : (box13175_14_gram3_left.bind (run row13175Orientation.signs 1 0x4031)) = box13175_14_gram4_run0 := by decide +kernel

private theorem box13175_14_gram4_run : box13175_14_gram3_left.bind (run row13175Orientation.signs 1 0x4031) = box13175_14_gram4_run0 :=
  box13175_14_gram4_run0_eq

private def box13175_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram4_run0 0 0 4 7 (-83537225443306) false).map Grid.toRows)
private def box13175_14_gram4_left : Option (Grid 12) := box13175_14_gram4_leftRows.map Grid.ofRows
private theorem box13175_14_gram4_left_eq : splitChild? row13175Orientation.signs box13175_14_gram4_run0 0 0 4 7 (-83537225443306) false = box13175_14_gram4_left := by decide +kernel

private def box13175_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram4_run0 0 0 4 7 (-83537225443306) true).map Grid.toRows)
private def box13175_14_gram4_right : Option (Grid 12) := box13175_14_gram4_rightRows.map Grid.ofRows
private theorem box13175_14_gram4_right_eq : splitChild? row13175Orientation.signs box13175_14_gram4_run0 0 0 4 7 (-83537225443306) true = box13175_14_gram4_right := by decide +kernel

private def box13175_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7))).map Grid.toRows)
private def box13175_14_gram5_run0 : Option (Grid 12) := box13175_14_gram5_run0Rows.map Grid.ofRows
private theorem box13175_14_gram5_run0_eq : (box13175_14_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7)) = box13175_14_gram5_run0 := by decide +kernel

private theorem box13175_14_gram5_run : box13175_14_gram4_left.bind (run row13175Orientation.signs 3 0xb054705454b7) = box13175_14_gram5_run0 :=
  box13175_14_gram5_run0_eq

private def box13175_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram5_run0 0 0 3 4 (48770781360442) false).map Grid.toRows)
private def box13175_14_gram5_left : Option (Grid 12) := box13175_14_gram5_leftRows.map Grid.ofRows
private theorem box13175_14_gram5_left_eq : splitChild? row13175Orientation.signs box13175_14_gram5_run0 0 0 3 4 (48770781360442) false = box13175_14_gram5_left := by decide +kernel

private def box13175_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram5_run0 0 0 3 4 (48770781360442) true).map Grid.toRows)
private def box13175_14_gram5_right : Option (Grid 12) := box13175_14_gram5_rightRows.map Grid.ofRows
private theorem box13175_14_gram5_right_eq : splitChild? row13175Orientation.signs box13175_14_gram5_run0 0 0 3 4 (48770781360442) true = box13175_14_gram5_right := by decide +kernel

private def box13175_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram5_left.bind (run row13175Orientation.signs 3 0x904191434031))).map Grid.toRows)
private def box13175_14_gram6_run0 : Option (Grid 12) := box13175_14_gram6_run0Rows.map Grid.ofRows
private theorem box13175_14_gram6_run0_eq : (box13175_14_gram5_left.bind (run row13175Orientation.signs 3 0x904191434031)) = box13175_14_gram6_run0 := by decide +kernel

private theorem box13175_14_gram6_run : box13175_14_gram5_left.bind (run row13175Orientation.signs 3 0x904191434031) = box13175_14_gram6_run0 :=
  box13175_14_gram6_run0_eq

private def box13175_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram6_run0 0 0 4 7 (-102024791971056) false).map Grid.toRows)
private def box13175_14_gram6_left : Option (Grid 12) := box13175_14_gram6_leftRows.map Grid.ofRows
private theorem box13175_14_gram6_left_eq : splitChild? row13175Orientation.signs box13175_14_gram6_run0 0 0 4 7 (-102024791971056) false = box13175_14_gram6_left := by decide +kernel

private def box13175_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram6_run0 0 0 4 7 (-102024791971056) true).map Grid.toRows)
private def box13175_14_gram6_right : Option (Grid 12) := box13175_14_gram6_rightRows.map Grid.ofRows
private theorem box13175_14_gram6_right_eq : splitChild? row13175Orientation.signs box13175_14_gram6_run0 0 0 4 7 (-102024791971056) true = box13175_14_gram6_right := by decide +kernel

private def box13175_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram6_left.bind (run row13175Orientation.signs 32 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374b1745174b183b9439143814390437043213093b8a9b754b7b3a774b5a3b4ba74b943974354b7b3a774b5a3b497a47054a9b384b393b854b7b3a7a3b4ba74b374))).map Grid.toRows)
private def box13175_14_gram7_run0 : Option (Grid 12) := box13175_14_gram7_run0Rows.map Grid.ofRows
private theorem box13175_14_gram7_run0_eq : (box13175_14_gram6_left.bind (run row13175Orientation.signs 32 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374b1745174b183b9439143814390437043213093b8a9b754b7b3a774b5a3b4ba74b943974354b7b3a774b5a3b497a47054a9b384b393b854b7b3a7a3b4ba74b374)) = box13175_14_gram7_run0 := by decide +kernel

private def box13175_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram7_run0.bind (run row13175Orientation.signs 32 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374))).map Grid.toRows)
private def box13175_14_gram7_run32 : Option (Grid 12) := box13175_14_gram7_run32Rows.map Grid.ofRows
private theorem box13175_14_gram7_run32_eq : (box13175_14_gram7_run0.bind (run row13175Orientation.signs 32 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374)) = box13175_14_gram7_run32 := by decide +kernel

private def box13175_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram7_run32.bind (run row13175Orientation.signs 13 0x932092a6a97432544293974390439052a2514251927032702170))).map Grid.toRows)
private def box13175_14_gram7_run64 : Option (Grid 12) := box13175_14_gram7_run64Rows.map Grid.ofRows
private theorem box13175_14_gram7_run64_eq : (box13175_14_gram7_run32.bind (run row13175Orientation.signs 13 0x932092a6a97432544293974390439052a2514251927032702170)) = box13175_14_gram7_run64 := by decide +kernel

private theorem box13175_14_gram7_run : box13175_14_gram6_left.bind (run row13175Orientation.signs 77 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374b1745174b183b9439143814390437043213093b8a9b754b7b3a774b5a3b4ba74b943974354b7b3a774b5a3b497a47054a9b384b393b854b7b3a7a3b4ba74b374) = box13175_14_gram7_run64 :=
  run_from_eq row13175Orientation.signs 32 45 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374b1745174b183b9439143814390437043213093b8a9b754b7b3a774b5a3b4ba74b943974354b7b3a774b5a3b497a47054a9b384b393b854b7b3a7a3b4ba74b374 box13175_14_gram7_run0_eq (run_from_eq row13175Orientation.signs 32 13 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374 box13175_14_gram7_run32_eq (box13175_14_gram7_run64_eq))

def box13175_14_gram7 : Tree 12 := .close 77 0x932092a6a97432544293974390439052a251425192703270217093b8a5b754b792a674b5b875a1b451b495a4ba74a9745374b174b1838753b9439743704350439271a251217093b8a5b754b7b3a774b5a3b4a1b451b4ba745374b1745174b183b9439143814390437043213093b8a9b754b7b3a774b5a3b4ba74b943974354b7b3a774b5a3b497a47054a9b384b393b854b7b3a7a3b4ba74b374
private theorem box13175_14_gram7_checked : box13175_14_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram7_run (by decide +kernel)

private def box13175_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram6_right.bind (run row13175Orientation.signs 26 0x93b8b94393b89785b94393b853b8b3a7b875a354b1838753b943814393b853b8b3a7b8755174a35451738753a5b754b7ba745374))).map Grid.toRows)
private def box13175_14_gram8_run0 : Option (Grid 12) := box13175_14_gram8_run0Rows.map Grid.ofRows
private theorem box13175_14_gram8_run0_eq : (box13175_14_gram6_right.bind (run row13175Orientation.signs 26 0x93b8b94393b89785b94393b853b8b3a7b875a354b1838753b943814393b853b8b3a7b8755174a35451738753a5b754b7ba745374)) = box13175_14_gram8_run0 := by decide +kernel

private theorem box13175_14_gram8_run : box13175_14_gram6_right.bind (run row13175Orientation.signs 26 0x93b8b94393b89785b94393b853b8b3a7b875a354b1838753b943814393b853b8b3a7b8755174a35451738753a5b754b7ba745374) = box13175_14_gram8_run0 :=
  box13175_14_gram8_run0_eq

private def box13175_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram8_run0 0 0 3 4 (38774571809576) false).map Grid.toRows)
private def box13175_14_gram8_left : Option (Grid 12) := box13175_14_gram8_leftRows.map Grid.ofRows
private theorem box13175_14_gram8_left_eq : splitChild? row13175Orientation.signs box13175_14_gram8_run0 0 0 3 4 (38774571809576) false = box13175_14_gram8_left := by decide +kernel

private def box13175_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram8_run0 0 0 3 4 (38774571809576) true).map Grid.toRows)
private def box13175_14_gram8_right : Option (Grid 12) := box13175_14_gram8_rightRows.map Grid.ofRows
private theorem box13175_14_gram8_right_eq : splitChild? row13175Orientation.signs box13175_14_gram8_run0 0 0 3 4 (38774571809576) true = box13175_14_gram8_right := by decide +kernel

private def box13175_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram8_left.bind (run row13175Orientation.signs 32 0xa092a962a05250429270429792a642a6a296a9859785a054a8738753954390435043a25142519270217093b864975374a354a154b943974371435143904370434031))).map Grid.toRows)
private def box13175_14_gram9_run0 : Option (Grid 12) := box13175_14_gram9_run0Rows.map Grid.ofRows
private theorem box13175_14_gram9_run0_eq : (box13175_14_gram8_left.bind (run row13175Orientation.signs 32 0xa092a962a05250429270429792a642a6a296a9859785a054a8738753954390435043a25142519270217093b864975374a354a154b943974371435143904370434031)) = box13175_14_gram9_run0 := by decide +kernel

private def box13175_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram9_run0.bind (run row13175Orientation.signs 1 0xa092))).map Grid.toRows)
private def box13175_14_gram9_run32 : Option (Grid 12) := box13175_14_gram9_run32Rows.map Grid.ofRows
private theorem box13175_14_gram9_run32_eq : (box13175_14_gram9_run0.bind (run row13175Orientation.signs 1 0xa092)) = box13175_14_gram9_run32 := by decide +kernel

private theorem box13175_14_gram9_run : box13175_14_gram8_left.bind (run row13175Orientation.signs 33 0xa092a962a05250429270429792a642a6a296a9859785a054a8738753954390435043a25142519270217093b864975374a354a154b943974371435143904370434031) = box13175_14_gram9_run32 :=
  run_from_eq row13175Orientation.signs 32 1 0xa092a962a05250429270429792a642a6a296a9859785a054a8738753954390435043a25142519270217093b864975374a354a154b943974371435143904370434031 box13175_14_gram9_run0_eq (box13175_14_gram9_run32_eq)

def box13175_14_gram9 : Tree 12 := .close 33 0xa092a962a05250429270429792a642a6a296a9859785a054a8738753954390435043a25142519270217093b864975374a354a154b943974371435143904370434031
private theorem box13175_14_gram9_checked : box13175_14_gram9.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram9_run (by decide +kernel)

private def box13175_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram8_right.bind (run row13175Orientation.signs 30 0xa5215120219792a6a296a1549743914351435043a962a25192702170a94093b8a1b45374b1745174a054b9439743b143714351439043704350434031))).map Grid.toRows)
private def box13175_14_gram10_run0 : Option (Grid 12) := box13175_14_gram10_run0Rows.map Grid.ofRows
private theorem box13175_14_gram10_run0_eq : (box13175_14_gram8_right.bind (run row13175Orientation.signs 30 0xa5215120219792a6a296a1549743914351435043a962a25192702170a94093b8a1b45374b1745174a054b9439743b143714351439043704350434031)) = box13175_14_gram10_run0 := by decide +kernel

private theorem box13175_14_gram10_run : box13175_14_gram8_right.bind (run row13175Orientation.signs 30 0xa5215120219792a6a296a1549743914351435043a962a25192702170a94093b8a1b45374b1745174a054b9439743b143714351439043704350434031) = box13175_14_gram10_run0 :=
  box13175_14_gram10_run0_eq

def box13175_14_gram10 : Tree 12 := .close 30 0xa5215120219792a6a296a1549743914351435043a962a25192702170a94093b8a1b45374b1745174a054b9439743b143714351439043704350434031
private theorem box13175_14_gram10_checked : box13175_14_gram10.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram10_run (by decide +kernel)

def box13175_14_gram8 : Tree 12 := .split 26 0x93b8b94393b89785b94393b853b8b3a7b875a354b1838753b943814393b853b8b3a7b8755174a35451738753a5b754b7ba745374 3 4 (38774571809576) box13175_14_gram9 box13175_14_gram10
private theorem box13175_14_gram8_checked : box13175_14_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram8_run box13175_14_gram8_left_eq box13175_14_gram8_right_eq box13175_14_gram9_checked box13175_14_gram10_checked

def box13175_14_gram6 : Tree 12 := .split 3 0x904191434031 4 7 (-102024791971056) box13175_14_gram7 box13175_14_gram8
private theorem box13175_14_gram6_checked : box13175_14_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box13175_14_gram6_run box13175_14_gram6_left_eq box13175_14_gram6_right_eq box13175_14_gram7_checked box13175_14_gram8_checked

private def box13175_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram5_right.bind (run row13175Orientation.signs 13 0xa940a054904350435140213093b83270934090b8b04390414031))).map Grid.toRows)
private def box13175_14_gram11_run0 : Option (Grid 12) := box13175_14_gram11_run0Rows.map Grid.ofRows
private theorem box13175_14_gram11_run0_eq : (box13175_14_gram5_right.bind (run row13175Orientation.signs 13 0xa940a054904350435140213093b83270934090b8b04390414031)) = box13175_14_gram11_run0 := by decide +kernel

private theorem box13175_14_gram11_run : box13175_14_gram5_right.bind (run row13175Orientation.signs 13 0xa940a054904350435140213093b83270934090b8b04390414031) = box13175_14_gram11_run0 :=
  box13175_14_gram11_run0_eq

private def box13175_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram11_run0 0 0 4 7 (-102024791971056) false).map Grid.toRows)
private def box13175_14_gram11_left : Option (Grid 12) := box13175_14_gram11_leftRows.map Grid.ofRows
private theorem box13175_14_gram11_left_eq : splitChild? row13175Orientation.signs box13175_14_gram11_run0 0 0 4 7 (-102024791971056) false = box13175_14_gram11_left := by decide +kernel

private def box13175_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram11_run0 0 0 4 7 (-102024791971056) true).map Grid.toRows)
private def box13175_14_gram11_right : Option (Grid 12) := box13175_14_gram11_rightRows.map Grid.ofRows
private theorem box13175_14_gram11_right_eq : splitChild? row13175Orientation.signs box13175_14_gram11_run0 0 0 4 7 (-102024791971056) true = box13175_14_gram11_right := by decide +kernel

private def box13175_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram11_left.bind (run row13175Orientation.signs 32 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4ba74a9749743b1439143324093b8a9b754b7b3a774b542a5b9a4ba74a3745374b1745174b1838143a9b754b774b584b39743a5b754b7a3b497a4ba74b3744271))).map Grid.toRows)
private def box13175_14_gram12_run0 : Option (Grid 12) := box13175_14_gram12_run0Rows.map Grid.ofRows
private theorem box13175_14_gram12_run0_eq : (box13175_14_gram11_left.bind (run row13175Orientation.signs 32 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4ba74a9749743b1439143324093b8a9b754b7b3a774b542a5b9a4ba74a3745374b1745174b1838143a9b754b774b584b39743a5b754b7a3b497a4ba74b3744271)) = box13175_14_gram12_run0 := by decide +kernel

private def box13175_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram12_run0.bind (run row13175Orientation.signs 32 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4))).map Grid.toRows)
private def box13175_14_gram12_run32 : Option (Grid 12) := box13175_14_gram12_run32Rows.map Grid.ofRows
private theorem box13175_14_gram12_run32_eq : (box13175_14_gram12_run0.bind (run row13175Orientation.signs 32 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4)) = box13175_14_gram12_run32 := by decide +kernel

private def box13175_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram12_run32.bind (run row13175Orientation.signs 3 0x312032b92197))).map Grid.toRows)
private def box13175_14_gram12_run64 : Option (Grid 12) := box13175_14_gram12_run64Rows.map Grid.ofRows
private theorem box13175_14_gram12_run64_eq : (box13175_14_gram12_run32.bind (run row13175Orientation.signs 3 0x312032b92197)) = box13175_14_gram12_run64 := by decide +kernel

private theorem box13175_14_gram12_run : box13175_14_gram11_left.bind (run row13175Orientation.signs 67 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4ba74a9749743b1439143324093b8a9b754b7b3a774b542a5b9a4ba74a3745374b1745174b1838143a9b754b774b584b39743a5b754b7a3b497a4ba74b3744271) = box13175_14_gram12_run64 :=
  run_from_eq row13175Orientation.signs 32 35 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4ba74a9749743b1439143324093b8a9b754b7b3a774b542a5b9a4ba74a3745374b1745174b1838143a9b754b774b584b39743a5b754b7a3b497a4ba74b3744271 box13175_14_gram12_run0_eq (run_from_eq row13175Orientation.signs 32 3 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4 box13175_14_gram12_run32_eq (box13175_14_gram12_run64_eq))

def box13175_14_gram12 : Tree 12 := .close 67 0x312032b9219792a6b254a25442934270324093b8a5b754b7b3a742a792a6a29674b5b9a4ba74a974a35497439143704392714251213093b8a5b754b792a674b551b4b9a497a4ba74a9749743b1439143324093b8a9b754b7b3a774b542a5b9a4ba74a3745374b1745174b1838143a9b754b774b584b39743a5b754b7a3b497a4ba74b3744271
private theorem box13175_14_gram12_checked : box13175_14_gram12.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram12_run (by decide +kernel)

private def box13175_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram11_right.bind (run row13175Orientation.signs 17 0x93b8b3a7b875a354a1548753517442512170a5b754b797a4ba745374517471437043))).map Grid.toRows)
private def box13175_14_gram13_run0 : Option (Grid 12) := box13175_14_gram13_run0Rows.map Grid.ofRows
private theorem box13175_14_gram13_run0_eq : (box13175_14_gram11_right.bind (run row13175Orientation.signs 17 0x93b8b3a7b875a354a1548753517442512170a5b754b797a4ba745374517471437043)) = box13175_14_gram13_run0 := by decide +kernel

private theorem box13175_14_gram13_run : box13175_14_gram11_right.bind (run row13175Orientation.signs 17 0x93b8b3a7b875a354a1548753517442512170a5b754b797a4ba745374517471437043) = box13175_14_gram13_run0 :=
  box13175_14_gram13_run0_eq

private def box13175_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram13_run0 0 0 3 4 (58766990911308) false).map Grid.toRows)
private def box13175_14_gram13_left : Option (Grid 12) := box13175_14_gram13_leftRows.map Grid.ofRows
private theorem box13175_14_gram13_left_eq : splitChild? row13175Orientation.signs box13175_14_gram13_run0 0 0 3 4 (58766990911308) false = box13175_14_gram13_left := by decide +kernel

private def box13175_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram13_run0 0 0 3 4 (58766990911308) true).map Grid.toRows)
private def box13175_14_gram13_right : Option (Grid 12) := box13175_14_gram13_rightRows.map Grid.ofRows
private theorem box13175_14_gram13_right_eq : splitChild? row13175Orientation.signs box13175_14_gram13_run0 0 0 3 4 (58766990911308) true = box13175_14_gram13_right := by decide +kernel

private def box13175_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram13_left.bind (run row13175Orientation.signs 31 0x953295719270972051203210219792a6974395439143904350439271a2512170a94093b8b3a7a37453745174a054b9439743914371439043704350434031))).map Grid.toRows)
private def box13175_14_gram14_run0 : Option (Grid 12) := box13175_14_gram14_run0Rows.map Grid.ofRows
private theorem box13175_14_gram14_run0_eq : (box13175_14_gram13_left.bind (run row13175Orientation.signs 31 0x953295719270972051203210219792a6974395439143904350439271a2512170a94093b8b3a7a37453745174a054b9439743914371439043704350434031)) = box13175_14_gram14_run0 := by decide +kernel

private theorem box13175_14_gram14_run : box13175_14_gram13_left.bind (run row13175Orientation.signs 31 0x953295719270972051203210219792a6974395439143904350439271a2512170a94093b8b3a7a37453745174a054b9439743914371439043704350434031) = box13175_14_gram14_run0 :=
  box13175_14_gram14_run0_eq

def box13175_14_gram14 : Tree 12 := .close 31 0x953295719270972051203210219792a6974395439143904350439271a2512170a94093b8b3a7a37453745174a054b9439743914371439043704350434031
private theorem box13175_14_gram14_checked : box13175_14_gram14.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram14_run (by decide +kernel)

private def box13175_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram13_right.bind (run row13175Orientation.signs 20 0xa296a254429342539243324042a792a6a296a9719271a25142702170974391437143514370434031))).map Grid.toRows)
private def box13175_14_gram15_run0 : Option (Grid 12) := box13175_14_gram15_run0Rows.map Grid.ofRows
private theorem box13175_14_gram15_run0_eq : (box13175_14_gram13_right.bind (run row13175Orientation.signs 20 0xa296a254429342539243324042a792a6a296a9719271a25142702170974391437143514370434031)) = box13175_14_gram15_run0 := by decide +kernel

private theorem box13175_14_gram15_run : box13175_14_gram13_right.bind (run row13175Orientation.signs 20 0xa296a254429342539243324042a792a6a296a9719271a25142702170974391437143514370434031) = box13175_14_gram15_run0 :=
  box13175_14_gram15_run0_eq

def box13175_14_gram15 : Tree 12 := .close 20 0xa296a254429342539243324042a792a6a296a9719271a25142702170974391437143514370434031
private theorem box13175_14_gram15_checked : box13175_14_gram15.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram15_run (by decide +kernel)

def box13175_14_gram13 : Tree 12 := .split 17 0x93b8b3a7b875a354a1548753517442512170a5b754b797a4ba745374517471437043 3 4 (58766990911308) box13175_14_gram14 box13175_14_gram15
private theorem box13175_14_gram13_checked : box13175_14_gram13.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram13_run box13175_14_gram13_left_eq box13175_14_gram13_right_eq box13175_14_gram14_checked box13175_14_gram15_checked

def box13175_14_gram11 : Tree 12 := .split 13 0xa940a054904350435140213093b83270934090b8b04390414031 4 7 (-102024791971056) box13175_14_gram12 box13175_14_gram13
private theorem box13175_14_gram11_checked : box13175_14_gram11.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram11_run box13175_14_gram11_left_eq box13175_14_gram11_right_eq box13175_14_gram12_checked box13175_14_gram13_checked

def box13175_14_gram5 : Tree 12 := .split 3 0xb054705454b7 3 4 (48770781360442) box13175_14_gram6 box13175_14_gram11
private theorem box13175_14_gram5_checked : box13175_14_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box13175_14_gram5_run box13175_14_gram5_left_eq box13175_14_gram5_right_eq box13175_14_gram6_checked box13175_14_gram11_checked

private def box13175_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram4_right.bind (run row13175Orientation.signs 32 0xa251217093b853b8a5b7b3a7b875a875ba7470434071a154a87387537043213053745174a354705490835173504393b874a542a5b3855374a5b754a774a597b4ba74a574))).map Grid.toRows)
private def box13175_14_gram16_run0 : Option (Grid 12) := box13175_14_gram16_run0Rows.map Grid.ofRows
private theorem box13175_14_gram16_run0_eq : (box13175_14_gram4_right.bind (run row13175Orientation.signs 32 0xa251217093b853b8a5b7b3a7b875a875ba7470434071a154a87387537043213053745174a354705490835173504393b874a542a5b3855374a5b754a774a597b4ba74a574)) = box13175_14_gram16_run0 := by decide +kernel

private def box13175_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram16_run0.bind (run row13175Orientation.signs 2 0xa2512170))).map Grid.toRows)
private def box13175_14_gram16_run32 : Option (Grid 12) := box13175_14_gram16_run32Rows.map Grid.ofRows
private theorem box13175_14_gram16_run32_eq : (box13175_14_gram16_run0.bind (run row13175Orientation.signs 2 0xa2512170)) = box13175_14_gram16_run32 := by decide +kernel

private theorem box13175_14_gram16_run : box13175_14_gram4_right.bind (run row13175Orientation.signs 34 0xa251217093b853b8a5b7b3a7b875a875ba7470434071a154a87387537043213053745174a354705490835173504393b874a542a5b3855374a5b754a774a597b4ba74a574) = box13175_14_gram16_run32 :=
  run_from_eq row13175Orientation.signs 32 2 0xa251217093b853b8a5b7b3a7b875a875ba7470434071a154a87387537043213053745174a354705490835173504393b874a542a5b3855374a5b754a774a597b4ba74a574 box13175_14_gram16_run0_eq (box13175_14_gram16_run32_eq)

private def box13175_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram16_run32 0 0 3 4 (48770781360442) false).map Grid.toRows)
private def box13175_14_gram16_left : Option (Grid 12) := box13175_14_gram16_leftRows.map Grid.ofRows
private theorem box13175_14_gram16_left_eq : splitChild? row13175Orientation.signs box13175_14_gram16_run32 0 0 3 4 (48770781360442) false = box13175_14_gram16_left := by decide +kernel

private def box13175_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram16_run32 0 0 3 4 (48770781360442) true).map Grid.toRows)
private def box13175_14_gram16_right : Option (Grid 12) := box13175_14_gram16_rightRows.map Grid.ofRows
private theorem box13175_14_gram16_right_eq : splitChild? row13175Orientation.signs box13175_14_gram16_run32 0 0 3 4 (48770781360442) true = box13175_14_gram16_right := by decide +kernel

private def box13175_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram16_left.bind (run row13175Orientation.signs 23 0x429792a642a6a296a9859785a8539543a25142519270217093b897855374a354b943974395435143904370434031))).map Grid.toRows)
private def box13175_14_gram17_run0 : Option (Grid 12) := box13175_14_gram17_run0Rows.map Grid.ofRows
private theorem box13175_14_gram17_run0_eq : (box13175_14_gram16_left.bind (run row13175Orientation.signs 23 0x429792a642a6a296a9859785a8539543a25142519270217093b897855374a354b943974395435143904370434031)) = box13175_14_gram17_run0 := by decide +kernel

private theorem box13175_14_gram17_run : box13175_14_gram16_left.bind (run row13175Orientation.signs 23 0x429792a642a6a296a9859785a8539543a25142519270217093b897855374a354b943974395435143904370434031) = box13175_14_gram17_run0 :=
  box13175_14_gram17_run0_eq

def box13175_14_gram17 : Tree 12 := .close 23 0x429792a642a6a296a9859785a8539543a25142519270217093b897855374a354b943974395435143904370434031
private theorem box13175_14_gram17_checked : box13175_14_gram17.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram17_run (by decide +kernel)

private def box13175_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram16_right.bind (run row13175Orientation.signs 32 0x9532927032409720429792a642a6a296a9859785a8758753954390529271a25142702170649792a6a98597855374974395439143714351439043704350434031))).map Grid.toRows)
private def box13175_14_gram18_run0 : Option (Grid 12) := box13175_14_gram18_run0Rows.map Grid.ofRows
private theorem box13175_14_gram18_run0_eq : (box13175_14_gram16_right.bind (run row13175Orientation.signs 32 0x9532927032409720429792a642a6a296a9859785a8758753954390529271a25142702170649792a6a98597855374974395439143714351439043704350434031)) = box13175_14_gram18_run0 := by decide +kernel

private theorem box13175_14_gram18_run : box13175_14_gram16_right.bind (run row13175Orientation.signs 32 0x9532927032409720429792a642a6a296a9859785a8758753954390529271a25142702170649792a6a98597855374974395439143714351439043704350434031) = box13175_14_gram18_run0 :=
  box13175_14_gram18_run0_eq

def box13175_14_gram18 : Tree 12 := .close 32 0x9532927032409720429792a642a6a296a9859785a8758753954390529271a25142702170649792a6a98597855374974395439143714351439043704350434031
private theorem box13175_14_gram18_checked : box13175_14_gram18.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram18_run (by decide +kernel)

def box13175_14_gram16 : Tree 12 := .split 34 0xa251217093b853b8a5b7b3a7b875a875ba7470434071a154a87387537043213053745174a354705490835173504393b874a542a5b3855374a5b754a774a597b4ba74a574 3 4 (48770781360442) box13175_14_gram17 box13175_14_gram18
private theorem box13175_14_gram16_checked : box13175_14_gram16.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram16_run box13175_14_gram16_left_eq box13175_14_gram16_right_eq box13175_14_gram17_checked box13175_14_gram18_checked

def box13175_14_gram4 : Tree 12 := .split 1 0x4031 4 7 (-83537225443306) box13175_14_gram5 box13175_14_gram16
private theorem box13175_14_gram4_checked : box13175_14_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_14_gram4_run box13175_14_gram4_left_eq box13175_14_gram4_right_eq box13175_14_gram5_checked box13175_14_gram16_checked

private def box13175_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram3_right.bind (run row13175Orientation.signs 2 0x32704031))).map Grid.toRows)
private def box13175_14_gram19_run0 : Option (Grid 12) := box13175_14_gram19_run0Rows.map Grid.ofRows
private theorem box13175_14_gram19_run0_eq : (box13175_14_gram3_right.bind (run row13175Orientation.signs 2 0x32704031)) = box13175_14_gram19_run0 := by decide +kernel

private theorem box13175_14_gram19_run : box13175_14_gram3_right.bind (run row13175Orientation.signs 2 0x32704031) = box13175_14_gram19_run0 :=
  box13175_14_gram19_run0_eq

private def box13175_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram19_run0 0 0 4 7 (-83537225443306) false).map Grid.toRows)
private def box13175_14_gram19_left : Option (Grid 12) := box13175_14_gram19_leftRows.map Grid.ofRows
private theorem box13175_14_gram19_left_eq : splitChild? row13175Orientation.signs box13175_14_gram19_run0 0 0 4 7 (-83537225443306) false = box13175_14_gram19_left := by decide +kernel

private def box13175_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram19_run0 0 0 4 7 (-83537225443306) true).map Grid.toRows)
private def box13175_14_gram19_right : Option (Grid 12) := box13175_14_gram19_rightRows.map Grid.ofRows
private theorem box13175_14_gram19_right_eq : splitChild? row13175Orientation.signs box13175_14_gram19_run0 0 0 4 7 (-83537225443306) true = box13175_14_gram19_right := by decide +kernel

private def box13175_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram19_left.bind (run row13175Orientation.signs 10 0x324042102130324042102130b05454b7ba744273))).map Grid.toRows)
private def box13175_14_gram20_run0 : Option (Grid 12) := box13175_14_gram20_run0Rows.map Grid.ofRows
private theorem box13175_14_gram20_run0_eq : (box13175_14_gram19_left.bind (run row13175Orientation.signs 10 0x324042102130324042102130b05454b7ba744273)) = box13175_14_gram20_run0 := by decide +kernel

private theorem box13175_14_gram20_run : box13175_14_gram19_left.bind (run row13175Orientation.signs 10 0x324042102130324042102130b05454b7ba744273) = box13175_14_gram20_run0 :=
  box13175_14_gram20_run0_eq

private def box13175_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram20_run0 0 0 3 4 (88755619563908) false).map Grid.toRows)
private def box13175_14_gram20_left : Option (Grid 12) := box13175_14_gram20_leftRows.map Grid.ofRows
private theorem box13175_14_gram20_left_eq : splitChild? row13175Orientation.signs box13175_14_gram20_run0 0 0 3 4 (88755619563908) false = box13175_14_gram20_left := by decide +kernel

private def box13175_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram20_run0 0 0 3 4 (88755619563908) true).map Grid.toRows)
private def box13175_14_gram20_right : Option (Grid 12) := box13175_14_gram20_rightRows.map Grid.ofRows
private theorem box13175_14_gram20_right_eq : splitChild? row13175Orientation.signs box13175_14_gram20_run0 0 0 3 4 (88755619563908) true = box13175_14_gram20_right := by decide +kernel

private def box13175_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram20_left.bind (run row13175Orientation.signs 32 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231324021304231324021304231a940324042109043213093b893403240421090b8a0b4b04390414031))).map Grid.toRows)
private def box13175_14_gram21_run0 : Option (Grid 12) := box13175_14_gram21_run0Rows.map Grid.ofRows
private theorem box13175_14_gram21_run0_eq : (box13175_14_gram20_left.bind (run row13175Orientation.signs 32 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231324021304231324021304231a940324042109043213093b893403240421090b8a0b4b04390414031)) = box13175_14_gram21_run0 := by decide +kernel

private def box13175_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram21_run0.bind (run row13175Orientation.signs 22 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7))).map Grid.toRows)
private def box13175_14_gram21_run32 : Option (Grid 12) := box13175_14_gram21_run32Rows.map Grid.ofRows
private theorem box13175_14_gram21_run32_eq : (box13175_14_gram21_run0.bind (run row13175Orientation.signs 22 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7)) = box13175_14_gram21_run32 := by decide +kernel

private theorem box13175_14_gram21_run : box13175_14_gram20_left.bind (run row13175Orientation.signs 54 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231324021304231324021304231a940324042109043213093b893403240421090b8a0b4b04390414031) = box13175_14_gram21_run32 :=
  run_from_eq row13175Orientation.signs 32 22 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231324021304231324021304231a940324042109043213093b893403240421090b8a0b4b04390414031 box13175_14_gram21_run0_eq (box13175_14_gram21_run32_eq)

def box13175_14_gram21 : Tree 12 := .close 54 0x92a6a254924354a2a5424231a9403240213042a7a296a05492435042324042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231324021304231324021304231a940324042109043213093b893403240421090b8a0b4b04390414031
private theorem box13175_14_gram21_checked : box13175_14_gram21.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram21_run (by decide +kernel)

private def box13175_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram20_right.bind (run row13175Orientation.signs 32 0x9432423193213240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b0437043904140312130))).map Grid.toRows)
private def box13175_14_gram22_run0 : Option (Grid 12) := box13175_14_gram22_run0Rows.map Grid.ofRows
private theorem box13175_14_gram22_run0_eq : (box13175_14_gram20_right.bind (run row13175Orientation.signs 32 0x9432423193213240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b0437043904140312130)) = box13175_14_gram22_run0 := by decide +kernel

private def box13175_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram22_run0.bind (run row13175Orientation.signs 6 0x943242319321324021303210))).map Grid.toRows)
private def box13175_14_gram22_run32 : Option (Grid 12) := box13175_14_gram22_run32Rows.map Grid.ofRows
private theorem box13175_14_gram22_run32_eq : (box13175_14_gram22_run0.bind (run row13175Orientation.signs 6 0x943242319321324021303210)) = box13175_14_gram22_run32 := by decide +kernel

private theorem box13175_14_gram22_run : box13175_14_gram20_right.bind (run row13175Orientation.signs 38 0x9432423193213240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b0437043904140312130) = box13175_14_gram22_run32 :=
  run_from_eq row13175Orientation.signs 32 6 0x9432423193213240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b0437043904140312130 box13175_14_gram22_run0_eq (box13175_14_gram22_run32_eq)

def box13175_14_gram22 : Tree 12 := .close 38 0x9432423193213240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b0437043904140312130
private theorem box13175_14_gram22_checked : box13175_14_gram22.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram22_run (by decide +kernel)

def box13175_14_gram20 : Tree 12 := .split 10 0x324042102130324042102130b05454b7ba744273 3 4 (88755619563908) box13175_14_gram21 box13175_14_gram22
private theorem box13175_14_gram20_checked : box13175_14_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box13175_14_gram20_run box13175_14_gram20_left_eq box13175_14_gram20_right_eq box13175_14_gram21_checked box13175_14_gram22_checked

private def box13175_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram19_right.bind (run row13175Orientation.signs 15 0x74a53270a5b7ba74a15474a542a55174b05470545140a5b754a797b4ba74))).map Grid.toRows)
private def box13175_14_gram23_run0 : Option (Grid 12) := box13175_14_gram23_run0Rows.map Grid.ofRows
private theorem box13175_14_gram23_run0_eq : (box13175_14_gram19_right.bind (run row13175Orientation.signs 15 0x74a53270a5b7ba74a15474a542a55174b05470545140a5b754a797b4ba74)) = box13175_14_gram23_run0 := by decide +kernel

private theorem box13175_14_gram23_run : box13175_14_gram19_right.bind (run row13175Orientation.signs 15 0x74a53270a5b7ba74a15474a542a55174b05470545140a5b754a797b4ba74) = box13175_14_gram23_run0 :=
  box13175_14_gram23_run0_eq

private def box13175_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram23_run0 0 0 3 4 (88755619563908) false).map Grid.toRows)
private def box13175_14_gram23_left : Option (Grid 12) := box13175_14_gram23_leftRows.map Grid.ofRows
private theorem box13175_14_gram23_left_eq : splitChild? row13175Orientation.signs box13175_14_gram23_run0 0 0 3 4 (88755619563908) false = box13175_14_gram23_left := by decide +kernel

private def box13175_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_14_gram23_run0 0 0 3 4 (88755619563908) true).map Grid.toRows)
private def box13175_14_gram23_right : Option (Grid 12) := box13175_14_gram23_rightRows.map Grid.ofRows
private theorem box13175_14_gram23_right_eq : splitChild? row13175Orientation.signs box13175_14_gram23_run0 0 0 3 4 (88755619563908) true = box13175_14_gram23_right := by decide +kernel

private def box13175_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram23_left.bind (run row13175Orientation.signs 32 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a592712130a2969271a9403240213042b39743914351439043324093b853b890b8b3a7b875a35442b387534270a0b4b3745374b0747143b04370434271904140312130))).map Grid.toRows)
private def box13175_14_gram24_run0 : Option (Grid 12) := box13175_14_gram24_run0Rows.map Grid.ofRows
private theorem box13175_14_gram24_run0_eq : (box13175_14_gram23_left.bind (run row13175Orientation.signs 32 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a592712130a2969271a9403240213042b39743914351439043324093b853b890b8b3a7b875a35442b387534270a0b4b3745374b0747143b04370434271904140312130)) = box13175_14_gram24_run0 := by decide +kernel

private def box13175_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram24_run0.bind (run row13175Orientation.signs 28 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a59271))).map Grid.toRows)
private def box13175_14_gram24_run32 : Option (Grid 12) := box13175_14_gram24_run32Rows.map Grid.ofRows
private theorem box13175_14_gram24_run32_eq : (box13175_14_gram24_run0.bind (run row13175Orientation.signs 28 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a59271)) = box13175_14_gram24_run32 := by decide +kernel

private theorem box13175_14_gram24_run : box13175_14_gram23_left.bind (run row13175Orientation.signs 60 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a592712130a2969271a9403240213042b39743914351439043324093b853b890b8b3a7b875a35442b387534270a0b4b3745374b0747143b04370434271904140312130) = box13175_14_gram24_run32 :=
  run_from_eq row13175Orientation.signs 32 28 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a592712130a2969271a9403240213042b39743914351439043324093b853b890b8b3a7b875a35442b387534270a0b4b3745374b0747143b04370434271904140312130 box13175_14_gram24_run0_eq (box13175_14_gram24_run32_eq)

def box13175_14_gram24 : Tree 12 := .close 60 0xa352a342a2514231324021303210a29642a521a5a1544293924351a2427142312130321092a6a29621a59271a25121303210a29621a592712130a2969271a9403240213042b39743914351439043324093b853b890b8b3a7b875a35442b387534270a0b4b3745374b0747143b04370434271904140312130
private theorem box13175_14_gram24_checked : box13175_14_gram24.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box13175_14_gram24_run (by decide +kernel)

private def box13175_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram23_right.bind (run row13175Orientation.signs 32 0x92a6a25442b3924354a2423132402130b2a742a7a29692434231a94032402130904342313240213093b8423193403240421090b8a0b4b0744273b0437043904140312130))).map Grid.toRows)
private def box13175_14_gram25_run0 : Option (Grid 12) := box13175_14_gram25_run0Rows.map Grid.ofRows
private theorem box13175_14_gram25_run0_eq : (box13175_14_gram23_right.bind (run row13175Orientation.signs 32 0x92a6a25442b3924354a2423132402130b2a742a7a29692434231a94032402130904342313240213093b8423193403240421090b8a0b4b0744273b0437043904140312130)) = box13175_14_gram25_run0 := by decide +kernel

private def box13175_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram25_run0.bind (run row13175Orientation.signs 2 0x92a6a254))).map Grid.toRows)
private def box13175_14_gram25_run32 : Option (Grid 12) := box13175_14_gram25_run32Rows.map Grid.ofRows
private theorem box13175_14_gram25_run32_eq : (box13175_14_gram25_run0.bind (run row13175Orientation.signs 2 0x92a6a254)) = box13175_14_gram25_run32 := by decide +kernel

private theorem box13175_14_gram25_run : box13175_14_gram23_right.bind (run row13175Orientation.signs 34 0x92a6a25442b3924354a2423132402130b2a742a7a29692434231a94032402130904342313240213093b8423193403240421090b8a0b4b0744273b0437043904140312130) = box13175_14_gram25_run32 :=
  run_from_eq row13175Orientation.signs 32 2 0x92a6a25442b3924354a2423132402130b2a742a7a29692434231a94032402130904342313240213093b8423193403240421090b8a0b4b0744273b0437043904140312130 box13175_14_gram25_run0_eq (box13175_14_gram25_run32_eq)

def box13175_14_gram25 : Tree 12 := .close 34 0x92a6a25442b3924354a2423132402130b2a742a7a29692434231a94032402130904342313240213093b8423193403240421090b8a0b4b0744273b0437043904140312130
private theorem box13175_14_gram25_checked : box13175_14_gram25.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram25_run (by decide +kernel)

def box13175_14_gram23 : Tree 12 := .split 15 0x74a53270a5b7ba74a15474a542a55174b05470545140a5b754a797b4ba74 3 4 (88755619563908) box13175_14_gram24 box13175_14_gram25
private theorem box13175_14_gram23_checked : box13175_14_gram23.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram23_run box13175_14_gram23_left_eq box13175_14_gram23_right_eq box13175_14_gram24_checked box13175_14_gram25_checked

def box13175_14_gram19 : Tree 12 := .split 2 0x32704031 4 7 (-83537225443306) box13175_14_gram20 box13175_14_gram23
private theorem box13175_14_gram19_checked : box13175_14_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram19_run box13175_14_gram19_left_eq box13175_14_gram19_right_eq box13175_14_gram20_checked box13175_14_gram23_checked

def box13175_14_gram3 : Tree 12 := .split 0 0x0 3 4 (68763200462175) box13175_14_gram4 box13175_14_gram19
private theorem box13175_14_gram3_checked : box13175_14_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_14_gram3_run box13175_14_gram3_left_eq box13175_14_gram3_right_eq box13175_14_gram4_checked box13175_14_gram19_checked

private def box13175_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_14_gram2_right.bind (run row13175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13175_14_gram26_run0 : Option (Grid 12) := box13175_14_gram26_run0Rows.map Grid.ofRows
private theorem box13175_14_gram26_run0_eq : (box13175_14_gram2_right.bind (run row13175Orientation.signs 1 0x3041)) = box13175_14_gram26_run0 := by decide +kernel

private theorem box13175_14_gram26_run : box13175_14_gram2_right.bind (run row13175Orientation.signs 1 0x3041) = box13175_14_gram26_run0 :=
  box13175_14_gram26_run0_eq

def box13175_14_gram26 : Tree 12 := .close 1 0x3041
private theorem box13175_14_gram26_checked : box13175_14_gram26.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_14_gram26_run (by decide +kernel)

def box13175_14_gram2 : Tree 12 := .split 3 0x54b774a554b7 3 4 (108748038665641) box13175_14_gram3 box13175_14_gram26
private theorem box13175_14_gram2_checked : box13175_14_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_14_gram2_run box13175_14_gram2_left_eq box13175_14_gram2_right_eq box13175_14_gram3_checked box13175_14_gram26_checked

def box13175_14_gram0 : Tree 12 := .split 4 0x53b851a7a276a072 4 7 (-120512358498806) box13175_14_gram1 box13175_14_gram2
private theorem box13175_14_gram0_checked : box13175_14_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_14_start = true :=
  Tree.checkToFrom_split_eq box13175_14_gram0_run box13175_14_gram0_left_eq box13175_14_gram0_right_eq box13175_14_gram1_checked box13175_14_gram2_checked

def box13175_14 : CoherenceTree 12 := .box box13175_14_gram0

theorem box13175_14_checked : box13175_14.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13175_14_gram0)
    box13175_14_start_eq box13175_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
