module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box01.Bounds

/-! # Gram checks for row 23817 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_1_gram7_run : box23817_1_gram6_left.bind (run row23817Orientation.signs 0 0x0) = box23817_1_gram6_left :=
  run_from_zero row23817Orientation.signs 0 box23817_1_gram6_left

private def box23817_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram6_left 0 0 1 2 (78204874920813) false).map Grid.toRows)
private def box23817_1_gram7_left : Option (Grid 12) := box23817_1_gram7_leftRows.map Grid.ofRows
private theorem box23817_1_gram7_left_eq : splitChild? row23817Orientation.signs box23817_1_gram6_left 0 0 1 2 (78204874920813) false = box23817_1_gram7_left := by decide +kernel

private def box23817_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram6_left 0 0 1 2 (78204874920813) true).map Grid.toRows)
private def box23817_1_gram7_right : Option (Grid 12) := box23817_1_gram7_rightRows.map Grid.ofRows
private theorem box23817_1_gram7_right_eq : splitChild? row23817Orientation.signs box23817_1_gram6_left 0 0 1 2 (78204874920813) true = box23817_1_gram7_right := by decide +kernel

private def box23817_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram7_left.bind (run row23817Orientation.signs 3 0x615260525021))).map Grid.toRows)
private def box23817_1_gram8_run0 : Option (Grid 12) := box23817_1_gram8_run0Rows.map Grid.ofRows
private theorem box23817_1_gram8_run0_eq : (box23817_1_gram7_left.bind (run row23817Orientation.signs 3 0x615260525021)) = box23817_1_gram8_run0 := by decide +kernel

private theorem box23817_1_gram8_run : box23817_1_gram7_left.bind (run row23817Orientation.signs 3 0x615260525021) = box23817_1_gram8_run0 :=
  box23817_1_gram8_run0_eq

private def box23817_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram8_run0 0 0 0 7 (147607061774290) false).map Grid.toRows)
private def box23817_1_gram8_left : Option (Grid 12) := box23817_1_gram8_leftRows.map Grid.ofRows
private theorem box23817_1_gram8_left_eq : splitChild? row23817Orientation.signs box23817_1_gram8_run0 0 0 0 7 (147607061774290) false = box23817_1_gram8_left := by decide +kernel

private def box23817_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram8_run0 0 0 0 7 (147607061774290) true).map Grid.toRows)
private def box23817_1_gram8_right : Option (Grid 12) := box23817_1_gram8_rightRows.map Grid.ofRows
private theorem box23817_1_gram8_right_eq : splitChild? row23817Orientation.signs box23817_1_gram8_run0 0 0 0 7 (147607061774290) true = box23817_1_gram8_right := by decide +kernel

private theorem box23817_1_gram9_run : box23817_1_gram8_left.bind (run row23817Orientation.signs 0 0x0) = box23817_1_gram8_left :=
  run_from_zero row23817Orientation.signs 0 box23817_1_gram8_left

private def box23817_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram8_left 0 0 1 2 (64149884885244) false).map Grid.toRows)
private def box23817_1_gram9_left : Option (Grid 12) := box23817_1_gram9_leftRows.map Grid.ofRows
private theorem box23817_1_gram9_left_eq : splitChild? row23817Orientation.signs box23817_1_gram8_left 0 0 1 2 (64149884885244) false = box23817_1_gram9_left := by decide +kernel

private def box23817_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram8_left 0 0 1 2 (64149884885244) true).map Grid.toRows)
private def box23817_1_gram9_right : Option (Grid 12) := box23817_1_gram9_rightRows.map Grid.ofRows
private theorem box23817_1_gram9_right_eq : splitChild? row23817Orientation.signs box23817_1_gram8_left 0 0 1 2 (64149884885244) true = box23817_1_gram9_right := by decide +kernel

private def box23817_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671976071607620605250216120))).map Grid.toRows)
private def box23817_1_gram10_run0 : Option (Grid 12) := box23817_1_gram10_run0Rows.map Grid.ofRows
private theorem box23817_1_gram10_run0_eq : (box23817_1_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671976071607620605250216120)) = box23817_1_gram10_run0 := by decide +kernel

private theorem box23817_1_gram10_run : box23817_1_gram9_left.bind (run row23817Orientation.signs 8 0x76a9a671976071607620605250216120) = box23817_1_gram10_run0 :=
  box23817_1_gram10_run0_eq

def box23817_1_gram10 : Tree 12 := .close 8 0x76a9a671976071607620605250216120
private theorem box23817_1_gram10_checked : box23817_1_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram10_run (by decide +kernel)

private def box23817_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram9_right.bind (run row23817Orientation.signs 6 0x916091536352615253213210))).map Grid.toRows)
private def box23817_1_gram11_run0 : Option (Grid 12) := box23817_1_gram11_run0Rows.map Grid.ofRows
private theorem box23817_1_gram11_run0_eq : (box23817_1_gram9_right.bind (run row23817Orientation.signs 6 0x916091536352615253213210)) = box23817_1_gram11_run0 := by decide +kernel

private theorem box23817_1_gram11_run : box23817_1_gram9_right.bind (run row23817Orientation.signs 6 0x916091536352615253213210) = box23817_1_gram11_run0 :=
  box23817_1_gram11_run0_eq

private def box23817_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram11_run0 0 0 0 7 (138120446244608) false).map Grid.toRows)
private def box23817_1_gram11_left : Option (Grid 12) := box23817_1_gram11_leftRows.map Grid.ofRows
private theorem box23817_1_gram11_left_eq : splitChild? row23817Orientation.signs box23817_1_gram11_run0 0 0 0 7 (138120446244608) false = box23817_1_gram11_left := by decide +kernel

private def box23817_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram11_run0 0 0 0 7 (138120446244608) true).map Grid.toRows)
private def box23817_1_gram11_right : Option (Grid 12) := box23817_1_gram11_rightRows.map Grid.ofRows
private theorem box23817_1_gram11_right_eq : splitChild? row23817Orientation.signs box23817_1_gram11_run0 0 0 0 7 (138120446244608) true = box23817_1_gram11_right := by decide +kernel

private def box23817_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120))).map Grid.toRows)
private def box23817_1_gram12_run0 : Option (Grid 12) := box23817_1_gram12_run0Rows.map Grid.ofRows
private theorem box23817_1_gram12_run0_eq : (box23817_1_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120)) = box23817_1_gram12_run0 := by decide +kernel

private theorem box23817_1_gram12_run : box23817_1_gram11_left.bind (run row23817Orientation.signs 7 0x76a997537532a671762173217120) = box23817_1_gram12_run0 :=
  box23817_1_gram12_run0_eq

def box23817_1_gram12 : Tree 12 := .close 7 0x76a997537532a671762173217120
private theorem box23817_1_gram12_checked : box23817_1_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram12_run (by decide +kernel)

private def box23817_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram11_right.bind (run row23817Orientation.signs 14 0xa693a672a372736176a9a396a29697537532a6719231762173217120))).map Grid.toRows)
private def box23817_1_gram13_run0 : Option (Grid 12) := box23817_1_gram13_run0Rows.map Grid.ofRows
private theorem box23817_1_gram13_run0_eq : (box23817_1_gram11_right.bind (run row23817Orientation.signs 14 0xa693a672a372736176a9a396a29697537532a6719231762173217120)) = box23817_1_gram13_run0 := by decide +kernel

private theorem box23817_1_gram13_run : box23817_1_gram11_right.bind (run row23817Orientation.signs 14 0xa693a672a372736176a9a396a29697537532a6719231762173217120) = box23817_1_gram13_run0 :=
  box23817_1_gram13_run0_eq

def box23817_1_gram13 : Tree 12 := .close 14 0xa693a672a372736176a9a396a29697537532a6719231762173217120
private theorem box23817_1_gram13_checked : box23817_1_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box23817_1_gram13_run (by decide +kernel)

def box23817_1_gram11 : Tree 12 := .split 6 0x916091536352615253213210 0 7 (138120446244608) box23817_1_gram12 box23817_1_gram13
private theorem box23817_1_gram11_checked : box23817_1_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram11_run box23817_1_gram11_left_eq box23817_1_gram11_right_eq box23817_1_gram12_checked box23817_1_gram13_checked

def box23817_1_gram9 : Tree 12 := .split 0 0x0 1 2 (64149884885244) box23817_1_gram10 box23817_1_gram11
private theorem box23817_1_gram9_checked : box23817_1_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box23817_1_gram9_run box23817_1_gram9_left_eq box23817_1_gram9_right_eq box23817_1_gram10_checked box23817_1_gram11_checked

private def box23817_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram8_right.bind (run row23817Orientation.signs 6 0x762171607621716076217120))).map Grid.toRows)
private def box23817_1_gram14_run0 : Option (Grid 12) := box23817_1_gram14_run0Rows.map Grid.ofRows
private theorem box23817_1_gram14_run0_eq : (box23817_1_gram8_right.bind (run row23817Orientation.signs 6 0x762171607621716076217120)) = box23817_1_gram14_run0 := by decide +kernel

private theorem box23817_1_gram14_run : box23817_1_gram8_right.bind (run row23817Orientation.signs 6 0x762171607621716076217120) = box23817_1_gram14_run0 :=
  box23817_1_gram14_run0_eq

private def box23817_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram14_run0 0 0 1 2 (64149884885244) false).map Grid.toRows)
private def box23817_1_gram14_left : Option (Grid 12) := box23817_1_gram14_leftRows.map Grid.ofRows
private theorem box23817_1_gram14_left_eq : splitChild? row23817Orientation.signs box23817_1_gram14_run0 0 0 1 2 (64149884885244) false = box23817_1_gram14_left := by decide +kernel

private def box23817_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram14_run0 0 0 1 2 (64149884885244) true).map Grid.toRows)
private def box23817_1_gram14_right : Option (Grid 12) := box23817_1_gram14_rightRows.map Grid.ofRows
private theorem box23817_1_gram14_right_eq : splitChild? row23817Orientation.signs box23817_1_gram14_run0 0 0 1 2 (64149884885244) true = box23817_1_gram14_right := by decide +kernel

private def box23817_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram14_left.bind (run row23817Orientation.signs 32 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382b3626052b732b5327532827174617621b32173215321502164b09760b1607160216076206310b063b38263526052827132517621b32163215021716021606120))).map Grid.toRows)
private def box23817_1_gram15_run0 : Option (Grid 12) := box23817_1_gram15_run0Rows.map Grid.ofRows
private theorem box23817_1_gram15_run0_eq : (box23817_1_gram14_left.bind (run row23817Orientation.signs 32 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382b3626052b732b5327532827174617621b32173215321502164b09760b1607160216076206310b063b38263526052827132517621b32163215021716021606120)) = box23817_1_gram15_run0 := by decide +kernel

private def box23817_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram15_run0.bind (run row23817Orientation.signs 15 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382))).map Grid.toRows)
private def box23817_1_gram15_run32 : Option (Grid 12) := box23817_1_gram15_run32Rows.map Grid.ofRows
private theorem box23817_1_gram15_run32_eq : (box23817_1_gram15_run0.bind (run row23817Orientation.signs 15 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382)) = box23817_1_gram15_run32 := by decide +kernel

private theorem box23817_1_gram15_run : box23817_1_gram14_left.bind (run row23817Orientation.signs 47 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382b3626052b732b5327532827174617621b32173215321502164b09760b1607160216076206310b063b38263526052827132517621b32163215021716021606120) = box23817_1_gram15_run32 :=
  run_from_eq row23817Orientation.signs 32 15 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382b3626052b732b5327532827174617621b32173215321502164b09760b1607160216076206310b063b38263526052827132517621b32163215021716021606120 box23817_1_gram15_run0_eq (box23817_1_gram15_run32_eq)

def box23817_1_gram15 : Tree 12 := .close 47 0x6397739697a47461762194b064b07160631073b894a7b765b963b063b382b3626052b732b5327532827174617621b32173215321502164b09760b1607160216076206310b063b38263526052827132517621b32163215021716021606120
private theorem box23817_1_gram15_checked : box23817_1_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram15_run (by decide +kernel)

private def box23817_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram14_right.bind (run row23817Orientation.signs 16 0x91629231916243214261425192319160b162635261526052b321632150213210))).map Grid.toRows)
private def box23817_1_gram16_run0 : Option (Grid 12) := box23817_1_gram16_run0Rows.map Grid.ofRows
private theorem box23817_1_gram16_run0_eq : (box23817_1_gram14_right.bind (run row23817Orientation.signs 16 0x91629231916243214261425192319160b162635261526052b321632150213210)) = box23817_1_gram16_run0 := by decide +kernel

private theorem box23817_1_gram16_run : box23817_1_gram14_right.bind (run row23817Orientation.signs 16 0x91629231916243214261425192319160b162635261526052b321632150213210) = box23817_1_gram16_run0 :=
  box23817_1_gram16_run0_eq

private def box23817_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram16_run0 0 0 0 7 (157093677303971) false).map Grid.toRows)
private def box23817_1_gram16_left : Option (Grid 12) := box23817_1_gram16_leftRows.map Grid.ofRows
private theorem box23817_1_gram16_left_eq : splitChild? row23817Orientation.signs box23817_1_gram16_run0 0 0 0 7 (157093677303971) false = box23817_1_gram16_left := by decide +kernel

private def box23817_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram16_run0 0 0 0 7 (157093677303971) true).map Grid.toRows)
private def box23817_1_gram16_right : Option (Grid 12) := box23817_1_gram16_rightRows.map Grid.ofRows
private theorem box23817_1_gram16_right_eq : splitChild? row23817Orientation.signs box23817_1_gram16_run0 0 0 0 7 (157093677303971) true = box23817_1_gram16_right := by decide +kernel

private def box23817_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram16_left.bind (run row23817Orientation.signs 18 0xa690a670a096a076904394a0a690a096a693a372a072a396a296a6719231762173217120))).map Grid.toRows)
private def box23817_1_gram17_run0 : Option (Grid 12) := box23817_1_gram17_run0Rows.map Grid.ofRows
private theorem box23817_1_gram17_run0_eq : (box23817_1_gram16_left.bind (run row23817Orientation.signs 18 0xa690a670a096a076904394a0a690a096a693a372a072a396a296a6719231762173217120)) = box23817_1_gram17_run0 := by decide +kernel

private theorem box23817_1_gram17_run : box23817_1_gram16_left.bind (run row23817Orientation.signs 18 0xa690a670a096a076904394a0a690a096a693a372a072a396a296a6719231762173217120) = box23817_1_gram17_run0 :=
  box23817_1_gram17_run0_eq

def box23817_1_gram17 : Tree 12 := .close 18 0xa690a670a096a076904394a0a690a096a693a372a072a396a296a6719231762173217120
private theorem box23817_1_gram17_checked : box23817_1_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram17_run (by decide +kernel)

private def box23817_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram16_right.bind (run row23817Orientation.signs 26 0xb241427074a994a797a47461406164b0946094a77461b061406164b09760b132b261b061b382b13282717160b382827176217120))).map Grid.toRows)
private def box23817_1_gram18_run0 : Option (Grid 12) := box23817_1_gram18_run0Rows.map Grid.ofRows
private theorem box23817_1_gram18_run0_eq : (box23817_1_gram16_right.bind (run row23817Orientation.signs 26 0xb241427074a994a797a47461406164b0946094a77461b061406164b09760b132b261b061b382b13282717160b382827176217120)) = box23817_1_gram18_run0 := by decide +kernel

private theorem box23817_1_gram18_run : box23817_1_gram16_right.bind (run row23817Orientation.signs 26 0xb241427074a994a797a47461406164b0946094a77461b061406164b09760b132b261b061b382b13282717160b382827176217120) = box23817_1_gram18_run0 :=
  box23817_1_gram18_run0_eq

def box23817_1_gram18 : Tree 12 := .close 26 0xb241427074a994a797a47461406164b0946094a77461b061406164b09760b132b261b061b382b13282717160b382827176217120
private theorem box23817_1_gram18_checked : box23817_1_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box23817_1_gram18_run (by decide +kernel)

def box23817_1_gram16 : Tree 12 := .split 16 0x91629231916243214261425192319160b162635261526052b321632150213210 0 7 (157093677303971) box23817_1_gram17 box23817_1_gram18
private theorem box23817_1_gram16_checked : box23817_1_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram16_run box23817_1_gram16_left_eq box23817_1_gram16_right_eq box23817_1_gram17_checked box23817_1_gram18_checked

def box23817_1_gram14 : Tree 12 := .split 6 0x762171607621716076217120 1 2 (64149884885244) box23817_1_gram15 box23817_1_gram16
private theorem box23817_1_gram14_checked : box23817_1_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram14_run box23817_1_gram14_left_eq box23817_1_gram14_right_eq box23817_1_gram15_checked box23817_1_gram16_checked

def box23817_1_gram8 : Tree 12 := .split 3 0x615260525021 0 7 (147607061774290) box23817_1_gram9 box23817_1_gram14
private theorem box23817_1_gram8_checked : box23817_1_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box23817_1_gram8_run box23817_1_gram8_left_eq box23817_1_gram8_right_eq box23817_1_gram9_checked box23817_1_gram14_checked

private def box23817_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram7_right.bind (run row23817Orientation.signs 32 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b06142514051862176219453b182b1626352615260528132713282718231732153214321502121307120321081328271546142612130712032106152213042103210823121303210))).map Grid.toRows)
private def box23817_1_gram19_run0 : Option (Grid 12) := box23817_1_gram19_run0Rows.map Grid.ofRows
private theorem box23817_1_gram19_run0_eq : (box23817_1_gram7_right.bind (run row23817Orientation.signs 32 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b06142514051862176219453b182b1626352615260528132713282718231732153214321502121307120321081328271546142612130712032106152213042103210823121303210)) = box23817_1_gram19_run0 := by decide +kernel

private def box23817_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram19_run0.bind (run row23817Orientation.signs 32 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b061425140518621))).map Grid.toRows)
private def box23817_1_gram19_run32 : Option (Grid 12) := box23817_1_gram19_run32Rows.map Grid.ofRows
private theorem box23817_1_gram19_run32_eq : (box23817_1_gram19_run0.bind (run row23817Orientation.signs 32 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b061425140518621)) = box23817_1_gram19_run32 := by decide +kernel

private def box23817_1_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram19_run32.bind (run row23817Orientation.signs 12 0xb098b960b098986381328032867182717621b960b098b960))).map Grid.toRows)
private def box23817_1_gram19_run64 : Option (Grid 12) := box23817_1_gram19_run64Rows.map Grid.ofRows
private theorem box23817_1_gram19_run64_eq : (box23817_1_gram19_run32.bind (run row23817Orientation.signs 12 0xb098b960b098986381328032867182717621b960b098b960)) = box23817_1_gram19_run64 := by decide +kernel

private theorem box23817_1_gram19_run : box23817_1_gram7_right.bind (run row23817Orientation.signs 76 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b06142514051862176219453b182b1626352615260528132713282718231732153214321502121307120321081328271546142612130712032106152213042103210823121303210) = box23817_1_gram19_run64 :=
  run_from_eq row23817Orientation.signs 32 44 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b06142514051862176219453b182b1626352615260528132713282718231732153214321502121307120321081328271546142612130712032106152213042103210823121303210 box23817_1_gram19_run0_eq (run_from_eq row23817Orientation.signs 32 12 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b061425140518621 box23817_1_gram19_run32_eq (box23817_1_gram19_run64_eq))

private def box23817_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram19_run64 0 0 0 7 (147607061774290) false).map Grid.toRows)
private def box23817_1_gram19_left : Option (Grid 12) := box23817_1_gram19_leftRows.map Grid.ofRows
private theorem box23817_1_gram19_left_eq : splitChild? row23817Orientation.signs box23817_1_gram19_run64 0 0 0 7 (147607061774290) false = box23817_1_gram19_left := by decide +kernel

private def box23817_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram19_run64 0 0 0 7 (147607061774290) true).map Grid.toRows)
private def box23817_1_gram19_right : Option (Grid 12) := box23817_1_gram19_rightRows.map Grid.ofRows
private theorem box23817_1_gram19_right_eq : splitChild? row23817Orientation.signs box23817_1_gram19_run64 0 0 0 7 (147607061774290) true = box23817_1_gram19_right := by decide +kernel

private def box23817_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram19_left.bind (run row23817Orientation.signs 32 0x709697a4904374324271432142709460734074a994a797a4432164b064909460b09894a798638671426180617451862164b06490b960b09894a7986397536352753281328032867153718271745176217321b9607120))).map Grid.toRows)
private def box23817_1_gram20_run0 : Option (Grid 12) := box23817_1_gram20_run0Rows.map Grid.ofRows
private theorem box23817_1_gram20_run0_eq : (box23817_1_gram19_left.bind (run row23817Orientation.signs 32 0x709697a4904374324271432142709460734074a994a797a4432164b064909460b09894a798638671426180617451862164b06490b960b09894a7986397536352753281328032867153718271745176217321b9607120)) = box23817_1_gram20_run0 := by decide +kernel

private def box23817_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram20_run0.bind (run row23817Orientation.signs 11 0x709697a4904374324271432142709460734074a994a7))).map Grid.toRows)
private def box23817_1_gram20_run32 : Option (Grid 12) := box23817_1_gram20_run32Rows.map Grid.ofRows
private theorem box23817_1_gram20_run32_eq : (box23817_1_gram20_run0.bind (run row23817Orientation.signs 11 0x709697a4904374324271432142709460734074a994a7)) = box23817_1_gram20_run32 := by decide +kernel

private theorem box23817_1_gram20_run : box23817_1_gram19_left.bind (run row23817Orientation.signs 43 0x709697a4904374324271432142709460734074a994a797a4432164b064909460b09894a798638671426180617451862164b06490b960b09894a7986397536352753281328032867153718271745176217321b9607120) = box23817_1_gram20_run32 :=
  run_from_eq row23817Orientation.signs 32 11 0x709697a4904374324271432142709460734074a994a797a4432164b064909460b09894a798638671426180617451862164b06490b960b09894a7986397536352753281328032867153718271745176217321b9607120 box23817_1_gram20_run0_eq (box23817_1_gram20_run32_eq)

def box23817_1_gram20 : Tree 12 := .close 43 0x709697a4904374324271432142709460734074a994a797a4432164b064909460b09894a798638671426180617451862164b06490b960b09894a7986397536352753281328032867153718271745176217321b9607120
private theorem box23817_1_gram20_checked : box23817_1_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram20_run (by decide +kernel)

private def box23817_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram19_right.bind (run row23817Orientation.signs 6 0x94a797537532745173217120))).map Grid.toRows)
private def box23817_1_gram21_run0 : Option (Grid 12) := box23817_1_gram21_run0Rows.map Grid.ofRows
private theorem box23817_1_gram21_run0_eq : (box23817_1_gram19_right.bind (run row23817Orientation.signs 6 0x94a797537532745173217120)) = box23817_1_gram21_run0 := by decide +kernel

private theorem box23817_1_gram21_run : box23817_1_gram19_right.bind (run row23817Orientation.signs 6 0x94a797537532745173217120) = box23817_1_gram21_run0 :=
  box23817_1_gram21_run0_eq

private def box23817_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram21_run0 0 0 1 2 (88016898951552) false).map Grid.toRows)
private def box23817_1_gram21_left : Option (Grid 12) := box23817_1_gram21_leftRows.map Grid.ofRows
private theorem box23817_1_gram21_left_eq : splitChild? row23817Orientation.signs box23817_1_gram21_run0 0 0 1 2 (88016898951552) false = box23817_1_gram21_left := by decide +kernel

private def box23817_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram21_run0 0 0 1 2 (88016898951552) true).map Grid.toRows)
private def box23817_1_gram21_right : Option (Grid 12) := box23817_1_gram21_rightRows.map Grid.ofRows
private theorem box23817_1_gram21_right_eq : splitChild? row23817Orientation.signs box23817_1_gram21_run0 0 0 1 2 (88016898951552) true = box23817_1_gram21_right := by decide +kernel

private def box23817_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram21_left.bind (run row23817Orientation.signs 27 0x6397739597a47461762194b064b0b96094a7b0839753b382b362b0626352615260527532745140518231b32173215321502171203210))).map Grid.toRows)
private def box23817_1_gram22_run0 : Option (Grid 12) := box23817_1_gram22_run0Rows.map Grid.ofRows
private theorem box23817_1_gram22_run0_eq : (box23817_1_gram21_left.bind (run row23817Orientation.signs 27 0x6397739597a47461762194b064b0b96094a7b0839753b382b362b0626352615260527532745140518231b32173215321502171203210)) = box23817_1_gram22_run0 := by decide +kernel

private theorem box23817_1_gram22_run : box23817_1_gram21_left.bind (run row23817Orientation.signs 27 0x6397739597a47461762194b064b0b96094a7b0839753b382b362b0626352615260527532745140518231b32173215321502171203210) = box23817_1_gram22_run0 :=
  box23817_1_gram22_run0_eq

def box23817_1_gram22 : Tree 12 := .close 27 0x6397739597a47461762194b064b0b96094a7b0839753b382b362b0626352615260527532745140518231b32173215321502171203210
private theorem box23817_1_gram22_checked : box23817_1_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box23817_1_gram22_run (by decide +kernel)

private def box23817_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram21_right.bind (run row23817Orientation.signs 29 0x7420421040b974a994a797a4b083b9639753945343b2b382b3626352753254328271426174514251405182317321532143215021213071203210))).map Grid.toRows)
private def box23817_1_gram23_run0 : Option (Grid 12) := box23817_1_gram23_run0Rows.map Grid.ofRows
private theorem box23817_1_gram23_run0_eq : (box23817_1_gram21_right.bind (run row23817Orientation.signs 29 0x7420421040b974a994a797a4b083b9639753945343b2b382b3626352753254328271426174514251405182317321532143215021213071203210)) = box23817_1_gram23_run0 := by decide +kernel

private theorem box23817_1_gram23_run : box23817_1_gram21_right.bind (run row23817Orientation.signs 29 0x7420421040b974a994a797a4b083b9639753945343b2b382b3626352753254328271426174514251405182317321532143215021213071203210) = box23817_1_gram23_run0 :=
  box23817_1_gram23_run0_eq

def box23817_1_gram23 : Tree 12 := .close 29 0x7420421040b974a994a797a4b083b9639753945343b2b382b3626352753254328271426174514251405182317321532143215021213071203210
private theorem box23817_1_gram23_checked : box23817_1_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box23817_1_gram23_run (by decide +kernel)

def box23817_1_gram21 : Tree 12 := .split 6 0x94a797537532745173217120 1 2 (88016898951552) box23817_1_gram22 box23817_1_gram23
private theorem box23817_1_gram21_checked : box23817_1_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram21_run box23817_1_gram21_left_eq box23817_1_gram21_right_eq box23817_1_gram22_checked box23817_1_gram23_checked

def box23817_1_gram19 : Tree 12 := .split 76 0xb098b960b098986381328032867182717621b960b098b96071203210b09898636352b96021303210b098b960b098b960b09898636152605275328132713280328671827153215021b960213071203210b06142514051862176219453b182b1626352615260528132713282718231732153214321502121307120321081328271546142612130712032106152213042103210823121303210 0 7 (147607061774290) box23817_1_gram20 box23817_1_gram21
private theorem box23817_1_gram19_checked : box23817_1_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box23817_1_gram19_run box23817_1_gram19_left_eq box23817_1_gram19_right_eq box23817_1_gram20_checked box23817_1_gram21_checked

def box23817_1_gram7 : Tree 12 := .split 0 0x0 1 2 (78204874920813) box23817_1_gram8 box23817_1_gram19
theorem box23817_1_gram7_checked : box23817_1_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box23817_1_gram7_run box23817_1_gram7_left_eq box23817_1_gram7_right_eq box23817_1_gram8_checked box23817_1_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
