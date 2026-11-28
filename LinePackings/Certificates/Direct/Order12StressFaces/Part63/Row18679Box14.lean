module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box18679_14_start : Option (Grid 12) := box18679_14_startRows.map Grid.ofRows
private theorem box18679_14_start_eq : (some (angleStart row18679Pattern row18679Cuts (208959985835573, 209329421742506))) = box18679_14_start := by decide +kernel

private def box18679_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_start.bind (run row18679Orientation.signs 6 0x2130b4989084215363514380))).map Grid.toRows)
private def box18679_14_gram0_run0 : Option (Grid 12) := box18679_14_gram0_run0Rows.map Grid.ofRows
private theorem box18679_14_gram0_run0_eq : (box18679_14_start.bind (run row18679Orientation.signs 6 0x2130b4989084215363514380)) = box18679_14_gram0_run0 := by decide +kernel

private theorem box18679_14_gram0_run : box18679_14_start.bind (run row18679Orientation.signs 6 0x2130b4989084215363514380) = box18679_14_gram0_run0 :=
  box18679_14_gram0_run0_eq

private def box18679_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram0_run0 0 0 3 9 (-119053892000608) false).map Grid.toRows)
private def box18679_14_gram0_left : Option (Grid 12) := box18679_14_gram0_leftRows.map Grid.ofRows
private theorem box18679_14_gram0_left_eq : splitChild? row18679Orientation.signs box18679_14_gram0_run0 0 0 3 9 (-119053892000608) false = box18679_14_gram0_left := by decide +kernel

private def box18679_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram0_run0 0 0 3 9 (-119053892000608) true).map Grid.toRows)
private def box18679_14_gram0_right : Option (Grid 12) := box18679_14_gram0_rightRows.map Grid.ofRows
private theorem box18679_14_gram0_right_eq : splitChild? row18679Orientation.signs box18679_14_gram0_run0 0 0 3 9 (-119053892000608) true = box18679_14_gram0_right := by decide +kernel

private def box18679_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram0_left.bind (run row18679Orientation.signs 10 0x8231823021303210639781939083215321303210))).map Grid.toRows)
private def box18679_14_gram1_run0 : Option (Grid 12) := box18679_14_gram1_run0Rows.map Grid.ofRows
private theorem box18679_14_gram1_run0_eq : (box18679_14_gram0_left.bind (run row18679Orientation.signs 10 0x8231823021303210639781939083215321303210)) = box18679_14_gram1_run0 := by decide +kernel

private theorem box18679_14_gram1_run : box18679_14_gram0_left.bind (run row18679Orientation.signs 10 0x8231823021303210639781939083215321303210) = box18679_14_gram1_run0 :=
  box18679_14_gram1_run0_eq

private def box18679_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram1_run0 0 0 3 4 (89374688161530) false).map Grid.toRows)
private def box18679_14_gram1_left : Option (Grid 12) := box18679_14_gram1_leftRows.map Grid.ofRows
private theorem box18679_14_gram1_left_eq : splitChild? row18679Orientation.signs box18679_14_gram1_run0 0 0 3 4 (89374688161530) false = box18679_14_gram1_left := by decide +kernel

private def box18679_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram1_run0 0 0 3 4 (89374688161530) true).map Grid.toRows)
private def box18679_14_gram1_right : Option (Grid 12) := box18679_14_gram1_rightRows.map Grid.ofRows
private theorem box18679_14_gram1_right_eq : splitChild? row18679Orientation.signs box18679_14_gram1_run0 0 0 3 4 (89374688161530) true = box18679_14_gram1_right := by decide +kernel

private def box18679_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram1_left.bind (run row18679Orientation.signs 7 0x8240324080434031438080434031))).map Grid.toRows)
private def box18679_14_gram2_run0 : Option (Grid 12) := box18679_14_gram2_run0Rows.map Grid.ofRows
private theorem box18679_14_gram2_run0_eq : (box18679_14_gram1_left.bind (run row18679Orientation.signs 7 0x8240324080434031438080434031)) = box18679_14_gram2_run0 := by decide +kernel

private theorem box18679_14_gram2_run : box18679_14_gram1_left.bind (run row18679Orientation.signs 7 0x8240324080434031438080434031) = box18679_14_gram2_run0 :=
  box18679_14_gram2_run0_eq

private def box18679_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram2_run0 0 0 3 9 (-153895891534700) false).map Grid.toRows)
private def box18679_14_gram2_left : Option (Grid 12) := box18679_14_gram2_leftRows.map Grid.ofRows
private theorem box18679_14_gram2_left_eq : splitChild? row18679Orientation.signs box18679_14_gram2_run0 0 0 3 9 (-153895891534700) false = box18679_14_gram2_left := by decide +kernel

private def box18679_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram2_run0 0 0 3 9 (-153895891534700) true).map Grid.toRows)
private def box18679_14_gram2_right : Option (Grid 12) := box18679_14_gram2_rightRows.map Grid.ofRows
private theorem box18679_14_gram2_right_eq : splitChild? row18679Orientation.signs box18679_14_gram2_run0 0 0 3 9 (-153895891534700) true = box18679_14_gram2_right := by decide +kernel

private def box18679_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram2_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_14_gram3_run0 : Option (Grid 12) := box18679_14_gram3_run0Rows.map Grid.ofRows
private theorem box18679_14_gram3_run0_eq : (box18679_14_gram2_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_14_gram3_run0 := by decide +kernel

private theorem box18679_14_gram3_run : box18679_14_gram2_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_14_gram3_run0 :=
  box18679_14_gram3_run0_eq

def box18679_14_gram3 : Tree 12 := .close 1 0x9043
private theorem box18679_14_gram3_checked : box18679_14_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram3_run (by decide +kernel)

private def box18679_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130))).map Grid.toRows)
private def box18679_14_gram4_run0 : Option (Grid 12) := box18679_14_gram4_run0Rows.map Grid.ofRows
private theorem box18679_14_gram4_run0_eq : (box18679_14_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130)) = box18679_14_gram4_run0 := by decide +kernel

private theorem box18679_14_gram4_run : box18679_14_gram2_right.bind (run row18679Orientation.signs 3 0x605250212130) = box18679_14_gram4_run0 :=
  box18679_14_gram4_run0_eq

private def box18679_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram4_run0 0 0 3 9 (-136474891767654) false).map Grid.toRows)
private def box18679_14_gram4_left : Option (Grid 12) := box18679_14_gram4_leftRows.map Grid.ofRows
private theorem box18679_14_gram4_left_eq : splitChild? row18679Orientation.signs box18679_14_gram4_run0 0 0 3 9 (-136474891767654) false = box18679_14_gram4_left := by decide +kernel

private def box18679_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram4_run0 0 0 3 9 (-136474891767654) true).map Grid.toRows)
private def box18679_14_gram4_right : Option (Grid 12) := box18679_14_gram4_rightRows.map Grid.ofRows
private theorem box18679_14_gram4_right_eq : splitChild? row18679Orientation.signs box18679_14_gram4_run0 0 0 3 9 (-136474891767654) true = box18679_14_gram4_right := by decide +kernel

private def box18679_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram4_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b64296927672937263b06286917691b491b961983190318031913092b8b298b19882b6b26560848193918390839253653286916391953190319130))).map Grid.toRows)
private def box18679_14_gram5_run0 : Option (Grid 12) := box18679_14_gram5_run0Rows.map Grid.ofRows
private theorem box18679_14_gram5_run0_eq : (box18679_14_gram4_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b64296927672937263b06286917691b491b961983190318031913092b8b298b19882b6b26560848193918390839253653286916391953190319130)) = box18679_14_gram5_run0 := by decide +kernel

private def box18679_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram5_run0.bind (run row18679Orientation.signs 2 0xb480b420))).map Grid.toRows)
private def box18679_14_gram5_run32 : Option (Grid 12) := box18679_14_gram5_run32Rows.map Grid.ofRows
private theorem box18679_14_gram5_run32_eq : (box18679_14_gram5_run0.bind (run row18679Orientation.signs 2 0xb480b420)) = box18679_14_gram5_run32 := by decide +kernel

private theorem box18679_14_gram5_run : box18679_14_gram4_left.bind (run row18679Orientation.signs 34 0xb480b420b298b09882b64296927672937263b06286917691b491b961983190318031913092b8b298b19882b6b26560848193918390839253653286916391953190319130) = box18679_14_gram5_run32 :=
  run_from_eq row18679Orientation.signs 32 2 0xb480b420b298b09882b64296927672937263b06286917691b491b961983190318031913092b8b298b19882b6b26560848193918390839253653286916391953190319130 box18679_14_gram5_run0_eq (box18679_14_gram5_run32_eq)

def box18679_14_gram5 : Tree 12 := .close 34 0xb480b420b298b09882b64296927672937263b06286917691b491b961983190318031913092b8b298b19882b6b26560848193918390839253653286916391953190319130
private theorem box18679_14_gram5_checked : box18679_14_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram5_run (by decide +kernel)

private theorem box18679_14_gram6_run : box18679_14_gram4_right.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram4_right :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram4_right

private def box18679_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram4_right 0 0 3 4 (72981488373826) false).map Grid.toRows)
private def box18679_14_gram6_left : Option (Grid 12) := box18679_14_gram6_leftRows.map Grid.ofRows
private theorem box18679_14_gram6_left_eq : splitChild? row18679Orientation.signs box18679_14_gram4_right 0 0 3 4 (72981488373826) false = box18679_14_gram6_left := by decide +kernel

private def box18679_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram4_right 0 0 3 4 (72981488373826) true).map Grid.toRows)
private def box18679_14_gram6_right : Option (Grid 12) := box18679_14_gram6_rightRows.map Grid.ofRows
private theorem box18679_14_gram6_right_eq : splitChild? row18679Orientation.signs box18679_14_gram4_right 0 0 3 4 (72981488373826) true = box18679_14_gram6_right := by decide +kernel

private def box18679_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram6_left.bind (run row18679Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box18679_14_gram7_run0 : Option (Grid 12) := box18679_14_gram7_run0Rows.map Grid.ofRows
private theorem box18679_14_gram7_run0_eq : (box18679_14_gram6_left.bind (run row18679Orientation.signs 2 0x43104083)) = box18679_14_gram7_run0 := by decide +kernel

private theorem box18679_14_gram7_run : box18679_14_gram6_left.bind (run row18679Orientation.signs 2 0x43104083) = box18679_14_gram7_run0 :=
  box18679_14_gram7_run0_eq

def box18679_14_gram7 : Tree 12 := .close 2 0x43104083
private theorem box18679_14_gram7_checked : box18679_14_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram7_run (by decide +kernel)

private def box18679_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram6_right.bind (run row18679Orientation.signs 32 0x98b2b2919261b980824091302130321090b8b1984296219692636392b062605291325021213092b8b298b265608492632153824365328691903182403240914381434031))).map Grid.toRows)
private def box18679_14_gram8_run0 : Option (Grid 12) := box18679_14_gram8_run0Rows.map Grid.ofRows
private theorem box18679_14_gram8_run0_eq : (box18679_14_gram6_right.bind (run row18679Orientation.signs 32 0x98b2b2919261b980824091302130321090b8b1984296219692636392b062605291325021213092b8b298b265608492632153824365328691903182403240914381434031)) = box18679_14_gram8_run0 := by decide +kernel

private def box18679_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram8_run0.bind (run row18679Orientation.signs 2 0x98b2b291))).map Grid.toRows)
private def box18679_14_gram8_run32 : Option (Grid 12) := box18679_14_gram8_run32Rows.map Grid.ofRows
private theorem box18679_14_gram8_run32_eq : (box18679_14_gram8_run0.bind (run row18679Orientation.signs 2 0x98b2b291)) = box18679_14_gram8_run32 := by decide +kernel

private theorem box18679_14_gram8_run : box18679_14_gram6_right.bind (run row18679Orientation.signs 34 0x98b2b2919261b980824091302130321090b8b1984296219692636392b062605291325021213092b8b298b265608492632153824365328691903182403240914381434031) = box18679_14_gram8_run32 :=
  run_from_eq row18679Orientation.signs 32 2 0x98b2b2919261b980824091302130321090b8b1984296219692636392b062605291325021213092b8b298b265608492632153824365328691903182403240914381434031 box18679_14_gram8_run0_eq (box18679_14_gram8_run32_eq)

def box18679_14_gram8 : Tree 12 := .close 34 0x98b2b2919261b980824091302130321090b8b1984296219692636392b062605291325021213092b8b298b265608492632153824365328691903182403240914381434031
private theorem box18679_14_gram8_checked : box18679_14_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram8_run (by decide +kernel)

def box18679_14_gram6 : Tree 12 := .split 0 0x0 3 4 (72981488373826) box18679_14_gram7 box18679_14_gram8
private theorem box18679_14_gram6_checked : box18679_14_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram6_run box18679_14_gram6_left_eq box18679_14_gram6_right_eq box18679_14_gram7_checked box18679_14_gram8_checked

def box18679_14_gram4 : Tree 12 := .split 3 0x605250212130 3 9 (-136474891767654) box18679_14_gram5 box18679_14_gram6
private theorem box18679_14_gram4_checked : box18679_14_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram4_run box18679_14_gram4_left_eq box18679_14_gram4_right_eq box18679_14_gram5_checked box18679_14_gram6_checked

def box18679_14_gram2 : Tree 12 := .split 7 0x8240324080434031438080434031 3 9 (-153895891534700) box18679_14_gram3 box18679_14_gram4
private theorem box18679_14_gram2_checked : box18679_14_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram2_run box18679_14_gram2_left_eq box18679_14_gram2_right_eq box18679_14_gram3_checked box18679_14_gram4_checked

private def box18679_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram1_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_14_gram9_run0 : Option (Grid 12) := box18679_14_gram9_run0Rows.map Grid.ofRows
private theorem box18679_14_gram9_run0_eq : (box18679_14_gram1_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_14_gram9_run0 := by decide +kernel

private theorem box18679_14_gram9_run : box18679_14_gram1_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_14_gram9_run0 :=
  box18679_14_gram9_run0_eq

def box18679_14_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_14_gram9_checked : box18679_14_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram9_run (by decide +kernel)

def box18679_14_gram1 : Tree 12 := .split 10 0x8231823021303210639781939083215321303210 3 4 (89374688161530) box18679_14_gram2 box18679_14_gram9
private theorem box18679_14_gram1_checked : box18679_14_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram1_run box18679_14_gram1_left_eq box18679_14_gram1_right_eq box18679_14_gram2_checked box18679_14_gram9_checked

private def box18679_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_14_gram10_run0 : Option (Grid 12) := box18679_14_gram10_run0Rows.map Grid.ofRows
private theorem box18679_14_gram10_run0_eq : (box18679_14_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210)) = box18679_14_gram10_run0 := by decide +kernel

private theorem box18679_14_gram10_run : box18679_14_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210) = box18679_14_gram10_run0 :=
  box18679_14_gram10_run0_eq

private def box18679_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram10_run0 0 0 3 4 (126587037229733) false).map Grid.toRows)
private def box18679_14_gram10_left : Option (Grid 12) := box18679_14_gram10_leftRows.map Grid.ofRows
private theorem box18679_14_gram10_left_eq : splitChild? row18679Orientation.signs box18679_14_gram10_run0 0 0 3 4 (126587037229733) false = box18679_14_gram10_left := by decide +kernel

private def box18679_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram10_run0 0 0 3 4 (126587037229733) true).map Grid.toRows)
private def box18679_14_gram10_right : Option (Grid 12) := box18679_14_gram10_rightRows.map Grid.ofRows
private theorem box18679_14_gram10_right_eq : splitChild? row18679Orientation.signs box18679_14_gram10_run0 0 0 3 4 (126587037229733) true = box18679_14_gram10_right := by decide +kernel

private def box18679_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram10_left.bind (run row18679Orientation.signs 2 0x82318143))).map Grid.toRows)
private def box18679_14_gram11_run0 : Option (Grid 12) := box18679_14_gram11_run0Rows.map Grid.ofRows
private theorem box18679_14_gram11_run0_eq : (box18679_14_gram10_left.bind (run row18679Orientation.signs 2 0x82318143)) = box18679_14_gram11_run0 := by decide +kernel

private theorem box18679_14_gram11_run : box18679_14_gram10_left.bind (run row18679Orientation.signs 2 0x82318143) = box18679_14_gram11_run0 :=
  box18679_14_gram11_run0_eq

private def box18679_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
private def box18679_14_gram11_left : Option (Grid 12) := box18679_14_gram11_leftRows.map Grid.ofRows
private theorem box18679_14_gram11_left_eq : splitChild? row18679Orientation.signs box18679_14_gram11_run0 0 0 3 9 (-73916127129659) false = box18679_14_gram11_left := by decide +kernel

private def box18679_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
private def box18679_14_gram11_right : Option (Grid 12) := box18679_14_gram11_rightRows.map Grid.ofRows
private theorem box18679_14_gram11_right_eq : splitChild? row18679Orientation.signs box18679_14_gram11_run0 0 0 3 9 (-73916127129659) true = box18679_14_gram11_right := by decide +kernel

private theorem box18679_14_gram12_run : box18679_14_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram11_left

private def box18679_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_left 0 0 3 4 (88989532615157) false).map Grid.toRows)
private def box18679_14_gram12_left : Option (Grid 12) := box18679_14_gram12_leftRows.map Grid.ofRows
private theorem box18679_14_gram12_left_eq : splitChild? row18679Orientation.signs box18679_14_gram11_left 0 0 3 4 (88989532615157) false = box18679_14_gram12_left := by decide +kernel

private def box18679_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_left 0 0 3 4 (88989532615157) true).map Grid.toRows)
private def box18679_14_gram12_right : Option (Grid 12) := box18679_14_gram12_rightRows.map Grid.ofRows
private theorem box18679_14_gram12_right_eq : splitChild? row18679Orientation.signs box18679_14_gram11_left 0 0 3 4 (88989532615157) true = box18679_14_gram12_right := by decide +kernel

private def box18679_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram12_left.bind (run row18679Orientation.signs 6 0x403143808240408380436341))).map Grid.toRows)
private def box18679_14_gram13_run0 : Option (Grid 12) := box18679_14_gram13_run0Rows.map Grid.ofRows
private theorem box18679_14_gram13_run0_eq : (box18679_14_gram12_left.bind (run row18679Orientation.signs 6 0x403143808240408380436341)) = box18679_14_gram13_run0 := by decide +kernel

private theorem box18679_14_gram13_run : box18679_14_gram12_left.bind (run row18679Orientation.signs 6 0x403143808240408380436341) = box18679_14_gram13_run0 :=
  box18679_14_gram13_run0_eq

private def box18679_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram13_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18679_14_gram13_left : Option (Grid 12) := box18679_14_gram13_leftRows.map Grid.ofRows
private theorem box18679_14_gram13_left_eq : splitChild? row18679Orientation.signs box18679_14_gram13_run0 0 0 3 9 (-96485009565134) false = box18679_14_gram13_left := by decide +kernel

private def box18679_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram13_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18679_14_gram13_right : Option (Grid 12) := box18679_14_gram13_rightRows.map Grid.ofRows
private theorem box18679_14_gram13_right_eq : splitChild? row18679Orientation.signs box18679_14_gram13_run0 0 0 3 9 (-96485009565134) true = box18679_14_gram13_right := by decide +kernel

private def box18679_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram13_left.bind (run row18679Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18679_14_gram14_run0 : Option (Grid 12) := box18679_14_gram14_run0Rows.map Grid.ofRows
private theorem box18679_14_gram14_run0_eq : (box18679_14_gram13_left.bind (run row18679Orientation.signs 1 0x9531)) = box18679_14_gram14_run0 := by decide +kernel

private theorem box18679_14_gram14_run : box18679_14_gram13_left.bind (run row18679Orientation.signs 1 0x9531) = box18679_14_gram14_run0 :=
  box18679_14_gram14_run0_eq

private def box18679_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram14_run0 0 0 3 4 (72881179236631) false).map Grid.toRows)
private def box18679_14_gram14_left : Option (Grid 12) := box18679_14_gram14_leftRows.map Grid.ofRows
private theorem box18679_14_gram14_left_eq : splitChild? row18679Orientation.signs box18679_14_gram14_run0 0 0 3 4 (72881179236631) false = box18679_14_gram14_left := by decide +kernel

private def box18679_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram14_run0 0 0 3 4 (72881179236631) true).map Grid.toRows)
private def box18679_14_gram14_right : Option (Grid 12) := box18679_14_gram14_rightRows.map Grid.ofRows
private theorem box18679_14_gram14_right_eq : splitChild? row18679Orientation.signs box18679_14_gram14_run0 0 0 3 4 (72881179236631) true = box18679_14_gram14_right := by decide +kernel

private def box18679_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram14_left.bind (run row18679Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box18679_14_gram15_run0 : Option (Grid 12) := box18679_14_gram15_run0Rows.map Grid.ofRows
private theorem box18679_14_gram15_run0_eq : (box18679_14_gram14_left.bind (run row18679Orientation.signs 2 0x43104083)) = box18679_14_gram15_run0 := by decide +kernel

private theorem box18679_14_gram15_run : box18679_14_gram14_left.bind (run row18679Orientation.signs 2 0x43104083) = box18679_14_gram15_run0 :=
  box18679_14_gram15_run0_eq

def box18679_14_gram15 : Tree 12 := .close 2 0x43104083
private theorem box18679_14_gram15_checked : box18679_14_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram15_run (by decide +kernel)

private def box18679_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram14_right.bind (run row18679Orientation.signs 17 0xb265b598608460528642854150218243953265325432824032402130814340313240))).map Grid.toRows)
private def box18679_14_gram16_run0 : Option (Grid 12) := box18679_14_gram16_run0Rows.map Grid.ofRows
private theorem box18679_14_gram16_run0_eq : (box18679_14_gram14_right.bind (run row18679Orientation.signs 17 0xb265b598608460528642854150218243953265325432824032402130814340313240)) = box18679_14_gram16_run0 := by decide +kernel

private theorem box18679_14_gram16_run : box18679_14_gram14_right.bind (run row18679Orientation.signs 17 0xb265b598608460528642854150218243953265325432824032402130814340313240) = box18679_14_gram16_run0 :=
  box18679_14_gram16_run0_eq

private def box18679_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram16_run0 0 0 3 9 (-107769450782871) false).map Grid.toRows)
private def box18679_14_gram16_left : Option (Grid 12) := box18679_14_gram16_leftRows.map Grid.ofRows
private theorem box18679_14_gram16_left_eq : splitChild? row18679Orientation.signs box18679_14_gram16_run0 0 0 3 9 (-107769450782871) false = box18679_14_gram16_left := by decide +kernel

private def box18679_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram16_run0 0 0 3 9 (-107769450782871) true).map Grid.toRows)
private def box18679_14_gram16_right : Option (Grid 12) := box18679_14_gram16_rightRows.map Grid.ofRows
private theorem box18679_14_gram16_right_eq : splitChild? row18679Orientation.signs box18679_14_gram16_run0 0 0 3 9 (-107769450782871) true = box18679_14_gram16_right := by decide +kernel

private def box18679_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram16_left.bind (run row18679Orientation.signs 16 0x82b6869498b292618240213032104296219692636392913292b8b29892636397))).map Grid.toRows)
private def box18679_14_gram17_run0 : Option (Grid 12) := box18679_14_gram17_run0Rows.map Grid.ofRows
private theorem box18679_14_gram17_run0_eq : (box18679_14_gram16_left.bind (run row18679Orientation.signs 16 0x82b6869498b292618240213032104296219692636392913292b8b29892636397)) = box18679_14_gram17_run0 := by decide +kernel

private theorem box18679_14_gram17_run : box18679_14_gram16_left.bind (run row18679Orientation.signs 16 0x82b6869498b292618240213032104296219692636392913292b8b29892636397) = box18679_14_gram17_run0 :=
  box18679_14_gram17_run0_eq

def box18679_14_gram17 : Tree 12 := .close 16 0x82b6869498b292618240213032104296219692636392913292b8b29892636397
private theorem box18679_14_gram17_checked : box18679_14_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram17_run (by decide +kernel)

private def box18679_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram16_right.bind (run row18679Orientation.signs 24 0xb98398b2b982b3629261824091302130321090b882b64296219663946384926386536392b0629062913292b8b2989263))).map Grid.toRows)
private def box18679_14_gram18_run0 : Option (Grid 12) := box18679_14_gram18_run0Rows.map Grid.ofRows
private theorem box18679_14_gram18_run0_eq : (box18679_14_gram16_right.bind (run row18679Orientation.signs 24 0xb98398b2b982b3629261824091302130321090b882b64296219663946384926386536392b0629062913292b8b2989263)) = box18679_14_gram18_run0 := by decide +kernel

private theorem box18679_14_gram18_run : box18679_14_gram16_right.bind (run row18679Orientation.signs 24 0xb98398b2b982b3629261824091302130321090b882b64296219663946384926386536392b0629062913292b8b2989263) = box18679_14_gram18_run0 :=
  box18679_14_gram18_run0_eq

def box18679_14_gram18 : Tree 12 := .close 24 0xb98398b2b982b3629261824091302130321090b882b64296219663946384926386536392b0629062913292b8b2989263
private theorem box18679_14_gram18_checked : box18679_14_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram18_run (by decide +kernel)

def box18679_14_gram16 : Tree 12 := .split 17 0xb265b598608460528642854150218243953265325432824032402130814340313240 3 9 (-107769450782871) box18679_14_gram17 box18679_14_gram18
private theorem box18679_14_gram16_checked : box18679_14_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram16_run box18679_14_gram16_left_eq box18679_14_gram16_right_eq box18679_14_gram17_checked box18679_14_gram18_checked

def box18679_14_gram14 : Tree 12 := .split 1 0x9531 3 4 (72881179236631) box18679_14_gram15 box18679_14_gram16
private theorem box18679_14_gram14_checked : box18679_14_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram14_run box18679_14_gram14_left_eq box18679_14_gram14_right_eq box18679_14_gram15_checked box18679_14_gram16_checked

private theorem box18679_14_gram19_run : box18679_14_gram13_right.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram13_right :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram13_right

private def box18679_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram13_right 0 0 3 4 (72881179236631) false).map Grid.toRows)
private def box18679_14_gram19_left : Option (Grid 12) := box18679_14_gram19_leftRows.map Grid.ofRows
private theorem box18679_14_gram19_left_eq : splitChild? row18679Orientation.signs box18679_14_gram13_right 0 0 3 4 (72881179236631) false = box18679_14_gram19_left := by decide +kernel

private def box18679_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram13_right 0 0 3 4 (72881179236631) true).map Grid.toRows)
private def box18679_14_gram19_right : Option (Grid 12) := box18679_14_gram19_rightRows.map Grid.ofRows
private theorem box18679_14_gram19_right_eq : splitChild? row18679Orientation.signs box18679_14_gram13_right 0 0 3 4 (72881179236631) true = box18679_14_gram19_right := by decide +kernel

private def box18679_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240))).map Grid.toRows)
private def box18679_14_gram20_run0 : Option (Grid 12) := box18679_14_gram20_run0Rows.map Grid.ofRows
private theorem box18679_14_gram20_run0_eq : (box18679_14_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240)) = box18679_14_gram20_run0 := by decide +kernel

private theorem box18679_14_gram20_run : box18679_14_gram19_left.bind (run row18679Orientation.signs 4 0x9263924363413240) = box18679_14_gram20_run0 :=
  box18679_14_gram20_run0_eq

def box18679_14_gram20 : Tree 12 := .close 4 0x9263924363413240
private theorem box18679_14_gram20_checked : box18679_14_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram20_run (by decide +kernel)

private def box18679_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram19_right.bind (run row18679Orientation.signs 14 0x6394638463928642824092b8b298b296869492639843824340313240))).map Grid.toRows)
private def box18679_14_gram21_run0 : Option (Grid 12) := box18679_14_gram21_run0Rows.map Grid.ofRows
private theorem box18679_14_gram21_run0_eq : (box18679_14_gram19_right.bind (run row18679Orientation.signs 14 0x6394638463928642824092b8b298b296869492639843824340313240)) = box18679_14_gram21_run0 := by decide +kernel

private theorem box18679_14_gram21_run : box18679_14_gram19_right.bind (run row18679Orientation.signs 14 0x6394638463928642824092b8b298b296869492639843824340313240) = box18679_14_gram21_run0 :=
  box18679_14_gram21_run0_eq

def box18679_14_gram21 : Tree 12 := .close 14 0x6394638463928642824092b8b298b296869492639843824340313240
private theorem box18679_14_gram21_checked : box18679_14_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram21_run (by decide +kernel)

def box18679_14_gram19 : Tree 12 := .split 0 0x0 3 4 (72881179236631) box18679_14_gram20 box18679_14_gram21
private theorem box18679_14_gram19_checked : box18679_14_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram19_run box18679_14_gram19_left_eq box18679_14_gram19_right_eq box18679_14_gram20_checked box18679_14_gram21_checked

def box18679_14_gram13 : Tree 12 := .split 6 0x403143808240408380436341 3 9 (-96485009565134) box18679_14_gram14 box18679_14_gram19
private theorem box18679_14_gram13_checked : box18679_14_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram13_run box18679_14_gram13_left_eq box18679_14_gram13_right_eq box18679_14_gram14_checked box18679_14_gram19_checked

private def box18679_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031))).map Grid.toRows)
private def box18679_14_gram22_run0 : Option (Grid 12) := box18679_14_gram22_run0Rows.map Grid.ofRows
private theorem box18679_14_gram22_run0_eq : (box18679_14_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031)) = box18679_14_gram22_run0 := by decide +kernel

private theorem box18679_14_gram22_run : box18679_14_gram12_right.bind (run row18679Orientation.signs 5 0x21308642824032404031) = box18679_14_gram22_run0 :=
  box18679_14_gram22_run0_eq

private def box18679_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram22_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18679_14_gram22_left : Option (Grid 12) := box18679_14_gram22_leftRows.map Grid.ofRows
private theorem box18679_14_gram22_left_eq : splitChild? row18679Orientation.signs box18679_14_gram22_run0 0 0 3 9 (-96485009565134) false = box18679_14_gram22_left := by decide +kernel

private def box18679_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram22_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18679_14_gram22_right : Option (Grid 12) := box18679_14_gram22_rightRows.map Grid.ofRows
private theorem box18679_14_gram22_right_eq : splitChild? row18679Orientation.signs box18679_14_gram22_run0 0 0 3 9 (-96485009565134) true = box18679_14_gram22_right := by decide +kernel

private def box18679_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram22_left.bind (run row18679Orientation.signs 2 0x70939043))).map Grid.toRows)
private def box18679_14_gram23_run0 : Option (Grid 12) := box18679_14_gram23_run0Rows.map Grid.ofRows
private theorem box18679_14_gram23_run0_eq : (box18679_14_gram22_left.bind (run row18679Orientation.signs 2 0x70939043)) = box18679_14_gram23_run0 := by decide +kernel

private theorem box18679_14_gram23_run : box18679_14_gram22_left.bind (run row18679Orientation.signs 2 0x70939043) = box18679_14_gram23_run0 :=
  box18679_14_gram23_run0_eq

private def box18679_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram23_run0 0 0 3 4 (107788284922445) false).map Grid.toRows)
private def box18679_14_gram23_left : Option (Grid 12) := box18679_14_gram23_leftRows.map Grid.ofRows
private theorem box18679_14_gram23_left_eq : splitChild? row18679Orientation.signs box18679_14_gram23_run0 0 0 3 4 (107788284922445) false = box18679_14_gram23_left := by decide +kernel

private def box18679_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram23_run0 0 0 3 4 (107788284922445) true).map Grid.toRows)
private def box18679_14_gram23_right : Option (Grid 12) := box18679_14_gram23_rightRows.map Grid.ofRows
private theorem box18679_14_gram23_right_eq : splitChild? row18679Orientation.signs box18679_14_gram23_run0 0 0 3 4 (107788284922445) true = box18679_14_gram23_right := by decide +kernel

private def box18679_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram23_left.bind (run row18679Orientation.signs 26 0x608460528642653250212130b084b06185418240724032407230b1986384b1846084749391438143214370435432543140313240))).map Grid.toRows)
private def box18679_14_gram24_run0 : Option (Grid 12) := box18679_14_gram24_run0Rows.map Grid.ofRows
private theorem box18679_14_gram24_run0_eq : (box18679_14_gram23_left.bind (run row18679Orientation.signs 26 0x608460528642653250212130b084b06185418240724032407230b1986384b1846084749391438143214370435432543140313240)) = box18679_14_gram24_run0 := by decide +kernel

private theorem box18679_14_gram24_run : box18679_14_gram23_left.bind (run row18679Orientation.signs 26 0x608460528642653250212130b084b06185418240724032407230b1986384b1846084749391438143214370435432543140313240) = box18679_14_gram24_run0 :=
  box18679_14_gram24_run0_eq

private def box18679_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram24_run0 0 0 3 9 (-107769450782871) false).map Grid.toRows)
private def box18679_14_gram24_left : Option (Grid 12) := box18679_14_gram24_leftRows.map Grid.ofRows
private theorem box18679_14_gram24_left_eq : splitChild? row18679Orientation.signs box18679_14_gram24_run0 0 0 3 9 (-107769450782871) false = box18679_14_gram24_left := by decide +kernel

private def box18679_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram24_run0 0 0 3 9 (-107769450782871) true).map Grid.toRows)
private def box18679_14_gram24_right : Option (Grid 12) := box18679_14_gram24_rightRows.map Grid.ofRows
private theorem box18679_14_gram24_right_eq : splitChild? row18679Orientation.signs box18679_14_gram24_run0 0 0 3 9 (-107769450782871) true = box18679_14_gram24_right := by decide +kernel

private def box18679_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram24_left.bind (run row18679Orientation.signs 32 0x321032b8b398b29882b6219691b48694b384618498b28692b192b982b3429261b4804280913082b992b890b8b29882b661849263b0628691b291b198b09892767694639474937293924391439043))).map Grid.toRows)
private def box18679_14_gram25_run0 : Option (Grid 12) := box18679_14_gram25_run0Rows.map Grid.ofRows
private theorem box18679_14_gram25_run0_eq : (box18679_14_gram24_left.bind (run row18679Orientation.signs 32 0x321032b8b398b29882b6219691b48694b384618498b28692b192b982b3429261b4804280913082b992b890b8b29882b661849263b0628691b291b198b09892767694639474937293924391439043)) = box18679_14_gram25_run0 := by decide +kernel

private def box18679_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram25_run0.bind (run row18679Orientation.signs 7 0x321032b8b398b29882b6219691b4))).map Grid.toRows)
private def box18679_14_gram25_run32 : Option (Grid 12) := box18679_14_gram25_run32Rows.map Grid.ofRows
private theorem box18679_14_gram25_run32_eq : (box18679_14_gram25_run0.bind (run row18679Orientation.signs 7 0x321032b8b398b29882b6219691b4)) = box18679_14_gram25_run32 := by decide +kernel

private theorem box18679_14_gram25_run : box18679_14_gram24_left.bind (run row18679Orientation.signs 39 0x321032b8b398b29882b6219691b48694b384618498b28692b192b982b3429261b4804280913082b992b890b8b29882b661849263b0628691b291b198b09892767694639474937293924391439043) = box18679_14_gram25_run32 :=
  run_from_eq row18679Orientation.signs 32 7 0x321032b8b398b29882b6219691b48694b384618498b28692b192b982b3429261b4804280913082b992b890b8b29882b661849263b0628691b291b198b09892767694639474937293924391439043 box18679_14_gram25_run0_eq (box18679_14_gram25_run32_eq)

def box18679_14_gram25 : Tree 12 := .close 39 0x321032b8b398b29882b6219691b48694b384618498b28692b192b982b3429261b4804280913082b992b890b8b29882b661849263b0628691b291b198b09892767694639474937293924391439043
private theorem box18679_14_gram25_checked : box18679_14_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram25_run (by decide +kernel)

private def box18679_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram24_right.bind (run row18679Orientation.signs 26 0x96429261423191302130321090b8429621966184926386536392b0626532913292b8b29882b663849263b271b761639472939263))).map Grid.toRows)
private def box18679_14_gram26_run0 : Option (Grid 12) := box18679_14_gram26_run0Rows.map Grid.ofRows
private theorem box18679_14_gram26_run0_eq : (box18679_14_gram24_right.bind (run row18679Orientation.signs 26 0x96429261423191302130321090b8429621966184926386536392b0626532913292b8b29882b663849263b271b761639472939263)) = box18679_14_gram26_run0 := by decide +kernel

private theorem box18679_14_gram26_run : box18679_14_gram24_right.bind (run row18679Orientation.signs 26 0x96429261423191302130321090b8429621966184926386536392b0626532913292b8b29882b663849263b271b761639472939263) = box18679_14_gram26_run0 :=
  box18679_14_gram26_run0_eq

def box18679_14_gram26 : Tree 12 := .close 26 0x96429261423191302130321090b8429621966184926386536392b0626532913292b8b29882b663849263b271b761639472939263
private theorem box18679_14_gram26_checked : box18679_14_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram26_run (by decide +kernel)

def box18679_14_gram24 : Tree 12 := .split 26 0x608460528642653250212130b084b06185418240724032407230b1986384b1846084749391438143214370435432543140313240 3 9 (-107769450782871) box18679_14_gram25 box18679_14_gram26
private theorem box18679_14_gram24_checked : box18679_14_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram24_run box18679_14_gram24_left_eq box18679_14_gram24_right_eq box18679_14_gram25_checked box18679_14_gram26_checked

private def box18679_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram23_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_14_gram27_run0 : Option (Grid 12) := box18679_14_gram27_run0Rows.map Grid.ofRows
private theorem box18679_14_gram27_run0_eq : (box18679_14_gram23_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_14_gram27_run0 := by decide +kernel

private theorem box18679_14_gram27_run : box18679_14_gram23_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_14_gram27_run0 :=
  box18679_14_gram27_run0_eq

def box18679_14_gram27 : Tree 12 := .close 1 0x9043
private theorem box18679_14_gram27_checked : box18679_14_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram27_run (by decide +kernel)

def box18679_14_gram23 : Tree 12 := .split 2 0x70939043 3 4 (107788284922445) box18679_14_gram24 box18679_14_gram27
private theorem box18679_14_gram23_checked : box18679_14_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram23_run box18679_14_gram23_left_eq box18679_14_gram23_right_eq box18679_14_gram24_checked box18679_14_gram27_checked

private theorem box18679_14_gram28_run : box18679_14_gram22_right.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram22_right :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram22_right

private def box18679_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram22_right 0 0 3 4 (107788284922445) false).map Grid.toRows)
private def box18679_14_gram28_left : Option (Grid 12) := box18679_14_gram28_leftRows.map Grid.ofRows
private theorem box18679_14_gram28_left_eq : splitChild? row18679Orientation.signs box18679_14_gram22_right 0 0 3 4 (107788284922445) false = box18679_14_gram28_left := by decide +kernel

private def box18679_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram22_right 0 0 3 4 (107788284922445) true).map Grid.toRows)
private def box18679_14_gram28_right : Option (Grid 12) := box18679_14_gram28_rightRows.map Grid.ofRows
private theorem box18679_14_gram28_right_eq : splitChild? row18679Orientation.signs box18679_14_gram22_right 0 0 3 4 (107788284922445) true = box18679_14_gram28_right := by decide +kernel

private def box18679_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram28_left.bind (run row18679Orientation.signs 21 0x3120329621966384865363926532913292b8b29882b6b296926363848642854182403240814354314031))).map Grid.toRows)
private def box18679_14_gram29_run0 : Option (Grid 12) := box18679_14_gram29_run0Rows.map Grid.ofRows
private theorem box18679_14_gram29_run0_eq : (box18679_14_gram28_left.bind (run row18679Orientation.signs 21 0x3120329621966384865363926532913292b8b29882b6b296926363848642854182403240814354314031)) = box18679_14_gram29_run0 := by decide +kernel

private theorem box18679_14_gram29_run : box18679_14_gram28_left.bind (run row18679Orientation.signs 21 0x3120329621966384865363926532913292b8b29882b6b296926363848642854182403240814354314031) = box18679_14_gram29_run0 :=
  box18679_14_gram29_run0_eq

def box18679_14_gram29 : Tree 12 := .close 21 0x3120329621966384865363926532913292b8b29882b6b296926363848642854182403240814354314031
private theorem box18679_14_gram29_checked : box18679_14_gram29.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram29_run (by decide +kernel)

private def box18679_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram28_right.bind (run row18679Orientation.signs 27 0x96329261324163214280213082b992b8b29882b663846184b29392638642824032406394b38463849174749381438043864242314031))).map Grid.toRows)
private def box18679_14_gram30_run0 : Option (Grid 12) := box18679_14_gram30_run0Rows.map Grid.ofRows
private theorem box18679_14_gram30_run0_eq : (box18679_14_gram28_right.bind (run row18679Orientation.signs 27 0x96329261324163214280213082b992b8b29882b663846184b29392638642824032406394b38463849174749381438043864242314031)) = box18679_14_gram30_run0 := by decide +kernel

private theorem box18679_14_gram30_run : box18679_14_gram28_right.bind (run row18679Orientation.signs 27 0x96329261324163214280213082b992b8b29882b663846184b29392638642824032406394b38463849174749381438043864242314031) = box18679_14_gram30_run0 :=
  box18679_14_gram30_run0_eq

def box18679_14_gram30 : Tree 12 := .close 27 0x96329261324163214280213082b992b8b29882b663846184b29392638642824032406394b38463849174749381438043864242314031
private theorem box18679_14_gram30_checked : box18679_14_gram30.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram30_run (by decide +kernel)

def box18679_14_gram28 : Tree 12 := .split 0 0x0 3 4 (107788284922445) box18679_14_gram29 box18679_14_gram30
private theorem box18679_14_gram28_checked : box18679_14_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram28_run box18679_14_gram28_left_eq box18679_14_gram28_right_eq box18679_14_gram29_checked box18679_14_gram30_checked

def box18679_14_gram22 : Tree 12 := .split 5 0x21308642824032404031 3 9 (-96485009565134) box18679_14_gram23 box18679_14_gram28
private theorem box18679_14_gram22_checked : box18679_14_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram22_run box18679_14_gram22_left_eq box18679_14_gram22_right_eq box18679_14_gram23_checked box18679_14_gram28_checked

def box18679_14_gram12 : Tree 12 := .split 0 0x0 3 4 (88989532615157) box18679_14_gram13 box18679_14_gram22
private theorem box18679_14_gram12_checked : box18679_14_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram12_run box18679_14_gram12_left_eq box18679_14_gram12_right_eq box18679_14_gram13_checked box18679_14_gram22_checked

private theorem box18679_14_gram31_run : box18679_14_gram11_right.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram11_right :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram11_right

private def box18679_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_right 0 0 3 4 (88989532615157) false).map Grid.toRows)
private def box18679_14_gram31_left : Option (Grid 12) := box18679_14_gram31_leftRows.map Grid.ofRows
private theorem box18679_14_gram31_left_eq : splitChild? row18679Orientation.signs box18679_14_gram11_right 0 0 3 4 (88989532615157) false = box18679_14_gram31_left := by decide +kernel

private def box18679_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram11_right 0 0 3 4 (88989532615157) true).map Grid.toRows)
private def box18679_14_gram31_right : Option (Grid 12) := box18679_14_gram31_rightRows.map Grid.ofRows
private theorem box18679_14_gram31_right_eq : splitChild? row18679Orientation.signs box18679_14_gram11_right 0 0 3 4 (88989532615157) true = box18679_14_gram31_right := by decide +kernel

private def box18679_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram31_left.bind (run row18679Orientation.signs 4 0x3294926392436341))).map Grid.toRows)
private def box18679_14_gram32_run0 : Option (Grid 12) := box18679_14_gram32_run0Rows.map Grid.ofRows
private theorem box18679_14_gram32_run0_eq : (box18679_14_gram31_left.bind (run row18679Orientation.signs 4 0x3294926392436341)) = box18679_14_gram32_run0 := by decide +kernel

private theorem box18679_14_gram32_run : box18679_14_gram31_left.bind (run row18679Orientation.signs 4 0x3294926392436341) = box18679_14_gram32_run0 :=
  box18679_14_gram32_run0_eq

def box18679_14_gram32 : Tree 12 := .close 4 0x3294926392436341
private theorem box18679_14_gram32_checked : box18679_14_gram32.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram32_run (by decide +kernel)

private def box18679_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram31_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031))).map Grid.toRows)
private def box18679_14_gram33_run0 : Option (Grid 12) := box18679_14_gram33_run0Rows.map Grid.ofRows
private theorem box18679_14_gram33_run0_eq : (box18679_14_gram31_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031)) = box18679_14_gram33_run0 := by decide +kernel

private theorem box18679_14_gram33_run : box18679_14_gram31_right.bind (run row18679Orientation.signs 6 0x213063848642824032404031) = box18679_14_gram33_run0 :=
  box18679_14_gram33_run0_eq

private def box18679_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram33_run0 0 0 3 9 (-51347244694185) false).map Grid.toRows)
private def box18679_14_gram33_left : Option (Grid 12) := box18679_14_gram33_leftRows.map Grid.ofRows
private theorem box18679_14_gram33_left_eq : splitChild? row18679Orientation.signs box18679_14_gram33_run0 0 0 3 9 (-51347244694185) false = box18679_14_gram33_left := by decide +kernel

private def box18679_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram33_run0 0 0 3 9 (-51347244694185) true).map Grid.toRows)
private def box18679_14_gram33_right : Option (Grid 12) := box18679_14_gram33_rightRows.map Grid.ofRows
private theorem box18679_14_gram33_right_eq : splitChild? row18679Orientation.signs box18679_14_gram33_run0 0 0 3 9 (-51347244694185) true = box18679_14_gram33_right := by decide +kernel

private def box18679_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram33_left.bind (run row18679Orientation.signs 5 0x6384864282b6b2939263))).map Grid.toRows)
private def box18679_14_gram34_run0 : Option (Grid 12) := box18679_14_gram34_run0Rows.map Grid.ofRows
private theorem box18679_14_gram34_run0_eq : (box18679_14_gram33_left.bind (run row18679Orientation.signs 5 0x6384864282b6b2939263)) = box18679_14_gram34_run0 := by decide +kernel

private theorem box18679_14_gram34_run : box18679_14_gram33_left.bind (run row18679Orientation.signs 5 0x6384864282b6b2939263) = box18679_14_gram34_run0 :=
  box18679_14_gram34_run0_eq

private def box18679_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram34_run0 0 0 3 4 (107788284922445) false).map Grid.toRows)
private def box18679_14_gram34_left : Option (Grid 12) := box18679_14_gram34_leftRows.map Grid.ofRows
private theorem box18679_14_gram34_left_eq : splitChild? row18679Orientation.signs box18679_14_gram34_run0 0 0 3 4 (107788284922445) false = box18679_14_gram34_left := by decide +kernel

private def box18679_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram34_run0 0 0 3 4 (107788284922445) true).map Grid.toRows)
private def box18679_14_gram34_right : Option (Grid 12) := box18679_14_gram34_rightRows.map Grid.ofRows
private theorem box18679_14_gram34_right_eq : splitChild? row18679Orientation.signs box18679_14_gram34_run0 0 0 3 4 (107788284922445) true = box18679_14_gram34_right := by decide +kernel

private def box18679_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram34_left.bind (run row18679Orientation.signs 10 0x312032b992b8b398b298b2939263984321433240))).map Grid.toRows)
private def box18679_14_gram35_run0 : Option (Grid 12) := box18679_14_gram35_run0Rows.map Grid.ofRows
private theorem box18679_14_gram35_run0_eq : (box18679_14_gram34_left.bind (run row18679Orientation.signs 10 0x312032b992b8b398b298b2939263984321433240)) = box18679_14_gram35_run0 := by decide +kernel

private theorem box18679_14_gram35_run : box18679_14_gram34_left.bind (run row18679Orientation.signs 10 0x312032b992b8b398b298b2939263984321433240) = box18679_14_gram35_run0 :=
  box18679_14_gram35_run0_eq

def box18679_14_gram35 : Tree 12 := .close 10 0x312032b992b8b398b298b2939263984321433240
private theorem box18679_14_gram35_checked : box18679_14_gram35.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram35_run (by decide +kernel)

private def box18679_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram34_right.bind (run row18679Orientation.signs 13 0x312032b992b8b398b29882b6b384b29392632143634242313240))).map Grid.toRows)
private def box18679_14_gram36_run0 : Option (Grid 12) := box18679_14_gram36_run0Rows.map Grid.ofRows
private theorem box18679_14_gram36_run0_eq : (box18679_14_gram34_right.bind (run row18679Orientation.signs 13 0x312032b992b8b398b29882b6b384b29392632143634242313240)) = box18679_14_gram36_run0 := by decide +kernel

private theorem box18679_14_gram36_run : box18679_14_gram34_right.bind (run row18679Orientation.signs 13 0x312032b992b8b398b29882b6b384b29392632143634242313240) = box18679_14_gram36_run0 :=
  box18679_14_gram36_run0_eq

def box18679_14_gram36 : Tree 12 := .close 13 0x312032b992b8b398b29882b6b384b29392632143634242313240
private theorem box18679_14_gram36_checked : box18679_14_gram36.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram36_run (by decide +kernel)

def box18679_14_gram34 : Tree 12 := .split 5 0x6384864282b6b2939263 3 4 (107788284922445) box18679_14_gram35 box18679_14_gram36
private theorem box18679_14_gram34_checked : box18679_14_gram34.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram34_run box18679_14_gram34_left_eq box18679_14_gram34_right_eq box18679_14_gram35_checked box18679_14_gram36_checked

private def box18679_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram33_right.bind (run row18679Orientation.signs 7 0x32b992b8b398b29882b6b2939263))).map Grid.toRows)
private def box18679_14_gram37_run0 : Option (Grid 12) := box18679_14_gram37_run0Rows.map Grid.ofRows
private theorem box18679_14_gram37_run0_eq : (box18679_14_gram33_right.bind (run row18679Orientation.signs 7 0x32b992b8b398b29882b6b2939263)) = box18679_14_gram37_run0 := by decide +kernel

private theorem box18679_14_gram37_run : box18679_14_gram33_right.bind (run row18679Orientation.signs 7 0x32b992b8b398b29882b6b2939263) = box18679_14_gram37_run0 :=
  box18679_14_gram37_run0_eq

def box18679_14_gram37 : Tree 12 := .close 7 0x32b992b8b398b29882b6b2939263
private theorem box18679_14_gram37_checked : box18679_14_gram37.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram37_run (by decide +kernel)

def box18679_14_gram33 : Tree 12 := .split 6 0x213063848642824032404031 3 9 (-51347244694185) box18679_14_gram34 box18679_14_gram37
private theorem box18679_14_gram33_checked : box18679_14_gram33.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram33_run box18679_14_gram33_left_eq box18679_14_gram33_right_eq box18679_14_gram34_checked box18679_14_gram37_checked

def box18679_14_gram31 : Tree 12 := .split 0 0x0 3 4 (88989532615157) box18679_14_gram32 box18679_14_gram33
private theorem box18679_14_gram31_checked : box18679_14_gram31.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram31_run box18679_14_gram31_left_eq box18679_14_gram31_right_eq box18679_14_gram32_checked box18679_14_gram33_checked

def box18679_14_gram11 : Tree 12 := .split 2 0x82318143 3 9 (-73916127129659) box18679_14_gram12 box18679_14_gram31
private theorem box18679_14_gram11_checked : box18679_14_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram11_run box18679_14_gram11_left_eq box18679_14_gram11_right_eq box18679_14_gram12_checked box18679_14_gram31_checked

private def box18679_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431))).map Grid.toRows)
private def box18679_14_gram38_run0 : Option (Grid 12) := box18679_14_gram38_run0Rows.map Grid.ofRows
private theorem box18679_14_gram38_run0_eq : (box18679_14_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431)) = box18679_14_gram38_run0 := by decide +kernel

private theorem box18679_14_gram38_run : box18679_14_gram10_right.bind (run row18679Orientation.signs 4 0x8231819491747431) = box18679_14_gram38_run0 :=
  box18679_14_gram38_run0_eq

private def box18679_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram38_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
private def box18679_14_gram38_left : Option (Grid 12) := box18679_14_gram38_leftRows.map Grid.ofRows
private theorem box18679_14_gram38_left_eq : splitChild? row18679Orientation.signs box18679_14_gram38_run0 0 0 3 9 (-73916127129659) false = box18679_14_gram38_left := by decide +kernel

private def box18679_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram38_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
private def box18679_14_gram38_right : Option (Grid 12) := box18679_14_gram38_rightRows.map Grid.ofRows
private theorem box18679_14_gram38_right_eq : splitChild? row18679Orientation.signs box18679_14_gram38_run0 0 0 3 9 (-73916127129659) true = box18679_14_gram38_right := by decide +kernel

private def box18679_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram38_left.bind (run row18679Orientation.signs 12 0xb098b0616031b1986394b184824381439043423140314398))).map Grid.toRows)
private def box18679_14_gram39_run0 : Option (Grid 12) := box18679_14_gram39_run0Rows.map Grid.ofRows
private theorem box18679_14_gram39_run0_eq : (box18679_14_gram38_left.bind (run row18679Orientation.signs 12 0xb098b0616031b1986394b184824381439043423140314398)) = box18679_14_gram39_run0 := by decide +kernel

private theorem box18679_14_gram39_run : box18679_14_gram38_left.bind (run row18679Orientation.signs 12 0xb098b0616031b1986394b184824381439043423140314398) = box18679_14_gram39_run0 :=
  box18679_14_gram39_run0_eq

private def box18679_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram39_run0 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18679_14_gram39_left : Option (Grid 12) := box18679_14_gram39_leftRows.map Grid.ofRows
private theorem box18679_14_gram39_left_eq : splitChild? row18679Orientation.signs box18679_14_gram39_run0 0 0 3 9 (-96485009565134) false = box18679_14_gram39_left := by decide +kernel

private def box18679_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram39_run0 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18679_14_gram39_right : Option (Grid 12) := box18679_14_gram39_rightRows.map Grid.ofRows
private theorem box18679_14_gram39_right_eq : splitChild? row18679Orientation.signs box18679_14_gram39_run0 0 0 3 9 (-96485009565134) true = box18679_14_gram39_right := by decide +kernel

private def box18679_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram39_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_14_gram40_run0 : Option (Grid 12) := box18679_14_gram40_run0Rows.map Grid.ofRows
private theorem box18679_14_gram40_run0_eq : (box18679_14_gram39_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_14_gram40_run0 := by decide +kernel

private theorem box18679_14_gram40_run : box18679_14_gram39_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_14_gram40_run0 :=
  box18679_14_gram40_run0_eq

def box18679_14_gram40 : Tree 12 := .close 1 0x9043
private theorem box18679_14_gram40_checked : box18679_14_gram40.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram40_run (by decide +kernel)

private def box18679_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram39_right.bind (run row18679Orientation.signs 17 0x3294926492b8b298b290324082b69243b0628642603242312130b296926382403240))).map Grid.toRows)
private def box18679_14_gram41_run0 : Option (Grid 12) := box18679_14_gram41_run0Rows.map Grid.ofRows
private theorem box18679_14_gram41_run0_eq : (box18679_14_gram39_right.bind (run row18679Orientation.signs 17 0x3294926492b8b298b290324082b69243b0628642603242312130b296926382403240)) = box18679_14_gram41_run0 := by decide +kernel

private theorem box18679_14_gram41_run : box18679_14_gram39_right.bind (run row18679Orientation.signs 17 0x3294926492b8b298b290324082b69243b0628642603242312130b296926382403240) = box18679_14_gram41_run0 :=
  box18679_14_gram41_run0_eq

def box18679_14_gram41 : Tree 12 := .close 17 0x3294926492b8b298b290324082b69243b0628642603242312130b296926382403240
private theorem box18679_14_gram41_checked : box18679_14_gram41.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram41_run (by decide +kernel)

def box18679_14_gram39 : Tree 12 := .split 12 0xb098b0616031b1986394b184824381439043423140314398 3 9 (-96485009565134) box18679_14_gram40 box18679_14_gram41
private theorem box18679_14_gram39_checked : box18679_14_gram39.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box18679_14_gram39_run box18679_14_gram39_left_eq box18679_14_gram39_right_eq box18679_14_gram40_checked box18679_14_gram41_checked

private theorem box18679_14_gram42_run : box18679_14_gram38_right.bind (run row18679Orientation.signs 0 0x0) = box18679_14_gram38_right :=
  run_from_zero row18679Orientation.signs 0 box18679_14_gram38_right

private def box18679_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram38_right 0 0 3 4 (164184541844309) false).map Grid.toRows)
private def box18679_14_gram42_left : Option (Grid 12) := box18679_14_gram42_leftRows.map Grid.ofRows
private theorem box18679_14_gram42_left_eq : splitChild? row18679Orientation.signs box18679_14_gram38_right 0 0 3 4 (164184541844309) false = box18679_14_gram42_left := by decide +kernel

private def box18679_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_14_gram38_right 0 0 3 4 (164184541844309) true).map Grid.toRows)
private def box18679_14_gram42_right : Option (Grid 12) := box18679_14_gram42_rightRows.map Grid.ofRows
private theorem box18679_14_gram42_right_eq : splitChild? row18679Orientation.signs box18679_14_gram38_right 0 0 3 4 (164184541844309) true = box18679_14_gram42_right := by decide +kernel

private def box18679_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram42_left.bind (run row18679Orientation.signs 17 0x321032962196638492849174926492b38642634282407430b398b384704342314031))).map Grid.toRows)
private def box18679_14_gram43_run0 : Option (Grid 12) := box18679_14_gram43_run0Rows.map Grid.ofRows
private theorem box18679_14_gram43_run0_eq : (box18679_14_gram42_left.bind (run row18679Orientation.signs 17 0x321032962196638492849174926492b38642634282407430b398b384704342314031)) = box18679_14_gram43_run0 := by decide +kernel

private theorem box18679_14_gram43_run : box18679_14_gram42_left.bind (run row18679Orientation.signs 17 0x321032962196638492849174926492b38642634282407430b398b384704342314031) = box18679_14_gram43_run0 :=
  box18679_14_gram43_run0_eq

def box18679_14_gram43 : Tree 12 := .close 17 0x321032962196638492849174926492b38642634282407430b398b384704342314031
private theorem box18679_14_gram43_checked : box18679_14_gram43.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box18679_14_gram43_run (by decide +kernel)

private def box18679_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_14_gram42_right.bind (run row18679Orientation.signs 17 0x312032b6639463849374b2938691437174317130b3989184b3749374814370437431))).map Grid.toRows)
private def box18679_14_gram44_run0 : Option (Grid 12) := box18679_14_gram44_run0Rows.map Grid.ofRows
private theorem box18679_14_gram44_run0_eq : (box18679_14_gram42_right.bind (run row18679Orientation.signs 17 0x312032b6639463849374b2938691437174317130b3989184b3749374814370437431)) = box18679_14_gram44_run0 := by decide +kernel

private theorem box18679_14_gram44_run : box18679_14_gram42_right.bind (run row18679Orientation.signs 17 0x312032b6639463849374b2938691437174317130b3989184b3749374814370437431) = box18679_14_gram44_run0 :=
  box18679_14_gram44_run0_eq

def box18679_14_gram44 : Tree 12 := .close 17 0x312032b6639463849374b2938691437174317130b3989184b3749374814370437431
private theorem box18679_14_gram44_checked : box18679_14_gram44.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box18679_14_gram44_run (by decide +kernel)

def box18679_14_gram42 : Tree 12 := .split 0 0x0 3 4 (164184541844309) box18679_14_gram43 box18679_14_gram44
private theorem box18679_14_gram42_checked : box18679_14_gram42.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram42_run box18679_14_gram42_left_eq box18679_14_gram42_right_eq box18679_14_gram43_checked box18679_14_gram44_checked

def box18679_14_gram38 : Tree 12 := .split 4 0x8231819491747431 3 9 (-73916127129659) box18679_14_gram39 box18679_14_gram42
private theorem box18679_14_gram38_checked : box18679_14_gram38.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram38_run box18679_14_gram38_left_eq box18679_14_gram38_right_eq box18679_14_gram39_checked box18679_14_gram42_checked

def box18679_14_gram10 : Tree 12 := .split 18 0x213032102153823021303210215321303210215321303210215321303210215321303210 3 4 (126587037229733) box18679_14_gram11 box18679_14_gram38
private theorem box18679_14_gram10_checked : box18679_14_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_14_gram10_run box18679_14_gram10_left_eq box18679_14_gram10_right_eq box18679_14_gram11_checked box18679_14_gram38_checked

def box18679_14_gram0 : Tree 12 := .split 6 0x2130b4989084215363514380 3 9 (-119053892000608) box18679_14_gram1 box18679_14_gram10
private theorem box18679_14_gram0_checked : box18679_14_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_14_start = true :=
  Tree.checkToFrom_split_eq box18679_14_gram0_run box18679_14_gram0_left_eq box18679_14_gram0_right_eq box18679_14_gram1_checked box18679_14_gram10_checked

def box18679_14 : CoherenceTree 12 := .box box18679_14_gram0

theorem box18679_14_checked : box18679_14.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box18679_14_gram0)
    box18679_14_start_eq box18679_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
