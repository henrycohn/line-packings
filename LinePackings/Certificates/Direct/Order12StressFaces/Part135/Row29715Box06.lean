module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box29715_6_start : Option (Grid 12) := box29715_6_startRows.map Grid.ofRows
private theorem box29715_6_start_eq : (some (angleStart row29715Pattern row29715Cuts (206373934487043, 206743370393976))) = box29715_6_start := by decide +kernel

private def box29715_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_start.bind (run row29715Orientation.signs 6 0x21303210948673a521303210))).map Grid.toRows)
private def box29715_6_gram0_run0 : Option (Grid 12) := box29715_6_gram0_run0Rows.map Grid.ofRows
private theorem box29715_6_gram0_run0_eq : (box29715_6_start.bind (run row29715Orientation.signs 6 0x21303210948673a521303210)) = box29715_6_gram0_run0 := by decide +kernel

private theorem box29715_6_gram0_run : box29715_6_start.bind (run row29715Orientation.signs 6 0x21303210948673a521303210) = box29715_6_gram0_run0 :=
  box29715_6_gram0_run0_eq

private def box29715_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram0_run0 0 0 2 4 (-109234137144637) false).map Grid.toRows)
private def box29715_6_gram0_left : Option (Grid 12) := box29715_6_gram0_leftRows.map Grid.ofRows
private theorem box29715_6_gram0_left_eq : splitChild? row29715Orientation.signs box29715_6_gram0_run0 0 0 2 4 (-109234137144637) false = box29715_6_gram0_left := by decide +kernel

private def box29715_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram0_run0 0 0 2 4 (-109234137144637) true).map Grid.toRows)
private def box29715_6_gram0_right : Option (Grid 12) := box29715_6_gram0_rightRows.map Grid.ofRows
private theorem box29715_6_gram0_right_eq : splitChild? row29715Orientation.signs box29715_6_gram0_run0 0 0 2 4 (-109234137144637) true = box29715_6_gram0_right := by decide +kernel

private def box29715_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_6_gram1_run0 : Option (Grid 12) := box29715_6_gram1_run0Rows.map Grid.ofRows
private theorem box29715_6_gram1_run0_eq : (box29715_6_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_6_gram1_run0 := by decide +kernel

private theorem box29715_6_gram1_run : box29715_6_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_6_gram1_run0 :=
  box29715_6_gram1_run0_eq

private def box29715_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram1_run0 0 0 1 2 (80180003398906) false).map Grid.toRows)
private def box29715_6_gram1_left : Option (Grid 12) := box29715_6_gram1_leftRows.map Grid.ofRows
private theorem box29715_6_gram1_left_eq : splitChild? row29715Orientation.signs box29715_6_gram1_run0 0 0 1 2 (80180003398906) false = box29715_6_gram1_left := by decide +kernel

private def box29715_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram1_run0 0 0 1 2 (80180003398906) true).map Grid.toRows)
private def box29715_6_gram1_right : Option (Grid 12) := box29715_6_gram1_rightRows.map Grid.ofRows
private theorem box29715_6_gram1_right_eq : splitChild? row29715Orientation.signs box29715_6_gram1_run0 0 0 1 2 (80180003398906) true = box29715_6_gram1_right := by decide +kernel

private def box29715_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram1_left.bind (run row29715Orientation.signs 1 0x5241))).map Grid.toRows)
private def box29715_6_gram2_run0 : Option (Grid 12) := box29715_6_gram2_run0Rows.map Grid.ofRows
private theorem box29715_6_gram2_run0_eq : (box29715_6_gram1_left.bind (run row29715Orientation.signs 1 0x5241)) = box29715_6_gram2_run0 := by decide +kernel

private theorem box29715_6_gram2_run : box29715_6_gram1_left.bind (run row29715Orientation.signs 1 0x5241) = box29715_6_gram2_run0 :=
  box29715_6_gram2_run0_eq

private def box29715_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram2_run0 0 0 2 4 (-141957764090366) false).map Grid.toRows)
private def box29715_6_gram2_left : Option (Grid 12) := box29715_6_gram2_leftRows.map Grid.ofRows
private theorem box29715_6_gram2_left_eq : splitChild? row29715Orientation.signs box29715_6_gram2_run0 0 0 2 4 (-141957764090366) false = box29715_6_gram2_left := by decide +kernel

private def box29715_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram2_run0 0 0 2 4 (-141957764090366) true).map Grid.toRows)
private def box29715_6_gram2_right : Option (Grid 12) := box29715_6_gram2_rightRows.map Grid.ofRows
private theorem box29715_6_gram2_right_eq : splitChild? row29715Orientation.signs box29715_6_gram2_run0 0 0 2 4 (-141957764090366) true = box29715_6_gram2_right := by decide +kernel

private def box29715_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram2_left.bind (run row29715Orientation.signs 2 0x61426042))).map Grid.toRows)
private def box29715_6_gram3_run0 : Option (Grid 12) := box29715_6_gram3_run0Rows.map Grid.ofRows
private theorem box29715_6_gram3_run0_eq : (box29715_6_gram2_left.bind (run row29715Orientation.signs 2 0x61426042)) = box29715_6_gram3_run0 := by decide +kernel

private theorem box29715_6_gram3_run : box29715_6_gram2_left.bind (run row29715Orientation.signs 2 0x61426042) = box29715_6_gram3_run0 :=
  box29715_6_gram3_run0_eq

private def box29715_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram3_run0 0 0 1 2 (50663302435843) false).map Grid.toRows)
private def box29715_6_gram3_left : Option (Grid 12) := box29715_6_gram3_leftRows.map Grid.ofRows
private theorem box29715_6_gram3_left_eq : splitChild? row29715Orientation.signs box29715_6_gram3_run0 0 0 1 2 (50663302435843) false = box29715_6_gram3_left := by decide +kernel

private def box29715_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram3_run0 0 0 1 2 (50663302435843) true).map Grid.toRows)
private def box29715_6_gram3_right : Option (Grid 12) := box29715_6_gram3_rightRows.map Grid.ofRows
private theorem box29715_6_gram3_right_eq : splitChild? row29715Orientation.signs box29715_6_gram3_run0 0 0 1 2 (50663302435843) true = box29715_6_gram3_right := by decide +kernel

private def box29715_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram3_left.bind (run row29715Orientation.signs 11 0x81548521815485216310b16585726152874242515241))).map Grid.toRows)
private def box29715_6_gram4_run0 : Option (Grid 12) := box29715_6_gram4_run0Rows.map Grid.ofRows
private theorem box29715_6_gram4_run0_eq : (box29715_6_gram3_left.bind (run row29715Orientation.signs 11 0x81548521815485216310b16585726152874242515241)) = box29715_6_gram4_run0 := by decide +kernel

private theorem box29715_6_gram4_run : box29715_6_gram3_left.bind (run row29715Orientation.signs 11 0x81548521815485216310b16585726152874242515241) = box29715_6_gram4_run0 :=
  box29715_6_gram4_run0_eq

private def box29715_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram4_run0 0 0 1 2 (35904951954311) false).map Grid.toRows)
private def box29715_6_gram4_left : Option (Grid 12) := box29715_6_gram4_leftRows.map Grid.ofRows
private theorem box29715_6_gram4_left_eq : splitChild? row29715Orientation.signs box29715_6_gram4_run0 0 0 1 2 (35904951954311) false = box29715_6_gram4_left := by decide +kernel

private def box29715_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram4_run0 0 0 1 2 (35904951954311) true).map Grid.toRows)
private def box29715_6_gram4_right : Option (Grid 12) := box29715_6_gram4_rightRows.map Grid.ofRows
private theorem box29715_6_gram4_right_eq : splitChild? row29715Orientation.signs box29715_6_gram4_run0 0 0 1 2 (35904951954311) true = box29715_6_gram4_right := by decide +kernel

private def box29715_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram4_left.bind (run row29715Orientation.signs 32 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b7819281b82195218521b321532163106387839673a5a275b265b16576848154a25371828572715287429132b891b291928142515241852183215321632061203210))).map Grid.toRows)
private def box29715_6_gram5_run0 : Option (Grid 12) := box29715_6_gram5_run0Rows.map Grid.ofRows
private theorem box29715_6_gram5_run0_eq : (box29715_6_gram4_left.bind (run row29715Orientation.signs 32 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b7819281b82195218521b321532163106387839673a5a275b265b16576848154a25371828572715287429132b891b291928142515241852183215321632061203210)) = box29715_6_gram5_run0 := by decide +kernel

private def box29715_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram5_run0.bind (run row29715Orientation.signs 26 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b781))).map Grid.toRows)
private def box29715_6_gram5_run32 : Option (Grid 12) := box29715_6_gram5_run32Rows.map Grid.ofRows
private theorem box29715_6_gram5_run32_eq : (box29715_6_gram5_run0.bind (run row29715Orientation.signs 26 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b781)) = box29715_6_gram5_run32 := by decide +kernel

private theorem box29715_6_gram5_run : box29715_6_gram4_left.bind (run row29715Orientation.signs 58 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b7819281b82195218521b321532163106387839673a5a275b265b16576848154a25371828572715287429132b891b291928142515241852183215321632061203210) = box29715_6_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 26 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b7819281b82195218521b321532163106387839673a5a275b265b16576848154a25371828572715287429132b891b291928142515241852183215321632061203210 box29715_6_gram5_run0_eq (box29715_6_gram5_run32_eq)

def box29715_6_gram5 : Tree 12 := .close 58 0x873287b1b89173813281b7a083ba73ba32ba83b9b3a8b0a8b365b1658154a89361927382a872b062a952913292b1b891b291b7819281b82195218521b321532163106387839673a5a275b265b16576848154a25371828572715287429132b891b291928142515241852183215321632061203210
private theorem box29715_6_gram5_checked : box29715_6_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_6_gram5_run (by decide +kernel)

private def box29715_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210))).map Grid.toRows)
private def box29715_6_gram6_run0 : Option (Grid 12) := box29715_6_gram6_run0Rows.map Grid.ofRows
private theorem box29715_6_gram6_run0_eq : (box29715_6_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210)) = box29715_6_gram6_run0 := by decide +kernel

private theorem box29715_6_gram6_run : box29715_6_gram4_right.bind (run row29715Orientation.signs 7 0x4372735243525241532143213210) = box29715_6_gram6_run0 :=
  box29715_6_gram6_run0_eq

def box29715_6_gram6 : Tree 12 := .close 7 0x4372735243525241532143213210
private theorem box29715_6_gram6_checked : box29715_6_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram6_run (by decide +kernel)

def box29715_6_gram4 : Tree 12 := .split 11 0x81548521815485216310b16585726152874242515241 1 2 (35904951954311) box29715_6_gram5 box29715_6_gram6
private theorem box29715_6_gram4_checked : box29715_6_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram4_run box29715_6_gram4_left_eq box29715_6_gram4_right_eq box29715_6_gram5_checked box29715_6_gram6_checked

private def box29715_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram3_right.bind (run row29715Orientation.signs 1 0x5142))).map Grid.toRows)
private def box29715_6_gram7_run0 : Option (Grid 12) := box29715_6_gram7_run0Rows.map Grid.ofRows
private theorem box29715_6_gram7_run0_eq : (box29715_6_gram3_right.bind (run row29715Orientation.signs 1 0x5142)) = box29715_6_gram7_run0 := by decide +kernel

private theorem box29715_6_gram7_run : box29715_6_gram3_right.bind (run row29715Orientation.signs 1 0x5142) = box29715_6_gram7_run0 :=
  box29715_6_gram7_run0_eq

def box29715_6_gram7 : Tree 12 := .close 1 0x5142
private theorem box29715_6_gram7_checked : box29715_6_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram7_run (by decide +kernel)

def box29715_6_gram3 : Tree 12 := .split 2 0x61426042 1 2 (50663302435843) box29715_6_gram4 box29715_6_gram7
private theorem box29715_6_gram3_checked : box29715_6_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram3_run box29715_6_gram3_left_eq box29715_6_gram3_right_eq box29715_6_gram4_checked box29715_6_gram7_checked

private def box29715_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_6_gram8_run0 : Option (Grid 12) := box29715_6_gram8_run0Rows.map Grid.ofRows
private theorem box29715_6_gram8_run0_eq : (box29715_6_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_6_gram8_run0 := by decide +kernel

private theorem box29715_6_gram8_run : box29715_6_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_6_gram8_run0 :=
  box29715_6_gram8_run0_eq

private def box29715_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram8_run0 0 0 1 2 (50663302435843) false).map Grid.toRows)
private def box29715_6_gram8_left : Option (Grid 12) := box29715_6_gram8_leftRows.map Grid.ofRows
private theorem box29715_6_gram8_left_eq : splitChild? row29715Orientation.signs box29715_6_gram8_run0 0 0 1 2 (50663302435843) false = box29715_6_gram8_left := by decide +kernel

private def box29715_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram8_run0 0 0 1 2 (50663302435843) true).map Grid.toRows)
private def box29715_6_gram8_right : Option (Grid 12) := box29715_6_gram8_rightRows.map Grid.ofRows
private theorem box29715_6_gram8_right_eq : splitChild? row29715Orientation.signs box29715_6_gram8_run0 0 0 1 2 (50663302435843) true = box29715_6_gram8_right := by decide +kernel

private def box29715_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram8_left.bind (run row29715Orientation.signs 3 0x6192b2919281))).map Grid.toRows)
private def box29715_6_gram9_run0 : Option (Grid 12) := box29715_6_gram9_run0Rows.map Grid.ofRows
private theorem box29715_6_gram9_run0_eq : (box29715_6_gram8_left.bind (run row29715Orientation.signs 3 0x6192b2919281)) = box29715_6_gram9_run0 := by decide +kernel

private theorem box29715_6_gram9_run : box29715_6_gram8_left.bind (run row29715Orientation.signs 3 0x6192b2919281) = box29715_6_gram9_run0 :=
  box29715_6_gram9_run0_eq

private def box29715_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram9_run0 0 0 2 4 (-125595950617502) false).map Grid.toRows)
private def box29715_6_gram9_left : Option (Grid 12) := box29715_6_gram9_leftRows.map Grid.ofRows
private theorem box29715_6_gram9_left_eq : splitChild? row29715Orientation.signs box29715_6_gram9_run0 0 0 2 4 (-125595950617502) false = box29715_6_gram9_left := by decide +kernel

private def box29715_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram9_run0 0 0 2 4 (-125595950617502) true).map Grid.toRows)
private def box29715_6_gram9_right : Option (Grid 12) := box29715_6_gram9_rightRows.map Grid.ofRows
private theorem box29715_6_gram9_right_eq : splitChild? row29715Orientation.signs box29715_6_gram9_run0 0 0 2 4 (-125595950617502) true = box29715_6_gram9_right := by decide +kernel

private def box29715_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram9_left.bind (run row29715Orientation.signs 5 0x80747182874260425241))).map Grid.toRows)
private def box29715_6_gram10_run0 : Option (Grid 12) := box29715_6_gram10_run0Rows.map Grid.ofRows
private theorem box29715_6_gram10_run0_eq : (box29715_6_gram9_left.bind (run row29715Orientation.signs 5 0x80747182874260425241)) = box29715_6_gram10_run0 := by decide +kernel

private theorem box29715_6_gram10_run : box29715_6_gram9_left.bind (run row29715Orientation.signs 5 0x80747182874260425241) = box29715_6_gram10_run0 :=
  box29715_6_gram10_run0_eq

private def box29715_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram10_run0 0 0 1 2 (35904951954311) false).map Grid.toRows)
private def box29715_6_gram10_left : Option (Grid 12) := box29715_6_gram10_leftRows.map Grid.ofRows
private theorem box29715_6_gram10_left_eq : splitChild? row29715Orientation.signs box29715_6_gram10_run0 0 0 1 2 (35904951954311) false = box29715_6_gram10_left := by decide +kernel

private def box29715_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram10_run0 0 0 1 2 (35904951954311) true).map Grid.toRows)
private def box29715_6_gram10_right : Option (Grid 12) := box29715_6_gram10_rightRows.map Grid.ofRows
private theorem box29715_6_gram10_right_eq : splitChild? row29715Orientation.signs box29715_6_gram10_run0 0 0 1 2 (35904951954311) true = box29715_6_gram10_right := by decide +kernel

private def box29715_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram10_left.bind (run row29715Orientation.signs 32 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021b7a052b673a5b265b16561927082b0629132b291928132817541803183215321b02152b68396b265b165817461927142b2919281524183216321632061203210))).map Grid.toRows)
private def box29715_6_gram11_run0 : Option (Grid 12) := box29715_6_gram11_run0Rows.map Grid.ofRows
private theorem box29715_6_gram11_run0_eq : (box29715_6_gram10_left.bind (run row29715Orientation.signs 32 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021b7a052b673a5b265b16561927082b0629132b291928132817541803183215321b02152b68396b265b165817461927142b2919281524183216321632061203210)) = box29715_6_gram11_run0 := by decide +kernel

private def box29715_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram11_run0.bind (run row29715Orientation.signs 18 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021))).map Grid.toRows)
private def box29715_6_gram11_run32 : Option (Grid 12) := box29715_6_gram11_run32Rows.map Grid.ofRows
private theorem box29715_6_gram11_run32_eq : (box29715_6_gram11_run0.bind (run row29715Orientation.signs 18 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021)) = box29715_6_gram11_run32 := by decide +kernel

private theorem box29715_6_gram11_run : box29715_6_gram10_left.bind (run row29715Orientation.signs 50 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021b7a052b673a5b265b16561927082b0629132b291928132817541803183215321b02152b68396b265b165817461927142b2919281524183216321632061203210) = box29715_6_gram11_run32 :=
  run_from_eq row29715Orientation.signs 32 18 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021b7a052b673a5b265b16561927082b0629132b291928132817541803183215321b02152b68396b265b165817461927142b2919281524183216321632061203210 box29715_6_gram11_run0_eq (box29715_6_gram11_run32_eq)

def box29715_6_gram11 : Tree 12 := .close 50 0x709397827382708290628062874287b186b192b180b1b891b2919281b261425190216021b7a052b673a5b265b16561927082b0629132b291928132817541803183215321b02152b68396b265b165817461927142b2919281524183216321632061203210
private theorem box29715_6_gram11_checked : box29715_6_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_6_gram11_run (by decide +kernel)

private def box29715_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210))).map Grid.toRows)
private def box29715_6_gram12_run0 : Option (Grid 12) := box29715_6_gram12_run0Rows.map Grid.ofRows
private theorem box29715_6_gram12_run0_eq : (box29715_6_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210)) = box29715_6_gram12_run0 := by decide +kernel

private theorem box29715_6_gram12_run : box29715_6_gram10_right.bind (run row29715Orientation.signs 6 0x715475a37382832153213210) = box29715_6_gram12_run0 :=
  box29715_6_gram12_run0_eq

def box29715_6_gram12 : Tree 12 := .close 6 0x715475a37382832153213210
private theorem box29715_6_gram12_checked : box29715_6_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram12_run (by decide +kernel)

def box29715_6_gram10 : Tree 12 := .split 5 0x80747182874260425241 1 2 (35904951954311) box29715_6_gram11 box29715_6_gram12
private theorem box29715_6_gram10_checked : box29715_6_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram10_run box29715_6_gram10_left_eq box29715_6_gram10_right_eq box29715_6_gram11_checked box29715_6_gram12_checked

private def box29715_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram9_right.bind (run row29715Orientation.signs 11 0x514252b6b265b291928152b6b2658174718287425241))).map Grid.toRows)
private def box29715_6_gram13_run0 : Option (Grid 12) := box29715_6_gram13_run0Rows.map Grid.ofRows
private theorem box29715_6_gram13_run0_eq : (box29715_6_gram9_right.bind (run row29715Orientation.signs 11 0x514252b6b265b291928152b6b2658174718287425241)) = box29715_6_gram13_run0 := by decide +kernel

private theorem box29715_6_gram13_run : box29715_6_gram9_right.bind (run row29715Orientation.signs 11 0x514252b6b265b291928152b6b2658174718287425241) = box29715_6_gram13_run0 :=
  box29715_6_gram13_run0_eq

def box29715_6_gram13 : Tree 12 := .close 11 0x514252b6b265b291928152b6b2658174718287425241
private theorem box29715_6_gram13_checked : box29715_6_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram13_run (by decide +kernel)

def box29715_6_gram9 : Tree 12 := .split 3 0x6192b2919281 2 4 (-125595950617502) box29715_6_gram10 box29715_6_gram13
private theorem box29715_6_gram9_checked : box29715_6_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram9_run box29715_6_gram9_left_eq box29715_6_gram9_right_eq box29715_6_gram10_checked box29715_6_gram13_checked

private def box29715_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram8_right.bind (run row29715Orientation.signs 9 0x437273a57382438283728321532143213210))).map Grid.toRows)
private def box29715_6_gram14_run0 : Option (Grid 12) := box29715_6_gram14_run0Rows.map Grid.ofRows
private theorem box29715_6_gram14_run0_eq : (box29715_6_gram8_right.bind (run row29715Orientation.signs 9 0x437273a57382438283728321532143213210)) = box29715_6_gram14_run0 := by decide +kernel

private theorem box29715_6_gram14_run : box29715_6_gram8_right.bind (run row29715Orientation.signs 9 0x437273a57382438283728321532143213210) = box29715_6_gram14_run0 :=
  box29715_6_gram14_run0_eq

def box29715_6_gram14 : Tree 12 := .close 9 0x437273a57382438283728321532143213210
private theorem box29715_6_gram14_checked : box29715_6_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram14_run (by decide +kernel)

def box29715_6_gram8 : Tree 12 := .split 1 0x8742 1 2 (50663302435843) box29715_6_gram9 box29715_6_gram14
private theorem box29715_6_gram8_checked : box29715_6_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_6_gram8_run box29715_6_gram8_left_eq box29715_6_gram8_right_eq box29715_6_gram9_checked box29715_6_gram14_checked

def box29715_6_gram2 : Tree 12 := .split 1 0x5241 2 4 (-141957764090366) box29715_6_gram3 box29715_6_gram8
private theorem box29715_6_gram2_checked : box29715_6_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram2_run box29715_6_gram2_left_eq box29715_6_gram2_right_eq box29715_6_gram3_checked box29715_6_gram8_checked

private def box29715_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210))).map Grid.toRows)
private def box29715_6_gram15_run0 : Option (Grid 12) := box29715_6_gram15_run0Rows.map Grid.ofRows
private theorem box29715_6_gram15_run0_eq : (box29715_6_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210)) = box29715_6_gram15_run0 := by decide +kernel

private theorem box29715_6_gram15_run : box29715_6_gram1_right.bind (run row29715Orientation.signs 10 0x4382837243727352874242515241432121303210) = box29715_6_gram15_run0 :=
  box29715_6_gram15_run0_eq

def box29715_6_gram15 : Tree 12 := .close 10 0x4382837243727352874242515241432121303210
private theorem box29715_6_gram15_checked : box29715_6_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram15_run (by decide +kernel)

def box29715_6_gram1 : Tree 12 := .split 1 0x2140 1 2 (80180003398906) box29715_6_gram2 box29715_6_gram15
private theorem box29715_6_gram1_checked : box29715_6_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram1_run box29715_6_gram1_left_eq box29715_6_gram1_right_eq box29715_6_gram2_checked box29715_6_gram15_checked

private def box29715_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_6_gram16_run0 : Option (Grid 12) := box29715_6_gram16_run0Rows.map Grid.ofRows
private theorem box29715_6_gram16_run0_eq : (box29715_6_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_6_gram16_run0 := by decide +kernel

private theorem box29715_6_gram16_run : box29715_6_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_6_gram16_run0 :=
  box29715_6_gram16_run0_eq

private def box29715_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram16_run0 0 0 1 2 (86702370399419) false).map Grid.toRows)
private def box29715_6_gram16_left : Option (Grid 12) := box29715_6_gram16_leftRows.map Grid.ofRows
private theorem box29715_6_gram16_left_eq : splitChild? row29715Orientation.signs box29715_6_gram16_run0 0 0 1 2 (86702370399419) false = box29715_6_gram16_left := by decide +kernel

private def box29715_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram16_run0 0 0 1 2 (86702370399419) true).map Grid.toRows)
private def box29715_6_gram16_right : Option (Grid 12) := box29715_6_gram16_rightRows.map Grid.ofRows
private theorem box29715_6_gram16_right_eq : splitChild? row29715Orientation.signs box29715_6_gram16_run0 0 0 1 2 (86702370399419) true = box29715_6_gram16_right := by decide +kernel

private def box29715_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram16_left.bind (run row29715Orientation.signs 2 0x42989281))).map Grid.toRows)
private def box29715_6_gram17_run0 : Option (Grid 12) := box29715_6_gram17_run0Rows.map Grid.ofRows
private theorem box29715_6_gram17_run0_eq : (box29715_6_gram16_left.bind (run row29715Orientation.signs 2 0x42989281)) = box29715_6_gram17_run0 := by decide +kernel

private theorem box29715_6_gram17_run : box29715_6_gram16_left.bind (run row29715Orientation.signs 2 0x42989281) = box29715_6_gram17_run0 :=
  box29715_6_gram17_run0_eq

private def box29715_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram17_run0 0 0 2 4 (-66237364787812) false).map Grid.toRows)
private def box29715_6_gram17_left : Option (Grid 12) := box29715_6_gram17_leftRows.map Grid.ofRows
private theorem box29715_6_gram17_left_eq : splitChild? row29715Orientation.signs box29715_6_gram17_run0 0 0 2 4 (-66237364787812) false = box29715_6_gram17_left := by decide +kernel

private def box29715_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram17_run0 0 0 2 4 (-66237364787812) true).map Grid.toRows)
private def box29715_6_gram17_right : Option (Grid 12) := box29715_6_gram17_rightRows.map Grid.ofRows
private theorem box29715_6_gram17_right_eq : splitChild? row29715Orientation.signs box29715_6_gram17_run0 0 0 2 4 (-66237364787812) true = box29715_6_gram17_right := by decide +kernel

private theorem box29715_6_gram18_run : box29715_6_gram17_left.bind (run row29715Orientation.signs 0 0x0) = box29715_6_gram17_left :=
  run_from_zero row29715Orientation.signs 0 box29715_6_gram17_left

private def box29715_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram17_left 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box29715_6_gram18_left : Option (Grid 12) := box29715_6_gram18_leftRows.map Grid.ofRows
private theorem box29715_6_gram18_left_eq : splitChild? row29715Orientation.signs box29715_6_gram17_left 0 0 1 2 (53924485936099) false = box29715_6_gram18_left := by decide +kernel

private def box29715_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram17_left 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box29715_6_gram18_right : Option (Grid 12) := box29715_6_gram18_rightRows.map Grid.ofRows
private theorem box29715_6_gram18_right_eq : splitChild? row29715Orientation.signs box29715_6_gram17_left 0 0 1 2 (53924485936099) true = box29715_6_gram18_right := by decide +kernel

private def box29715_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram18_left.bind (run row29715Orientation.signs 7 0x514252b6b26552b6b29192815241))).map Grid.toRows)
private def box29715_6_gram19_run0 : Option (Grid 12) := box29715_6_gram19_run0Rows.map Grid.ofRows
private theorem box29715_6_gram19_run0_eq : (box29715_6_gram18_left.bind (run row29715Orientation.signs 7 0x514252b6b26552b6b29192815241)) = box29715_6_gram19_run0 := by decide +kernel

private theorem box29715_6_gram19_run : box29715_6_gram18_left.bind (run row29715Orientation.signs 7 0x514252b6b26552b6b29192815241) = box29715_6_gram19_run0 :=
  box29715_6_gram19_run0_eq

def box29715_6_gram19 : Tree 12 := .close 7 0x514252b6b26552b6b29192815241
private theorem box29715_6_gram19_checked : box29715_6_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box29715_6_gram19_run (by decide +kernel)

private def box29715_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram18_right.bind (run row29715Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box29715_6_gram20_run0 : Option (Grid 12) := box29715_6_gram20_run0Rows.map Grid.ofRows
private theorem box29715_6_gram20_run0_eq : (box29715_6_gram18_right.bind (run row29715Orientation.signs 2 0x63203210)) = box29715_6_gram20_run0 := by decide +kernel

private theorem box29715_6_gram20_run : box29715_6_gram18_right.bind (run row29715Orientation.signs 2 0x63203210) = box29715_6_gram20_run0 :=
  box29715_6_gram20_run0_eq

private def box29715_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram20_run0 0 0 2 4 (-87735750966225) false).map Grid.toRows)
private def box29715_6_gram20_left : Option (Grid 12) := box29715_6_gram20_leftRows.map Grid.ofRows
private theorem box29715_6_gram20_left_eq : splitChild? row29715Orientation.signs box29715_6_gram20_run0 0 0 2 4 (-87735750966225) false = box29715_6_gram20_left := by decide +kernel

private def box29715_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_6_gram20_run0 0 0 2 4 (-87735750966225) true).map Grid.toRows)
private def box29715_6_gram20_right : Option (Grid 12) := box29715_6_gram20_rightRows.map Grid.ofRows
private theorem box29715_6_gram20_right_eq : splitChild? row29715Orientation.signs box29715_6_gram20_run0 0 0 2 4 (-87735750966225) true = box29715_6_gram20_right := by decide +kernel

private def box29715_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram20_left.bind (run row29715Orientation.signs 15 0x4293924343727342948673a5867276425321432176844382837287425241))).map Grid.toRows)
private def box29715_6_gram21_run0 : Option (Grid 12) := box29715_6_gram21_run0Rows.map Grid.ofRows
private theorem box29715_6_gram21_run0_eq : (box29715_6_gram20_left.bind (run row29715Orientation.signs 15 0x4293924343727342948673a5867276425321432176844382837287425241)) = box29715_6_gram21_run0 := by decide +kernel

private theorem box29715_6_gram21_run : box29715_6_gram20_left.bind (run row29715Orientation.signs 15 0x4293924343727342948673a5867276425321432176844382837287425241) = box29715_6_gram21_run0 :=
  box29715_6_gram21_run0_eq

def box29715_6_gram21 : Tree 12 := .close 15 0x4293924343727342948673a5867276425321432176844382837287425241
private theorem box29715_6_gram21_checked : box29715_6_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box29715_6_gram21_run (by decide +kernel)

private def box29715_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram20_right.bind (run row29715Orientation.signs 20 0x53626398839686728372763263ba73a5a6727642b321532152b6b2657684a2538742634252414321))).map Grid.toRows)
private def box29715_6_gram22_run0 : Option (Grid 12) := box29715_6_gram22_run0Rows.map Grid.ofRows
private theorem box29715_6_gram22_run0_eq : (box29715_6_gram20_right.bind (run row29715Orientation.signs 20 0x53626398839686728372763263ba73a5a6727642b321532152b6b2657684a2538742634252414321)) = box29715_6_gram22_run0 := by decide +kernel

private theorem box29715_6_gram22_run : box29715_6_gram20_right.bind (run row29715Orientation.signs 20 0x53626398839686728372763263ba73a5a6727642b321532152b6b2657684a2538742634252414321) = box29715_6_gram22_run0 :=
  box29715_6_gram22_run0_eq

def box29715_6_gram22 : Tree 12 := .close 20 0x53626398839686728372763263ba73a5a6727642b321532152b6b2657684a2538742634252414321
private theorem box29715_6_gram22_checked : box29715_6_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram22_run (by decide +kernel)

def box29715_6_gram20 : Tree 12 := .split 2 0x63203210 2 4 (-87735750966225) box29715_6_gram21 box29715_6_gram22
private theorem box29715_6_gram20_checked : box29715_6_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box29715_6_gram20_run box29715_6_gram20_left_eq box29715_6_gram20_right_eq box29715_6_gram21_checked box29715_6_gram22_checked

def box29715_6_gram18 : Tree 12 := .split 0 0x0 1 2 (53924485936099) box29715_6_gram19 box29715_6_gram20
private theorem box29715_6_gram18_checked : box29715_6_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram18_run box29715_6_gram18_left_eq box29715_6_gram18_right_eq box29715_6_gram19_checked box29715_6_gram20_checked

private def box29715_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram17_right.bind (run row29715Orientation.signs 14 0x92419421428794869264867287427642942142877684926487429421))).map Grid.toRows)
private def box29715_6_gram23_run0 : Option (Grid 12) := box29715_6_gram23_run0Rows.map Grid.ofRows
private theorem box29715_6_gram23_run0_eq : (box29715_6_gram17_right.bind (run row29715Orientation.signs 14 0x92419421428794869264867287427642942142877684926487429421)) = box29715_6_gram23_run0 := by decide +kernel

private theorem box29715_6_gram23_run : box29715_6_gram17_right.bind (run row29715Orientation.signs 14 0x92419421428794869264867287427642942142877684926487429421) = box29715_6_gram23_run0 :=
  box29715_6_gram23_run0_eq

def box29715_6_gram23 : Tree 12 := .close 14 0x92419421428794869264867287427642942142877684926487429421
private theorem box29715_6_gram23_checked : box29715_6_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram23_run (by decide +kernel)

def box29715_6_gram17 : Tree 12 := .split 2 0x42989281 2 4 (-66237364787812) box29715_6_gram18 box29715_6_gram23
private theorem box29715_6_gram17_checked : box29715_6_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_6_gram17_run box29715_6_gram17_left_eq box29715_6_gram17_right_eq box29715_6_gram18_checked box29715_6_gram23_checked

private def box29715_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_6_gram16_right.bind (run row29715Orientation.signs 21 0x52312130321053a752a752b6b26575a3a2735273a2537382832153212130321052b6b293928121303210))).map Grid.toRows)
private def box29715_6_gram24_run0 : Option (Grid 12) := box29715_6_gram24_run0Rows.map Grid.ofRows
private theorem box29715_6_gram24_run0_eq : (box29715_6_gram16_right.bind (run row29715Orientation.signs 21 0x52312130321053a752a752b6b26575a3a2735273a2537382832153212130321052b6b293928121303210)) = box29715_6_gram24_run0 := by decide +kernel

private theorem box29715_6_gram24_run : box29715_6_gram16_right.bind (run row29715Orientation.signs 21 0x52312130321053a752a752b6b26575a3a2735273a2537382832153212130321052b6b293928121303210) = box29715_6_gram24_run0 :=
  box29715_6_gram24_run0_eq

def box29715_6_gram24 : Tree 12 := .close 21 0x52312130321053a752a752b6b26575a3a2735273a2537382832153212130321052b6b293928121303210
private theorem box29715_6_gram24_checked : box29715_6_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_6_gram24_run (by decide +kernel)

def box29715_6_gram16 : Tree 12 := .split 1 0x8742 1 2 (86702370399419) box29715_6_gram17 box29715_6_gram24
private theorem box29715_6_gram16_checked : box29715_6_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_6_gram16_run box29715_6_gram16_left_eq box29715_6_gram16_right_eq box29715_6_gram17_checked box29715_6_gram24_checked

def box29715_6_gram0 : Tree 12 := .split 6 0x21303210948673a521303210 2 4 (-109234137144637) box29715_6_gram1 box29715_6_gram16
private theorem box29715_6_gram0_checked : box29715_6_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_6_start = true :=
  Tree.checkToFrom_split_eq box29715_6_gram0_run box29715_6_gram0_left_eq box29715_6_gram0_right_eq box29715_6_gram1_checked box29715_6_gram16_checked

def box29715_6 : CoherenceTree 12 := .box box29715_6_gram0

theorem box29715_6_checked : box29715_6.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29715_6_gram0)
    box29715_6_start_eq box29715_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
