module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box21898_3_start : Option (Grid 12) := box21898_3_startRows.map Grid.ofRows
private theorem box21898_3_start_eq : (some (angleStart row21898Pattern row21898Cuts (204896190859312, 205265626766245))) = box21898_3_start := by decide +kernel

private def box21898_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_start.bind (run row21898Orientation.signs 21 0x21303210a9532153b781537121303210b375b175215321303210ba857385b78185717351946021303210))).map Grid.toRows)
private def box21898_3_gram0_run0 : Option (Grid 12) := box21898_3_gram0_run0Rows.map Grid.ofRows
private theorem box21898_3_gram0_run0_eq : (box21898_3_start.bind (run row21898Orientation.signs 21 0x21303210a9532153b781537121303210b375b175215321303210ba857385b78185717351946021303210)) = box21898_3_gram0_run0 := by decide +kernel

private theorem box21898_3_gram0_run : box21898_3_start.bind (run row21898Orientation.signs 21 0x21303210a9532153b781537121303210b375b175215321303210ba857385b78185717351946021303210) = box21898_3_gram0_run0 :=
  box21898_3_gram0_run0_eq

private def box21898_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram0_run0 0 0 2 4 (-100452806206376) false).map Grid.toRows)
private def box21898_3_gram0_left : Option (Grid 12) := box21898_3_gram0_leftRows.map Grid.ofRows
private theorem box21898_3_gram0_left_eq : splitChild? row21898Orientation.signs box21898_3_gram0_run0 0 0 2 4 (-100452806206376) false = box21898_3_gram0_left := by decide +kernel

private def box21898_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram0_run0 0 0 2 4 (-100452806206376) true).map Grid.toRows)
private def box21898_3_gram0_right : Option (Grid 12) := box21898_3_gram0_rightRows.map Grid.ofRows
private theorem box21898_3_gram0_right_eq : splitChild? row21898Orientation.signs box21898_3_gram0_run0 0 0 2 4 (-100452806206376) true = box21898_3_gram0_right := by decide +kernel

private def box21898_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram0_left.bind (run row21898Orientation.signs 18 0xb4813210a9b898a3215384a28271a940213032102153a05154315021321043a2a142a042))).map Grid.toRows)
private def box21898_3_gram1_run0 : Option (Grid 12) := box21898_3_gram1_run0Rows.map Grid.ofRows
private theorem box21898_3_gram1_run0_eq : (box21898_3_gram0_left.bind (run row21898Orientation.signs 18 0xb4813210a9b898a3215384a28271a940213032102153a05154315021321043a2a142a042)) = box21898_3_gram1_run0 := by decide +kernel

private theorem box21898_3_gram1_run : box21898_3_gram0_left.bind (run row21898Orientation.signs 18 0xb4813210a9b898a3215384a28271a940213032102153a05154315021321043a2a142a042) = box21898_3_gram1_run0 :=
  box21898_3_gram1_run0_eq

private def box21898_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram1_run0 0 0 2 4 (-138241799325356) false).map Grid.toRows)
private def box21898_3_gram1_left : Option (Grid 12) := box21898_3_gram1_leftRows.map Grid.ofRows
private theorem box21898_3_gram1_left_eq : splitChild? row21898Orientation.signs box21898_3_gram1_run0 0 0 2 4 (-138241799325356) false = box21898_3_gram1_left := by decide +kernel

private def box21898_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram1_run0 0 0 2 4 (-138241799325356) true).map Grid.toRows)
private def box21898_3_gram1_right : Option (Grid 12) := box21898_3_gram1_rightRows.map Grid.ofRows
private theorem box21898_3_gram1_right_eq : splitChild? row21898Orientation.signs box21898_3_gram1_run0 0 0 2 4 (-138241799325356) true = box21898_3_gram1_right := by decide +kernel

private def box21898_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram1_left.bind (run row21898Orientation.signs 11 0x429694b5b4a592a3b4939543a24343a2543243515420))).map Grid.toRows)
private def box21898_3_gram2_run0 : Option (Grid 12) := box21898_3_gram2_run0Rows.map Grid.ofRows
private theorem box21898_3_gram2_run0_eq : (box21898_3_gram1_left.bind (run row21898Orientation.signs 11 0x429694b5b4a592a3b4939543a24343a2543243515420)) = box21898_3_gram2_run0 := by decide +kernel

private theorem box21898_3_gram2_run : box21898_3_gram1_left.bind (run row21898Orientation.signs 11 0x429694b5b4a592a3b4939543a24343a2543243515420) = box21898_3_gram2_run0 :=
  box21898_3_gram2_run0_eq

def box21898_3_gram2 : Tree 12 := .close 11 0x429694b5b4a592a3b4939543a24343a2543243515420
private theorem box21898_3_gram2_checked : box21898_3_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_3_gram2_run (by decide +kernel)

private def box21898_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram1_right.bind (run row21898Orientation.signs 10 0x63b9b4a5b67454324351b4a55432435176425432))).map Grid.toRows)
private def box21898_3_gram3_run0 : Option (Grid 12) := box21898_3_gram3_run0Rows.map Grid.ofRows
private theorem box21898_3_gram3_run0_eq : (box21898_3_gram1_right.bind (run row21898Orientation.signs 10 0x63b9b4a5b67454324351b4a55432435176425432)) = box21898_3_gram3_run0 := by decide +kernel

private theorem box21898_3_gram3_run : box21898_3_gram1_right.bind (run row21898Orientation.signs 10 0x63b9b4a5b67454324351b4a55432435176425432) = box21898_3_gram3_run0 :=
  box21898_3_gram3_run0_eq

private def box21898_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram3_run0 0 0 1 2 (78920435806009) false).map Grid.toRows)
private def box21898_3_gram3_left : Option (Grid 12) := box21898_3_gram3_leftRows.map Grid.ofRows
private theorem box21898_3_gram3_left_eq : splitChild? row21898Orientation.signs box21898_3_gram3_run0 0 0 1 2 (78920435806009) false = box21898_3_gram3_left := by decide +kernel

private def box21898_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram3_run0 0 0 1 2 (78920435806009) true).map Grid.toRows)
private def box21898_3_gram3_right : Option (Grid 12) := box21898_3_gram3_rightRows.map Grid.ofRows
private theorem box21898_3_gram3_right_eq : splitChild? row21898Orientation.signs box21898_3_gram3_run0 0 0 1 2 (78920435806009) true = box21898_3_gram3_right := by decide +kernel

private def box21898_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram3_left.bind (run row21898Orientation.signs 31 0xb3a8a3b6b3a6b396b6a5b3a5ba65a674b69376536372a762b35265325321321063b9b674a67465a3b493a25321536372b352a7324351b251325154215321))).map Grid.toRows)
private def box21898_3_gram4_run0 : Option (Grid 12) := box21898_3_gram4_run0Rows.map Grid.ofRows
private theorem box21898_3_gram4_run0_eq : (box21898_3_gram3_left.bind (run row21898Orientation.signs 31 0xb3a8a3b6b3a6b396b6a5b3a5ba65a674b69376536372a762b35265325321321063b9b674a67465a3b493a25321536372b352a7324351b251325154215321)) = box21898_3_gram4_run0 := by decide +kernel

private theorem box21898_3_gram4_run : box21898_3_gram3_left.bind (run row21898Orientation.signs 31 0xb3a8a3b6b3a6b396b6a5b3a5ba65a674b69376536372a762b35265325321321063b9b674a67465a3b493a25321536372b352a7324351b251325154215321) = box21898_3_gram4_run0 :=
  box21898_3_gram4_run0_eq

def box21898_3_gram4 : Tree 12 := .close 31 0xb3a8a3b6b3a6b396b6a5b3a5ba65a674b69376536372a762b35265325321321063b9b674a67465a3b493a25321536372b352a7324351b251325154215321
private theorem box21898_3_gram4_checked : box21898_3_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box21898_3_gram4_run (by decide +kernel)

private def box21898_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram3_right.bind (run row21898Orientation.signs 4 0x4362634243213210))).map Grid.toRows)
private def box21898_3_gram5_run0 : Option (Grid 12) := box21898_3_gram5_run0Rows.map Grid.ofRows
private theorem box21898_3_gram5_run0_eq : (box21898_3_gram3_right.bind (run row21898Orientation.signs 4 0x4362634243213210)) = box21898_3_gram5_run0 := by decide +kernel

private theorem box21898_3_gram5_run : box21898_3_gram3_right.bind (run row21898Orientation.signs 4 0x4362634243213210) = box21898_3_gram5_run0 :=
  box21898_3_gram5_run0_eq

def box21898_3_gram5 : Tree 12 := .close 4 0x4362634243213210
private theorem box21898_3_gram5_checked : box21898_3_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box21898_3_gram5_run (by decide +kernel)

def box21898_3_gram3 : Tree 12 := .split 10 0x63b9b4a5b67454324351b4a55432435176425432 1 2 (78920435806009) box21898_3_gram4 box21898_3_gram5
private theorem box21898_3_gram3_checked : box21898_3_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box21898_3_gram3_run box21898_3_gram3_left_eq box21898_3_gram3_right_eq box21898_3_gram4_checked box21898_3_gram5_checked

def box21898_3_gram1 : Tree 12 := .split 18 0xb4813210a9b898a3215384a28271a940213032102153a05154315021321043a2a142a042 2 4 (-138241799325356) box21898_3_gram2 box21898_3_gram3
private theorem box21898_3_gram1_checked : box21898_3_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_3_gram1_run box21898_3_gram1_left_eq box21898_3_gram1_right_eq box21898_3_gram2_checked box21898_3_gram3_checked

private def box21898_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram0_right.bind (run row21898Orientation.signs 18 0xa051a1325021213032102153321021303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21898_3_gram6_run0 : Option (Grid 12) := box21898_3_gram6_run0Rows.map Grid.ofRows
private theorem box21898_3_gram6_run0_eq : (box21898_3_gram0_right.bind (run row21898Orientation.signs 18 0xa051a1325021213032102153321021303210215321303210215321303210215321303210)) = box21898_3_gram6_run0 := by decide +kernel

private theorem box21898_3_gram6_run : box21898_3_gram0_right.bind (run row21898Orientation.signs 18 0xa051a1325021213032102153321021303210215321303210215321303210215321303210) = box21898_3_gram6_run0 :=
  box21898_3_gram6_run0_eq

private def box21898_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram6_run0 0 0 2 4 (-58640535681509) false).map Grid.toRows)
private def box21898_3_gram6_left : Option (Grid 12) := box21898_3_gram6_leftRows.map Grid.ofRows
private theorem box21898_3_gram6_left_eq : splitChild? row21898Orientation.signs box21898_3_gram6_run0 0 0 2 4 (-58640535681509) false = box21898_3_gram6_left := by decide +kernel

private def box21898_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram6_run0 0 0 2 4 (-58640535681509) true).map Grid.toRows)
private def box21898_3_gram6_right : Option (Grid 12) := box21898_3_gram6_rightRows.map Grid.ofRows
private theorem box21898_3_gram6_right_eq : splitChild? row21898Orientation.signs box21898_3_gram6_run0 0 0 2 4 (-58640535681509) true = box21898_3_gram6_right := by decide +kernel

private def box21898_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram6_left.bind (run row21898Orientation.signs 8 0x976292a3a9b898a3a96043a27642a042))).map Grid.toRows)
private def box21898_3_gram7_run0 : Option (Grid 12) := box21898_3_gram7_run0Rows.map Grid.ofRows
private theorem box21898_3_gram7_run0_eq : (box21898_3_gram6_left.bind (run row21898Orientation.signs 8 0x976292a3a9b898a3a96043a27642a042)) = box21898_3_gram7_run0 := by decide +kernel

private theorem box21898_3_gram7_run : box21898_3_gram6_left.bind (run row21898Orientation.signs 8 0x976292a3a9b898a3a96043a27642a042) = box21898_3_gram7_run0 :=
  box21898_3_gram7_run0_eq

private def box21898_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram7_run0 0 0 1 2 (78920435806009) false).map Grid.toRows)
private def box21898_3_gram7_left : Option (Grid 12) := box21898_3_gram7_leftRows.map Grid.ofRows
private theorem box21898_3_gram7_left_eq : splitChild? row21898Orientation.signs box21898_3_gram7_run0 0 0 1 2 (78920435806009) false = box21898_3_gram7_left := by decide +kernel

private def box21898_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_3_gram7_run0 0 0 1 2 (78920435806009) true).map Grid.toRows)
private def box21898_3_gram7_right : Option (Grid 12) := box21898_3_gram7_rightRows.map Grid.ofRows
private theorem box21898_3_gram7_right_eq : splitChild? row21898Orientation.signs box21898_3_gram7_run0 0 0 1 2 (78920435806009) true = box21898_3_gram7_right := by decide +kernel

private def box21898_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram7_left.bind (run row21898Orientation.signs 28 0xa63263b9a3b8a2b5b674b283b352b2718271b251b4903210b4a5b1a5b47571a454a32153b052a142a732a132b25132515431532143215021))).map Grid.toRows)
private def box21898_3_gram8_run0 : Option (Grid 12) := box21898_3_gram8_run0Rows.map Grid.ofRows
private theorem box21898_3_gram8_run0_eq : (box21898_3_gram7_left.bind (run row21898Orientation.signs 28 0xa63263b9a3b8a2b5b674b283b352b2718271b251b4903210b4a5b1a5b47571a454a32153b052a142a732a132b25132515431532143215021)) = box21898_3_gram8_run0 := by decide +kernel

private theorem box21898_3_gram8_run : box21898_3_gram7_left.bind (run row21898Orientation.signs 28 0xa63263b9a3b8a2b5b674b283b352b2718271b251b4903210b4a5b1a5b47571a454a32153b052a142a732a132b25132515431532143215021) = box21898_3_gram8_run0 :=
  box21898_3_gram8_run0_eq

def box21898_3_gram8 : Tree 12 := .close 28 0xa63263b9a3b8a2b5b674b283b352b2718271b251b4903210b4a5b1a5b47571a454a32153b052a142a732a132b25132515431532143215021
private theorem box21898_3_gram8_checked : box21898_3_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box21898_3_gram8_run (by decide +kernel)

private def box21898_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram7_right.bind (run row21898Orientation.signs 32 0xa396a9b595a363727321a96021303210a9b8a3b895b7b375a67498a39762b352a7327532b7815371b251a05173215021a96021309510321091b7b1a5b17571a497a392a3a253a7327532a132a0517321502121303210))).map Grid.toRows)
private def box21898_3_gram9_run0 : Option (Grid 12) := box21898_3_gram9_run0Rows.map Grid.ofRows
private theorem box21898_3_gram9_run0_eq : (box21898_3_gram7_right.bind (run row21898Orientation.signs 32 0xa396a9b595a363727321a96021303210a9b8a3b895b7b375a67498a39762b352a7327532b7815371b251a05173215021a96021309510321091b7b1a5b17571a497a392a3a253a7327532a132a0517321502121303210)) = box21898_3_gram9_run0 := by decide +kernel

private def box21898_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram9_run0.bind (run row21898Orientation.signs 11 0xa396a9b595a363727321a96021303210a9b8a3b895b7))).map Grid.toRows)
private def box21898_3_gram9_run32 : Option (Grid 12) := box21898_3_gram9_run32Rows.map Grid.ofRows
private theorem box21898_3_gram9_run32_eq : (box21898_3_gram9_run0.bind (run row21898Orientation.signs 11 0xa396a9b595a363727321a96021303210a9b8a3b895b7)) = box21898_3_gram9_run32 := by decide +kernel

private theorem box21898_3_gram9_run : box21898_3_gram7_right.bind (run row21898Orientation.signs 43 0xa396a9b595a363727321a96021303210a9b8a3b895b7b375a67498a39762b352a7327532b7815371b251a05173215021a96021309510321091b7b1a5b17571a497a392a3a253a7327532a132a0517321502121303210) = box21898_3_gram9_run32 :=
  run_from_eq row21898Orientation.signs 32 11 0xa396a9b595a363727321a96021303210a9b8a3b895b7b375a67498a39762b352a7327532b7815371b251a05173215021a96021309510321091b7b1a5b17571a497a392a3a253a7327532a132a0517321502121303210 box21898_3_gram9_run0_eq (box21898_3_gram9_run32_eq)

def box21898_3_gram9 : Tree 12 := .close 43 0xa396a9b595a363727321a96021303210a9b8a3b895b7b375a67498a39762b352a7327532b7815371b251a05173215021a96021309510321091b7b1a5b17571a497a392a3a253a7327532a132a0517321502121303210
private theorem box21898_3_gram9_checked : box21898_3_gram9.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box21898_3_gram9_run (by decide +kernel)

def box21898_3_gram7 : Tree 12 := .split 8 0x976292a3a9b898a3a96043a27642a042 1 2 (78920435806009) box21898_3_gram8 box21898_3_gram9
private theorem box21898_3_gram7_checked : box21898_3_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box21898_3_gram7_run box21898_3_gram7_left_eq box21898_3_gram7_right_eq box21898_3_gram8_checked box21898_3_gram9_checked

private def box21898_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_3_gram6_right.bind (run row21898Orientation.signs 2 0x42767642))).map Grid.toRows)
private def box21898_3_gram10_run0 : Option (Grid 12) := box21898_3_gram10_run0Rows.map Grid.ofRows
private theorem box21898_3_gram10_run0_eq : (box21898_3_gram6_right.bind (run row21898Orientation.signs 2 0x42767642)) = box21898_3_gram10_run0 := by decide +kernel

private theorem box21898_3_gram10_run : box21898_3_gram6_right.bind (run row21898Orientation.signs 2 0x42767642) = box21898_3_gram10_run0 :=
  box21898_3_gram10_run0_eq

def box21898_3_gram10 : Tree 12 := .close 2 0x42767642
private theorem box21898_3_gram10_checked : box21898_3_gram10.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box21898_3_gram10_run (by decide +kernel)

def box21898_3_gram6 : Tree 12 := .split 18 0xa051a1325021213032102153321021303210215321303210215321303210215321303210 2 4 (-58640535681509) box21898_3_gram7 box21898_3_gram10
private theorem box21898_3_gram6_checked : box21898_3_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_3_gram6_run box21898_3_gram6_left_eq box21898_3_gram6_right_eq box21898_3_gram7_checked box21898_3_gram10_checked

def box21898_3_gram0 : Tree 12 := .split 21 0x21303210a9532153b781537121303210b375b175215321303210ba857385b78185717351946021303210 2 4 (-100452806206376) box21898_3_gram1 box21898_3_gram6
private theorem box21898_3_gram0_checked : box21898_3_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_3_start = true :=
  Tree.checkToFrom_split_eq box21898_3_gram0_run box21898_3_gram0_left_eq box21898_3_gram0_right_eq box21898_3_gram1_checked box21898_3_gram6_checked

def box21898_3 : CoherenceTree 12 := .box box21898_3_gram0

theorem box21898_3_checked : box21898_3.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box21898_3_gram0)
    box21898_3_start_eq box21898_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
