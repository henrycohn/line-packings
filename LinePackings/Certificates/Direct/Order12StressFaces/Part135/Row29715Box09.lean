module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box29715_9_start : Option (Grid 12) := box29715_9_startRows.map Grid.ofRows
private theorem box29715_9_start_eq : (some (angleStart row29715Pattern row29715Cuts (207482242207841, 207851678114774))) = box29715_9_start := by decide +kernel

private def box29715_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_start.bind (run row29715Orientation.signs 5 0x213032104391948673a5))).map Grid.toRows)
private def box29715_9_gram0_run0 : Option (Grid 12) := box29715_9_gram0_run0Rows.map Grid.ofRows
private theorem box29715_9_gram0_run0_eq : (box29715_9_start.bind (run row29715Orientation.signs 5 0x213032104391948673a5)) = box29715_9_gram0_run0 := by decide +kernel

private theorem box29715_9_gram0_run : box29715_9_start.bind (run row29715Orientation.signs 5 0x213032104391948673a5) = box29715_9_gram0_run0 :=
  box29715_9_gram0_run0_eq

private def box29715_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram0_run0 0 0 2 4 (-108696714681336) false).map Grid.toRows)
private def box29715_9_gram0_left : Option (Grid 12) := box29715_9_gram0_leftRows.map Grid.ofRows
private theorem box29715_9_gram0_left_eq : splitChild? row29715Orientation.signs box29715_9_gram0_run0 0 0 2 4 (-108696714681336) false = box29715_9_gram0_left := by decide +kernel

private def box29715_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram0_run0 0 0 2 4 (-108696714681336) true).map Grid.toRows)
private def box29715_9_gram0_right : Option (Grid 12) := box29715_9_gram0_rightRows.map Grid.ofRows
private theorem box29715_9_gram0_right_eq : splitChild? row29715Orientation.signs box29715_9_gram0_run0 0 0 2 4 (-108696714681336) true = box29715_9_gram0_right := by decide +kernel

private def box29715_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_9_gram1_run0 : Option (Grid 12) := box29715_9_gram1_run0Rows.map Grid.ofRows
private theorem box29715_9_gram1_run0_eq : (box29715_9_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_9_gram1_run0 := by decide +kernel

private theorem box29715_9_gram1_run : box29715_9_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_9_gram1_run0 :=
  box29715_9_gram1_run0_eq

private def box29715_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram1_run0 0 0 1 2 (81556162456523) false).map Grid.toRows)
private def box29715_9_gram1_left : Option (Grid 12) := box29715_9_gram1_leftRows.map Grid.ofRows
private theorem box29715_9_gram1_left_eq : splitChild? row29715Orientation.signs box29715_9_gram1_run0 0 0 1 2 (81556162456523) false = box29715_9_gram1_left := by decide +kernel

private def box29715_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram1_run0 0 0 1 2 (81556162456523) true).map Grid.toRows)
private def box29715_9_gram1_right : Option (Grid 12) := box29715_9_gram1_rightRows.map Grid.ofRows
private theorem box29715_9_gram1_right_eq : splitChild? row29715Orientation.signs box29715_9_gram1_run0 0 0 1 2 (81556162456523) true = box29715_9_gram1_right := by decide +kernel

private def box29715_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram1_left.bind (run row29715Orientation.signs 1 0x4251))).map Grid.toRows)
private def box29715_9_gram2_run0 : Option (Grid 12) := box29715_9_gram2_run0Rows.map Grid.ofRows
private theorem box29715_9_gram2_run0_eq : (box29715_9_gram1_left.bind (run row29715Orientation.signs 1 0x4251)) = box29715_9_gram2_run0 := by decide +kernel

private theorem box29715_9_gram2_run : box29715_9_gram1_left.bind (run row29715Orientation.signs 1 0x4251) = box29715_9_gram2_run0 :=
  box29715_9_gram2_run0_eq

private def box29715_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram2_run0 0 0 2 4 (-139383300065877) false).map Grid.toRows)
private def box29715_9_gram2_left : Option (Grid 12) := box29715_9_gram2_leftRows.map Grid.ofRows
private theorem box29715_9_gram2_left_eq : splitChild? row29715Orientation.signs box29715_9_gram2_run0 0 0 2 4 (-139383300065877) false = box29715_9_gram2_left := by decide +kernel

private def box29715_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram2_run0 0 0 2 4 (-139383300065877) true).map Grid.toRows)
private def box29715_9_gram2_right : Option (Grid 12) := box29715_9_gram2_rightRows.map Grid.ofRows
private theorem box29715_9_gram2_right_eq : splitChild? row29715Orientation.signs box29715_9_gram2_run0 0 0 2 4 (-139383300065877) true = box29715_9_gram2_right := by decide +kernel

private def box29715_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042))).map Grid.toRows)
private def box29715_9_gram3_run0 : Option (Grid 12) := box29715_9_gram3_run0Rows.map Grid.ofRows
private theorem box29715_9_gram3_run0_eq : (box29715_9_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042)) = box29715_9_gram3_run0 := by decide +kernel

private theorem box29715_9_gram3_run : box29715_9_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042) = box29715_9_gram3_run0 :=
  box29715_9_gram3_run0_eq

private def box29715_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram3_run0 0 0 1 2 (52980940660386) false).map Grid.toRows)
private def box29715_9_gram3_left : Option (Grid 12) := box29715_9_gram3_leftRows.map Grid.ofRows
private theorem box29715_9_gram3_left_eq : splitChild? row29715Orientation.signs box29715_9_gram3_run0 0 0 1 2 (52980940660386) false = box29715_9_gram3_left := by decide +kernel

private def box29715_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram3_run0 0 0 1 2 (52980940660386) true).map Grid.toRows)
private def box29715_9_gram3_right : Option (Grid 12) := box29715_9_gram3_rightRows.map Grid.ofRows
private theorem box29715_9_gram3_right_eq : splitChild? row29715Orientation.signs box29715_9_gram3_run0 0 0 1 2 (52980940660386) true = box29715_9_gram3_right := by decide +kernel

private def box29715_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram3_left.bind (run row29715Orientation.signs 8 0x81548521b16585726152874242515241))).map Grid.toRows)
private def box29715_9_gram4_run0 : Option (Grid 12) := box29715_9_gram4_run0Rows.map Grid.ofRows
private theorem box29715_9_gram4_run0_eq : (box29715_9_gram3_left.bind (run row29715Orientation.signs 8 0x81548521b16585726152874242515241)) = box29715_9_gram4_run0 := by decide +kernel

private theorem box29715_9_gram4_run : box29715_9_gram3_left.bind (run row29715Orientation.signs 8 0x81548521b16585726152874242515241) = box29715_9_gram4_run0 :=
  box29715_9_gram4_run0_eq

private def box29715_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram4_run0 0 0 1 2 (38693329762318) false).map Grid.toRows)
private def box29715_9_gram4_left : Option (Grid 12) := box29715_9_gram4_leftRows.map Grid.ofRows
private theorem box29715_9_gram4_left_eq : splitChild? row29715Orientation.signs box29715_9_gram4_run0 0 0 1 2 (38693329762318) false = box29715_9_gram4_left := by decide +kernel

private def box29715_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram4_run0 0 0 1 2 (38693329762318) true).map Grid.toRows)
private def box29715_9_gram4_right : Option (Grid 12) := box29715_9_gram4_rightRows.map Grid.ofRows
private theorem box29715_9_gram4_right_eq : splitChild? row29715Orientation.signs box29715_9_gram4_run0 0 0 1 2 (38693329762318) true = box29715_9_gram4_right := by decide +kernel

private def box29715_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram4_left.bind (run row29715Orientation.signs 32 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b78197819281b821832173ba83b9b3658154a253b891b781b8219521852153216310a275b265b165768481547182857271528742b891928142515241852161203210))).map Grid.toRows)
private def box29715_9_gram5_run0 : Option (Grid 12) := box29715_9_gram5_run0Rows.map Grid.ofRows
private theorem box29715_9_gram5_run0_eq : (box29715_9_gram4_left.bind (run row29715Orientation.signs 32 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b78197819281b821832173ba83b9b3658154a253b891b781b8219521852153216310a275b265b165768481547182857271528742b891928142515241852161203210)) = box29715_9_gram5_run0 := by decide +kernel

private def box29715_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram5_run0.bind (run row29715Orientation.signs 25 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b781))).map Grid.toRows)
private def box29715_9_gram5_run32 : Option (Grid 12) := box29715_9_gram5_run32Rows.map Grid.ofRows
private theorem box29715_9_gram5_run32_eq : (box29715_9_gram5_run0.bind (run row29715Orientation.signs 25 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b781)) = box29715_9_gram5_run32 := by decide +kernel

private theorem box29715_9_gram5_run : box29715_9_gram4_left.bind (run row29715Orientation.signs 57 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b78197819281b821832173ba83b9b3658154a253b891b781b8219521852153216310a275b265b165768481547182857271528742b891928142515241852161203210) = box29715_9_gram5_run32 :=
  run_from_eq row29715Orientation.signs 32 25 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b78197819281b821832173ba83b9b3658154a253b891b781b8219521852153216310a275b265b165768481547182857271528742b891928142515241852161203210 box29715_9_gram5_run0_eq (box29715_9_gram5_run32_eq)

def box29715_9_gram5 : Tree 12 := .close 57 0x8732328173ba83b983753275b36575848154b7938573639292b19281b82173ba83b9639797a376537382a9529132b291b78197819281b821832173ba83b9b3658154a253b891b781b8219521852153216310a275b265b165768481547182857271528742b891928142515241852161203210
private theorem box29715_9_gram5_checked : box29715_9_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_9_gram5_run (by decide +kernel)

private def box29715_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210))).map Grid.toRows)
private def box29715_9_gram6_run0 : Option (Grid 12) := box29715_9_gram6_run0Rows.map Grid.ofRows
private theorem box29715_9_gram6_run0_eq : (box29715_9_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210)) = box29715_9_gram6_run0 := by decide +kernel

private theorem box29715_9_gram6_run : box29715_9_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210) = box29715_9_gram6_run0 :=
  box29715_9_gram6_run0_eq

def box29715_9_gram6 : Tree 12 := .close 8 0x705475a3735240515241532150213210
private theorem box29715_9_gram6_checked : box29715_9_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram6_run (by decide +kernel)

def box29715_9_gram4 : Tree 12 := .split 8 0x81548521b16585726152874242515241 1 2 (38693329762318) box29715_9_gram5 box29715_9_gram6
private theorem box29715_9_gram4_checked : box29715_9_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram4_run box29715_9_gram4_left_eq box29715_9_gram4_right_eq box29715_9_gram5_checked box29715_9_gram6_checked

private def box29715_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram3_right.bind (run row29715Orientation.signs 2 0x52415210))).map Grid.toRows)
private def box29715_9_gram7_run0 : Option (Grid 12) := box29715_9_gram7_run0Rows.map Grid.ofRows
private theorem box29715_9_gram7_run0_eq : (box29715_9_gram3_right.bind (run row29715Orientation.signs 2 0x52415210)) = box29715_9_gram7_run0 := by decide +kernel

private theorem box29715_9_gram7_run : box29715_9_gram3_right.bind (run row29715Orientation.signs 2 0x52415210) = box29715_9_gram7_run0 :=
  box29715_9_gram7_run0_eq

def box29715_9_gram7 : Tree 12 := .close 2 0x52415210
private theorem box29715_9_gram7_checked : box29715_9_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram7_run (by decide +kernel)

def box29715_9_gram3 : Tree 12 := .split 5 0x97848742614260425042 1 2 (52980940660386) box29715_9_gram4 box29715_9_gram7
private theorem box29715_9_gram3_checked : box29715_9_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram3_run box29715_9_gram3_left_eq box29715_9_gram3_right_eq box29715_9_gram4_checked box29715_9_gram7_checked

private def box29715_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_9_gram8_run0 : Option (Grid 12) := box29715_9_gram8_run0Rows.map Grid.ofRows
private theorem box29715_9_gram8_run0_eq : (box29715_9_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_9_gram8_run0 := by decide +kernel

private theorem box29715_9_gram8_run : box29715_9_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_9_gram8_run0 :=
  box29715_9_gram8_run0_eq

private def box29715_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram8_run0 0 0 1 2 (52980940660386) false).map Grid.toRows)
private def box29715_9_gram8_left : Option (Grid 12) := box29715_9_gram8_leftRows.map Grid.ofRows
private theorem box29715_9_gram8_left_eq : splitChild? row29715Orientation.signs box29715_9_gram8_run0 0 0 1 2 (52980940660386) false = box29715_9_gram8_left := by decide +kernel

private def box29715_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram8_run0 0 0 1 2 (52980940660386) true).map Grid.toRows)
private def box29715_9_gram8_right : Option (Grid 12) := box29715_9_gram8_rightRows.map Grid.ofRows
private theorem box29715_9_gram8_right_eq : splitChild? row29715Orientation.signs box29715_9_gram8_run0 0 0 1 2 (52980940660386) true = box29715_9_gram8_right := by decide +kernel

private theorem box29715_9_gram9_run : box29715_9_gram8_left.bind (run row29715Orientation.signs 0 0x0) = box29715_9_gram8_left :=
  run_from_zero row29715Orientation.signs 0 box29715_9_gram8_left

private def box29715_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram8_left 0 0 2 4 (-124040007373607) false).map Grid.toRows)
private def box29715_9_gram9_left : Option (Grid 12) := box29715_9_gram9_leftRows.map Grid.ofRows
private theorem box29715_9_gram9_left_eq : splitChild? row29715Orientation.signs box29715_9_gram8_left 0 0 2 4 (-124040007373607) false = box29715_9_gram9_left := by decide +kernel

private def box29715_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram8_left 0 0 2 4 (-124040007373607) true).map Grid.toRows)
private def box29715_9_gram9_right : Option (Grid 12) := box29715_9_gram9_rightRows.map Grid.ofRows
private theorem box29715_9_gram9_right_eq : splitChild? row29715Orientation.signs box29715_9_gram8_left 0 0 2 4 (-124040007373607) true = box29715_9_gram9_right := by decide +kernel

private def box29715_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram9_left.bind (run row29715Orientation.signs 4 0x7182874261425241))).map Grid.toRows)
private def box29715_9_gram10_run0 : Option (Grid 12) := box29715_9_gram10_run0Rows.map Grid.ofRows
private theorem box29715_9_gram10_run0_eq : (box29715_9_gram9_left.bind (run row29715Orientation.signs 4 0x7182874261425241)) = box29715_9_gram10_run0 := by decide +kernel

private theorem box29715_9_gram10_run : box29715_9_gram9_left.bind (run row29715Orientation.signs 4 0x7182874261425241) = box29715_9_gram10_run0 :=
  box29715_9_gram10_run0_eq

private def box29715_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram10_run0 0 0 1 2 (38693329762318) false).map Grid.toRows)
private def box29715_9_gram10_left : Option (Grid 12) := box29715_9_gram10_leftRows.map Grid.ofRows
private theorem box29715_9_gram10_left_eq : splitChild? row29715Orientation.signs box29715_9_gram10_run0 0 0 1 2 (38693329762318) false = box29715_9_gram10_left := by decide +kernel

private def box29715_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram10_run0 0 0 1 2 (38693329762318) true).map Grid.toRows)
private def box29715_9_gram10_right : Option (Grid 12) := box29715_9_gram10_rightRows.map Grid.ofRows
private theorem box29715_9_gram10_right_eq : splitChild? row29715Orientation.signs box29715_9_gram10_run0 0 0 1 2 (38693329762318) true = box29715_9_gram10_right := by decide +kernel

private def box29715_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram10_left.bind (run row29715Orientation.signs 32 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b16563926192b062a9529132b891b291928140514321b02160215021639852b6a275b16581748074619271829132b291928143718321b265817471425241632161203210))).map Grid.toRows)
private def box29715_9_gram11_run0 : Option (Grid 12) := box29715_9_gram11_run0Rows.map Grid.ofRows
private theorem box29715_9_gram11_run0_eq : (box29715_9_gram10_left.bind (run row29715Orientation.signs 32 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b16563926192b062a9529132b891b291928140514321b02160215021639852b6a275b16581748074619271829132b291928143718321b265817471425241632161203210)) = box29715_9_gram11_run0 := by decide +kernel

private def box29715_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram11_run0.bind (run row29715Orientation.signs 32 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b1656392))).map Grid.toRows)
private def box29715_9_gram11_run32 : Option (Grid 12) := box29715_9_gram11_run32Rows.map Grid.ofRows
private theorem box29715_9_gram11_run32_eq : (box29715_9_gram11_run0.bind (run row29715Orientation.signs 32 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b1656392)) = box29715_9_gram11_run32 := by decide +kernel

private def box29715_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram11_run32.bind (run row29715Orientation.signs 3 0x923032bab3a8))).map Grid.toRows)
private def box29715_9_gram11_run64 : Option (Grid 12) := box29715_9_gram11_run64Rows.map Grid.ofRows
private theorem box29715_9_gram11_run64_eq : (box29715_9_gram11_run32.bind (run row29715Orientation.signs 3 0x923032bab3a8)) = box29715_9_gram11_run64 := by decide +kernel

private theorem box29715_9_gram11_run : box29715_9_gram10_left.bind (run row29715Orientation.signs 67 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b16563926192b062a9529132b891b291928140514321b02160215021639852b6a275b16581748074619271829132b291928143718321b265817471425241632161203210) = box29715_9_gram11_run64 :=
  run_from_eq row29715Orientation.signs 32 35 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b16563926192b062a9529132b891b291928140514321b02160215021639852b6a275b16581748074619271829132b291928143718321b265817471425241632161203210 box29715_9_gram11_run0_eq (run_from_eq row29715Orientation.signs 32 3 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b1656392 box29715_9_gram11_run32_eq (box29715_9_gram11_run64_eq))

def box29715_9_gram11 : Tree 12 := .close 67 0x923032bab3a8a8b6a2b6839696b5a875a275b365b2657584a893a653a6b29062a9528742b891b29192814251b8218621952185215321a8b06340a8b952b6a275b265b16563926192b062a9529132b891b291928140514321b02160215021639852b6a275b16581748074619271829132b291928143718321b265817471425241632161203210
private theorem box29715_9_gram11_checked : box29715_9_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_9_gram11_run (by decide +kernel)

private def box29715_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210))).map Grid.toRows)
private def box29715_9_gram12_run0 : Option (Grid 12) := box29715_9_gram12_run0Rows.map Grid.ofRows
private theorem box29715_9_gram12_run0_eq : (box29715_9_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210)) = box29715_9_gram12_run0 := by decide +kernel

private theorem box29715_9_gram12_run : box29715_9_gram10_right.bind (run row29715Orientation.signs 7 0x715475a373827182832153213210) = box29715_9_gram12_run0 :=
  box29715_9_gram12_run0_eq

def box29715_9_gram12 : Tree 12 := .close 7 0x715475a373827182832153213210
private theorem box29715_9_gram12_checked : box29715_9_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram12_run (by decide +kernel)

def box29715_9_gram10 : Tree 12 := .split 4 0x7182874261425241 1 2 (38693329762318) box29715_9_gram11 box29715_9_gram12
private theorem box29715_9_gram10_checked : box29715_9_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram10_run box29715_9_gram10_left_eq box29715_9_gram10_right_eq box29715_9_gram11_checked box29715_9_gram12_checked

private def box29715_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram9_right.bind (run row29715Orientation.signs 20 0x514252b6b265b28152b6b265b891b291928152b681747182b2919281b26581747182874281425241))).map Grid.toRows)
private def box29715_9_gram13_run0 : Option (Grid 12) := box29715_9_gram13_run0Rows.map Grid.ofRows
private theorem box29715_9_gram13_run0_eq : (box29715_9_gram9_right.bind (run row29715Orientation.signs 20 0x514252b6b265b28152b6b265b891b291928152b681747182b2919281b26581747182874281425241)) = box29715_9_gram13_run0 := by decide +kernel

private theorem box29715_9_gram13_run : box29715_9_gram9_right.bind (run row29715Orientation.signs 20 0x514252b6b265b28152b6b265b891b291928152b681747182b2919281b26581747182874281425241) = box29715_9_gram13_run0 :=
  box29715_9_gram13_run0_eq

def box29715_9_gram13 : Tree 12 := .close 20 0x514252b6b265b28152b6b265b891b291928152b681747182b2919281b26581747182874281425241
private theorem box29715_9_gram13_checked : box29715_9_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram13_run (by decide +kernel)

def box29715_9_gram9 : Tree 12 := .split 0 0x0 2 4 (-124040007373607) box29715_9_gram10 box29715_9_gram13
private theorem box29715_9_gram9_checked : box29715_9_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram9_run box29715_9_gram9_left_eq box29715_9_gram9_right_eq box29715_9_gram10_checked box29715_9_gram13_checked

private def box29715_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram8_right.bind (run row29715Orientation.signs 12 0x43724321427373824382837273a553215241832143213210))).map Grid.toRows)
private def box29715_9_gram14_run0 : Option (Grid 12) := box29715_9_gram14_run0Rows.map Grid.ofRows
private theorem box29715_9_gram14_run0_eq : (box29715_9_gram8_right.bind (run row29715Orientation.signs 12 0x43724321427373824382837273a553215241832143213210)) = box29715_9_gram14_run0 := by decide +kernel

private theorem box29715_9_gram14_run : box29715_9_gram8_right.bind (run row29715Orientation.signs 12 0x43724321427373824382837273a553215241832143213210) = box29715_9_gram14_run0 :=
  box29715_9_gram14_run0_eq

def box29715_9_gram14 : Tree 12 := .close 12 0x43724321427373824382837273a553215241832143213210
private theorem box29715_9_gram14_checked : box29715_9_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram14_run (by decide +kernel)

def box29715_9_gram8 : Tree 12 := .split 1 0x8742 1 2 (52980940660386) box29715_9_gram9 box29715_9_gram14
private theorem box29715_9_gram8_checked : box29715_9_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_9_gram8_run box29715_9_gram8_left_eq box29715_9_gram8_right_eq box29715_9_gram9_checked box29715_9_gram14_checked

def box29715_9_gram2 : Tree 12 := .split 1 0x4251 2 4 (-139383300065877) box29715_9_gram3 box29715_9_gram8
private theorem box29715_9_gram2_checked : box29715_9_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram2_run box29715_9_gram2_left_eq box29715_9_gram2_right_eq box29715_9_gram3_checked box29715_9_gram8_checked

private def box29715_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_9_gram15_run0 : Option (Grid 12) := box29715_9_gram15_run0Rows.map Grid.ofRows
private theorem box29715_9_gram15_run0_eq : (box29715_9_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210)) = box29715_9_gram15_run0 := by decide +kernel

private theorem box29715_9_gram15_run : box29715_9_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210) = box29715_9_gram15_run0 :=
  box29715_9_gram15_run0_eq

def box29715_9_gram15 : Tree 12 := .close 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210
private theorem box29715_9_gram15_checked : box29715_9_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram15_run (by decide +kernel)

def box29715_9_gram1 : Tree 12 := .split 1 0x2140 1 2 (81556162456523) box29715_9_gram2 box29715_9_gram15
private theorem box29715_9_gram1_checked : box29715_9_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram1_run box29715_9_gram1_left_eq box29715_9_gram1_right_eq box29715_9_gram2_checked box29715_9_gram15_checked

private def box29715_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_9_gram16_run0 : Option (Grid 12) := box29715_9_gram16_run0Rows.map Grid.ofRows
private theorem box29715_9_gram16_run0_eq : (box29715_9_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_9_gram16_run0 := by decide +kernel

private theorem box29715_9_gram16_run : box29715_9_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_9_gram16_run0 :=
  box29715_9_gram16_run0_eq

private def box29715_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram16_run0 0 0 1 2 (89150402626726) false).map Grid.toRows)
private def box29715_9_gram16_left : Option (Grid 12) := box29715_9_gram16_leftRows.map Grid.ofRows
private theorem box29715_9_gram16_left_eq : splitChild? row29715Orientation.signs box29715_9_gram16_run0 0 0 1 2 (89150402626726) false = box29715_9_gram16_left := by decide +kernel

private def box29715_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram16_run0 0 0 1 2 (89150402626726) true).map Grid.toRows)
private def box29715_9_gram16_right : Option (Grid 12) := box29715_9_gram16_rightRows.map Grid.ofRows
private theorem box29715_9_gram16_right_eq : splitChild? row29715Orientation.signs box29715_9_gram16_run0 0 0 1 2 (89150402626726) true = box29715_9_gram16_right := by decide +kernel

private theorem box29715_9_gram17_run : box29715_9_gram16_left.bind (run row29715Orientation.signs 0 0x0) = box29715_9_gram16_left :=
  run_from_zero row29715Orientation.signs 0 box29715_9_gram16_left

private def box29715_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram16_left 0 0 2 4 (-66551216772793) false).map Grid.toRows)
private def box29715_9_gram17_left : Option (Grid 12) := box29715_9_gram17_leftRows.map Grid.ofRows
private theorem box29715_9_gram17_left_eq : splitChild? row29715Orientation.signs box29715_9_gram16_left 0 0 2 4 (-66551216772793) false = box29715_9_gram17_left := by decide +kernel

private def box29715_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram16_left 0 0 2 4 (-66551216772793) true).map Grid.toRows)
private def box29715_9_gram17_right : Option (Grid 12) := box29715_9_gram17_rightRows.map Grid.ofRows
private theorem box29715_9_gram17_right_eq : splitChild? row29715Orientation.signs box29715_9_gram16_left 0 0 2 4 (-66551216772793) true = box29715_9_gram17_right := by decide +kernel

private def box29715_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram17_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_9_gram18_run0 : Option (Grid 12) := box29715_9_gram18_run0Rows.map Grid.ofRows
private theorem box29715_9_gram18_run0_eq : (box29715_9_gram17_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_9_gram18_run0 := by decide +kernel

private theorem box29715_9_gram18_run : box29715_9_gram17_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_9_gram18_run0 :=
  box29715_9_gram18_run0_eq

private def box29715_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram18_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
private def box29715_9_gram18_left : Option (Grid 12) := box29715_9_gram18_leftRows.map Grid.ofRows
private theorem box29715_9_gram18_left_eq : splitChild? row29715Orientation.signs box29715_9_gram18_run0 0 0 1 2 (56778060745488) false = box29715_9_gram18_left := by decide +kernel

private def box29715_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram18_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
private def box29715_9_gram18_right : Option (Grid 12) := box29715_9_gram18_rightRows.map Grid.ofRows
private theorem box29715_9_gram18_right_eq : splitChild? row29715Orientation.signs box29715_9_gram18_run0 0 0 1 2 (56778060745488) true = box29715_9_gram18_right := by decide +kernel

private def box29715_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram18_left.bind (run row29715Orientation.signs 4 0x52b6b26571825241))).map Grid.toRows)
private def box29715_9_gram19_run0 : Option (Grid 12) := box29715_9_gram19_run0Rows.map Grid.ofRows
private theorem box29715_9_gram19_run0_eq : (box29715_9_gram18_left.bind (run row29715Orientation.signs 4 0x52b6b26571825241)) = box29715_9_gram19_run0 := by decide +kernel

private theorem box29715_9_gram19_run : box29715_9_gram18_left.bind (run row29715Orientation.signs 4 0x52b6b26571825241) = box29715_9_gram19_run0 :=
  box29715_9_gram19_run0_eq

private def box29715_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram19_run0 0 0 2 4 (-87623965727065) false).map Grid.toRows)
private def box29715_9_gram19_left : Option (Grid 12) := box29715_9_gram19_leftRows.map Grid.ofRows
private theorem box29715_9_gram19_left_eq : splitChild? row29715Orientation.signs box29715_9_gram19_run0 0 0 2 4 (-87623965727065) false = box29715_9_gram19_left := by decide +kernel

private def box29715_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram19_run0 0 0 2 4 (-87623965727065) true).map Grid.toRows)
private def box29715_9_gram19_right : Option (Grid 12) := box29715_9_gram19_rightRows.map Grid.ofRows
private theorem box29715_9_gram19_right_eq : splitChild? row29715Orientation.signs box29715_9_gram19_run0 0 0 2 4 (-87623965727065) true = box29715_9_gram19_right := by decide +kernel

private def box29715_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram19_left.bind (run row29715Orientation.signs 20 0x514252b6b265b291b15252b6b265b291928152b6b26581747182b291928152b6b265817487427142))).map Grid.toRows)
private def box29715_9_gram20_run0 : Option (Grid 12) := box29715_9_gram20_run0Rows.map Grid.ofRows
private theorem box29715_9_gram20_run0_eq : (box29715_9_gram19_left.bind (run row29715Orientation.signs 20 0x514252b6b265b291b15252b6b265b291928152b6b26581747182b291928152b6b265817487427142)) = box29715_9_gram20_run0 := by decide +kernel

private theorem box29715_9_gram20_run : box29715_9_gram19_left.bind (run row29715Orientation.signs 20 0x514252b6b265b291b15252b6b265b291928152b6b26581747182b291928152b6b265817487427142) = box29715_9_gram20_run0 :=
  box29715_9_gram20_run0_eq

def box29715_9_gram20 : Tree 12 := .close 20 0x514252b6b265b291b15252b6b265b291928152b6b26581747182b291928152b6b265817487427142
private theorem box29715_9_gram20_checked : box29715_9_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box29715_9_gram20_run (by decide +kernel)

private def box29715_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram19_right.bind (run row29715Orientation.signs 10 0xb562b2919281b265817471b252b6b26571425241))).map Grid.toRows)
private def box29715_9_gram21_run0 : Option (Grid 12) := box29715_9_gram21_run0Rows.map Grid.ofRows
private theorem box29715_9_gram21_run0_eq : (box29715_9_gram19_right.bind (run row29715Orientation.signs 10 0xb562b2919281b265817471b252b6b26571425241)) = box29715_9_gram21_run0 := by decide +kernel

private theorem box29715_9_gram21_run : box29715_9_gram19_right.bind (run row29715Orientation.signs 10 0xb562b2919281b265817471b252b6b26571425241) = box29715_9_gram21_run0 :=
  box29715_9_gram21_run0_eq

def box29715_9_gram21 : Tree 12 := .close 10 0xb562b2919281b265817471b252b6b26571425241
private theorem box29715_9_gram21_checked : box29715_9_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram21_run (by decide +kernel)

def box29715_9_gram19 : Tree 12 := .split 4 0x52b6b26571825241 2 4 (-87623965727065) box29715_9_gram20 box29715_9_gram21
private theorem box29715_9_gram19_checked : box29715_9_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram19_run box29715_9_gram19_left_eq box29715_9_gram19_right_eq box29715_9_gram20_checked box29715_9_gram21_checked

private def box29715_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram18_right.bind (run row29715Orientation.signs 3 0x803263203210))).map Grid.toRows)
private def box29715_9_gram22_run0 : Option (Grid 12) := box29715_9_gram22_run0Rows.map Grid.ofRows
private theorem box29715_9_gram22_run0_eq : (box29715_9_gram18_right.bind (run row29715Orientation.signs 3 0x803263203210)) = box29715_9_gram22_run0 := by decide +kernel

private theorem box29715_9_gram22_run : box29715_9_gram18_right.bind (run row29715Orientation.signs 3 0x803263203210) = box29715_9_gram22_run0 :=
  box29715_9_gram22_run0_eq

private def box29715_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram22_run0 0 0 2 4 (-87623965727065) false).map Grid.toRows)
private def box29715_9_gram22_left : Option (Grid 12) := box29715_9_gram22_leftRows.map Grid.ofRows
private theorem box29715_9_gram22_left_eq : splitChild? row29715Orientation.signs box29715_9_gram22_run0 0 0 2 4 (-87623965727065) false = box29715_9_gram22_left := by decide +kernel

private def box29715_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram22_run0 0 0 2 4 (-87623965727065) true).map Grid.toRows)
private def box29715_9_gram22_right : Option (Grid 12) := box29715_9_gram22_rightRows.map Grid.ofRows
private theorem box29715_9_gram22_right_eq : splitChild? row29715Orientation.signs box29715_9_gram22_run0 0 0 2 4 (-87623965727065) true = box29715_9_gram22_right := by decide +kernel

private def box29715_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram22_left.bind (run row29715Orientation.signs 8 0x438273a55321a4707082874280425241))).map Grid.toRows)
private def box29715_9_gram23_run0 : Option (Grid 12) := box29715_9_gram23_run0Rows.map Grid.ofRows
private theorem box29715_9_gram23_run0_eq : (box29715_9_gram22_left.bind (run row29715Orientation.signs 8 0x438273a55321a4707082874280425241)) = box29715_9_gram23_run0 := by decide +kernel

private theorem box29715_9_gram23_run : box29715_9_gram22_left.bind (run row29715Orientation.signs 8 0x438273a55321a4707082874280425241) = box29715_9_gram23_run0 :=
  box29715_9_gram23_run0_eq

private def box29715_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram23_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box29715_9_gram23_left : Option (Grid 12) := box29715_9_gram23_leftRows.map Grid.ofRows
private theorem box29715_9_gram23_left_eq : splitChild? row29715Orientation.signs box29715_9_gram23_run0 0 0 1 2 (72964231686107) false = box29715_9_gram23_left := by decide +kernel

private def box29715_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram23_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box29715_9_gram23_right : Option (Grid 12) := box29715_9_gram23_rightRows.map Grid.ofRows
private theorem box29715_9_gram23_right_eq : splitChild? row29715Orientation.signs box29715_9_gram23_run0 0 0 1 2 (72964231686107) true = box29715_9_gram23_right := by decide +kernel

private def box29715_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram23_left.bind (run row29715Orientation.signs 24 0x32a773a5a274a453a253a5437543524343725321a47073a5a04373827082437273428042524183215321432140213210))).map Grid.toRows)
private def box29715_9_gram24_run0 : Option (Grid 12) := box29715_9_gram24_run0Rows.map Grid.ofRows
private theorem box29715_9_gram24_run0_eq : (box29715_9_gram23_left.bind (run row29715Orientation.signs 24 0x32a773a5a274a453a253a5437543524343725321a47073a5a04373827082437273428042524183215321432140213210)) = box29715_9_gram24_run0 := by decide +kernel

private theorem box29715_9_gram24_run : box29715_9_gram23_left.bind (run row29715Orientation.signs 24 0x32a773a5a274a453a253a5437543524343725321a47073a5a04373827082437273428042524183215321432140213210) = box29715_9_gram24_run0 :=
  box29715_9_gram24_run0_eq

def box29715_9_gram24 : Tree 12 := .close 24 0x32a773a5a274a453a253a5437543524343725321a47073a5a04373827082437273428042524183215321432140213210
private theorem box29715_9_gram24_checked : box29715_9_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box29715_9_gram24_run (by decide +kernel)

private def box29715_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram23_right.bind (run row29715Orientation.signs 12 0x705475a37543504373824372734283215321432150213210))).map Grid.toRows)
private def box29715_9_gram25_run0 : Option (Grid 12) := box29715_9_gram25_run0Rows.map Grid.ofRows
private theorem box29715_9_gram25_run0_eq : (box29715_9_gram23_right.bind (run row29715Orientation.signs 12 0x705475a37543504373824372734283215321432150213210)) = box29715_9_gram25_run0 := by decide +kernel

private theorem box29715_9_gram25_run : box29715_9_gram23_right.bind (run row29715Orientation.signs 12 0x705475a37543504373824372734283215321432150213210) = box29715_9_gram25_run0 :=
  box29715_9_gram25_run0_eq

def box29715_9_gram25 : Tree 12 := .close 12 0x705475a37543504373824372734283215321432150213210
private theorem box29715_9_gram25_checked : box29715_9_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram25_run (by decide +kernel)

def box29715_9_gram23 : Tree 12 := .split 8 0x438273a55321a4707082874280425241 1 2 (72964231686107) box29715_9_gram24 box29715_9_gram25
private theorem box29715_9_gram23_checked : box29715_9_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram23_run box29715_9_gram23_left_eq box29715_9_gram23_right_eq box29715_9_gram24_checked box29715_9_gram25_checked

private def box29715_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram22_right.bind (run row29715Orientation.signs 24 0x52b683968672763263ba73a5b265a672b321532152b6b265a253532152b6b265764252b6b26576848742634252414321))).map Grid.toRows)
private def box29715_9_gram26_run0 : Option (Grid 12) := box29715_9_gram26_run0Rows.map Grid.ofRows
private theorem box29715_9_gram26_run0_eq : (box29715_9_gram22_right.bind (run row29715Orientation.signs 24 0x52b683968672763263ba73a5b265a672b321532152b6b265a253532152b6b265764252b6b26576848742634252414321)) = box29715_9_gram26_run0 := by decide +kernel

private theorem box29715_9_gram26_run : box29715_9_gram22_right.bind (run row29715Orientation.signs 24 0x52b683968672763263ba73a5b265a672b321532152b6b265a253532152b6b265764252b6b26576848742634252414321) = box29715_9_gram26_run0 :=
  box29715_9_gram26_run0_eq

private def box29715_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram26_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box29715_9_gram26_left : Option (Grid 12) := box29715_9_gram26_leftRows.map Grid.ofRows
private theorem box29715_9_gram26_left_eq : splitChild? row29715Orientation.signs box29715_9_gram26_run0 0 0 1 2 (72964231686107) false = box29715_9_gram26_left := by decide +kernel

private def box29715_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_9_gram26_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box29715_9_gram26_right : Option (Grid 12) := box29715_9_gram26_rightRows.map Grid.ofRows
private theorem box29715_9_gram26_right_eq : splitChild? row29715Orientation.signs box29715_9_gram26_run0 0 0 1 2 (72964231686107) true = box29715_9_gram26_right := by decide +kernel

private def box29715_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram26_left.bind (run row29715Orientation.signs 19 0x91866185857481748754715475a38543754371b2738286727162615276328532532143213210))).map Grid.toRows)
private def box29715_9_gram27_run0 : Option (Grid 12) := box29715_9_gram27_run0Rows.map Grid.ofRows
private theorem box29715_9_gram27_run0_eq : (box29715_9_gram26_left.bind (run row29715Orientation.signs 19 0x91866185857481748754715475a38543754371b2738286727162615276328532532143213210)) = box29715_9_gram27_run0 := by decide +kernel

private theorem box29715_9_gram27_run : box29715_9_gram26_left.bind (run row29715Orientation.signs 19 0x91866185857481748754715475a38543754371b2738286727162615276328532532143213210) = box29715_9_gram27_run0 :=
  box29715_9_gram27_run0_eq

def box29715_9_gram27 : Tree 12 := .close 19 0x91866185857481748754715475a38543754371b2738286727162615276328532532143213210
private theorem box29715_9_gram27_checked : box29715_9_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box29715_9_gram27_run (by decide +kernel)

private def box29715_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3504373827082437280325321502140213210))).map Grid.toRows)
private def box29715_9_gram28_run0 : Option (Grid 12) := box29715_9_gram28_run0Rows.map Grid.ofRows
private theorem box29715_9_gram28_run0_eq : (box29715_9_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3504373827082437280325321502140213210)) = box29715_9_gram28_run0 := by decide +kernel

private theorem box29715_9_gram28_run : box29715_9_gram26_right.bind (run row29715Orientation.signs 11 0x705475a3504373827082437280325321502140213210) = box29715_9_gram28_run0 :=
  box29715_9_gram28_run0_eq

def box29715_9_gram28 : Tree 12 := .close 11 0x705475a3504373827082437280325321502140213210
private theorem box29715_9_gram28_checked : box29715_9_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram28_run (by decide +kernel)

def box29715_9_gram26 : Tree 12 := .split 24 0x52b683968672763263ba73a5b265a672b321532152b6b265a253532152b6b265764252b6b26576848742634252414321 1 2 (72964231686107) box29715_9_gram27 box29715_9_gram28
private theorem box29715_9_gram26_checked : box29715_9_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box29715_9_gram26_run box29715_9_gram26_left_eq box29715_9_gram26_right_eq box29715_9_gram27_checked box29715_9_gram28_checked

def box29715_9_gram22 : Tree 12 := .split 3 0x803263203210 2 4 (-87623965727065) box29715_9_gram23 box29715_9_gram26
private theorem box29715_9_gram22_checked : box29715_9_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box29715_9_gram22_run box29715_9_gram22_left_eq box29715_9_gram22_right_eq box29715_9_gram23_checked box29715_9_gram26_checked

def box29715_9_gram18 : Tree 12 := .split 1 0x8742 1 2 (56778060745488) box29715_9_gram19 box29715_9_gram22
private theorem box29715_9_gram18_checked : box29715_9_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram18_run box29715_9_gram18_left_eq box29715_9_gram18_right_eq box29715_9_gram19_checked box29715_9_gram22_checked

private def box29715_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742))).map Grid.toRows)
private def box29715_9_gram29_run0 : Option (Grid 12) := box29715_9_gram29_run0Rows.map Grid.ofRows
private theorem box29715_9_gram29_run0_eq : (box29715_9_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742)) = box29715_9_gram29_run0 := by decide +kernel

private theorem box29715_9_gram29_run : box29715_9_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742) = box29715_9_gram29_run0 :=
  box29715_9_gram29_run0_eq

def box29715_9_gram29 : Tree 12 := .close 3 0x874242878742
private theorem box29715_9_gram29_checked : box29715_9_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram29_run (by decide +kernel)

def box29715_9_gram17 : Tree 12 := .split 0 0x0 2 4 (-66551216772793) box29715_9_gram18 box29715_9_gram29
private theorem box29715_9_gram17_checked : box29715_9_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_9_gram17_run box29715_9_gram17_left_eq box29715_9_gram17_right_eq box29715_9_gram18_checked box29715_9_gram29_checked

private def box29715_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_9_gram16_right.bind (run row29715Orientation.signs 23 0x5174715475a373827132832153212130321052b673a5b2937382b321832153212130321052b6b293928121303210))).map Grid.toRows)
private def box29715_9_gram30_run0 : Option (Grid 12) := box29715_9_gram30_run0Rows.map Grid.ofRows
private theorem box29715_9_gram30_run0_eq : (box29715_9_gram16_right.bind (run row29715Orientation.signs 23 0x5174715475a373827132832153212130321052b673a5b2937382b321832153212130321052b6b293928121303210)) = box29715_9_gram30_run0 := by decide +kernel

private theorem box29715_9_gram30_run : box29715_9_gram16_right.bind (run row29715Orientation.signs 23 0x5174715475a373827132832153212130321052b673a5b2937382b321832153212130321052b6b293928121303210) = box29715_9_gram30_run0 :=
  box29715_9_gram30_run0_eq

def box29715_9_gram30 : Tree 12 := .close 23 0x5174715475a373827132832153212130321052b673a5b2937382b321832153212130321052b6b293928121303210
private theorem box29715_9_gram30_checked : box29715_9_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_9_gram30_run (by decide +kernel)

def box29715_9_gram16 : Tree 12 := .split 1 0x8742 1 2 (89150402626726) box29715_9_gram17 box29715_9_gram30
private theorem box29715_9_gram16_checked : box29715_9_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_9_gram16_run box29715_9_gram16_left_eq box29715_9_gram16_right_eq box29715_9_gram17_checked box29715_9_gram30_checked

def box29715_9_gram0 : Tree 12 := .split 5 0x213032104391948673a5 2 4 (-108696714681336) box29715_9_gram1 box29715_9_gram16
private theorem box29715_9_gram0_checked : box29715_9_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_9_start = true :=
  Tree.checkToFrom_split_eq box29715_9_gram0_run box29715_9_gram0_left_eq box29715_9_gram0_right_eq box29715_9_gram1_checked box29715_9_gram16_checked

def box29715_9 : CoherenceTree 12 := .box box29715_9_gram0

theorem box29715_9_checked : box29715_9.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29715_9_gram0)
    box29715_9_start_eq box29715_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
