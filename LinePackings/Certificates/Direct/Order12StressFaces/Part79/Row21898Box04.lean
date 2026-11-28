module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21898_4_start : Option (Grid 12) := box21898_4_startRows.map Grid.ofRows
private theorem box21898_4_start_eq : (some (angleStart row21898Pattern row21898Cuts (205265626766245, 205635062673177))) = box21898_4_start := by decide +kernel

private def box21898_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_start.bind (run row21898Orientation.signs 22 0x5371213032107385b375b1752153b7815371213032102153213032107385215321303210ba85857173512130))).map Grid.toRows)
private def box21898_4_gram0_run0 : Option (Grid 12) := box21898_4_gram0_run0Rows.map Grid.ofRows
private theorem box21898_4_gram0_run0_eq : (box21898_4_start.bind (run row21898Orientation.signs 22 0x5371213032107385b375b1752153b7815371213032102153213032107385215321303210ba85857173512130)) = box21898_4_gram0_run0 := by decide +kernel

private theorem box21898_4_gram0_run : box21898_4_start.bind (run row21898Orientation.signs 22 0x5371213032107385b375b1752153b7815371213032102153213032107385215321303210ba85857173512130) = box21898_4_gram0_run0 :=
  box21898_4_gram0_run0_eq

private def box21898_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram0_run0 0 0 2 4 (-100105579394897) false).map Grid.toRows)
private def box21898_4_gram0_left : Option (Grid 12) := box21898_4_gram0_leftRows.map Grid.ofRows
private theorem box21898_4_gram0_left_eq : splitChild? row21898Orientation.signs box21898_4_gram0_run0 0 0 2 4 (-100105579394897) false = box21898_4_gram0_left := by decide +kernel

private def box21898_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram0_run0 0 0 2 4 (-100105579394897) true).map Grid.toRows)
private def box21898_4_gram0_right : Option (Grid 12) := box21898_4_gram0_rightRows.map Grid.ofRows
private theorem box21898_4_gram0_right_eq : splitChild? row21898Orientation.signs box21898_4_gram0_run0 0 0 2 4 (-100105579394897) true = box21898_4_gram0_right := by decide +kernel

private def box21898_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram0_left.bind (run row21898Orientation.signs 16 0x2153b4813210215384a22130321021538271543121303210215343a221303210))).map Grid.toRows)
private def box21898_4_gram1_run0 : Option (Grid 12) := box21898_4_gram1_run0Rows.map Grid.ofRows
private theorem box21898_4_gram1_run0_eq : (box21898_4_gram0_left.bind (run row21898Orientation.signs 16 0x2153b4813210215384a22130321021538271543121303210215343a221303210)) = box21898_4_gram1_run0 := by decide +kernel

private theorem box21898_4_gram1_run : box21898_4_gram0_left.bind (run row21898Orientation.signs 16 0x2153b4813210215384a22130321021538271543121303210215343a221303210) = box21898_4_gram1_run0 :=
  box21898_4_gram1_run0_eq

private def box21898_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram1_run0 0 0 2 4 (-136850375031915) false).map Grid.toRows)
private def box21898_4_gram1_left : Option (Grid 12) := box21898_4_gram1_leftRows.map Grid.ofRows
private theorem box21898_4_gram1_left_eq : splitChild? row21898Orientation.signs box21898_4_gram1_run0 0 0 2 4 (-136850375031915) false = box21898_4_gram1_left := by decide +kernel

private def box21898_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram1_run0 0 0 2 4 (-136850375031915) true).map Grid.toRows)
private def box21898_4_gram1_right : Option (Grid 12) := box21898_4_gram1_rightRows.map Grid.ofRows
private theorem box21898_4_gram1_right_eq : splitChild? row21898Orientation.signs box21898_4_gram1_run0 0 0 2 4 (-136850375031915) true = box21898_4_gram1_right := by decide +kernel

private def box21898_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram1_left.bind (run row21898Orientation.signs 2 0x10a3a142))).map Grid.toRows)
private def box21898_4_gram2_run0 : Option (Grid 12) := box21898_4_gram2_run0Rows.map Grid.ofRows
private theorem box21898_4_gram2_run0_eq : (box21898_4_gram1_left.bind (run row21898Orientation.signs 2 0x10a3a142)) = box21898_4_gram2_run0 := by decide +kernel

private theorem box21898_4_gram2_run : box21898_4_gram1_left.bind (run row21898Orientation.signs 2 0x10a3a142) = box21898_4_gram2_run0 :=
  box21898_4_gram2_run0_eq

def box21898_4_gram2 : Tree 12 := .close 2 0x10a3a142
private theorem box21898_4_gram2_checked : box21898_4_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_4_gram2_run (by decide +kernel)

private def box21898_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram1_right.bind (run row21898Orientation.signs 9 0x63b9b674b4a55432435165a3637276425432))).map Grid.toRows)
private def box21898_4_gram3_run0 : Option (Grid 12) := box21898_4_gram3_run0Rows.map Grid.ofRows
private theorem box21898_4_gram3_run0_eq : (box21898_4_gram1_right.bind (run row21898Orientation.signs 9 0x63b9b674b4a55432435165a3637276425432)) = box21898_4_gram3_run0 := by decide +kernel

private theorem box21898_4_gram3_run : box21898_4_gram1_right.bind (run row21898Orientation.signs 9 0x63b9b674b4a55432435165a3637276425432) = box21898_4_gram3_run0 :=
  box21898_4_gram3_run0_eq

private def box21898_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram3_run0 0 0 1 2 (79704889992354) false).map Grid.toRows)
private def box21898_4_gram3_left : Option (Grid 12) := box21898_4_gram3_leftRows.map Grid.ofRows
private theorem box21898_4_gram3_left_eq : splitChild? row21898Orientation.signs box21898_4_gram3_run0 0 0 1 2 (79704889992354) false = box21898_4_gram3_left := by decide +kernel

private def box21898_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram3_run0 0 0 1 2 (79704889992354) true).map Grid.toRows)
private def box21898_4_gram3_right : Option (Grid 12) := box21898_4_gram3_rightRows.map Grid.ofRows
private theorem box21898_4_gram3_right_eq : splitChild? row21898Orientation.signs box21898_4_gram3_run0 0 0 1 2 (79704889992354) true = box21898_4_gram3_right := by decide +kernel

private def box21898_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram3_left.bind (run row21898Orientation.signs 11 0x63b9b6a5b375a674765363727362a732653232515321))).map Grid.toRows)
private def box21898_4_gram4_run0 : Option (Grid 12) := box21898_4_gram4_run0Rows.map Grid.ofRows
private theorem box21898_4_gram4_run0_eq : (box21898_4_gram3_left.bind (run row21898Orientation.signs 11 0x63b9b6a5b375a674765363727362a732653232515321)) = box21898_4_gram4_run0 := by decide +kernel

private theorem box21898_4_gram4_run : box21898_4_gram3_left.bind (run row21898Orientation.signs 11 0x63b9b6a5b375a674765363727362a732653232515321) = box21898_4_gram4_run0 :=
  box21898_4_gram4_run0_eq

def box21898_4_gram4 : Tree 12 := .close 11 0x63b9b6a5b375a674765363727362a732653232515321
private theorem box21898_4_gram4_checked : box21898_4_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21898_4_gram4_run (by decide +kernel)

private def box21898_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram3_right.bind (run row21898Orientation.signs 3 0x436243213210))).map Grid.toRows)
private def box21898_4_gram5_run0 : Option (Grid 12) := box21898_4_gram5_run0Rows.map Grid.ofRows
private theorem box21898_4_gram5_run0_eq : (box21898_4_gram3_right.bind (run row21898Orientation.signs 3 0x436243213210)) = box21898_4_gram5_run0 := by decide +kernel

private theorem box21898_4_gram5_run : box21898_4_gram3_right.bind (run row21898Orientation.signs 3 0x436243213210) = box21898_4_gram5_run0 :=
  box21898_4_gram5_run0_eq

def box21898_4_gram5 : Tree 12 := .close 3 0x436243213210
private theorem box21898_4_gram5_checked : box21898_4_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box21898_4_gram5_run (by decide +kernel)

def box21898_4_gram3 : Tree 12 := .split 9 0x63b9b674b4a55432435165a3637276425432 1 2 (79704889992354) box21898_4_gram4 box21898_4_gram5
private theorem box21898_4_gram3_checked : box21898_4_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box21898_4_gram3_run box21898_4_gram3_left_eq box21898_4_gram3_right_eq box21898_4_gram4_checked box21898_4_gram5_checked

def box21898_4_gram1 : Tree 12 := .split 16 0x2153b4813210215384a22130321021538271543121303210215343a221303210 2 4 (-136850375031915) box21898_4_gram2 box21898_4_gram3
private theorem box21898_4_gram1_checked : box21898_4_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_4_gram1_run box21898_4_gram1_left_eq box21898_4_gram1_right_eq box21898_4_gram2_checked box21898_4_gram3_checked

private def box21898_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram0_right.bind (run row21898Orientation.signs 2 0x21533210))).map Grid.toRows)
private def box21898_4_gram6_run0 : Option (Grid 12) := box21898_4_gram6_run0Rows.map Grid.ofRows
private theorem box21898_4_gram6_run0_eq : (box21898_4_gram0_right.bind (run row21898Orientation.signs 2 0x21533210)) = box21898_4_gram6_run0 := by decide +kernel

private theorem box21898_4_gram6_run : box21898_4_gram0_right.bind (run row21898Orientation.signs 2 0x21533210) = box21898_4_gram6_run0 :=
  box21898_4_gram6_run0_eq

private def box21898_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram6_run0 0 0 2 4 (-59005259661404) false).map Grid.toRows)
private def box21898_4_gram6_left : Option (Grid 12) := box21898_4_gram6_leftRows.map Grid.ofRows
private theorem box21898_4_gram6_left_eq : splitChild? row21898Orientation.signs box21898_4_gram6_run0 0 0 2 4 (-59005259661404) false = box21898_4_gram6_left := by decide +kernel

private def box21898_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram6_run0 0 0 2 4 (-59005259661404) true).map Grid.toRows)
private def box21898_4_gram6_right : Option (Grid 12) := box21898_4_gram6_rightRows.map Grid.ofRows
private theorem box21898_4_gram6_right_eq : splitChild? row21898Orientation.signs box21898_4_gram6_run0 0 0 2 4 (-59005259661404) true = box21898_4_gram6_right := by decide +kernel

private def box21898_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram6_left.bind (run row21898Orientation.signs 2 0x43a27642))).map Grid.toRows)
private def box21898_4_gram7_run0 : Option (Grid 12) := box21898_4_gram7_run0Rows.map Grid.ofRows
private theorem box21898_4_gram7_run0_eq : (box21898_4_gram6_left.bind (run row21898Orientation.signs 2 0x43a27642)) = box21898_4_gram7_run0 := by decide +kernel

private theorem box21898_4_gram7_run : box21898_4_gram6_left.bind (run row21898Orientation.signs 2 0x43a27642) = box21898_4_gram7_run0 :=
  box21898_4_gram7_run0_eq

private def box21898_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram7_run0 0 0 1 2 (79704889992354) false).map Grid.toRows)
private def box21898_4_gram7_left : Option (Grid 12) := box21898_4_gram7_leftRows.map Grid.ofRows
private theorem box21898_4_gram7_left_eq : splitChild? row21898Orientation.signs box21898_4_gram7_run0 0 0 1 2 (79704889992354) false = box21898_4_gram7_left := by decide +kernel

private def box21898_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_4_gram7_run0 0 0 1 2 (79704889992354) true).map Grid.toRows)
private def box21898_4_gram7_right : Option (Grid 12) := box21898_4_gram7_rightRows.map Grid.ofRows
private theorem box21898_4_gram7_right_eq : splitChild? row21898Orientation.signs box21898_4_gram7_run0 0 0 1 2 (79704889992354) true = box21898_4_gram7_right := by decide +kernel

private def box21898_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram7_left.bind (run row21898Orientation.signs 32 0x42a3426363a243a2a3624362321063b9a3b8a2b5b674b283215363a2b352b7818271b2515321b49094603210b4a5b1a5b47554a3b2832153b052a142a132b2718271b2513251405154315421532143215021))).map Grid.toRows)
private def box21898_4_gram8_run0 : Option (Grid 12) := box21898_4_gram8_run0Rows.map Grid.ofRows
private theorem box21898_4_gram8_run0_eq : (box21898_4_gram7_left.bind (run row21898Orientation.signs 32 0x42a3426363a243a2a3624362321063b9a3b8a2b5b674b283215363a2b352b7818271b2515321b49094603210b4a5b1a5b47554a3b2832153b052a142a132b2718271b2513251405154315421532143215021)) = box21898_4_gram8_run0 := by decide +kernel

private def box21898_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram8_run0.bind (run row21898Orientation.signs 9 0x42a3426363a243a2a3624362321063b9a3b8))).map Grid.toRows)
private def box21898_4_gram8_run32 : Option (Grid 12) := box21898_4_gram8_run32Rows.map Grid.ofRows
private theorem box21898_4_gram8_run32_eq : (box21898_4_gram8_run0.bind (run row21898Orientation.signs 9 0x42a3426363a243a2a3624362321063b9a3b8)) = box21898_4_gram8_run32 := by decide +kernel

private theorem box21898_4_gram8_run : box21898_4_gram7_left.bind (run row21898Orientation.signs 41 0x42a3426363a243a2a3624362321063b9a3b8a2b5b674b283215363a2b352b7818271b2515321b49094603210b4a5b1a5b47554a3b2832153b052a142a132b2718271b2513251405154315421532143215021) = box21898_4_gram8_run32 :=
  run_from_eq row21898Orientation.signs 32 9 0x42a3426363a243a2a3624362321063b9a3b8a2b5b674b283215363a2b352b7818271b2515321b49094603210b4a5b1a5b47554a3b2832153b052a142a132b2718271b2513251405154315421532143215021 box21898_4_gram8_run0_eq (box21898_4_gram8_run32_eq)

def box21898_4_gram8 : Tree 12 := .close 41 0x42a3426363a243a2a3624362321063b9a3b8a2b5b674b283215363a2b352b7818271b2515321b49094603210b4a5b1a5b47554a3b2832153b052a142a132b2718271b2513251405154315421532143215021
private theorem box21898_4_gram8_checked : box21898_4_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box21898_4_gram8_run (by decide +kernel)

private def box21898_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram7_right.bind (run row21898Orientation.signs 32 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a73275325432a132813270325371b251a051542173214321b02121303210a3b8b1a5b375b17571a482a3b283b352b052a7327532a1328271b2517321502121303210))).map Grid.toRows)
private def box21898_4_gram9_run0 : Option (Grid 12) := box21898_4_gram9_run0Rows.map Grid.ofRows
private theorem box21898_4_gram9_run0_eq : (box21898_4_gram7_right.bind (run row21898Orientation.signs 32 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a73275325432a132813270325371b251a051542173214321b02121303210a3b8b1a5b375b17571a482a3b283b352b052a7327532a1328271b2517321502121303210)) = box21898_4_gram9_run0 := by decide +kernel

private def box21898_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram9_run0.bind (run row21898Orientation.signs 32 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a732))).map Grid.toRows)
private def box21898_4_gram9_run32 : Option (Grid 12) := box21898_4_gram9_run32Rows.map Grid.ofRows
private theorem box21898_4_gram9_run32_eq : (box21898_4_gram9_run0.bind (run row21898Orientation.signs 32 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a732)) = box21898_4_gram9_run32 := by decide +kernel

private def box21898_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram9_run32.bind (run row21898Orientation.signs 7 0xa0b9b0a9a9b8a0b6b0a6b096b674))).map Grid.toRows)
private def box21898_4_gram9_run64 : Option (Grid 12) := box21898_4_gram9_run64Rows.map Grid.ofRows
private theorem box21898_4_gram9_run64_eq : (box21898_4_gram9_run32.bind (run row21898Orientation.signs 7 0xa0b9b0a9a9b8a0b6b0a6b096b674)) = box21898_4_gram9_run64 := by decide +kernel

private theorem box21898_4_gram9_run : box21898_4_gram7_right.bind (run row21898Orientation.signs 71 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a73275325432a132813270325371b251a051542173214321b02121303210a3b8b1a5b375b17571a482a3b283b352b052a7327532a1328271b2517321502121303210) = box21898_4_gram9_run64 :=
  run_from_eq row21898Orientation.signs 32 39 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a73275325432a132813270325371b251a051542173214321b02121303210a3b8b1a5b375b17571a482a3b283b352b052a7327532a1328271b2517321502121303210 box21898_4_gram9_run0_eq (run_from_eq row21898Orientation.signs 32 7 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a732 box21898_4_gram9_run32_eq (box21898_4_gram9_run64_eq))

def box21898_4_gram9 : Tree 12 := .close 71 0xa0b9b0a9a9b8a0b6b0a6b096b674a67498a36072a7327032b781a0517321b0215021b690b490a960946021303210a9b8a3b8b7a8a2b5b4a5b1a5b375b175a674b693b28363726072b352b052a73275325432a132813270325371b251a051542173214321b02121303210a3b8b1a5b375b17571a482a3b283b352b052a7327532a1328271b2517321502121303210
private theorem box21898_4_gram9_checked : box21898_4_gram9.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box21898_4_gram9_run (by decide +kernel)

def box21898_4_gram7 : Tree 12 := .split 2 0x43a27642 1 2 (79704889992354) box21898_4_gram8 box21898_4_gram9
private theorem box21898_4_gram7_checked : box21898_4_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box21898_4_gram7_run box21898_4_gram7_left_eq box21898_4_gram7_right_eq box21898_4_gram8_checked box21898_4_gram9_checked

private def box21898_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_4_gram6_right.bind (run row21898Orientation.signs 2 0x42767642))).map Grid.toRows)
private def box21898_4_gram10_run0 : Option (Grid 12) := box21898_4_gram10_run0Rows.map Grid.ofRows
private theorem box21898_4_gram10_run0_eq : (box21898_4_gram6_right.bind (run row21898Orientation.signs 2 0x42767642)) = box21898_4_gram10_run0 := by decide +kernel

private theorem box21898_4_gram10_run : box21898_4_gram6_right.bind (run row21898Orientation.signs 2 0x42767642) = box21898_4_gram10_run0 :=
  box21898_4_gram10_run0_eq

def box21898_4_gram10 : Tree 12 := .close 2 0x42767642
private theorem box21898_4_gram10_checked : box21898_4_gram10.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21898_4_gram10_run (by decide +kernel)

def box21898_4_gram6 : Tree 12 := .split 2 0x21533210 2 4 (-59005259661404) box21898_4_gram7 box21898_4_gram10
private theorem box21898_4_gram6_checked : box21898_4_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_4_gram6_run box21898_4_gram6_left_eq box21898_4_gram6_right_eq box21898_4_gram7_checked box21898_4_gram10_checked

def box21898_4_gram0 : Tree 12 := .split 22 0x5371213032107385b375b1752153b7815371213032102153213032107385215321303210ba85857173512130 2 4 (-100105579394897) box21898_4_gram1 box21898_4_gram6
private theorem box21898_4_gram0_checked : box21898_4_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_4_start = true :=
  Tree.checkToFrom_split_eq box21898_4_gram0_run box21898_4_gram0_left_eq box21898_4_gram0_right_eq box21898_4_gram1_checked box21898_4_gram6_checked

def box21898_4 : CoherenceTree 12 := .box box21898_4_gram0

theorem box21898_4_checked : box21898_4.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21898_4_gram0)
    box21898_4_start_eq box21898_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
