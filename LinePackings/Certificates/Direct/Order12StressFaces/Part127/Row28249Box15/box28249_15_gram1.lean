module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box15.Bounds

/-! # Gram checks for row 28249 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28249_15_gram1_run : box28249_15_gram0_left.bind (run row28249Orientation.signs 0 0x0) = box28249_15_gram0_left :=
  run_from_zero row28249Orientation.signs 0 box28249_15_gram0_left

private def box28249_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram0_left 0 0 0 7 (82338199613548) false).map Grid.toRows)
private def box28249_15_gram1_left : Option (Grid 12) := box28249_15_gram1_leftRows.map Grid.ofRows
private theorem box28249_15_gram1_left_eq : splitChild? row28249Orientation.signs box28249_15_gram0_left 0 0 0 7 (82338199613548) false = box28249_15_gram1_left := by decide +kernel

private def box28249_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram0_left 0 0 0 7 (82338199613548) true).map Grid.toRows)
private def box28249_15_gram1_right : Option (Grid 12) := box28249_15_gram1_rightRows.map Grid.ofRows
private theorem box28249_15_gram1_right_eq : splitChild? row28249Orientation.signs box28249_15_gram0_left 0 0 0 7 (82338199613548) true = box28249_15_gram1_right := by decide +kernel

private def box28249_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram1_left.bind (run row28249Orientation.signs 8 0xa091a953714087937193957397407340))).map Grid.toRows)
private def box28249_15_gram2_run0 : Option (Grid 12) := box28249_15_gram2_run0Rows.map Grid.ofRows
private theorem box28249_15_gram2_run0_eq : (box28249_15_gram1_left.bind (run row28249Orientation.signs 8 0xa091a953714087937193957397407340)) = box28249_15_gram2_run0 := by decide +kernel

private theorem box28249_15_gram2_run : box28249_15_gram1_left.bind (run row28249Orientation.signs 8 0xa091a953714087937193957397407340) = box28249_15_gram2_run0 :=
  box28249_15_gram2_run0_eq

private def box28249_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram2_run0 0 0 0 10 (-126146146931230) false).map Grid.toRows)
private def box28249_15_gram2_left : Option (Grid 12) := box28249_15_gram2_leftRows.map Grid.ofRows
private theorem box28249_15_gram2_left_eq : splitChild? row28249Orientation.signs box28249_15_gram2_run0 0 0 0 10 (-126146146931230) false = box28249_15_gram2_left := by decide +kernel

private def box28249_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram2_run0 0 0 0 10 (-126146146931230) true).map Grid.toRows)
private def box28249_15_gram2_right : Option (Grid 12) := box28249_15_gram2_rightRows.map Grid.ofRows
private theorem box28249_15_gram2_right_eq : splitChild? row28249Orientation.signs box28249_15_gram2_run0 0 0 0 10 (-126146146931230) true = box28249_15_gram2_right := by decide +kernel

private def box28249_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram2_left.bind (run row28249Orientation.signs 13 0xa84184a0a190a47070a880a7a491a091a971a93187a0a190a370))).map Grid.toRows)
private def box28249_15_gram3_run0 : Option (Grid 12) := box28249_15_gram3_run0Rows.map Grid.ofRows
private theorem box28249_15_gram3_run0_eq : (box28249_15_gram2_left.bind (run row28249Orientation.signs 13 0xa84184a0a190a47070a880a7a491a091a971a93187a0a190a370)) = box28249_15_gram3_run0 := by decide +kernel

private theorem box28249_15_gram3_run : box28249_15_gram2_left.bind (run row28249Orientation.signs 13 0xa84184a0a190a47070a880a7a491a091a971a93187a0a190a370) = box28249_15_gram3_run0 :=
  box28249_15_gram3_run0_eq

def box28249_15_gram3 : Tree 12 := .close 13 0xa84184a0a190a47070a880a7a491a091a971a93187a0a190a370
private theorem box28249_15_gram3_checked : box28249_15_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram3_run (by decide +kernel)

private def box28249_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram2_right.bind (run row28249Orientation.signs 8 0x40a880a78793a47073a8a490a390a970))).map Grid.toRows)
private def box28249_15_gram4_run0 : Option (Grid 12) := box28249_15_gram4_run0Rows.map Grid.ofRows
private theorem box28249_15_gram4_run0_eq : (box28249_15_gram2_right.bind (run row28249Orientation.signs 8 0x40a880a78793a47073a8a490a390a970)) = box28249_15_gram4_run0 := by decide +kernel

private theorem box28249_15_gram4_run : box28249_15_gram2_right.bind (run row28249Orientation.signs 8 0x40a880a78793a47073a8a490a390a970) = box28249_15_gram4_run0 :=
  box28249_15_gram4_run0_eq

def box28249_15_gram4 : Tree 12 := .close 8 0x40a880a78793a47073a8a490a390a970
private theorem box28249_15_gram4_checked : box28249_15_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram4_run (by decide +kernel)

def box28249_15_gram2 : Tree 12 := .split 8 0xa091a953714087937193957397407340 0 10 (-126146146931230) box28249_15_gram3 box28249_15_gram4
private theorem box28249_15_gram2_checked : box28249_15_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram2_run box28249_15_gram2_left_eq box28249_15_gram2_right_eq box28249_15_gram3_checked box28249_15_gram4_checked

private def box28249_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram1_right.bind (run row28249Orientation.signs 1 0x7032))).map Grid.toRows)
private def box28249_15_gram5_run0 : Option (Grid 12) := box28249_15_gram5_run0Rows.map Grid.ofRows
private theorem box28249_15_gram5_run0_eq : (box28249_15_gram1_right.bind (run row28249Orientation.signs 1 0x7032)) = box28249_15_gram5_run0 := by decide +kernel

private theorem box28249_15_gram5_run : box28249_15_gram1_right.bind (run row28249Orientation.signs 1 0x7032) = box28249_15_gram5_run0 :=
  box28249_15_gram5_run0_eq

private def box28249_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram5_run0 0 0 0 10 (-126893314189144) false).map Grid.toRows)
private def box28249_15_gram5_left : Option (Grid 12) := box28249_15_gram5_leftRows.map Grid.ofRows
private theorem box28249_15_gram5_left_eq : splitChild? row28249Orientation.signs box28249_15_gram5_run0 0 0 0 10 (-126893314189144) false = box28249_15_gram5_left := by decide +kernel

private def box28249_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram5_run0 0 0 0 10 (-126893314189144) true).map Grid.toRows)
private def box28249_15_gram5_right : Option (Grid 12) := box28249_15_gram5_rightRows.map Grid.ofRows
private theorem box28249_15_gram5_right_eq : splitChild? row28249Orientation.signs box28249_15_gram5_run0 0 0 0 10 (-126893314189144) true = box28249_15_gram5_right := by decide +kernel

private def box28249_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_15_gram6_run0 : Option (Grid 12) := box28249_15_gram6_run0Rows.map Grid.ofRows
private theorem box28249_15_gram6_run0_eq : (box28249_15_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_15_gram6_run0 := by decide +kernel

private theorem box28249_15_gram6_run : box28249_15_gram5_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_15_gram6_run0 :=
  box28249_15_gram6_run0_eq

private def box28249_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram6_run0 0 0 0 7 (107869503166416) false).map Grid.toRows)
private def box28249_15_gram6_left : Option (Grid 12) := box28249_15_gram6_leftRows.map Grid.ofRows
private theorem box28249_15_gram6_left_eq : splitChild? row28249Orientation.signs box28249_15_gram6_run0 0 0 0 7 (107869503166416) false = box28249_15_gram6_left := by decide +kernel

private def box28249_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram6_run0 0 0 0 7 (107869503166416) true).map Grid.toRows)
private def box28249_15_gram6_right : Option (Grid 12) := box28249_15_gram6_rightRows.map Grid.ofRows
private theorem box28249_15_gram6_right_eq : splitChild? row28249Orientation.signs box28249_15_gram6_run0 0 0 0 7 (107869503166416) true = box28249_15_gram6_right := by decide +kernel

private def box28249_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram6_left.bind (run row28249Orientation.signs 14 0xa0878074879384939873807387a1a09187a0a1907190a97097407340))).map Grid.toRows)
private def box28249_15_gram7_run0 : Option (Grid 12) := box28249_15_gram7_run0Rows.map Grid.ofRows
private theorem box28249_15_gram7_run0_eq : (box28249_15_gram6_left.bind (run row28249Orientation.signs 14 0xa0878074879384939873807387a1a09187a0a1907190a97097407340)) = box28249_15_gram7_run0 := by decide +kernel

private theorem box28249_15_gram7_run : box28249_15_gram6_left.bind (run row28249Orientation.signs 14 0xa0878074879384939873807387a1a09187a0a1907190a97097407340) = box28249_15_gram7_run0 :=
  box28249_15_gram7_run0_eq

def box28249_15_gram7 : Tree 12 := .close 14 0xa0878074879384939873807387a1a09187a0a1907190a97097407340
private theorem box28249_15_gram7_checked : box28249_15_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram7_run (by decide +kernel)

private def box28249_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram6_right.bind (run row28249Orientation.signs 14 0x714021307032a091a971a190327071949743703287a0327097407320))).map Grid.toRows)
private def box28249_15_gram8_run0 : Option (Grid 12) := box28249_15_gram8_run0Rows.map Grid.ofRows
private theorem box28249_15_gram8_run0_eq : (box28249_15_gram6_right.bind (run row28249Orientation.signs 14 0x714021307032a091a971a190327071949743703287a0327097407320)) = box28249_15_gram8_run0 := by decide +kernel

private theorem box28249_15_gram8_run : box28249_15_gram6_right.bind (run row28249Orientation.signs 14 0x714021307032a091a971a190327071949743703287a0327097407320) = box28249_15_gram8_run0 :=
  box28249_15_gram8_run0_eq

private def box28249_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram8_run0 0 0 0 10 (-146427091996752) false).map Grid.toRows)
private def box28249_15_gram8_left : Option (Grid 12) := box28249_15_gram8_leftRows.map Grid.ofRows
private theorem box28249_15_gram8_left_eq : splitChild? row28249Orientation.signs box28249_15_gram8_run0 0 0 0 10 (-146427091996752) false = box28249_15_gram8_left := by decide +kernel

private def box28249_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram8_run0 0 0 0 10 (-146427091996752) true).map Grid.toRows)
private def box28249_15_gram8_right : Option (Grid 12) := box28249_15_gram8_rightRows.map Grid.ofRows
private theorem box28249_15_gram8_right_eq : splitChild? row28249Orientation.signs box28249_15_gram8_run0 0 0 0 10 (-146427091996752) true = box28249_15_gram8_right := by decide +kernel

private def box28249_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram8_left.bind (run row28249Orientation.signs 32 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a84287218771848493987381738073ba53703287a195a1a391a091a981a9719541854132a0a230a3207184849398738273817387a154a1a391a091a981a481a190a970a270))).map Grid.toRows)
private def box28249_15_gram9_run0 : Option (Grid 12) := box28249_15_gram9_run0Rows.map Grid.ofRows
private theorem box28249_15_gram9_run0_eq : (box28249_15_gram8_left.bind (run row28249Orientation.signs 32 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a84287218771848493987381738073ba53703287a195a1a391a091a981a9719541854132a0a230a3207184849398738273817387a154a1a391a091a981a481a190a970a270)) = box28249_15_gram9_run0 := by decide +kernel

private def box28249_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram9_run0.bind (run row28249Orientation.signs 31 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a842872187))).map Grid.toRows)
private def box28249_15_gram9_run32 : Option (Grid 12) := box28249_15_gram9_run32Rows.map Grid.ofRows
private theorem box28249_15_gram9_run32_eq : (box28249_15_gram9_run0.bind (run row28249Orientation.signs 31 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a842872187)) = box28249_15_gram9_run32 := by decide +kernel

private theorem box28249_15_gram9_run : box28249_15_gram8_left.bind (run row28249Orientation.signs 63 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a84287218771848493987381738073ba53703287a195a1a391a091a981a9719541854132a0a230a3207184849398738273817387a154a1a391a091a981a481a190a970a270) = box28249_15_gram9_run32 :=
  run_from_eq row28249Orientation.signs 32 31 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a84287218771848493987381738073ba53703287a195a1a391a091a981a9719541854132a0a230a3207184849398738273817387a154a1a391a091a981a481a190a970a270 box28249_15_gram9_run0_eq (box28249_15_gram9_run32_eq)

def box28249_15_gram9 : Tree 12 := .close 63 0xb382b352524054204210321050a952b852a74287b296827387a175a192a032a0a190a270b9502140a23021309510921052104210321050a9b0a84287218771848493987381738073ba53703287a195a1a391a091a981a9719541854132a0a230a3207184849398738273817387a154a1a391a091a981a481a190a970a270
private theorem box28249_15_gram9_checked : box28249_15_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram9_run (by decide +kernel)

private def box28249_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram8_right.bind (run row28249Orientation.signs 15 0xa382a2702130703232a0a3208273a38287a1a190a970a270827387a1a190))).map Grid.toRows)
private def box28249_15_gram10_run0 : Option (Grid 12) := box28249_15_gram10_run0Rows.map Grid.ofRows
private theorem box28249_15_gram10_run0_eq : (box28249_15_gram8_right.bind (run row28249Orientation.signs 15 0xa382a2702130703232a0a3208273a38287a1a190a970a270827387a1a190)) = box28249_15_gram10_run0 := by decide +kernel

private theorem box28249_15_gram10_run : box28249_15_gram8_right.bind (run row28249Orientation.signs 15 0xa382a2702130703232a0a3208273a38287a1a190a970a270827387a1a190) = box28249_15_gram10_run0 :=
  box28249_15_gram10_run0_eq

private def box28249_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram10_run0 0 0 0 10 (-136660203092948) false).map Grid.toRows)
private def box28249_15_gram10_left : Option (Grid 12) := box28249_15_gram10_leftRows.map Grid.ofRows
private theorem box28249_15_gram10_left_eq : splitChild? row28249Orientation.signs box28249_15_gram10_run0 0 0 0 10 (-136660203092948) false = box28249_15_gram10_left := by decide +kernel

private def box28249_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram10_run0 0 0 0 10 (-136660203092948) true).map Grid.toRows)
private def box28249_15_gram10_right : Option (Grid 12) := box28249_15_gram10_rightRows.map Grid.ofRows
private theorem box28249_15_gram10_right_eq : splitChild? row28249Orientation.signs box28249_15_gram10_run0 0 0 0 10 (-136660203092948) true = box28249_15_gram10_right := by decide +kernel

private def box28249_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram10_left.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a382854192a082a032a0a270b950a2308130a3209510521050a9b0a880a3a9832173ba53a382703295a154a182a1a981a48132a0a270a130a320))).map Grid.toRows)
private def box28249_15_gram11_run0 : Option (Grid 12) := box28249_15_gram11_run0Rows.map Grid.ofRows
private theorem box28249_15_gram11_run0_eq : (box28249_15_gram10_left.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a382854192a082a032a0a270b950a2308130a3209510521050a9b0a880a3a9832173ba53a382703295a154a182a1a981a48132a0a270a130a320)) = box28249_15_gram11_run0 := by decide +kernel

private def box28249_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram11_run0.bind (run row28249Orientation.signs 1 0x52b8))).map Grid.toRows)
private def box28249_15_gram11_run32 : Option (Grid 12) := box28249_15_gram11_run32Rows.map Grid.ofRows
private theorem box28249_15_gram11_run32_eq : (box28249_15_gram11_run0.bind (run row28249Orientation.signs 1 0x52b8)) = box28249_15_gram11_run32 := by decide +kernel

private theorem box28249_15_gram11_run : box28249_15_gram10_left.bind (run row28249Orientation.signs 33 0x52b8b29682a352a3a382854192a082a032a0a270b950a2308130a3209510521050a9b0a880a3a9832173ba53a382703295a154a182a1a981a48132a0a270a130a320) = box28249_15_gram11_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0x52b8b29682a352a3a382854192a082a032a0a270b950a2308130a3209510521050a9b0a880a3a9832173ba53a382703295a154a182a1a981a48132a0a270a130a320 box28249_15_gram11_run0_eq (box28249_15_gram11_run32_eq)

def box28249_15_gram11 : Tree 12 := .close 33 0x52b8b29682a352a3a382854192a082a032a0a270b950a2308130a3209510521050a9b0a880a3a9832173ba53a382703295a154a182a1a981a48132a0a270a130a320
private theorem box28249_15_gram11_checked : box28249_15_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram11_run (by decide +kernel)

private def box28249_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram10_right.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a273a382854192a082a032a0b9508430a2308130a3209510521050a9b0a895a380a3a9832173ba53a38254a182a032a0a490a270a230a130a32080a3a983a382703282a132a0a190a970a370a270))).map Grid.toRows)
private def box28249_15_gram12_run0 : Option (Grid 12) := box28249_15_gram12_run0Rows.map Grid.ofRows
private theorem box28249_15_gram12_run0_eq : (box28249_15_gram10_right.bind (run row28249Orientation.signs 32 0x52b8b29682a352a3a273a382854192a082a032a0b9508430a2308130a3209510521050a9b0a895a380a3a9832173ba53a38254a182a032a0a490a270a230a130a32080a3a983a382703282a132a0a190a970a370a270)) = box28249_15_gram12_run0 := by decide +kernel

private def box28249_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram12_run0.bind (run row28249Orientation.signs 11 0x52b8b29682a352a3a273a382854192a082a032a0b950))).map Grid.toRows)
private def box28249_15_gram12_run32 : Option (Grid 12) := box28249_15_gram12_run32Rows.map Grid.ofRows
private theorem box28249_15_gram12_run32_eq : (box28249_15_gram12_run0.bind (run row28249Orientation.signs 11 0x52b8b29682a352a3a273a382854192a082a032a0b950)) = box28249_15_gram12_run32 := by decide +kernel

private theorem box28249_15_gram12_run : box28249_15_gram10_right.bind (run row28249Orientation.signs 43 0x52b8b29682a352a3a273a382854192a082a032a0b9508430a2308130a3209510521050a9b0a895a380a3a9832173ba53a38254a182a032a0a490a270a230a130a32080a3a983a382703282a132a0a190a970a370a270) = box28249_15_gram12_run32 :=
  run_from_eq row28249Orientation.signs 32 11 0x52b8b29682a352a3a273a382854192a082a032a0b9508430a2308130a3209510521050a9b0a895a380a3a9832173ba53a38254a182a032a0a490a270a230a130a32080a3a983a382703282a132a0a190a970a370a270 box28249_15_gram12_run0_eq (box28249_15_gram12_run32_eq)

def box28249_15_gram12 : Tree 12 := .close 43 0x52b8b29682a352a3a273a382854192a082a032a0b9508430a2308130a3209510521050a9b0a895a380a3a9832173ba53a38254a182a032a0a490a270a230a130a32080a3a983a382703282a132a0a190a970a370a270
private theorem box28249_15_gram12_checked : box28249_15_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram12_run (by decide +kernel)

def box28249_15_gram10 : Tree 12 := .split 15 0xa382a2702130703232a0a3208273a38287a1a190a970a270827387a1a190 0 10 (-136660203092948) box28249_15_gram11 box28249_15_gram12
private theorem box28249_15_gram10_checked : box28249_15_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram10_run box28249_15_gram10_left_eq box28249_15_gram10_right_eq box28249_15_gram11_checked box28249_15_gram12_checked

def box28249_15_gram8 : Tree 12 := .split 14 0x714021307032a091a971a190327071949743703287a0327097407320 0 10 (-146427091996752) box28249_15_gram9 box28249_15_gram10
private theorem box28249_15_gram8_checked : box28249_15_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram8_run box28249_15_gram8_left_eq box28249_15_gram8_right_eq box28249_15_gram9_checked box28249_15_gram10_checked

def box28249_15_gram6 : Tree 12 := .split 2 0xa091a981 0 7 (107869503166416) box28249_15_gram7 box28249_15_gram8
private theorem box28249_15_gram6_checked : box28249_15_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram6_run box28249_15_gram6_left_eq box28249_15_gram6_right_eq box28249_15_gram7_checked box28249_15_gram8_checked

private def box28249_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram5_right.bind (run row28249Orientation.signs 1 0xa931))).map Grid.toRows)
private def box28249_15_gram13_run0 : Option (Grid 12) := box28249_15_gram13_run0Rows.map Grid.ofRows
private theorem box28249_15_gram13_run0_eq : (box28249_15_gram5_right.bind (run row28249Orientation.signs 1 0xa931)) = box28249_15_gram13_run0 := by decide +kernel

private theorem box28249_15_gram13_run : box28249_15_gram5_right.bind (run row28249Orientation.signs 1 0xa931) = box28249_15_gram13_run0 :=
  box28249_15_gram13_run0_eq

private def box28249_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram13_run0 0 0 0 7 (107869503166416) false).map Grid.toRows)
private def box28249_15_gram13_left : Option (Grid 12) := box28249_15_gram13_leftRows.map Grid.ofRows
private theorem box28249_15_gram13_left_eq : splitChild? row28249Orientation.signs box28249_15_gram13_run0 0 0 0 7 (107869503166416) false = box28249_15_gram13_left := by decide +kernel

private def box28249_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram13_run0 0 0 0 7 (107869503166416) true).map Grid.toRows)
private def box28249_15_gram13_right : Option (Grid 12) := box28249_15_gram13_rightRows.map Grid.ofRows
private theorem box28249_15_gram13_right_eq : splitChild? row28249Orientation.signs box28249_15_gram13_run0 0 0 0 7 (107869503166416) true = box28249_15_gram13_right := by decide +kernel

private def box28249_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram13_left.bind (run row28249Orientation.signs 7 0x8793a470a4907190a97097407340))).map Grid.toRows)
private def box28249_15_gram14_run0 : Option (Grid 12) := box28249_15_gram14_run0Rows.map Grid.ofRows
private theorem box28249_15_gram14_run0_eq : (box28249_15_gram13_left.bind (run row28249Orientation.signs 7 0x8793a470a4907190a97097407340)) = box28249_15_gram14_run0 := by decide +kernel

private theorem box28249_15_gram14_run : box28249_15_gram13_left.bind (run row28249Orientation.signs 7 0x8793a470a4907190a97097407340) = box28249_15_gram14_run0 :=
  box28249_15_gram14_run0_eq

private def box28249_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram14_run0 0 0 0 10 (-103434347342018) false).map Grid.toRows)
private def box28249_15_gram14_left : Option (Grid 12) := box28249_15_gram14_leftRows.map Grid.ofRows
private theorem box28249_15_gram14_left_eq : splitChild? row28249Orientation.signs box28249_15_gram14_run0 0 0 0 10 (-103434347342018) false = box28249_15_gram14_left := by decide +kernel

private def box28249_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram14_run0 0 0 0 10 (-103434347342018) true).map Grid.toRows)
private def box28249_15_gram14_right : Option (Grid 12) := box28249_15_gram14_rightRows.map Grid.ofRows
private theorem box28249_15_gram14_right_eq : splitChild? row28249Orientation.signs box28249_15_gram14_run0 0 0 0 10 (-103434347342018) true = box28249_15_gram14_right := by decide +kernel

private def box28249_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram14_left.bind (run row28249Orientation.signs 13 0x30a8a38780a4a08484939873807387a1a48187a0a390a190a470))).map Grid.toRows)
private def box28249_15_gram15_run0 : Option (Grid 12) := box28249_15_gram15_run0Rows.map Grid.ofRows
private theorem box28249_15_gram15_run0_eq : (box28249_15_gram14_left.bind (run row28249Orientation.signs 13 0x30a8a38780a4a08484939873807387a1a48187a0a390a190a470)) = box28249_15_gram15_run0 := by decide +kernel

private theorem box28249_15_gram15_run : box28249_15_gram14_left.bind (run row28249Orientation.signs 13 0x30a8a38780a4a08484939873807387a1a48187a0a390a190a470) = box28249_15_gram15_run0 :=
  box28249_15_gram15_run0_eq

def box28249_15_gram15 : Tree 12 := .close 13 0x30a8a38780a4a08484939873807387a1a48187a0a390a190a470
private theorem box28249_15_gram15_checked : box28249_15_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram15_run (by decide +kernel)

private def box28249_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram14_right.bind (run row28249Orientation.signs 21 0xa08480a3a083a370a34073a880a480a38793a49073a88793a983a34073a8a490a340a983a470a370a340))).map Grid.toRows)
private def box28249_15_gram16_run0 : Option (Grid 12) := box28249_15_gram16_run0Rows.map Grid.ofRows
private theorem box28249_15_gram16_run0_eq : (box28249_15_gram14_right.bind (run row28249Orientation.signs 21 0xa08480a3a083a370a34073a880a480a38793a49073a88793a983a34073a8a490a340a983a470a370a340)) = box28249_15_gram16_run0 := by decide +kernel

private theorem box28249_15_gram16_run : box28249_15_gram14_right.bind (run row28249Orientation.signs 21 0xa08480a3a083a370a34073a880a480a38793a49073a88793a983a34073a8a490a340a983a470a370a340) = box28249_15_gram16_run0 :=
  box28249_15_gram16_run0_eq

def box28249_15_gram16 : Tree 12 := .close 21 0xa08480a3a083a370a34073a880a480a38793a49073a88793a983a34073a8a490a340a983a470a370a340
private theorem box28249_15_gram16_checked : box28249_15_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram16_run (by decide +kernel)

def box28249_15_gram14 : Tree 12 := .split 7 0x8793a470a4907190a97097407340 0 10 (-103434347342018) box28249_15_gram15 box28249_15_gram16
private theorem box28249_15_gram14_checked : box28249_15_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram14_run box28249_15_gram14_left_eq box28249_15_gram14_right_eq box28249_15_gram15_checked box28249_15_gram16_checked

private def box28249_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram13_right.bind (run row28249Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28249_15_gram17_run0 : Option (Grid 12) := box28249_15_gram17_run0Rows.map Grid.ofRows
private theorem box28249_15_gram17_run0_eq : (box28249_15_gram13_right.bind (run row28249Orientation.signs 1 0x7320)) = box28249_15_gram17_run0 := by decide +kernel

private theorem box28249_15_gram17_run : box28249_15_gram13_right.bind (run row28249Orientation.signs 1 0x7320) = box28249_15_gram17_run0 :=
  box28249_15_gram17_run0_eq

private def box28249_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram17_run0 0 0 0 10 (-103434347342018) false).map Grid.toRows)
private def box28249_15_gram17_left : Option (Grid 12) := box28249_15_gram17_leftRows.map Grid.ofRows
private theorem box28249_15_gram17_left_eq : splitChild? row28249Orientation.signs box28249_15_gram17_run0 0 0 0 10 (-103434347342018) false = box28249_15_gram17_left := by decide +kernel

private def box28249_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram17_run0 0 0 0 10 (-103434347342018) true).map Grid.toRows)
private def box28249_15_gram17_right : Option (Grid 12) := box28249_15_gram17_rightRows.map Grid.ofRows
private theorem box28249_15_gram17_right_eq : splitChild? row28249Orientation.signs box28249_15_gram17_run0 0 0 0 10 (-103434347342018) true = box28249_15_gram17_right := by decide +kernel

private def box28249_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram17_left.bind (run row28249Orientation.signs 10 0x703232a02130a32032a0a270703232a0a370a270))).map Grid.toRows)
private def box28249_15_gram18_run0 : Option (Grid 12) := box28249_15_gram18_run0Rows.map Grid.ofRows
private theorem box28249_15_gram18_run0_eq : (box28249_15_gram17_left.bind (run row28249Orientation.signs 10 0x703232a02130a32032a0a270703232a0a370a270)) = box28249_15_gram18_run0 := by decide +kernel

private theorem box28249_15_gram18_run : box28249_15_gram17_left.bind (run row28249Orientation.signs 10 0x703232a02130a32032a0a270703232a0a370a270) = box28249_15_gram18_run0 :=
  box28249_15_gram18_run0_eq

private def box28249_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram18_run0 0 0 0 10 (-115163830765581) false).map Grid.toRows)
private def box28249_15_gram18_left : Option (Grid 12) := box28249_15_gram18_leftRows.map Grid.ofRows
private theorem box28249_15_gram18_left_eq : splitChild? row28249Orientation.signs box28249_15_gram18_run0 0 0 0 10 (-115163830765581) false = box28249_15_gram18_left := by decide +kernel

private def box28249_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram18_run0 0 0 0 10 (-115163830765581) true).map Grid.toRows)
private def box28249_15_gram18_right : Option (Grid 12) := box28249_15_gram18_rightRows.map Grid.ofRows
private theorem box28249_15_gram18_right_eq : splitChild? row28249Orientation.signs box28249_15_gram18_run0 0 0 0 10 (-115163830765581) true = box28249_15_gram18_right := by decide +kernel

private def box28249_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram18_left.bind (run row28249Orientation.signs 32 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230a130a320951050a982a3a983a38282a032a0a270a940a32080a3a382703282a032a0a270a320951080a3a382703282a150a182a032a0a370a270a430a130a320))).map Grid.toRows)
private def box28249_15_gram19_run0 : Option (Grid 12) := box28249_15_gram19_run0Rows.map Grid.ofRows
private theorem box28249_15_gram19_run0_eq : (box28249_15_gram18_left.bind (run row28249Orientation.signs 32 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230a130a320951050a982a3a983a38282a032a0a270a940a32080a3a382703282a032a0a270a320951080a3a382703282a150a182a032a0a370a270a430a130a320)) = box28249_15_gram19_run0 := by decide +kernel

private def box28249_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram19_run0.bind (run row28249Orientation.signs 25 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230))).map Grid.toRows)
private def box28249_15_gram19_run32 : Option (Grid 12) := box28249_15_gram19_run32Rows.map Grid.ofRows
private theorem box28249_15_gram19_run32_eq : (box28249_15_gram19_run0.bind (run row28249Orientation.signs 25 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230)) = box28249_15_gram19_run32 := by decide +kernel

private theorem box28249_15_gram19_run : box28249_15_gram18_left.bind (run row28249Orientation.signs 57 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230a130a320951050a982a3a983a38282a032a0a270a940a32080a3a382703282a032a0a270a320951080a3a382703282a150a182a032a0a370a270a430a130a320) = box28249_15_gram19_run32 :=
  run_from_eq row28249Orientation.signs 32 25 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230a130a320951050a982a3a983a38282a032a0a270a940a32080a3a382703282a032a0a270a320951080a3a382703282a150a182a032a0a370a270a430a130a320 box28249_15_gram19_run0_eq (box28249_15_gram19_run32_eq)

def box28249_15_gram19 : Tree 12 := .close 57 0xb3a2ba82b382ba3232a0a270a230b29682a3703292a0b950951050a9b0a880a3a983ba53a38295a132a0a190a940a430a230a130a320951050a982a3a983a38282a032a0a270a940a32080a3a382703282a032a0a270a320951080a3a382703282a150a182a032a0a370a270a430a130a320
private theorem box28249_15_gram19_checked : box28249_15_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram19_run (by decide +kernel)

private def box28249_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram18_right.bind (run row28249Orientation.signs 32 0xb0a880a3a38282a3a382703282a032a0a270a940a430a13080a3a38282a032a080a3a382a320703282a1ba8132a0a270a1302130a320a382703282a182a032a0a370a270a1302130a320703232a0a370a270))).map Grid.toRows)
private def box28249_15_gram20_run0 : Option (Grid 12) := box28249_15_gram20_run0Rows.map Grid.ofRows
private theorem box28249_15_gram20_run0_eq : (box28249_15_gram18_right.bind (run row28249Orientation.signs 32 0xb0a880a3a38282a3a382703282a032a0a270a940a430a13080a3a38282a032a080a3a382a320703282a1ba8132a0a270a1302130a320a382703282a182a032a0a370a270a1302130a320703232a0a370a270)) = box28249_15_gram20_run0 := by decide +kernel

private def box28249_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram20_run0.bind (run row28249Orientation.signs 9 0xb0a880a3a38282a3a382703282a032a0a270))).map Grid.toRows)
private def box28249_15_gram20_run32 : Option (Grid 12) := box28249_15_gram20_run32Rows.map Grid.ofRows
private theorem box28249_15_gram20_run32_eq : (box28249_15_gram20_run0.bind (run row28249Orientation.signs 9 0xb0a880a3a38282a3a382703282a032a0a270)) = box28249_15_gram20_run32 := by decide +kernel

private theorem box28249_15_gram20_run : box28249_15_gram18_right.bind (run row28249Orientation.signs 41 0xb0a880a3a38282a3a382703282a032a0a270a940a430a13080a3a38282a032a080a3a382a320703282a1ba8132a0a270a1302130a320a382703282a182a032a0a370a270a1302130a320703232a0a370a270) = box28249_15_gram20_run32 :=
  run_from_eq row28249Orientation.signs 32 9 0xb0a880a3a38282a3a382703282a032a0a270a940a430a13080a3a38282a032a080a3a382a320703282a1ba8132a0a270a1302130a320a382703282a182a032a0a370a270a1302130a320703232a0a370a270 box28249_15_gram20_run0_eq (box28249_15_gram20_run32_eq)

private def box28249_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram20_run32 0 0 0 7 (115482852928815) false).map Grid.toRows)
private def box28249_15_gram20_left : Option (Grid 12) := box28249_15_gram20_leftRows.map Grid.ofRows
private theorem box28249_15_gram20_left_eq : splitChild? row28249Orientation.signs box28249_15_gram20_run32 0 0 0 7 (115482852928815) false = box28249_15_gram20_left := by decide +kernel

private def box28249_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram20_run32 0 0 0 7 (115482852928815) true).map Grid.toRows)
private def box28249_15_gram20_right : Option (Grid 12) := box28249_15_gram20_rightRows.map Grid.ofRows
private theorem box28249_15_gram20_right_eq : splitChild? row28249Orientation.signs box28249_15_gram20_run32 0 0 0 7 (115482852928815) true = box28249_15_gram20_right := by decide +kernel

private def box28249_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram20_left.bind (run row28249Orientation.signs 4 0xa084804384a0a470))).map Grid.toRows)
private def box28249_15_gram21_run0 : Option (Grid 12) := box28249_15_gram21_run0Rows.map Grid.ofRows
private theorem box28249_15_gram21_run0_eq : (box28249_15_gram20_left.bind (run row28249Orientation.signs 4 0xa084804384a0a470)) = box28249_15_gram21_run0 := by decide +kernel

private theorem box28249_15_gram21_run : box28249_15_gram20_left.bind (run row28249Orientation.signs 4 0xa084804384a0a470) = box28249_15_gram21_run0 :=
  box28249_15_gram21_run0_eq

def box28249_15_gram21 : Tree 12 := .close 4 0xa084804384a0a470
private theorem box28249_15_gram21_checked : box28249_15_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram21_run (by decide +kernel)

private def box28249_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram20_right.bind (run row28249Orientation.signs 32 0x32baa2b8b387b796b296b9a5b7a587a395a375a382a3a983a973a27397437692a3828732763295a1a971973192a082a032a0ba90a190a970a370a2709740714071307320))).map Grid.toRows)
private def box28249_15_gram22_run0 : Option (Grid 12) := box28249_15_gram22_run0Rows.map Grid.ofRows
private theorem box28249_15_gram22_run0_eq : (box28249_15_gram20_right.bind (run row28249Orientation.signs 32 0x32baa2b8b387b796b296b9a5b7a587a395a375a382a3a983a973a27397437692a3828732763295a1a971973192a082a032a0ba90a190a970a370a2709740714071307320)) = box28249_15_gram22_run0 := by decide +kernel

private def box28249_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram22_run0.bind (run row28249Orientation.signs 2 0x32baa2b8))).map Grid.toRows)
private def box28249_15_gram22_run32 : Option (Grid 12) := box28249_15_gram22_run32Rows.map Grid.ofRows
private theorem box28249_15_gram22_run32_eq : (box28249_15_gram22_run0.bind (run row28249Orientation.signs 2 0x32baa2b8)) = box28249_15_gram22_run32 := by decide +kernel

private theorem box28249_15_gram22_run : box28249_15_gram20_right.bind (run row28249Orientation.signs 34 0x32baa2b8b387b796b296b9a5b7a587a395a375a382a3a983a973a27397437692a3828732763295a1a971973192a082a032a0ba90a190a970a370a2709740714071307320) = box28249_15_gram22_run32 :=
  run_from_eq row28249Orientation.signs 32 2 0x32baa2b8b387b796b296b9a5b7a587a395a375a382a3a983a973a27397437692a3828732763295a1a971973192a082a032a0ba90a190a970a370a2709740714071307320 box28249_15_gram22_run0_eq (box28249_15_gram22_run32_eq)

def box28249_15_gram22 : Tree 12 := .close 34 0x32baa2b8b387b796b296b9a5b7a587a395a375a382a3a983a973a27397437692a3828732763295a1a971973192a082a032a0ba90a190a970a370a2709740714071307320
private theorem box28249_15_gram22_checked : box28249_15_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram22_run (by decide +kernel)

def box28249_15_gram20 : Tree 12 := .split 41 0xb0a880a3a38282a3a382703282a032a0a270a940a430a13080a3a38282a032a080a3a382a320703282a1ba8132a0a270a1302130a320a382703282a182a032a0a370a270a1302130a320703232a0a370a270 0 7 (115482852928815) box28249_15_gram21 box28249_15_gram22
private theorem box28249_15_gram20_checked : box28249_15_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram20_run box28249_15_gram20_left_eq box28249_15_gram20_right_eq box28249_15_gram21_checked box28249_15_gram22_checked

def box28249_15_gram18 : Tree 12 := .split 10 0x703232a02130a32032a0a270703232a0a370a270 0 10 (-115163830765581) box28249_15_gram19 box28249_15_gram20
private theorem box28249_15_gram18_checked : box28249_15_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram18_run box28249_15_gram18_left_eq box28249_15_gram18_right_eq box28249_15_gram19_checked box28249_15_gram20_checked

private def box28249_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram17_right.bind (run row28249Orientation.signs 8 0x427097402130703232a0a470a370a270))).map Grid.toRows)
private def box28249_15_gram23_run0 : Option (Grid 12) := box28249_15_gram23_run0Rows.map Grid.ofRows
private theorem box28249_15_gram23_run0_eq : (box28249_15_gram17_right.bind (run row28249Orientation.signs 8 0x427097402130703232a0a470a370a270)) = box28249_15_gram23_run0 := by decide +kernel

private theorem box28249_15_gram23_run : box28249_15_gram17_right.bind (run row28249Orientation.signs 8 0x427097402130703232a0a470a370a270) = box28249_15_gram23_run0 :=
  box28249_15_gram23_run0_eq

private def box28249_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram23_run0 0 0 0 10 (-91704863918455) false).map Grid.toRows)
private def box28249_15_gram23_left : Option (Grid 12) := box28249_15_gram23_leftRows.map Grid.ofRows
private theorem box28249_15_gram23_left_eq : splitChild? row28249Orientation.signs box28249_15_gram23_run0 0 0 0 10 (-91704863918455) false = box28249_15_gram23_left := by decide +kernel

private def box28249_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram23_run0 0 0 0 10 (-91704863918455) true).map Grid.toRows)
private def box28249_15_gram23_right : Option (Grid 12) := box28249_15_gram23_rightRows.map Grid.ofRows
private theorem box28249_15_gram23_right_eq : splitChild? row28249Orientation.signs box28249_15_gram23_run0 0 0 0 10 (-91704863918455) true = box28249_15_gram23_right := by decide +kernel

private def box28249_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram23_left.bind (run row28249Orientation.signs 32 0xa430a1302130a320b1a575a32173703275a1ba81974132a06490a190a970a370a270a9407140a430a3206492a6726072763271327032423192a032a0a270a940a430))).map Grid.toRows)
private def box28249_15_gram24_run0 : Option (Grid 12) := box28249_15_gram24_run0Rows.map Grid.ofRows
private theorem box28249_15_gram24_run0_eq : (box28249_15_gram23_left.bind (run row28249Orientation.signs 32 0xa430a1302130a320b1a575a32173703275a1ba81974132a06490a190a970a370a270a9407140a430a3206492a6726072763271327032423192a032a0a270a940a430)) = box28249_15_gram24_run0 := by decide +kernel

private def box28249_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram24_run0.bind (run row28249Orientation.signs 1 0xa430))).map Grid.toRows)
private def box28249_15_gram24_run32 : Option (Grid 12) := box28249_15_gram24_run32Rows.map Grid.ofRows
private theorem box28249_15_gram24_run32_eq : (box28249_15_gram24_run0.bind (run row28249Orientation.signs 1 0xa430)) = box28249_15_gram24_run32 := by decide +kernel

private theorem box28249_15_gram24_run : box28249_15_gram23_left.bind (run row28249Orientation.signs 33 0xa430a1302130a320b1a575a32173703275a1ba81974132a06490a190a970a370a270a9407140a430a3206492a6726072763271327032423192a032a0a270a940a430) = box28249_15_gram24_run32 :=
  run_from_eq row28249Orientation.signs 32 1 0xa430a1302130a320b1a575a32173703275a1ba81974132a06490a190a970a370a270a9407140a430a3206492a6726072763271327032423192a032a0a270a940a430 box28249_15_gram24_run0_eq (box28249_15_gram24_run32_eq)

private def box28249_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram24_run32 0 0 0 7 (115460353575912) false).map Grid.toRows)
private def box28249_15_gram24_left : Option (Grid 12) := box28249_15_gram24_leftRows.map Grid.ofRows
private theorem box28249_15_gram24_left_eq : splitChild? row28249Orientation.signs box28249_15_gram24_run32 0 0 0 7 (115460353575912) false = box28249_15_gram24_left := by decide +kernel

private def box28249_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram24_run32 0 0 0 7 (115460353575912) true).map Grid.toRows)
private def box28249_15_gram24_right : Option (Grid 12) := box28249_15_gram24_rightRows.map Grid.ofRows
private theorem box28249_15_gram24_right_eq : splitChild? row28249Orientation.signs box28249_15_gram24_run32 0 0 0 7 (115460353575912) true = box28249_15_gram24_right := by decide +kernel

private def box28249_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram24_left.bind (run row28249Orientation.signs 19 0x30a880a4a08480a384939873a38287a182a187a082a0a190a970a470a370a270974073407140))).map Grid.toRows)
private def box28249_15_gram25_run0 : Option (Grid 12) := box28249_15_gram25_run0Rows.map Grid.ofRows
private theorem box28249_15_gram25_run0_eq : (box28249_15_gram24_left.bind (run row28249Orientation.signs 19 0x30a880a4a08480a384939873a38287a182a187a082a0a190a970a470a370a270974073407140)) = box28249_15_gram25_run0 := by decide +kernel

private theorem box28249_15_gram25_run : box28249_15_gram24_left.bind (run row28249Orientation.signs 19 0x30a880a4a08480a384939873a38287a182a187a082a0a190a970a470a370a270974073407140) = box28249_15_gram25_run0 :=
  box28249_15_gram25_run0_eq

def box28249_15_gram25 : Tree 12 := .close 19 0x30a880a4a08480a384939873a38287a182a187a082a0a190a970a470a370a270974073407140
private theorem box28249_15_gram25_checked : box28249_15_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram25_run (by decide +kernel)

private def box28249_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram24_right.bind (run row28249Orientation.signs 32 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5a97480a395736573a4735273217397437692a6426342b9a195a175a152a1ba81a97153719731423192a032a0a190a970a470a370a27042709740714071307320))).map Grid.toRows)
private def box28249_15_gram26_run0 : Option (Grid 12) := box28249_15_gram26_run0Rows.map Grid.ofRows
private theorem box28249_15_gram26_run0_eq : (box28249_15_gram24_right.bind (run row28249Orientation.signs 32 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5a97480a395736573a4735273217397437692a6426342b9a195a175a152a1ba81a97153719731423192a032a0a190a970a470a370a27042709740714071307320)) = box28249_15_gram26_run0 := by decide +kernel

private def box28249_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram26_run0.bind (run row28249Orientation.signs 9 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5))).map Grid.toRows)
private def box28249_15_gram26_run32 : Option (Grid 12) := box28249_15_gram26_run32Rows.map Grid.ofRows
private theorem box28249_15_gram26_run32_eq : (box28249_15_gram26_run0.bind (run row28249Orientation.signs 9 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5)) = box28249_15_gram26_run32 := by decide +kernel

private theorem box28249_15_gram26_run : box28249_15_gram24_right.bind (run row28249Orientation.signs 41 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5a97480a395736573a4735273217397437692a6426342b9a195a175a152a1ba81a97153719731423192a032a0a190a970a470a370a27042709740714071307320) = box28249_15_gram26_run32 :=
  run_from_eq row28249Orientation.signs 32 9 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5a97480a395736573a4735273217397437692a6426342b9a195a175a152a1ba81a97153719731423192a032a0a190a970a470a370a27042709740714071307320 box28249_15_gram26_run0_eq (box28249_15_gram26_run32_eq)

def box28249_15_gram26 : Tree 12 := .close 41 0xb25152b0b12050a9b0a8ba96b296a6b5b9a5a97480a395736573a4735273217397437692a6426342b9a195a175a152a1ba81a97153719731423192a032a0a190a970a470a370a27042709740714071307320
private theorem box28249_15_gram26_checked : box28249_15_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram26_run (by decide +kernel)

def box28249_15_gram24 : Tree 12 := .split 33 0xa430a1302130a320b1a575a32173703275a1ba81974132a06490a190a970a370a270a9407140a430a3206492a6726072763271327032423192a032a0a270a940a430 0 7 (115460353575912) box28249_15_gram25 box28249_15_gram26
private theorem box28249_15_gram24_checked : box28249_15_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram24_run box28249_15_gram24_left_eq box28249_15_gram24_right_eq box28249_15_gram25_checked box28249_15_gram26_checked

private def box28249_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram23_right.bind (run row28249Orientation.signs 28 0xb3a2b382a38282b1ba21b32182a0a270b296b1a580a3b983b3a27032ba212130b296b9a192a0b1a5ba8132a0a190a970a370a270a940a430))).map Grid.toRows)
private def box28249_15_gram27_run0 : Option (Grid 12) := box28249_15_gram27_run0Rows.map Grid.ofRows
private theorem box28249_15_gram27_run0_eq : (box28249_15_gram23_right.bind (run row28249Orientation.signs 28 0xb3a2b382a38282b1ba21b32182a0a270b296b1a580a3b983b3a27032ba212130b296b9a192a0b1a5ba8132a0a190a970a370a270a940a430)) = box28249_15_gram27_run0 := by decide +kernel

private theorem box28249_15_gram27_run : box28249_15_gram23_right.bind (run row28249Orientation.signs 28 0xb3a2b382a38282b1ba21b32182a0a270b296b1a580a3b983b3a27032ba212130b296b9a192a0b1a5ba8132a0a190a970a370a270a940a430) = box28249_15_gram27_run0 :=
  box28249_15_gram27_run0_eq

def box28249_15_gram27 : Tree 12 := .close 28 0xb3a2b382a38282b1ba21b32182a0a270b296b1a580a3b983b3a27032ba212130b296b9a192a0b1a5ba8132a0a190a970a370a270a940a430
private theorem box28249_15_gram27_checked : box28249_15_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram27_run (by decide +kernel)

def box28249_15_gram23 : Tree 12 := .split 8 0x427097402130703232a0a470a370a270 0 10 (-91704863918455) box28249_15_gram24 box28249_15_gram27
private theorem box28249_15_gram23_checked : box28249_15_gram23.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram23_run box28249_15_gram23_left_eq box28249_15_gram23_right_eq box28249_15_gram24_checked box28249_15_gram27_checked

def box28249_15_gram17 : Tree 12 := .split 1 0x7320 0 10 (-103434347342018) box28249_15_gram18 box28249_15_gram23
private theorem box28249_15_gram17_checked : box28249_15_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram17_run box28249_15_gram17_left_eq box28249_15_gram17_right_eq box28249_15_gram18_checked box28249_15_gram23_checked

def box28249_15_gram13 : Tree 12 := .split 1 0xa931 0 7 (107869503166416) box28249_15_gram14 box28249_15_gram17
private theorem box28249_15_gram13_checked : box28249_15_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram13_run box28249_15_gram13_left_eq box28249_15_gram13_right_eq box28249_15_gram14_checked box28249_15_gram17_checked

def box28249_15_gram5 : Tree 12 := .split 1 0x7032 0 10 (-126893314189144) box28249_15_gram6 box28249_15_gram13
private theorem box28249_15_gram5_checked : box28249_15_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram5_run box28249_15_gram5_left_eq box28249_15_gram5_right_eq box28249_15_gram6_checked box28249_15_gram13_checked

def box28249_15_gram1 : Tree 12 := .split 0 0x0 0 7 (82338199613548) box28249_15_gram2 box28249_15_gram5
theorem box28249_15_gram1_checked : box28249_15_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram1_run box28249_15_gram1_left_eq box28249_15_gram1_right_eq box28249_15_gram2_checked box28249_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
