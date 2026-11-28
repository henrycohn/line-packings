module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box08.Bounds

/-! # Gram checks for row 12271 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_8_gram24_run0 : Option (Grid 12) := box12271_8_gram24_run0Rows.map Grid.ofRows
private theorem box12271_8_gram24_run0_eq : (box12271_8_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_8_gram24_run0 := by decide +kernel

private theorem box12271_8_gram24_run : box12271_8_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_8_gram24_run0 :=
  box12271_8_gram24_run0_eq

private def box12271_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram24_run0 0 0 0 11 (111319323983025) false).map Grid.toRows)
private def box12271_8_gram24_left : Option (Grid 12) := box12271_8_gram24_leftRows.map Grid.ofRows
private theorem box12271_8_gram24_left_eq : splitChild? row12271Orientation.signs box12271_8_gram24_run0 0 0 0 11 (111319323983025) false = box12271_8_gram24_left := by decide +kernel

private def box12271_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram24_run0 0 0 0 11 (111319323983025) true).map Grid.toRows)
private def box12271_8_gram24_right : Option (Grid 12) := box12271_8_gram24_rightRows.map Grid.ofRows
private theorem box12271_8_gram24_right_eq : splitChild? row12271Orientation.signs box12271_8_gram24_run0 0 0 0 11 (111319323983025) true = box12271_8_gram24_right := by decide +kernel

private theorem box12271_8_gram25_run : box12271_8_gram24_left.bind (run row12271Orientation.signs 0 0x0) = box12271_8_gram24_left :=
  run_from_zero row12271Orientation.signs 0 box12271_8_gram24_left

private def box12271_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram24_left 0 0 3 11 (-129366020148848) false).map Grid.toRows)
private def box12271_8_gram25_left : Option (Grid 12) := box12271_8_gram25_leftRows.map Grid.ofRows
private theorem box12271_8_gram25_left_eq : splitChild? row12271Orientation.signs box12271_8_gram24_left 0 0 3 11 (-129366020148848) false = box12271_8_gram25_left := by decide +kernel

private def box12271_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram24_left 0 0 3 11 (-129366020148848) true).map Grid.toRows)
private def box12271_8_gram25_right : Option (Grid 12) := box12271_8_gram25_rightRows.map Grid.ofRows
private theorem box12271_8_gram25_right_eq : splitChild? row12271Orientation.signs box12271_8_gram24_left 0 0 3 11 (-129366020148848) true = box12271_8_gram25_right := by decide +kernel

private theorem box12271_8_gram26_run : box12271_8_gram25_left.bind (run row12271Orientation.signs 0 0x0) = box12271_8_gram25_left :=
  run_from_zero row12271Orientation.signs 0 box12271_8_gram25_left

private def box12271_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram25_left 0 0 0 11 (63422582824083) false).map Grid.toRows)
private def box12271_8_gram26_left : Option (Grid 12) := box12271_8_gram26_leftRows.map Grid.ofRows
private theorem box12271_8_gram26_left_eq : splitChild? row12271Orientation.signs box12271_8_gram25_left 0 0 0 11 (63422582824083) false = box12271_8_gram26_left := by decide +kernel

private def box12271_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram25_left 0 0 0 11 (63422582824083) true).map Grid.toRows)
private def box12271_8_gram26_right : Option (Grid 12) := box12271_8_gram26_rightRows.map Grid.ofRows
private theorem box12271_8_gram26_right_eq : splitChild? row12271Orientation.signs box12271_8_gram25_left 0 0 0 11 (63422582824083) true = box12271_8_gram26_right := by decide +kernel

private theorem box12271_8_gram27_run : box12271_8_gram26_left.bind (run row12271Orientation.signs 0 0x0) = box12271_8_gram26_left :=
  run_from_zero row12271Orientation.signs 0 box12271_8_gram26_left

private def box12271_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram26_left 0 0 3 11 (-168239413224878) false).map Grid.toRows)
private def box12271_8_gram27_left : Option (Grid 12) := box12271_8_gram27_leftRows.map Grid.ofRows
private theorem box12271_8_gram27_left_eq : splitChild? row12271Orientation.signs box12271_8_gram26_left 0 0 3 11 (-168239413224878) false = box12271_8_gram27_left := by decide +kernel

private def box12271_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram26_left 0 0 3 11 (-168239413224878) true).map Grid.toRows)
private def box12271_8_gram27_right : Option (Grid 12) := box12271_8_gram27_rightRows.map Grid.ofRows
private theorem box12271_8_gram27_right_eq : splitChild? row12271Orientation.signs box12271_8_gram26_left 0 0 3 11 (-168239413224878) true = box12271_8_gram27_right := by decide +kernel

private theorem box12271_8_gram28_run : box12271_8_gram27_left.bind (run row12271Orientation.signs 0 0x0) = box12271_8_gram27_left :=
  run_from_zero row12271Orientation.signs 0 box12271_8_gram27_left

private def box12271_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram27_left 0 0 0 11 (38066763594584) false).map Grid.toRows)
private def box12271_8_gram28_left : Option (Grid 12) := box12271_8_gram28_leftRows.map Grid.ofRows
private theorem box12271_8_gram28_left_eq : splitChild? row12271Orientation.signs box12271_8_gram27_left 0 0 0 11 (38066763594584) false = box12271_8_gram28_left := by decide +kernel

private def box12271_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram27_left 0 0 0 11 (38066763594584) true).map Grid.toRows)
private def box12271_8_gram28_right : Option (Grid 12) := box12271_8_gram28_rightRows.map Grid.ofRows
private theorem box12271_8_gram28_right_eq : splitChild? row12271Orientation.signs box12271_8_gram27_left 0 0 0 11 (38066763594584) true = box12271_8_gram28_right := by decide +kernel

private def box12271_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram28_left.bind (run row12271Orientation.signs 32 0xb192b162b152b26151b021b0b12061b992b6b296b28591b292b182b061b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b250512050b850b2b130))).map Grid.toRows)
private def box12271_8_gram29_run0 : Option (Grid 12) := box12271_8_gram29_run0Rows.map Grid.ofRows
private theorem box12271_8_gram29_run0_eq : (box12271_8_gram28_left.bind (run row12271Orientation.signs 32 0xb192b162b152b26151b021b0b12061b992b6b296b28591b292b182b061b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b250512050b850b2b130)) = box12271_8_gram29_run0 := by decide +kernel

private theorem box12271_8_gram29_run : box12271_8_gram28_left.bind (run row12271Orientation.signs 32 0xb192b162b152b26151b021b0b12061b992b6b296b28591b292b182b061b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b250512050b850b2b130) = box12271_8_gram29_run0 :=
  box12271_8_gram29_run0_eq

def box12271_8_gram29 : Tree 12 := .close 32 0xb192b162b152b26151b021b0b12061b992b6b296b28591b292b182b061b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b250512050b850b2b130
private theorem box12271_8_gram29_checked : box12271_8_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram29_run (by decide +kernel)

private def box12271_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram28_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_8_gram30_run0 : Option (Grid 12) := box12271_8_gram30_run0Rows.map Grid.ofRows
private theorem box12271_8_gram30_run0_eq : (box12271_8_gram28_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_8_gram30_run0 := by decide +kernel

private theorem box12271_8_gram30_run : box12271_8_gram28_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_8_gram30_run0 :=
  box12271_8_gram30_run0_eq

def box12271_8_gram30 : Tree 12 := .close 1 0xb130
private theorem box12271_8_gram30_checked : box12271_8_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram30_run (by decide +kernel)

def box12271_8_gram28 : Tree 12 := .split 0 0x0 0 11 (38066763594584) box12271_8_gram29 box12271_8_gram30
private theorem box12271_8_gram28_checked : box12271_8_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram28_run box12271_8_gram28_left_eq box12271_8_gram28_right_eq box12271_8_gram29_checked box12271_8_gram30_checked

private def box12271_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram27_right.bind (run row12271Orientation.signs 5 0xa5b3975353b8a3b763b7))).map Grid.toRows)
private def box12271_8_gram31_run0 : Option (Grid 12) := box12271_8_gram31_run0Rows.map Grid.ofRows
private theorem box12271_8_gram31_run0_eq : (box12271_8_gram27_right.bind (run row12271Orientation.signs 5 0xa5b3975353b8a3b763b7)) = box12271_8_gram31_run0 := by decide +kernel

private theorem box12271_8_gram31_run : box12271_8_gram27_right.bind (run row12271Orientation.signs 5 0xa5b3975353b8a3b763b7) = box12271_8_gram31_run0 :=
  box12271_8_gram31_run0_eq

private def box12271_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram31_run0 0 0 0 11 (39474212244612) false).map Grid.toRows)
private def box12271_8_gram31_left : Option (Grid 12) := box12271_8_gram31_leftRows.map Grid.ofRows
private theorem box12271_8_gram31_left_eq : splitChild? row12271Orientation.signs box12271_8_gram31_run0 0 0 0 11 (39474212244612) false = box12271_8_gram31_left := by decide +kernel

private def box12271_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram31_run0 0 0 0 11 (39474212244612) true).map Grid.toRows)
private def box12271_8_gram31_right : Option (Grid 12) := box12271_8_gram31_rightRows.map Grid.ofRows
private theorem box12271_8_gram31_right_eq : splitChild? row12271Orientation.signs box12271_8_gram31_run0 0 0 0 11 (39474212244612) true = box12271_8_gram31_right := by decide +kernel

private def box12271_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram31_left.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b690b682b5b28591b260b282b02130321032b892b682b5b28582b021b0b12082b5b28582b082b5b28582b082b5b28582b0b25082b550b2b250512050b850b2b130))).map Grid.toRows)
private def box12271_8_gram32_run0 : Option (Grid 12) := box12271_8_gram32_run0Rows.map Grid.ofRows
private theorem box12271_8_gram32_run0_eq : (box12271_8_gram31_left.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b690b682b5b28591b260b282b02130321032b892b682b5b28582b021b0b12082b5b28582b082b5b28582b082b5b28582b0b25082b550b2b250512050b850b2b130)) = box12271_8_gram32_run0 := by decide +kernel

private def box12271_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram32_run0.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b6))).map Grid.toRows)
private def box12271_8_gram32_run32 : Option (Grid 12) := box12271_8_gram32_run32Rows.map Grid.ofRows
private theorem box12271_8_gram32_run32_eq : (box12271_8_gram32_run0.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b6)) = box12271_8_gram32_run32 := by decide +kernel

private def box12271_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram32_run32.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a194))).map Grid.toRows)
private def box12271_8_gram32_run64 : Option (Grid 12) := box12271_8_gram32_run64Rows.map Grid.ofRows
private theorem box12271_8_gram32_run64_eq : (box12271_8_gram32_run32.bind (run row12271Orientation.signs 32 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a194)) = box12271_8_gram32_run64 := by decide +kernel

private def box12271_8_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram32_run64.bind (run row12271Orientation.signs 22 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b9803210))).map Grid.toRows)
private def box12271_8_gram32_run96 : Option (Grid 12) := box12271_8_gram32_run96Rows.map Grid.ofRows
private theorem box12271_8_gram32_run96_eq : (box12271_8_gram32_run64.bind (run row12271Orientation.signs 22 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b9803210)) = box12271_8_gram32_run96 := by decide +kernel

private theorem box12271_8_gram32_run : box12271_8_gram31_left.bind (run row12271Orientation.signs 118 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b690b682b5b28591b260b282b02130321032b892b682b5b28582b021b0b12082b5b28582b082b5b28582b082b5b28582b0b25082b550b2b250512050b850b2b130) = box12271_8_gram32_run96 :=
  run_from_eq row12271Orientation.signs 32 86 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b690b682b5b28591b260b282b02130321032b892b682b5b28582b021b0b12082b5b28582b082b5b28582b082b5b28582b0b25082b550b2b250512050b850b2b130 box12271_8_gram32_run0_eq (run_from_eq row12271Orientation.signs 32 54 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b6 box12271_8_gram32_run32_eq (run_from_eq row12271Orientation.signs 32 22 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a194 box12271_8_gram32_run64_eq (box12271_8_gram32_run96_eq)))

def box12271_8_gram32 : Tree 12 := .close 118 0x219691a461a4a194a983a1838163a653815393b263b26532513292b186b064b091b061b021b0b490b980321092b690b6b196b176b28561a4a194a183a5638163a653815363b260b26532513290b16571a941403182b061b0b98021306320321032b890b6b19682b5b285a19460b2513290b14391903186b082b061b093802130b120321032b890b682b5b285a18391b260b292b1903182b081b09380613021306320b120321032b893b792b690b682b5b28591b260b282b02130321032b892b682b5b28582b021b0b12082b5b28582b082b5b28582b082b5b28582b0b25082b550b2b250512050b850b2b130
private theorem box12271_8_gram32_checked : box12271_8_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram32_run (by decide +kernel)

private def box12271_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram31_right.bind (run row12271Orientation.signs 2 0x50b8b130))).map Grid.toRows)
private def box12271_8_gram33_run0 : Option (Grid 12) := box12271_8_gram33_run0Rows.map Grid.ofRows
private theorem box12271_8_gram33_run0_eq : (box12271_8_gram31_right.bind (run row12271Orientation.signs 2 0x50b8b130)) = box12271_8_gram33_run0 := by decide +kernel

private theorem box12271_8_gram33_run : box12271_8_gram31_right.bind (run row12271Orientation.signs 2 0x50b8b130) = box12271_8_gram33_run0 :=
  box12271_8_gram33_run0_eq

private def box12271_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram33_run0 0 0 3 11 (-148802716686863) false).map Grid.toRows)
private def box12271_8_gram33_left : Option (Grid 12) := box12271_8_gram33_leftRows.map Grid.ofRows
private theorem box12271_8_gram33_left_eq : splitChild? row12271Orientation.signs box12271_8_gram33_run0 0 0 3 11 (-148802716686863) false = box12271_8_gram33_left := by decide +kernel

private def box12271_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram33_run0 0 0 3 11 (-148802716686863) true).map Grid.toRows)
private def box12271_8_gram33_right : Option (Grid 12) := box12271_8_gram33_rightRows.map Grid.ofRows
private theorem box12271_8_gram33_right_eq : splitChild? row12271Orientation.signs box12271_8_gram33_run0 0 0 3 11 (-148802716686863) true = box12271_8_gram33_right := by decide +kernel

private def box12271_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram33_left.bind (run row12271Orientation.signs 32 0xb09660b290b1b251904191b051b021b0b1a491a4a183507391b290b29052605292b140a1b25181b051b021b0512075b850b8a8b7b1a491a4a0b3a183a0837083807387538170b21053b8a8b7a3b7a1b487b370b3b130))).map Grid.toRows)
private def box12271_8_gram34_run0 : Option (Grid 12) := box12271_8_gram34_run0Rows.map Grid.ofRows
private theorem box12271_8_gram34_run0_eq : (box12271_8_gram33_left.bind (run row12271Orientation.signs 32 0xb09660b290b1b251904191b051b021b0b1a491a4a183507391b290b29052605292b140a1b25181b051b021b0512075b850b8a8b7b1a491a4a0b3a183a0837083807387538170b21053b8a8b7a3b7a1b487b370b3b130)) = box12271_8_gram34_run0 := by decide +kernel

private def box12271_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram34_run0.bind (run row12271Orientation.signs 11 0xb09660b290b1b251904191b051b021b0b1a491a4a183))).map Grid.toRows)
private def box12271_8_gram34_run32 : Option (Grid 12) := box12271_8_gram34_run32Rows.map Grid.ofRows
private theorem box12271_8_gram34_run32_eq : (box12271_8_gram34_run0.bind (run row12271Orientation.signs 11 0xb09660b290b1b251904191b051b021b0b1a491a4a183)) = box12271_8_gram34_run32 := by decide +kernel

private theorem box12271_8_gram34_run : box12271_8_gram33_left.bind (run row12271Orientation.signs 43 0xb09660b290b1b251904191b051b021b0b1a491a4a183507391b290b29052605292b140a1b25181b051b021b0512075b850b8a8b7b1a491a4a0b3a183a0837083807387538170b21053b8a8b7a3b7a1b487b370b3b130) = box12271_8_gram34_run32 :=
  run_from_eq row12271Orientation.signs 32 11 0xb09660b290b1b251904191b051b021b0b1a491a4a183507391b290b29052605292b140a1b25181b051b021b0512075b850b8a8b7b1a491a4a0b3a183a0837083807387538170b21053b8a8b7a3b7a1b487b370b3b130 box12271_8_gram34_run0_eq (box12271_8_gram34_run32_eq)

def box12271_8_gram34 : Tree 12 := .close 43 0xb09660b290b1b251904191b051b021b0b1a491a4a183507391b290b29052605292b140a1b25181b051b021b0512075b850b8a8b7b1a491a4a0b3a183a0837083807387538170b21053b8a8b7a3b7a1b487b370b3b130
private theorem box12271_8_gram34_checked : box12271_8_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram34_run (by decide +kernel)

private def box12271_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram33_right.bind (run row12271Orientation.signs 31 0xb190b160b91061b9b196619490b191b061b0612090b691a4b193a1836052903191a4a9b3a8b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_8_gram35_run0 : Option (Grid 12) := box12271_8_gram35_run0Rows.map Grid.ofRows
private theorem box12271_8_gram35_run0_eq : (box12271_8_gram33_right.bind (run row12271Orientation.signs 31 0xb190b160b91061b9b196619490b191b061b0612090b691a4b193a1836052903191a4a9b3a8b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3)) = box12271_8_gram35_run0 := by decide +kernel

private theorem box12271_8_gram35_run : box12271_8_gram33_right.bind (run row12271Orientation.signs 31 0xb190b160b91061b9b196619490b191b061b0612090b691a4b193a1836052903191a4a9b3a8b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3) = box12271_8_gram35_run0 :=
  box12271_8_gram35_run0_eq

def box12271_8_gram35 : Tree 12 := .close 31 0xb190b160b91061b9b196619490b191b061b0612090b691a4b193a1836052903191a4a9b3a8b365b3b183a183817393b863b853b8a8b7a3b793b763b787b3
private theorem box12271_8_gram35_checked : box12271_8_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram35_run (by decide +kernel)

def box12271_8_gram33 : Tree 12 := .split 2 0x50b8b130 3 11 (-148802716686863) box12271_8_gram34 box12271_8_gram35
private theorem box12271_8_gram33_checked : box12271_8_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram33_run box12271_8_gram33_left_eq box12271_8_gram33_right_eq box12271_8_gram34_checked box12271_8_gram35_checked

def box12271_8_gram31 : Tree 12 := .split 5 0xa5b3975353b8a3b763b7 0 11 (39474212244612) box12271_8_gram32 box12271_8_gram33
private theorem box12271_8_gram31_checked : box12271_8_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram31_run box12271_8_gram31_left_eq box12271_8_gram31_right_eq box12271_8_gram32_checked box12271_8_gram33_checked

def box12271_8_gram27 : Tree 12 := .split 0 0x0 3 11 (-168239413224878) box12271_8_gram28 box12271_8_gram31
private theorem box12271_8_gram27_checked : box12271_8_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram27_run box12271_8_gram27_left_eq box12271_8_gram27_right_eq box12271_8_gram28_checked box12271_8_gram31_checked

private def box12271_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram26_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130))).map Grid.toRows)
private def box12271_8_gram36_run0 : Option (Grid 12) := box12271_8_gram36_run0Rows.map Grid.ofRows
private theorem box12271_8_gram36_run0_eq : (box12271_8_gram26_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130)) = box12271_8_gram36_run0 := by decide +kernel

private theorem box12271_8_gram36_run : box12271_8_gram26_right.bind (run row12271Orientation.signs 6 0xb28582b5b28582b5b210b130) = box12271_8_gram36_run0 :=
  box12271_8_gram36_run0_eq

private def box12271_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram36_run0 0 0 0 11 (87370953403554) false).map Grid.toRows)
private def box12271_8_gram36_left : Option (Grid 12) := box12271_8_gram36_leftRows.map Grid.ofRows
private theorem box12271_8_gram36_left_eq : splitChild? row12271Orientation.signs box12271_8_gram36_run0 0 0 0 11 (87370953403554) false = box12271_8_gram36_left := by decide +kernel

private def box12271_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram36_run0 0 0 0 11 (87370953403554) true).map Grid.toRows)
private def box12271_8_gram36_right : Option (Grid 12) := box12271_8_gram36_rightRows.map Grid.ofRows
private theorem box12271_8_gram36_right_eq : splitChild? row12271Orientation.signs box12271_8_gram36_run0 0 0 0 11 (87370953403554) true = box12271_8_gram36_right := by decide +kernel

private def box12271_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram36_left.bind (run row12271Orientation.signs 22 0x10b3b152513251b02130321053b832a8a3b7a2b582b550b2a2b021b05120b310b21050b8a0b321b0b130b120))).map Grid.toRows)
private def box12271_8_gram37_run0 : Option (Grid 12) := box12271_8_gram37_run0Rows.map Grid.ofRows
private theorem box12271_8_gram37_run0_eq : (box12271_8_gram36_left.bind (run row12271Orientation.signs 22 0x10b3b152513251b02130321053b832a8a3b7a2b582b550b2a2b021b05120b310b21050b8a0b321b0b130b120)) = box12271_8_gram37_run0 := by decide +kernel

private theorem box12271_8_gram37_run : box12271_8_gram36_left.bind (run row12271Orientation.signs 22 0x10b3b152513251b02130321053b832a8a3b7a2b582b550b2a2b021b05120b310b21050b8a0b321b0b130b120) = box12271_8_gram37_run0 :=
  box12271_8_gram37_run0_eq

def box12271_8_gram37 : Tree 12 := .close 22 0x10b3b152513251b02130321053b832a8a3b7a2b582b550b2a2b021b05120b310b21050b8a0b321b0b130b120
private theorem box12271_8_gram37_checked : box12271_8_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram37_run (by decide +kernel)

private def box12271_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram36_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_8_gram38_run0 : Option (Grid 12) := box12271_8_gram38_run0Rows.map Grid.ofRows
private theorem box12271_8_gram38_run0_eq : (box12271_8_gram36_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_8_gram38_run0 := by decide +kernel

private theorem box12271_8_gram38_run : box12271_8_gram36_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_8_gram38_run0 :=
  box12271_8_gram38_run0_eq

def box12271_8_gram38 : Tree 12 := .close 1 0xb130
private theorem box12271_8_gram38_checked : box12271_8_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram38_run (by decide +kernel)

def box12271_8_gram36 : Tree 12 := .split 6 0xb28582b5b28582b5b210b130 0 11 (87370953403554) box12271_8_gram37 box12271_8_gram38
private theorem box12271_8_gram36_checked : box12271_8_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram36_run box12271_8_gram36_left_eq box12271_8_gram36_right_eq box12271_8_gram37_checked box12271_8_gram38_checked

def box12271_8_gram26 : Tree 12 := .split 0 0x0 0 11 (63422582824083) box12271_8_gram27 box12271_8_gram36
private theorem box12271_8_gram26_checked : box12271_8_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram26_run box12271_8_gram26_left_eq box12271_8_gram26_right_eq box12271_8_gram27_checked box12271_8_gram36_checked

private def box12271_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram25_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7))).map Grid.toRows)
private def box12271_8_gram39_run0 : Option (Grid 12) := box12271_8_gram39_run0Rows.map Grid.ofRows
private theorem box12271_8_gram39_run0_eq : (box12271_8_gram25_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7)) = box12271_8_gram39_run0 := by decide +kernel

private theorem box12271_8_gram39_run : box12271_8_gram25_right.bind (run row12271Orientation.signs 4 0x93b863b893b763b7) = box12271_8_gram39_run0 :=
  box12271_8_gram39_run0_eq

private def box12271_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram39_run0 0 0 0 11 (63422582824083) false).map Grid.toRows)
private def box12271_8_gram39_left : Option (Grid 12) := box12271_8_gram39_leftRows.map Grid.ofRows
private theorem box12271_8_gram39_left_eq : splitChild? row12271Orientation.signs box12271_8_gram39_run0 0 0 0 11 (63422582824083) false = box12271_8_gram39_left := by decide +kernel

private def box12271_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram39_run0 0 0 0 11 (63422582824083) true).map Grid.toRows)
private def box12271_8_gram39_right : Option (Grid 12) := box12271_8_gram39_rightRows.map Grid.ofRows
private theorem box12271_8_gram39_right_eq : splitChild? row12271Orientation.signs box12271_8_gram39_run0 0 0 0 11 (63422582824083) true = box12271_8_gram39_right := by decide +kernel

private def box12271_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram39_left.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_8_gram40_run0 : Option (Grid 12) := box12271_8_gram40_run0Rows.map Grid.ofRows
private theorem box12271_8_gram40_run0_eq : (box12271_8_gram39_left.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_8_gram40_run0 := by decide +kernel

private theorem box12271_8_gram40_run : box12271_8_gram39_left.bind (run row12271Orientation.signs 1 0x50b8) = box12271_8_gram40_run0 :=
  box12271_8_gram40_run0_eq

private def box12271_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram40_run0 0 0 3 11 (-90492627072818) false).map Grid.toRows)
private def box12271_8_gram40_left : Option (Grid 12) := box12271_8_gram40_leftRows.map Grid.ofRows
private theorem box12271_8_gram40_left_eq : splitChild? row12271Orientation.signs box12271_8_gram40_run0 0 0 3 11 (-90492627072818) false = box12271_8_gram40_left := by decide +kernel

private def box12271_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram40_run0 0 0 3 11 (-90492627072818) true).map Grid.toRows)
private def box12271_8_gram40_right : Option (Grid 12) := box12271_8_gram40_rightRows.map Grid.ofRows
private theorem box12271_8_gram40_right_eq : splitChild? row12271Orientation.signs box12271_8_gram40_run0 0 0 3 11 (-90492627072818) true = box12271_8_gram40_right := by decide +kernel

private def box12271_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram40_left.bind (run row12271Orientation.signs 27 0x6052213065a7a6b363b886b0605265a7a6b363b886b0605265a7a6b363b886b03260605265a7a9b3a5b3978353b870b8a3b787b3a6b3))).map Grid.toRows)
private def box12271_8_gram41_run0 : Option (Grid 12) := box12271_8_gram41_run0Rows.map Grid.ofRows
private theorem box12271_8_gram41_run0_eq : (box12271_8_gram40_left.bind (run row12271Orientation.signs 27 0x6052213065a7a6b363b886b0605265a7a6b363b886b0605265a7a6b363b886b03260605265a7a9b3a5b3978353b870b8a3b787b3a6b3)) = box12271_8_gram41_run0 := by decide +kernel

private theorem box12271_8_gram41_run : box12271_8_gram40_left.bind (run row12271Orientation.signs 27 0x6052213065a7a6b363b886b0605265a7a6b363b886b0605265a7a6b363b886b03260605265a7a9b3a5b3978353b870b8a3b787b3a6b3) = box12271_8_gram41_run0 :=
  box12271_8_gram41_run0_eq

private def box12271_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram41_run0 0 0 0 11 (39474212244612) false).map Grid.toRows)
private def box12271_8_gram41_left : Option (Grid 12) := box12271_8_gram41_leftRows.map Grid.ofRows
private theorem box12271_8_gram41_left_eq : splitChild? row12271Orientation.signs box12271_8_gram41_run0 0 0 0 11 (39474212244612) false = box12271_8_gram41_left := by decide +kernel

private def box12271_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram41_run0 0 0 0 11 (39474212244612) true).map Grid.toRows)
private def box12271_8_gram41_right : Option (Grid 12) := box12271_8_gram41_rightRows.map Grid.ofRows
private theorem box12271_8_gram41_right_eq : splitChild? row12271Orientation.signs box12271_8_gram41_run0 0 0 0 11 (39474212244612) true = box12271_8_gram41_right := by decide +kernel

private def box12271_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram41_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0))).map Grid.toRows)
private def box12271_8_gram42_run0 : Option (Grid 12) := box12271_8_gram42_run0Rows.map Grid.ofRows
private theorem box12271_8_gram42_run0_eq : (box12271_8_gram41_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0)) = box12271_8_gram42_run0 := by decide +kernel

private theorem box12271_8_gram42_run : box12271_8_gram41_left.bind (run row12271Orientation.signs 4 0x60b3608386b063b0) = box12271_8_gram42_run0 :=
  box12271_8_gram42_run0_eq

def box12271_8_gram42 : Tree 12 := .close 4 0x60b3608386b063b0
private theorem box12271_8_gram42_checked : box12271_8_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram42_run (by decide +kernel)

private def box12271_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram41_right.bind (run row12271Orientation.signs 32 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0326021306320321065a7a6b36573605232602130321063b865a7a6b3605286b0326021306320321065a7a6b3605221305120321063b850b886b0326021303210))).map Grid.toRows)
private def box12271_8_gram43_run0 : Option (Grid 12) := box12271_8_gram43_run0Rows.map Grid.ofRows
private theorem box12271_8_gram43_run0_eq : (box12271_8_gram41_right.bind (run row12271Orientation.signs 32 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0326021306320321065a7a6b36573605232602130321063b865a7a6b3605286b0326021306320321065a7a6b3605221305120321063b850b886b0326021303210)) = box12271_8_gram43_run0 := by decide +kernel

private def box12271_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram43_run0.bind (run row12271Orientation.signs 22 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0))).map Grid.toRows)
private def box12271_8_gram43_run32 : Option (Grid 12) := box12271_8_gram43_run32Rows.map Grid.ofRows
private theorem box12271_8_gram43_run32_eq : (box12271_8_gram43_run0.bind (run row12271Orientation.signs 22 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0)) = box12271_8_gram43_run32 := by decide +kernel

private theorem box12271_8_gram43_run : box12271_8_gram41_right.bind (run row12271Orientation.signs 54 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0326021306320321065a7a6b36573605232602130321063b865a7a6b3605286b0326021306320321065a7a6b3605221305120321063b850b886b0326021303210) = box12271_8_gram43_run32 :=
  run_from_eq row12271Orientation.signs 32 22 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0326021306320321065a7a6b36573605232602130321063b865a7a6b3605286b0326021306320321065a7a6b3605221305120321063b850b886b0326021303210 box12271_8_gram43_run0_eq (box12271_8_gram43_run32_eq)

def box12271_8_gram43 : Tree 12 := .close 54 0x60b360736352709165719031326063206120321065a790b691a4a6b3a18381638153615361526052513286b0326021306320321065a7a6b36573605232602130321063b865a7a6b3605286b0326021306320321065a7a6b3605221305120321063b850b886b0326021303210
private theorem box12271_8_gram43_checked : box12271_8_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram43_run (by decide +kernel)

def box12271_8_gram41 : Tree 12 := .split 27 0x6052213065a7a6b363b886b0605265a7a6b363b886b0605265a7a6b363b886b03260605265a7a9b3a5b3978353b870b8a3b787b3a6b3 0 11 (39474212244612) box12271_8_gram42 box12271_8_gram43
private theorem box12271_8_gram41_checked : box12271_8_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram41_run box12271_8_gram41_left_eq box12271_8_gram41_right_eq box12271_8_gram42_checked box12271_8_gram43_checked

private def box12271_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram40_right.bind (run row12271Orientation.signs 11 0xb053506265b860b8b39886b793b753b7b6a7a68787b3))).map Grid.toRows)
private def box12271_8_gram44_run0 : Option (Grid 12) := box12271_8_gram44_run0Rows.map Grid.ofRows
private theorem box12271_8_gram44_run0_eq : (box12271_8_gram40_right.bind (run row12271Orientation.signs 11 0xb053506265b860b8b39886b793b753b7b6a7a68787b3)) = box12271_8_gram44_run0 := by decide +kernel

private theorem box12271_8_gram44_run : box12271_8_gram40_right.bind (run row12271Orientation.signs 11 0xb053506265b860b8b39886b793b753b7b6a7a68787b3) = box12271_8_gram44_run0 :=
  box12271_8_gram44_run0_eq

def box12271_8_gram44 : Tree 12 := .close 11 0xb053506265b860b8b39886b793b753b7b6a7a68787b3
private theorem box12271_8_gram44_checked : box12271_8_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram44_run (by decide +kernel)

def box12271_8_gram40 : Tree 12 := .split 1 0x50b8 3 11 (-90492627072818) box12271_8_gram41 box12271_8_gram44
private theorem box12271_8_gram40_checked : box12271_8_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram40_run box12271_8_gram40_left_eq box12271_8_gram40_right_eq box12271_8_gram41_checked box12271_8_gram44_checked

private def box12271_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram39_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_8_gram45_run0 : Option (Grid 12) := box12271_8_gram45_run0Rows.map Grid.ofRows
private theorem box12271_8_gram45_run0_eq : (box12271_8_gram39_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_8_gram45_run0 := by decide +kernel

private theorem box12271_8_gram45_run : box12271_8_gram39_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_8_gram45_run0 :=
  box12271_8_gram45_run0_eq

private def box12271_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram45_run0 0 0 3 11 (-90492627072818) false).map Grid.toRows)
private def box12271_8_gram45_left : Option (Grid 12) := box12271_8_gram45_leftRows.map Grid.ofRows
private theorem box12271_8_gram45_left_eq : splitChild? row12271Orientation.signs box12271_8_gram45_run0 0 0 3 11 (-90492627072818) false = box12271_8_gram45_left := by decide +kernel

private def box12271_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram45_run0 0 0 3 11 (-90492627072818) true).map Grid.toRows)
private def box12271_8_gram45_right : Option (Grid 12) := box12271_8_gram45_rightRows.map Grid.ofRows
private theorem box12271_8_gram45_right_eq : splitChild? row12271Orientation.signs box12271_8_gram45_run0 0 0 3 11 (-90492627072818) true = box12271_8_gram45_right := by decide +kernel

private def box12271_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram45_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_8_gram46_run0 : Option (Grid 12) := box12271_8_gram46_run0Rows.map Grid.ofRows
private theorem box12271_8_gram46_run0_eq : (box12271_8_gram45_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3)) = box12271_8_gram46_run0 := by decide +kernel

private theorem box12271_8_gram46_run : box12271_8_gram45_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3) = box12271_8_gram46_run0 :=
  box12271_8_gram46_run0_eq

private def box12271_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram46_run0 0 0 0 11 (87370953403554) false).map Grid.toRows)
private def box12271_8_gram46_left : Option (Grid 12) := box12271_8_gram46_leftRows.map Grid.ofRows
private theorem box12271_8_gram46_left_eq : splitChild? row12271Orientation.signs box12271_8_gram46_run0 0 0 0 11 (87370953403554) false = box12271_8_gram46_left := by decide +kernel

private def box12271_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram46_run0 0 0 0 11 (87370953403554) true).map Grid.toRows)
private def box12271_8_gram46_right : Option (Grid 12) := box12271_8_gram46_rightRows.map Grid.ofRows
private theorem box12271_8_gram46_right_eq : splitChild? row12271Orientation.signs box12271_8_gram46_run0 0 0 0 11 (87370953403554) true = box12271_8_gram46_right := by decide +kernel

private def box12271_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram46_left.bind (run row12271Orientation.signs 11 0x213032102130321021303210213032606052512050b8))).map Grid.toRows)
private def box12271_8_gram47_run0 : Option (Grid 12) := box12271_8_gram47_run0Rows.map Grid.ofRows
private theorem box12271_8_gram47_run0_eq : (box12271_8_gram46_left.bind (run row12271Orientation.signs 11 0x213032102130321021303210213032606052512050b8)) = box12271_8_gram47_run0 := by decide +kernel

private theorem box12271_8_gram47_run : box12271_8_gram46_left.bind (run row12271Orientation.signs 11 0x213032102130321021303210213032606052512050b8) = box12271_8_gram47_run0 :=
  box12271_8_gram47_run0_eq

private def box12271_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram47_run0 0 0 3 11 (-109929323610833) false).map Grid.toRows)
private def box12271_8_gram47_left : Option (Grid 12) := box12271_8_gram47_leftRows.map Grid.ofRows
private theorem box12271_8_gram47_left_eq : splitChild? row12271Orientation.signs box12271_8_gram47_run0 0 0 3 11 (-109929323610833) false = box12271_8_gram47_left := by decide +kernel

private def box12271_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram47_run0 0 0 3 11 (-109929323610833) true).map Grid.toRows)
private def box12271_8_gram47_right : Option (Grid 12) := box12271_8_gram47_rightRows.map Grid.ofRows
private theorem box12271_8_gram47_right_eq : splitChild? row12271Orientation.signs box12271_8_gram47_run0 0 0 3 11 (-109929323610833) true = box12271_8_gram47_right := by decide +kernel

private def box12271_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram47_left.bind (run row12271Orientation.signs 18 0xb91090b691a4a9b3b193a1536052903153b8a3b765a791a4a9b3a5b375b3a15351b0b130))).map Grid.toRows)
private def box12271_8_gram48_run0 : Option (Grid 12) := box12271_8_gram48_run0Rows.map Grid.ofRows
private theorem box12271_8_gram48_run0_eq : (box12271_8_gram47_left.bind (run row12271Orientation.signs 18 0xb91090b691a4a9b3b193a1536052903153b8a3b765a791a4a9b3a5b375b3a15351b0b130)) = box12271_8_gram48_run0 := by decide +kernel

private theorem box12271_8_gram48_run : box12271_8_gram47_left.bind (run row12271Orientation.signs 18 0xb91090b691a4a9b3b193a1536052903153b8a3b765a791a4a9b3a5b375b3a15351b0b130) = box12271_8_gram48_run0 :=
  box12271_8_gram48_run0_eq

def box12271_8_gram48 : Tree 12 := .close 18 0xb91090b691a4a9b3b193a1536052903153b8a3b765a791a4a9b3a5b375b3a15351b0b130
private theorem box12271_8_gram48_checked : box12271_8_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram48_run (by decide +kernel)

private def box12271_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram47_right.bind (run row12271Orientation.signs 15 0xb3626352b67161b0b1306130b12063b853b865a732b6a6b3a5b3b2533210))).map Grid.toRows)
private def box12271_8_gram49_run0 : Option (Grid 12) := box12271_8_gram49_run0Rows.map Grid.ofRows
private theorem box12271_8_gram49_run0_eq : (box12271_8_gram47_right.bind (run row12271Orientation.signs 15 0xb3626352b67161b0b1306130b12063b853b865a732b6a6b3a5b3b2533210)) = box12271_8_gram49_run0 := by decide +kernel

private theorem box12271_8_gram49_run : box12271_8_gram47_right.bind (run row12271Orientation.signs 15 0xb3626352b67161b0b1306130b12063b853b865a732b6a6b3a5b3b2533210) = box12271_8_gram49_run0 :=
  box12271_8_gram49_run0_eq

def box12271_8_gram49 : Tree 12 := .close 15 0xb3626352b67161b0b1306130b12063b853b865a732b6a6b3a5b3b2533210
private theorem box12271_8_gram49_checked : box12271_8_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram49_run (by decide +kernel)

def box12271_8_gram47 : Tree 12 := .split 11 0x213032102130321021303210213032606052512050b8 3 11 (-109929323610833) box12271_8_gram48 box12271_8_gram49
private theorem box12271_8_gram47_checked : box12271_8_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram47_run box12271_8_gram47_left_eq box12271_8_gram47_right_eq box12271_8_gram48_checked box12271_8_gram49_checked

private def box12271_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram46_right.bind (run row12271Orientation.signs 32 0xa2b1a231a1b021b0b2a0b1a0a2103210b285a194a9b3a0b1a031a2b091b021b0b980b12082b5b285a19490b191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120))).map Grid.toRows)
private def box12271_8_gram50_run0 : Option (Grid 12) := box12271_8_gram50_run0Rows.map Grid.ofRows
private theorem box12271_8_gram50_run0_eq : (box12271_8_gram46_right.bind (run row12271Orientation.signs 32 0xa2b1a231a1b021b0b2a0b1a0a2103210b285a194a9b3a0b1a031a2b091b021b0b980b12082b5b285a19490b191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120)) = box12271_8_gram50_run0 := by decide +kernel

private def box12271_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram50_run0.bind (run row12271Orientation.signs 6 0xa2b1a231a1b021b0b2a0b1a0))).map Grid.toRows)
private def box12271_8_gram50_run32 : Option (Grid 12) := box12271_8_gram50_run32Rows.map Grid.ofRows
private theorem box12271_8_gram50_run32_eq : (box12271_8_gram50_run0.bind (run row12271Orientation.signs 6 0xa2b1a231a1b021b0b2a0b1a0)) = box12271_8_gram50_run32 := by decide +kernel

private theorem box12271_8_gram50_run : box12271_8_gram46_right.bind (run row12271Orientation.signs 38 0xa2b1a231a1b021b0b2a0b1a0a2103210b285a194a9b3a0b1a031a2b091b021b0b980b12082b5b285a19490b191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120) = box12271_8_gram50_run32 :=
  run_from_eq row12271Orientation.signs 32 6 0xa2b1a231a1b021b0b2a0b1a0a2103210b285a194a9b3a0b1a031a2b091b021b0b980b12082b5b285a19490b191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120 box12271_8_gram50_run0_eq (box12271_8_gram50_run32_eq)

def box12271_8_gram50 : Tree 12 := .close 38 0xa2b1a231a1b021b0b2a0b1a0a2103210b285a194a9b3a0b1a031a2b091b021b0b980b12082b5b285a19490b191b0b12082b5b285903182b591a4a15351b05120b21090b850b8a0b3b130b120
private theorem box12271_8_gram50_checked : box12271_8_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram50_run (by decide +kernel)

def box12271_8_gram46 : Tree 12 := .split 6 0x65a7a9b3a5b353b8a3b7a6b3 0 11 (87370953403554) box12271_8_gram47 box12271_8_gram50
private theorem box12271_8_gram46_checked : box12271_8_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram46_run box12271_8_gram46_left_eq box12271_8_gram46_right_eq box12271_8_gram47_checked box12271_8_gram50_checked

private def box12271_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram45_right.bind (run row12271Orientation.signs 5 0x7396978393b863b787b3))).map Grid.toRows)
private def box12271_8_gram51_run0 : Option (Grid 12) := box12271_8_gram51_run0Rows.map Grid.ofRows
private theorem box12271_8_gram51_run0_eq : (box12271_8_gram45_right.bind (run row12271Orientation.signs 5 0x7396978393b863b787b3)) = box12271_8_gram51_run0 := by decide +kernel

private theorem box12271_8_gram51_run : box12271_8_gram45_right.bind (run row12271Orientation.signs 5 0x7396978393b863b787b3) = box12271_8_gram51_run0 :=
  box12271_8_gram51_run0_eq

def box12271_8_gram51 : Tree 12 := .close 5 0x7396978393b863b787b3
private theorem box12271_8_gram51_checked : box12271_8_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram51_run (by decide +kernel)

def box12271_8_gram45 : Tree 12 := .split 1 0xb120 3 11 (-90492627072818) box12271_8_gram46 box12271_8_gram51
private theorem box12271_8_gram45_checked : box12271_8_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram45_run box12271_8_gram45_left_eq box12271_8_gram45_right_eq box12271_8_gram46_checked box12271_8_gram51_checked

def box12271_8_gram39 : Tree 12 := .split 4 0x93b863b893b763b7 0 11 (63422582824083) box12271_8_gram40 box12271_8_gram45
private theorem box12271_8_gram39_checked : box12271_8_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram39_run box12271_8_gram39_left_eq box12271_8_gram39_right_eq box12271_8_gram40_checked box12271_8_gram45_checked

def box12271_8_gram25 : Tree 12 := .split 0 0x0 3 11 (-129366020148848) box12271_8_gram26 box12271_8_gram39
private theorem box12271_8_gram25_checked : box12271_8_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram25_run box12271_8_gram25_left_eq box12271_8_gram25_right_eq box12271_8_gram26_checked box12271_8_gram39_checked

private def box12271_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram24_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120))).map Grid.toRows)
private def box12271_8_gram52_run0 : Option (Grid 12) := box12271_8_gram52_run0Rows.map Grid.ofRows
private theorem box12271_8_gram52_run0_eq : (box12271_8_gram24_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120)) = box12271_8_gram52_run0 := by decide +kernel

private theorem box12271_8_gram52_run : box12271_8_gram24_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120) = box12271_8_gram52_run0 :=
  box12271_8_gram52_run0_eq

private def box12271_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram52_run0 0 0 0 11 (159216065141966) false).map Grid.toRows)
private def box12271_8_gram52_left : Option (Grid 12) := box12271_8_gram52_leftRows.map Grid.ofRows
private theorem box12271_8_gram52_left_eq : splitChild? row12271Orientation.signs box12271_8_gram52_run0 0 0 0 11 (159216065141966) false = box12271_8_gram52_left := by decide +kernel

private def box12271_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram52_run0 0 0 0 11 (159216065141966) true).map Grid.toRows)
private def box12271_8_gram52_right : Option (Grid 12) := box12271_8_gram52_rightRows.map Grid.ofRows
private theorem box12271_8_gram52_right_eq : splitChild? row12271Orientation.signs box12271_8_gram52_run0 0 0 0 11 (159216065141966) true = box12271_8_gram52_right := by decide +kernel

private def box12271_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram52_left.bind (run row12271Orientation.signs 18 0x9031917090319170903191a4a183817070b9a9839783321093b8a3b793b721b0b130b310))).map Grid.toRows)
private def box12271_8_gram53_run0 : Option (Grid 12) := box12271_8_gram53_run0Rows.map Grid.ofRows
private theorem box12271_8_gram53_run0_eq : (box12271_8_gram52_left.bind (run row12271Orientation.signs 18 0x9031917090319170903191a4a183817070b9a9839783321093b8a3b793b721b0b130b310)) = box12271_8_gram53_run0 := by decide +kernel

private theorem box12271_8_gram53_run : box12271_8_gram52_left.bind (run row12271Orientation.signs 18 0x9031917090319170903191a4a183817070b9a9839783321093b8a3b793b721b0b130b310) = box12271_8_gram53_run0 :=
  box12271_8_gram53_run0_eq

private def box12271_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram53_run0 0 0 3 11 (-87808887711099) false).map Grid.toRows)
private def box12271_8_gram53_left : Option (Grid 12) := box12271_8_gram53_leftRows.map Grid.ofRows
private theorem box12271_8_gram53_left_eq : splitChild? row12271Orientation.signs box12271_8_gram53_run0 0 0 3 11 (-87808887711099) false = box12271_8_gram53_left := by decide +kernel

private def box12271_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_8_gram53_run0 0 0 3 11 (-87808887711099) true).map Grid.toRows)
private def box12271_8_gram53_right : Option (Grid 12) := box12271_8_gram53_rightRows.map Grid.ofRows
private theorem box12271_8_gram53_right_eq : splitChild? row12271Orientation.signs box12271_8_gram53_run0 0 0 3 11 (-87808887711099) true = box12271_8_gram53_right := by decide +kernel

private def box12271_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram53_left.bind (run row12271Orientation.signs 21 0xa352a2b1b2a1a2312130a210321053b832a8a3b7a2b582b5a194a9b3a5b3a0b3a2b021b09170b230b130))).map Grid.toRows)
private def box12271_8_gram54_run0 : Option (Grid 12) := box12271_8_gram54_run0Rows.map Grid.ofRows
private theorem box12271_8_gram54_run0_eq : (box12271_8_gram53_left.bind (run row12271Orientation.signs 21 0xa352a2b1b2a1a2312130a210321053b832a8a3b7a2b582b5a194a9b3a5b3a0b3a2b021b09170b230b130)) = box12271_8_gram54_run0 := by decide +kernel

private theorem box12271_8_gram54_run : box12271_8_gram53_left.bind (run row12271Orientation.signs 21 0xa352a2b1b2a1a2312130a210321053b832a8a3b7a2b582b5a194a9b3a5b3a0b3a2b021b09170b230b130) = box12271_8_gram54_run0 :=
  box12271_8_gram54_run0_eq

def box12271_8_gram54 : Tree 12 := .close 21 0xa352a2b1b2a1a2312130a210321053b832a8a3b7a2b582b5a194a9b3a5b3a0b3a2b021b09170b230b130
private theorem box12271_8_gram54_checked : box12271_8_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box12271_8_gram54_run (by decide +kernel)

private def box12271_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram53_right.bind (run row12271Orientation.signs 5 0x971097b891a4a9b387b3))).map Grid.toRows)
private def box12271_8_gram55_run0 : Option (Grid 12) := box12271_8_gram55_run0Rows.map Grid.ofRows
private theorem box12271_8_gram55_run0_eq : (box12271_8_gram53_right.bind (run row12271Orientation.signs 5 0x971097b891a4a9b387b3)) = box12271_8_gram55_run0 := by decide +kernel

private theorem box12271_8_gram55_run : box12271_8_gram53_right.bind (run row12271Orientation.signs 5 0x971097b891a4a9b387b3) = box12271_8_gram55_run0 :=
  box12271_8_gram55_run0_eq

def box12271_8_gram55 : Tree 12 := .close 5 0x971097b891a4a9b387b3
private theorem box12271_8_gram55_checked : box12271_8_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram55_run (by decide +kernel)

def box12271_8_gram53 : Tree 12 := .split 18 0x9031917090319170903191a4a183817070b9a9839783321093b8a3b793b721b0b130b310 3 11 (-87808887711099) box12271_8_gram54 box12271_8_gram55
private theorem box12271_8_gram53_checked : box12271_8_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box12271_8_gram53_run box12271_8_gram53_left_eq box12271_8_gram53_right_eq box12271_8_gram54_checked box12271_8_gram55_checked

private def box12271_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_8_gram52_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_8_gram56_run0 : Option (Grid 12) := box12271_8_gram56_run0Rows.map Grid.ofRows
private theorem box12271_8_gram56_run0_eq : (box12271_8_gram52_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_8_gram56_run0 := by decide +kernel

private theorem box12271_8_gram56_run : box12271_8_gram52_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_8_gram56_run0 :=
  box12271_8_gram56_run0_eq

def box12271_8_gram56 : Tree 12 := .close 1 0xb130
private theorem box12271_8_gram56_checked : box12271_8_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box12271_8_gram56_run (by decide +kernel)

def box12271_8_gram52 : Tree 12 := .split 4 0xa0b890b887b0b120 0 11 (159216065141966) box12271_8_gram53 box12271_8_gram56
private theorem box12271_8_gram52_checked : box12271_8_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram52_run box12271_8_gram52_left_eq box12271_8_gram52_right_eq box12271_8_gram53_checked box12271_8_gram56_checked

def box12271_8_gram24 : Tree 12 := .split 1 0x90b8 0 11 (111319323983025) box12271_8_gram25 box12271_8_gram52
theorem box12271_8_gram24_checked : box12271_8_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_8_gram24_run box12271_8_gram24_left_eq box12271_8_gram24_right_eq box12271_8_gram25_checked box12271_8_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
