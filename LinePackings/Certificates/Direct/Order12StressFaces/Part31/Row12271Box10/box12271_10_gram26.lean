module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.Bounds

/-! # Gram checks for row 12271 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_10_gram26_run0 : Option (Grid 12) := box12271_10_gram26_run0Rows.map Grid.ofRows
private theorem box12271_10_gram26_run0_eq : (box12271_10_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_10_gram26_run0 := by decide +kernel

private theorem box12271_10_gram26_run : box12271_10_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_10_gram26_run0 :=
  box12271_10_gram26_run0_eq

private def box12271_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram26_run0 0 0 0 11 (112516547808105) false).map Grid.toRows)
private def box12271_10_gram26_left : Option (Grid 12) := box12271_10_gram26_leftRows.map Grid.ofRows
private theorem box12271_10_gram26_left_eq : splitChild? row12271Orientation.signs box12271_10_gram26_run0 0 0 0 11 (112516547808105) false = box12271_10_gram26_left := by decide +kernel

private def box12271_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram26_run0 0 0 0 11 (112516547808105) true).map Grid.toRows)
private def box12271_10_gram26_right : Option (Grid 12) := box12271_10_gram26_rightRows.map Grid.ofRows
private theorem box12271_10_gram26_right_eq : splitChild? row12271Orientation.signs box12271_10_gram26_run0 0 0 0 11 (112516547808105) true = box12271_10_gram26_right := by decide +kernel

private theorem box12271_10_gram27_run : box12271_10_gram26_left.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram26_left :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram26_left

private def box12271_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram26_left 0 0 3 11 (-130641247215583) false).map Grid.toRows)
private def box12271_10_gram27_left : Option (Grid 12) := box12271_10_gram27_leftRows.map Grid.ofRows
private theorem box12271_10_gram27_left_eq : splitChild? row12271Orientation.signs box12271_10_gram26_left 0 0 3 11 (-130641247215583) false = box12271_10_gram27_left := by decide +kernel

private def box12271_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram26_left 0 0 3 11 (-130641247215583) true).map Grid.toRows)
private def box12271_10_gram27_right : Option (Grid 12) := box12271_10_gram27_rightRows.map Grid.ofRows
private theorem box12271_10_gram27_right_eq : splitChild? row12271Orientation.signs box12271_10_gram26_left 0 0 3 11 (-130641247215583) true = box12271_10_gram27_right := by decide +kernel

private def box12271_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram27_left.bind (run row12271Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12271_10_gram28_run0 : Option (Grid 12) := box12271_10_gram28_run0Rows.map Grid.ofRows
private theorem box12271_10_gram28_run0_eq : (box12271_10_gram27_left.bind (run row12271Orientation.signs 1 0xa083)) = box12271_10_gram28_run0 := by decide +kernel

private theorem box12271_10_gram28_run : box12271_10_gram27_left.bind (run row12271Orientation.signs 1 0xa083) = box12271_10_gram28_run0 :=
  box12271_10_gram28_run0_eq

private def box12271_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram28_run0 0 0 0 11 (64848982654770) false).map Grid.toRows)
private def box12271_10_gram28_left : Option (Grid 12) := box12271_10_gram28_leftRows.map Grid.ofRows
private theorem box12271_10_gram28_left_eq : splitChild? row12271Orientation.signs box12271_10_gram28_run0 0 0 0 11 (64848982654770) false = box12271_10_gram28_left := by decide +kernel

private def box12271_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram28_run0 0 0 0 11 (64848982654770) true).map Grid.toRows)
private def box12271_10_gram28_right : Option (Grid 12) := box12271_10_gram28_rightRows.map Grid.ofRows
private theorem box12271_10_gram28_right_eq : splitChild? row12271Orientation.signs box12271_10_gram28_run0 0 0 0 11 (64848982654770) true = box12271_10_gram28_right := by decide +kernel

private theorem box12271_10_gram29_run : box12271_10_gram28_left.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram28_left :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram28_left

private def box12271_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram28_left 0 0 3 11 (-169246462665179) false).map Grid.toRows)
private def box12271_10_gram29_left : Option (Grid 12) := box12271_10_gram29_leftRows.map Grid.ofRows
private theorem box12271_10_gram29_left_eq : splitChild? row12271Orientation.signs box12271_10_gram28_left 0 0 3 11 (-169246462665179) false = box12271_10_gram29_left := by decide +kernel

private def box12271_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram28_left 0 0 3 11 (-169246462665179) true).map Grid.toRows)
private def box12271_10_gram29_right : Option (Grid 12) := box12271_10_gram29_rightRows.map Grid.ofRows
private theorem box12271_10_gram29_right_eq : splitChild? row12271Orientation.signs box12271_10_gram28_left 0 0 3 11 (-169246462665179) true = box12271_10_gram29_right := by decide +kernel

private def box12271_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram29_left.bind (run row12271Orientation.signs 2 0xa3b787b3))).map Grid.toRows)
private def box12271_10_gram30_run0 : Option (Grid 12) := box12271_10_gram30_run0Rows.map Grid.ofRows
private theorem box12271_10_gram30_run0_eq : (box12271_10_gram29_left.bind (run row12271Orientation.signs 2 0xa3b787b3)) = box12271_10_gram30_run0 := by decide +kernel

private theorem box12271_10_gram30_run : box12271_10_gram29_left.bind (run row12271Orientation.signs 2 0xa3b787b3) = box12271_10_gram30_run0 :=
  box12271_10_gram30_run0_eq

private def box12271_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram30_run0 0 0 0 11 (37744669028055) false).map Grid.toRows)
private def box12271_10_gram30_left : Option (Grid 12) := box12271_10_gram30_leftRows.map Grid.ofRows
private theorem box12271_10_gram30_left_eq : splitChild? row12271Orientation.signs box12271_10_gram30_run0 0 0 0 11 (37744669028055) false = box12271_10_gram30_left := by decide +kernel

private def box12271_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram30_run0 0 0 0 11 (37744669028055) true).map Grid.toRows)
private def box12271_10_gram30_right : Option (Grid 12) := box12271_10_gram30_rightRows.map Grid.ofRows
private theorem box12271_10_gram30_right_eq : splitChild? row12271Orientation.signs box12271_10_gram30_run0 0 0 0 11 (37744669028055) true = box12271_10_gram30_right := by decide +kernel

private def box12271_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram30_left.bind (run row12271Orientation.signs 32 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0b31082b5b285a1b4b1a4a18350b282b081b0b12082b5b285817582b051b0b12082b5b28582b082b5b28582b0b25082b550b26052b250512050b850b24031b130))).map Grid.toRows)
private def box12271_10_gram31_run0 : Option (Grid 12) := box12271_10_gram31_run0Rows.map Grid.ofRows
private theorem box12271_10_gram31_run0_eq : (box12271_10_gram30_left.bind (run row12271Orientation.signs 32 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0b31082b5b285a1b4b1a4a18350b282b081b0b12082b5b285817582b051b0b12082b5b28582b082b5b28582b0b25082b550b26052b250512050b850b24031b130)) = box12271_10_gram31_run0 := by decide +kernel

private def box12271_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram31_run0.bind (run row12271Orientation.signs 32 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0))).map Grid.toRows)
private def box12271_10_gram31_run32 : Option (Grid 12) := box12271_10_gram31_run32Rows.map Grid.ofRows
private theorem box12271_10_gram31_run32_eq : (box12271_10_gram31_run0.bind (run row12271Orientation.signs 32 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0)) = box12271_10_gram31_run32 := by decide +kernel

private def box12271_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram31_run32.bind (run row12271Orientation.signs 9 0xb21021b992b6b28591a482a391b2a241a9b0))).map Grid.toRows)
private def box12271_10_gram31_run64 : Option (Grid 12) := box12271_10_gram31_run64Rows.map Grid.ofRows
private theorem box12271_10_gram31_run64_eq : (box12271_10_gram31_run32.bind (run row12271Orientation.signs 9 0xb21021b992b6b28591a482a391b2a241a9b0)) = box12271_10_gram31_run64 := by decide +kernel

private theorem box12271_10_gram31_run : box12271_10_gram30_left.bind (run row12271Orientation.signs 73 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0b31082b5b285a1b4b1a4a18350b282b081b0b12082b5b285817582b051b0b12082b5b28582b082b5b28582b0b25082b550b26052b250512050b850b24031b130) = box12271_10_gram31_run64 :=
  run_from_eq row12271Orientation.signs 32 41 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0b31082b5b285a1b4b1a4a18350b282b081b0b12082b5b285817582b051b0b12082b5b28582b082b5b28582b0b25082b550b26052b250512050b850b24031b130 box12271_10_gram31_run0_eq (run_from_eq row12271Orientation.signs 32 9 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0 box12271_10_gram31_run32_eq (box12271_10_gram31_run64_eq))

def box12271_10_gram31 : Tree 12 := .close 73 0xb21021b992b6b28591a482a391b2a241a9b0a2b0b120321090b6429682b5b285a0b3a183a08390b260b292b1b25164b082b051b021b0b120a3b792b682b5b28560b250b2b4a1b251403143b082b051b021b0b31082b5b285a1b4b1a4a18350b282b081b0b12082b5b285817582b051b0b12082b5b28582b082b5b28582b0b25082b550b26052b250512050b850b24031b130
private theorem box12271_10_gram31_checked : box12271_10_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram31_run (by decide +kernel)

private def box12271_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram30_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_10_gram32_run0 : Option (Grid 12) := box12271_10_gram32_run0Rows.map Grid.ofRows
private theorem box12271_10_gram32_run0_eq : (box12271_10_gram30_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_10_gram32_run0 := by decide +kernel

private theorem box12271_10_gram32_run : box12271_10_gram30_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_10_gram32_run0 :=
  box12271_10_gram32_run0_eq

def box12271_10_gram32 : Tree 12 := .close 1 0xb130
private theorem box12271_10_gram32_checked : box12271_10_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram32_run (by decide +kernel)

def box12271_10_gram30 : Tree 12 := .split 2 0xa3b787b3 0 11 (37744669028055) box12271_10_gram31 box12271_10_gram32
private theorem box12271_10_gram30_checked : box12271_10_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram30_run box12271_10_gram30_left_eq box12271_10_gram30_right_eq box12271_10_gram31_checked box12271_10_gram32_checked

private def box12271_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram29_right.bind (run row12271Orientation.signs 2 0x708387b3))).map Grid.toRows)
private def box12271_10_gram33_run0 : Option (Grid 12) := box12271_10_gram33_run0Rows.map Grid.ofRows
private theorem box12271_10_gram33_run0_eq : (box12271_10_gram29_right.bind (run row12271Orientation.signs 2 0x708387b3)) = box12271_10_gram33_run0 := by decide +kernel

private theorem box12271_10_gram33_run : box12271_10_gram29_right.bind (run row12271Orientation.signs 2 0x708387b3) = box12271_10_gram33_run0 :=
  box12271_10_gram33_run0_eq

private def box12271_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram33_run0 0 0 0 11 (41015200078103) false).map Grid.toRows)
private def box12271_10_gram33_left : Option (Grid 12) := box12271_10_gram33_leftRows.map Grid.ofRows
private theorem box12271_10_gram33_left_eq : splitChild? row12271Orientation.signs box12271_10_gram33_run0 0 0 0 11 (41015200078103) false = box12271_10_gram33_left := by decide +kernel

private def box12271_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram33_run0 0 0 0 11 (41015200078103) true).map Grid.toRows)
private def box12271_10_gram33_right : Option (Grid 12) := box12271_10_gram33_rightRows.map Grid.ofRows
private theorem box12271_10_gram33_right_eq : splitChild? row12271Orientation.signs box12271_10_gram33_run0 0 0 0 11 (41015200078103) true = box12271_10_gram33_right := by decide +kernel

private def box12271_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram33_left.bind (run row12271Orientation.signs 6 0x50b26052b250512050b850b2))).map Grid.toRows)
private def box12271_10_gram34_run0 : Option (Grid 12) := box12271_10_gram34_run0Rows.map Grid.ofRows
private theorem box12271_10_gram34_run0_eq : (box12271_10_gram33_left.bind (run row12271Orientation.signs 6 0x50b26052b250512050b850b2)) = box12271_10_gram34_run0 := by decide +kernel

private theorem box12271_10_gram34_run : box12271_10_gram33_left.bind (run row12271Orientation.signs 6 0x50b26052b250512050b850b2) = box12271_10_gram34_run0 :=
  box12271_10_gram34_run0_eq

private def box12271_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram34_run0 0 0 3 11 (-149943854940381) false).map Grid.toRows)
private def box12271_10_gram34_left : Option (Grid 12) := box12271_10_gram34_leftRows.map Grid.ofRows
private theorem box12271_10_gram34_left_eq : splitChild? row12271Orientation.signs box12271_10_gram34_run0 0 0 3 11 (-149943854940381) false = box12271_10_gram34_left := by decide +kernel

private def box12271_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram34_run0 0 0 3 11 (-149943854940381) true).map Grid.toRows)
private def box12271_10_gram34_right : Option (Grid 12) := box12271_10_gram34_rightRows.map Grid.ofRows
private theorem box12271_10_gram34_right_eq : splitChild? row12271Orientation.signs box12271_10_gram34_run0 0 0 3 11 (-149943854940381) true = box12271_10_gram34_right := by decide +kernel

private def box12271_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram34_left.bind (run row12271Orientation.signs 18 0xb1a491a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130))).map Grid.toRows)
private def box12271_10_gram35_run0 : Option (Grid 12) := box12271_10_gram35_run0Rows.map Grid.ofRows
private theorem box12271_10_gram35_run0_eq : (box12271_10_gram34_left.bind (run row12271Orientation.signs 18 0xb1a491a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130)) = box12271_10_gram35_run0 := by decide +kernel

private theorem box12271_10_gram35_run : box12271_10_gram34_left.bind (run row12271Orientation.signs 18 0xb1a491a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130) = box12271_10_gram35_run0 :=
  box12271_10_gram35_run0_eq

private def box12271_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram35_run0 0 0 0 11 (29098308789769) false).map Grid.toRows)
private def box12271_10_gram35_left : Option (Grid 12) := box12271_10_gram35_leftRows.map Grid.ofRows
private theorem box12271_10_gram35_left_eq : splitChild? row12271Orientation.signs box12271_10_gram35_run0 0 0 0 11 (29098308789769) false = box12271_10_gram35_left := by decide +kernel

private def box12271_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram35_run0 0 0 0 11 (29098308789769) true).map Grid.toRows)
private def box12271_10_gram35_right : Option (Grid 12) := box12271_10_gram35_rightRows.map Grid.ofRows
private theorem box12271_10_gram35_right_eq : splitChild? row12271Orientation.signs box12271_10_gram35_run0 0 0 0 11 (29098308789769) true = box12271_10_gram35_right := by decide +kernel

private def box12271_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram35_left.bind (run row12271Orientation.signs 32 0x962191b061b021b0b980b160b12061b921b992b691b690b6b285b1a491a4a18391b261b290b260b292b1b25182b081b061b051b021b0b2506120512050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130))).map Grid.toRows)
private def box12271_10_gram36_run0 : Option (Grid 12) := box12271_10_gram36_run0Rows.map Grid.ofRows
private theorem box12271_10_gram36_run0_eq : (box12271_10_gram35_left.bind (run row12271Orientation.signs 32 0x962191b061b021b0b980b160b12061b921b992b691b690b6b285b1a491a4a18391b261b290b260b292b1b25182b081b061b051b021b0b2506120512050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130)) = box12271_10_gram36_run0 := by decide +kernel

private def box12271_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram36_run0.bind (run row12271Orientation.signs 11 0x962191b061b021b0b980b160b12061b921b992b691b6))).map Grid.toRows)
private def box12271_10_gram36_run32 : Option (Grid 12) := box12271_10_gram36_run32Rows.map Grid.ofRows
private theorem box12271_10_gram36_run32_eq : (box12271_10_gram36_run0.bind (run row12271Orientation.signs 11 0x962191b061b021b0b980b160b12061b921b992b691b6)) = box12271_10_gram36_run32 := by decide +kernel

private theorem box12271_10_gram36_run : box12271_10_gram35_left.bind (run row12271Orientation.signs 43 0x962191b061b021b0b980b160b12061b921b992b691b690b6b285b1a491a4a18391b261b290b260b292b1b25182b081b061b051b021b0b2506120512050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130) = box12271_10_gram36_run32 :=
  run_from_eq row12271Orientation.signs 32 11 0x962191b061b021b0b980b160b12061b921b992b691b690b6b285b1a491a4a18391b261b290b260b292b1b25182b081b061b051b021b0b2506120512050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130 box12271_10_gram36_run0_eq (box12271_10_gram36_run32_eq)

def box12271_10_gram36 : Tree 12 := .close 43 0x962191b061b021b0b980b160b12061b921b992b691b690b6b285b1a491a4a18391b261b290b260b292b1b25182b081b061b051b021b0b2506120512050b861b782b5b285b1a491a4a18350b282b081b021b0b250b130
private theorem box12271_10_gram36_checked : box12271_10_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram36_run (by decide +kernel)

private def box12271_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram35_right.bind (run row12271Orientation.signs 17 0xb09660b290b1b25191b021b0b1a491a4a18390b292b1b25181b051b021b0b250b130))).map Grid.toRows)
private def box12271_10_gram37_run0 : Option (Grid 12) := box12271_10_gram37_run0Rows.map Grid.ofRows
private theorem box12271_10_gram37_run0_eq : (box12271_10_gram35_right.bind (run row12271Orientation.signs 17 0xb09660b290b1b25191b021b0b1a491a4a18390b292b1b25181b051b021b0b250b130)) = box12271_10_gram37_run0 := by decide +kernel

private theorem box12271_10_gram37_run : box12271_10_gram35_right.bind (run row12271Orientation.signs 17 0xb09660b290b1b25191b021b0b1a491a4a18390b292b1b25181b051b021b0b250b130) = box12271_10_gram37_run0 :=
  box12271_10_gram37_run0_eq

def box12271_10_gram37 : Tree 12 := .close 17 0xb09660b290b1b25191b021b0b1a491a4a18390b292b1b25181b051b021b0b250b130
private theorem box12271_10_gram37_checked : box12271_10_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram37_run (by decide +kernel)

def box12271_10_gram35 : Tree 12 := .split 18 0xb1a491a4a18381b0b1a4a18381b0b1a4a18381b0a8b7b1838173875353b8a3b787b3b130 0 11 (29098308789769) box12271_10_gram36 box12271_10_gram37
private theorem box12271_10_gram35_checked : box12271_10_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram35_run box12271_10_gram35_left_eq box12271_10_gram35_right_eq box12271_10_gram36_checked box12271_10_gram37_checked

private def box12271_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram34_right.bind (run row12271Orientation.signs 30 0x703171baa1b7b1a7b196a19491b061b0b130613090b6b1936052903191a4a9b365b3b183a183817393b863b853b870b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_10_gram38_run0 : Option (Grid 12) := box12271_10_gram38_run0Rows.map Grid.ofRows
private theorem box12271_10_gram38_run0_eq : (box12271_10_gram34_right.bind (run row12271Orientation.signs 30 0x703171baa1b7b1a7b196a19491b061b0b130613090b6b1936052903191a4a9b365b3b183a183817393b863b853b870b8a8b7a3b793b763b787b370b3)) = box12271_10_gram38_run0 := by decide +kernel

private theorem box12271_10_gram38_run : box12271_10_gram34_right.bind (run row12271Orientation.signs 30 0x703171baa1b7b1a7b196a19491b061b0b130613090b6b1936052903191a4a9b365b3b183a183817393b863b853b870b8a8b7a3b793b763b787b370b3) = box12271_10_gram38_run0 :=
  box12271_10_gram38_run0_eq

def box12271_10_gram38 : Tree 12 := .close 30 0x703171baa1b7b1a7b196a19491b061b0b130613090b6b1936052903191a4a9b365b3b183a183817393b863b853b870b8a8b7a3b793b763b787b370b3
private theorem box12271_10_gram38_checked : box12271_10_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram38_run (by decide +kernel)

def box12271_10_gram34 : Tree 12 := .split 6 0x50b26052b250512050b850b2 3 11 (-149943854940381) box12271_10_gram35 box12271_10_gram38
private theorem box12271_10_gram34_checked : box12271_10_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram34_run box12271_10_gram34_left_eq box12271_10_gram34_right_eq box12271_10_gram35_checked box12271_10_gram38_checked

private def box12271_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130))).map Grid.toRows)
private def box12271_10_gram39_run0 : Option (Grid 12) := box12271_10_gram39_run0Rows.map Grid.ofRows
private theorem box12271_10_gram39_run0_eq : (box12271_10_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130)) = box12271_10_gram39_run0 := by decide +kernel

private theorem box12271_10_gram39_run : box12271_10_gram33_right.bind (run row12271Orientation.signs 2 0x50b8b130) = box12271_10_gram39_run0 :=
  box12271_10_gram39_run0_eq

private def box12271_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram39_run0 0 0 3 11 (-149943854940381) false).map Grid.toRows)
private def box12271_10_gram39_left : Option (Grid 12) := box12271_10_gram39_leftRows.map Grid.ofRows
private theorem box12271_10_gram39_left_eq : splitChild? row12271Orientation.signs box12271_10_gram39_run0 0 0 3 11 (-149943854940381) false = box12271_10_gram39_left := by decide +kernel

private def box12271_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram39_run0 0 0 3 11 (-149943854940381) true).map Grid.toRows)
private def box12271_10_gram39_right : Option (Grid 12) := box12271_10_gram39_rightRows.map Grid.ofRows
private theorem box12271_10_gram39_right_eq : splitChild? row12271Orientation.signs box12271_10_gram39_run0 0 0 3 11 (-149943854940381) true = box12271_10_gram39_right := by decide +kernel

private def box12271_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a2b0b210a210321032b882b5a1b4a083b4a1b25151b021b05120b210a8b7b1a4a5b3a0b3a183875350b221b08170b21053b8a8b7a3b7a1b487b370b321b0b130))).map Grid.toRows)
private def box12271_10_gram40_run0 : Option (Grid 12) := box12271_10_gram40_run0Rows.map Grid.ofRows
private theorem box12271_10_gram40_run0_eq : (box12271_10_gram39_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a253a2b0b210a210321032b882b5a1b4a083b4a1b25151b021b05120b210a8b7b1a4a5b3a0b3a183875350b221b08170b21053b8a8b7a3b7a1b487b370b321b0b130)) = box12271_10_gram40_run0 := by decide +kernel

private def box12271_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram40_run0.bind (run row12271Orientation.signs 4 0x82b5b28582a3a253))).map Grid.toRows)
private def box12271_10_gram40_run32 : Option (Grid 12) := box12271_10_gram40_run32Rows.map Grid.ofRows
private theorem box12271_10_gram40_run32_eq : (box12271_10_gram40_run0.bind (run row12271Orientation.signs 4 0x82b5b28582a3a253)) = box12271_10_gram40_run32 := by decide +kernel

private theorem box12271_10_gram40_run : box12271_10_gram39_left.bind (run row12271Orientation.signs 36 0x82b5b28582a3a253a2b0b210a210321032b882b5a1b4a083b4a1b25151b021b05120b210a8b7b1a4a5b3a0b3a183875350b221b08170b21053b8a8b7a3b7a1b487b370b321b0b130) = box12271_10_gram40_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0x82b5b28582a3a253a2b0b210a210321032b882b5a1b4a083b4a1b25151b021b05120b210a8b7b1a4a5b3a0b3a183875350b221b08170b21053b8a8b7a3b7a1b487b370b321b0b130 box12271_10_gram40_run0_eq (box12271_10_gram40_run32_eq)

def box12271_10_gram40 : Tree 12 := .close 36 0x82b5b28582a3a253a2b0b210a210321032b882b5a1b4a083b4a1b25151b021b05120b210a8b7b1a4a5b3a0b3a183875350b221b08170b21053b8a8b7a3b7a1b487b370b321b0b130
private theorem box12271_10_gram40_checked : box12271_10_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram40_run (by decide +kernel)

private def box12271_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram39_right.bind (run row12271Orientation.signs 32 0xb910b19691a4a98393b061b0613093106194b19390b191b090b691a4b193b183a183605290318170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_10_gram41_run0 : Option (Grid 12) := box12271_10_gram41_run0Rows.map Grid.ofRows
private theorem box12271_10_gram41_run0_eq : (box12271_10_gram39_right.bind (run row12271Orientation.signs 32 0xb910b19691a4a98393b061b0613093106194b19390b191b090b691a4b193b183a183605290318170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_10_gram41_run0 := by decide +kernel

private def box12271_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram41_run0.bind (run row12271Orientation.signs 5 0xb910b19691a4a98393b0))).map Grid.toRows)
private def box12271_10_gram41_run32 : Option (Grid 12) := box12271_10_gram41_run32Rows.map Grid.ofRows
private theorem box12271_10_gram41_run32_eq : (box12271_10_gram41_run0.bind (run row12271Orientation.signs 5 0xb910b19691a4a98393b0)) = box12271_10_gram41_run32 := by decide +kernel

private theorem box12271_10_gram41_run : box12271_10_gram39_right.bind (run row12271Orientation.signs 37 0xb910b19691a4a98393b061b0613093106194b19390b191b090b691a4b193b183a183605290318170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_10_gram41_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0xb910b19691a4a98393b061b0613093106194b19390b191b090b691a4b193b183a183605290318170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3 box12271_10_gram41_run0_eq (box12271_10_gram41_run32_eq)

def box12271_10_gram41 : Tree 12 := .close 37 0xb910b19691a4a98393b061b0613093106194b19390b191b090b691a4b193b183a183605290318170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_10_gram41_checked : box12271_10_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram41_run (by decide +kernel)

def box12271_10_gram39 : Tree 12 := .split 2 0x50b8b130 3 11 (-149943854940381) box12271_10_gram40 box12271_10_gram41
private theorem box12271_10_gram39_checked : box12271_10_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram39_run box12271_10_gram39_left_eq box12271_10_gram39_right_eq box12271_10_gram40_checked box12271_10_gram41_checked

def box12271_10_gram33 : Tree 12 := .split 2 0x708387b3 0 11 (41015200078103) box12271_10_gram34 box12271_10_gram39
private theorem box12271_10_gram33_checked : box12271_10_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram33_run box12271_10_gram33_left_eq box12271_10_gram33_right_eq box12271_10_gram34_checked box12271_10_gram39_checked

def box12271_10_gram29 : Tree 12 := .split 0 0x0 3 11 (-169246462665179) box12271_10_gram30 box12271_10_gram33
private theorem box12271_10_gram29_checked : box12271_10_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram29_run box12271_10_gram29_left_eq box12271_10_gram29_right_eq box12271_10_gram30_checked box12271_10_gram33_checked

private def box12271_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram28_right.bind (run row12271Orientation.signs 32 0xb28582a3b283a2737253321053b832b8a3b7a2b582b5b285b2302130b310321032b882b5b2852130b120321032b882b5b2852130321032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120))).map Grid.toRows)
private def box12271_10_gram42_run0 : Option (Grid 12) := box12271_10_gram42_run0Rows.map Grid.ofRows
private theorem box12271_10_gram42_run0_eq : (box12271_10_gram28_right.bind (run row12271Orientation.signs 32 0xb28582a3b283a2737253321053b832b8a3b7a2b582b5b285b2302130b310321032b882b5b2852130b120321032b882b5b2852130321032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120)) = box12271_10_gram42_run0 := by decide +kernel

private def box12271_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram42_run0.bind (run row12271Orientation.signs 6 0xb28582a3b283a27372533210))).map Grid.toRows)
private def box12271_10_gram42_run32 : Option (Grid 12) := box12271_10_gram42_run32Rows.map Grid.ofRows
private theorem box12271_10_gram42_run32_eq : (box12271_10_gram42_run0.bind (run row12271Orientation.signs 6 0xb28582a3b283a27372533210)) = box12271_10_gram42_run32 := by decide +kernel

private theorem box12271_10_gram42_run : box12271_10_gram28_right.bind (run row12271Orientation.signs 38 0xb28582a3b283a2737253321053b832b8a3b7a2b582b5b285b2302130b310321032b882b5b2852130b120321032b882b5b2852130321032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120) = box12271_10_gram42_run32 :=
  run_from_eq row12271Orientation.signs 32 6 0xb28582a3b283a2737253321053b832b8a3b7a2b582b5b285b2302130b310321032b882b5b2852130b120321032b882b5b2852130321032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120 box12271_10_gram42_run0_eq (box12271_10_gram42_run32_eq)

def box12271_10_gram42 : Tree 12 := .close 38 0xb28582a3b283a2737253321053b832b8a3b7a2b582b5b285b2302130b310321032b882b5b2852130b120321032b882b5b2852130321032a8a3b7a2b582b5a2b0b310b210a0b321b0b130b120
private theorem box12271_10_gram42_checked : box12271_10_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram42_run (by decide +kernel)

def box12271_10_gram28 : Tree 12 := .split 1 0xa083 0 11 (64848982654770) box12271_10_gram29 box12271_10_gram42
private theorem box12271_10_gram28_checked : box12271_10_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram28_run box12271_10_gram28_left_eq box12271_10_gram28_right_eq box12271_10_gram29_checked box12271_10_gram42_checked

private def box12271_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7))).map Grid.toRows)
private def box12271_10_gram43_run0 : Option (Grid 12) := box12271_10_gram43_run0Rows.map Grid.ofRows
private theorem box12271_10_gram43_run0_eq : (box12271_10_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7)) = box12271_10_gram43_run0 := by decide +kernel

private theorem box12271_10_gram43_run : box12271_10_gram27_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7) = box12271_10_gram43_run0 :=
  box12271_10_gram43_run0_eq

private def box12271_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram43_run0 0 0 0 11 (64848982654770) false).map Grid.toRows)
private def box12271_10_gram43_left : Option (Grid 12) := box12271_10_gram43_leftRows.map Grid.ofRows
private theorem box12271_10_gram43_left_eq : splitChild? row12271Orientation.signs box12271_10_gram43_run0 0 0 0 11 (64848982654770) false = box12271_10_gram43_left := by decide +kernel

private def box12271_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram43_run0 0 0 0 11 (64848982654770) true).map Grid.toRows)
private def box12271_10_gram43_right : Option (Grid 12) := box12271_10_gram43_rightRows.map Grid.ofRows
private theorem box12271_10_gram43_right_eq : splitChild? row12271Orientation.signs box12271_10_gram43_run0 0 0 0 11 (64848982654770) true = box12271_10_gram43_right := by decide +kernel

private def box12271_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram43_left.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_10_gram44_run0 : Option (Grid 12) := box12271_10_gram44_run0Rows.map Grid.ofRows
private theorem box12271_10_gram44_run0_eq : (box12271_10_gram43_left.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_10_gram44_run0 := by decide +kernel

private theorem box12271_10_gram44_run : box12271_10_gram43_left.bind (run row12271Orientation.signs 1 0x50b8) = box12271_10_gram44_run0 :=
  box12271_10_gram44_run0_eq

private def box12271_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram44_run0 0 0 3 11 (-92645274295808) false).map Grid.toRows)
private def box12271_10_gram44_left : Option (Grid 12) := box12271_10_gram44_leftRows.map Grid.ofRows
private theorem box12271_10_gram44_left_eq : splitChild? row12271Orientation.signs box12271_10_gram44_run0 0 0 3 11 (-92645274295808) false = box12271_10_gram44_left := by decide +kernel

private def box12271_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram44_run0 0 0 3 11 (-92645274295808) true).map Grid.toRows)
private def box12271_10_gram44_right : Option (Grid 12) := box12271_10_gram44_rightRows.map Grid.ofRows
private theorem box12271_10_gram44_right_eq : splitChild? row12271Orientation.signs box12271_10_gram44_run0 0 0 3 11 (-92645274295808) true = box12271_10_gram44_right := by decide +kernel

private def box12271_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram44_left.bind (run row12271Orientation.signs 8 0x6130605265a7a5b3a98353b8a3b7a6b3))).map Grid.toRows)
private def box12271_10_gram45_run0 : Option (Grid 12) := box12271_10_gram45_run0Rows.map Grid.ofRows
private theorem box12271_10_gram45_run0_eq : (box12271_10_gram44_left.bind (run row12271Orientation.signs 8 0x6130605265a7a5b3a98353b8a3b7a6b3)) = box12271_10_gram45_run0 := by decide +kernel

private theorem box12271_10_gram45_run : box12271_10_gram44_left.bind (run row12271Orientation.signs 8 0x6130605265a7a5b3a98353b8a3b7a6b3) = box12271_10_gram45_run0 :=
  box12271_10_gram45_run0_eq

private def box12271_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram45_run0 0 0 0 11 (41015200078103) false).map Grid.toRows)
private def box12271_10_gram45_left : Option (Grid 12) := box12271_10_gram45_leftRows.map Grid.ofRows
private theorem box12271_10_gram45_left_eq : splitChild? row12271Orientation.signs box12271_10_gram45_run0 0 0 0 11 (41015200078103) false = box12271_10_gram45_left := by decide +kernel

private def box12271_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram45_run0 0 0 0 11 (41015200078103) true).map Grid.toRows)
private def box12271_10_gram45_right : Option (Grid 12) := box12271_10_gram45_rightRows.map Grid.ofRows
private theorem box12271_10_gram45_right_eq : splitChild? row12271Orientation.signs box12271_10_gram45_run0 0 0 0 11 (41015200078103) true = box12271_10_gram45_right := by decide +kernel

private def box12271_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram45_left.bind (run row12271Orientation.signs 11 0x9130931090b691a460b3a18360839163816386b063b0))).map Grid.toRows)
private def box12271_10_gram46_run0 : Option (Grid 12) := box12271_10_gram46_run0Rows.map Grid.ofRows
private theorem box12271_10_gram46_run0_eq : (box12271_10_gram45_left.bind (run row12271Orientation.signs 11 0x9130931090b691a460b3a18360839163816386b063b0)) = box12271_10_gram46_run0 := by decide +kernel

private theorem box12271_10_gram46_run : box12271_10_gram45_left.bind (run row12271Orientation.signs 11 0x9130931090b691a460b3a18360839163816386b063b0) = box12271_10_gram46_run0 :=
  box12271_10_gram46_run0_eq

def box12271_10_gram46 : Tree 12 := .close 11 0x9130931090b691a460b3a18360839163816386b063b0
private theorem box12271_10_gram46_checked : box12271_10_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram46_run (by decide +kernel)

private def box12271_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram45_right.bind (run row12271Orientation.signs 9 0x213032102130321021303260605250b8b130))).map Grid.toRows)
private def box12271_10_gram47_run0 : Option (Grid 12) := box12271_10_gram47_run0Rows.map Grid.ofRows
private theorem box12271_10_gram47_run0_eq : (box12271_10_gram45_right.bind (run row12271Orientation.signs 9 0x213032102130321021303260605250b8b130)) = box12271_10_gram47_run0 := by decide +kernel

private theorem box12271_10_gram47_run : box12271_10_gram45_right.bind (run row12271Orientation.signs 9 0x213032102130321021303260605250b8b130) = box12271_10_gram47_run0 :=
  box12271_10_gram47_run0_eq

private def box12271_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram47_run0 0 0 3 11 (-111643260755696) false).map Grid.toRows)
private def box12271_10_gram47_left : Option (Grid 12) := box12271_10_gram47_leftRows.map Grid.ofRows
private theorem box12271_10_gram47_left_eq : splitChild? row12271Orientation.signs box12271_10_gram47_run0 0 0 3 11 (-111643260755696) false = box12271_10_gram47_left := by decide +kernel

private def box12271_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram47_run0 0 0 3 11 (-111643260755696) true).map Grid.toRows)
private def box12271_10_gram47_right : Option (Grid 12) := box12271_10_gram47_rightRows.map Grid.ofRows
private theorem box12271_10_gram47_right_eq : splitChild? row12271Orientation.signs box12271_10_gram47_run0 0 0 3 11 (-111643260755696) true = box12271_10_gram47_right := by decide +kernel

private def box12271_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram47_left.bind (run row12271Orientation.signs 32 0x109881b791b690b6b19691a4b183a1837183916381636153635260529031326063206120512065a791a4a9b3a5b350b36573a1736052321075b853b8a8b7a3b765a787b3a6b3a5b375b3b13021303210))).map Grid.toRows)
private def box12271_10_gram48_run0 : Option (Grid 12) := box12271_10_gram48_run0Rows.map Grid.ofRows
private theorem box12271_10_gram48_run0_eq : (box12271_10_gram47_left.bind (run row12271Orientation.signs 32 0x109881b791b690b6b19691a4b183a1837183916381636153635260529031326063206120512065a791a4a9b3a5b350b36573a1736052321075b853b8a8b7a3b765a787b3a6b3a5b375b3b13021303210)) = box12271_10_gram48_run0 := by decide +kernel

private def box12271_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram48_run0.bind (run row12271Orientation.signs 8 0x109881b791b690b6b19691a4b183a183))).map Grid.toRows)
private def box12271_10_gram48_run32 : Option (Grid 12) := box12271_10_gram48_run32Rows.map Grid.ofRows
private theorem box12271_10_gram48_run32_eq : (box12271_10_gram48_run0.bind (run row12271Orientation.signs 8 0x109881b791b690b6b19691a4b183a183)) = box12271_10_gram48_run32 := by decide +kernel

private theorem box12271_10_gram48_run : box12271_10_gram47_left.bind (run row12271Orientation.signs 40 0x109881b791b690b6b19691a4b183a1837183916381636153635260529031326063206120512065a791a4a9b3a5b350b36573a1736052321075b853b8a8b7a3b765a787b3a6b3a5b375b3b13021303210) = box12271_10_gram48_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0x109881b791b690b6b19691a4b183a1837183916381636153635260529031326063206120512065a791a4a9b3a5b350b36573a1736052321075b853b8a8b7a3b765a787b3a6b3a5b375b3b13021303210 box12271_10_gram48_run0_eq (box12271_10_gram48_run32_eq)

def box12271_10_gram48 : Tree 12 := .close 40 0x109881b791b690b6b19691a4b183a1837183916381636153635260529031326063206120512065a791a4a9b3a5b350b36573a1736052321075b853b8a8b7a3b765a787b3a6b3a5b375b3b13021303210
private theorem box12271_10_gram48_checked : box12271_10_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram48_run (by decide +kernel)

private def box12271_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram47_right.bind (run row12271Orientation.signs 15 0x21b992b6b19691a4a9b3b183a183b2638163b253613263b032b061203210))).map Grid.toRows)
private def box12271_10_gram49_run0 : Option (Grid 12) := box12271_10_gram49_run0Rows.map Grid.ofRows
private theorem box12271_10_gram49_run0_eq : (box12271_10_gram47_right.bind (run row12271Orientation.signs 15 0x21b992b6b19691a4a9b3b183a183b2638163b253613263b032b061203210)) = box12271_10_gram49_run0 := by decide +kernel

private theorem box12271_10_gram49_run : box12271_10_gram47_right.bind (run row12271Orientation.signs 15 0x21b992b6b19691a4a9b3b183a183b2638163b253613263b032b061203210) = box12271_10_gram49_run0 :=
  box12271_10_gram49_run0_eq

def box12271_10_gram49 : Tree 12 := .close 15 0x21b992b6b19691a4a9b3b183a183b2638163b253613263b032b061203210
private theorem box12271_10_gram49_checked : box12271_10_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram49_run (by decide +kernel)

def box12271_10_gram47 : Tree 12 := .split 9 0x213032102130321021303260605250b8b130 3 11 (-111643260755696) box12271_10_gram48 box12271_10_gram49
private theorem box12271_10_gram47_checked : box12271_10_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram47_run box12271_10_gram47_left_eq box12271_10_gram47_right_eq box12271_10_gram48_checked box12271_10_gram49_checked

def box12271_10_gram45 : Tree 12 := .split 8 0x6130605265a7a5b3a98353b8a3b7a6b3 0 11 (41015200078103) box12271_10_gram46 box12271_10_gram47
private theorem box12271_10_gram45_checked : box12271_10_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram45_run box12271_10_gram45_left_eq box12271_10_gram45_right_eq box12271_10_gram46_checked box12271_10_gram47_checked

private def box12271_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3))).map Grid.toRows)
private def box12271_10_gram50_run0 : Option (Grid 12) := box12271_10_gram50_run0Rows.map Grid.ofRows
private theorem box12271_10_gram50_run0_eq : (box12271_10_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3)) = box12271_10_gram50_run0 := by decide +kernel

private theorem box12271_10_gram50_run : box12271_10_gram44_right.bind (run row12271Orientation.signs 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3) = box12271_10_gram50_run0 :=
  box12271_10_gram50_run0_eq

def box12271_10_gram50 : Tree 12 := .close 11 0xb053506265b853b860b8b39886b793b7b6a7a68787b3
private theorem box12271_10_gram50_checked : box12271_10_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram50_run (by decide +kernel)

def box12271_10_gram44 : Tree 12 := .split 1 0x50b8 3 11 (-92645274295808) box12271_10_gram45 box12271_10_gram50
private theorem box12271_10_gram44_checked : box12271_10_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram44_run box12271_10_gram44_left_eq box12271_10_gram44_right_eq box12271_10_gram45_checked box12271_10_gram50_checked

private def box12271_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram43_right.bind (run row12271Orientation.signs 1 0xb120))).map Grid.toRows)
private def box12271_10_gram51_run0 : Option (Grid 12) := box12271_10_gram51_run0Rows.map Grid.ofRows
private theorem box12271_10_gram51_run0_eq : (box12271_10_gram43_right.bind (run row12271Orientation.signs 1 0xb120)) = box12271_10_gram51_run0 := by decide +kernel

private theorem box12271_10_gram51_run : box12271_10_gram43_right.bind (run row12271Orientation.signs 1 0xb120) = box12271_10_gram51_run0 :=
  box12271_10_gram51_run0_eq

private def box12271_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram51_run0 0 0 3 11 (-92645274295808) false).map Grid.toRows)
private def box12271_10_gram51_left : Option (Grid 12) := box12271_10_gram51_leftRows.map Grid.ofRows
private theorem box12271_10_gram51_left_eq : splitChild? row12271Orientation.signs box12271_10_gram51_run0 0 0 3 11 (-92645274295808) false = box12271_10_gram51_left := by decide +kernel

private def box12271_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram51_run0 0 0 3 11 (-92645274295808) true).map Grid.toRows)
private def box12271_10_gram51_right : Option (Grid 12) := box12271_10_gram51_rightRows.map Grid.ofRows
private theorem box12271_10_gram51_right_eq : splitChild? row12271Orientation.signs box12271_10_gram51_run0 0 0 3 11 (-92645274295808) true = box12271_10_gram51_right := by decide +kernel

private def box12271_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram51_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7))).map Grid.toRows)
private def box12271_10_gram52_run0 : Option (Grid 12) := box12271_10_gram52_run0Rows.map Grid.ofRows
private theorem box12271_10_gram52_run0_eq : (box12271_10_gram51_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7)) = box12271_10_gram52_run0 := by decide +kernel

private theorem box12271_10_gram52_run : box12271_10_gram51_left.bind (run row12271Orientation.signs 4 0xa9b3a5b353b8a3b7) = box12271_10_gram52_run0 :=
  box12271_10_gram52_run0_eq

private def box12271_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram52_run0 0 0 0 11 (88682765231437) false).map Grid.toRows)
private def box12271_10_gram52_left : Option (Grid 12) := box12271_10_gram52_leftRows.map Grid.ofRows
private theorem box12271_10_gram52_left_eq : splitChild? row12271Orientation.signs box12271_10_gram52_run0 0 0 0 11 (88682765231437) false = box12271_10_gram52_left := by decide +kernel

private def box12271_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram52_run0 0 0 0 11 (88682765231437) true).map Grid.toRows)
private def box12271_10_gram52_right : Option (Grid 12) := box12271_10_gram52_rightRows.map Grid.ofRows
private theorem box12271_10_gram52_right_eq : splitChild? row12271Orientation.signs box12271_10_gram52_run0 0 0 0 11 (88682765231437) true = box12271_10_gram52_right := by decide +kernel

private def box12271_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram52_left.bind (run row12271Orientation.signs 2 0x512050b8))).map Grid.toRows)
private def box12271_10_gram53_run0 : Option (Grid 12) := box12271_10_gram53_run0Rows.map Grid.ofRows
private theorem box12271_10_gram53_run0_eq : (box12271_10_gram52_left.bind (run row12271Orientation.signs 2 0x512050b8)) = box12271_10_gram53_run0 := by decide +kernel

private theorem box12271_10_gram53_run : box12271_10_gram52_left.bind (run row12271Orientation.signs 2 0x512050b8) = box12271_10_gram53_run0 :=
  box12271_10_gram53_run0_eq

private def box12271_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram53_run0 0 0 3 11 (-111643260755696) false).map Grid.toRows)
private def box12271_10_gram53_left : Option (Grid 12) := box12271_10_gram53_leftRows.map Grid.ofRows
private theorem box12271_10_gram53_left_eq : splitChild? row12271Orientation.signs box12271_10_gram53_run0 0 0 3 11 (-111643260755696) false = box12271_10_gram53_left := by decide +kernel

private def box12271_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram53_run0 0 0 3 11 (-111643260755696) true).map Grid.toRows)
private def box12271_10_gram53_right : Option (Grid 12) := box12271_10_gram53_rightRows.map Grid.ofRows
private theorem box12271_10_gram53_right_eq : splitChild? row12271Orientation.signs box12271_10_gram53_run0 0 0 3 11 (-111643260755696) true = box12271_10_gram53_right := by decide +kernel

private def box12271_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130))).map Grid.toRows)
private def box12271_10_gram54_run0 : Option (Grid 12) := box12271_10_gram54_run0Rows.map Grid.ofRows
private theorem box12271_10_gram54_run0_eq : (box12271_10_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130)) = box12271_10_gram54_run0 := by decide +kernel

private theorem box12271_10_gram54_run : box12271_10_gram53_left.bind (run row12271Orientation.signs 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130) = box12271_10_gram54_run0 :=
  box12271_10_gram54_run0_eq

def box12271_10_gram54 : Tree 12 := .close 17 0xb91090b691a4b193a18360529031817065a791a4a9b387b3a6b370b3a15351b0b130
private theorem box12271_10_gram54_checked : box12271_10_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram54_run (by decide +kernel)

private def box12271_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram53_right.bind (run row12271Orientation.signs 19 0xb091903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_10_gram55_run0 : Option (Grid 12) := box12271_10_gram55_run0Rows.map Grid.ofRows
private theorem box12271_10_gram55_run0_eq : (box12271_10_gram53_right.bind (run row12271Orientation.signs 19 0xb091903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3)) = box12271_10_gram55_run0 := by decide +kernel

private theorem box12271_10_gram55_run : box12271_10_gram53_right.bind (run row12271Orientation.signs 19 0xb091903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3) = box12271_10_gram55_run0 :=
  box12271_10_gram55_run0_eq

def box12271_10_gram55 : Tree 12 := .close 19 0xb091903191b0b130b19790b691a4a9b39783a1736052903193b8a3b793b765a787b3a6b3a5b3
private theorem box12271_10_gram55_checked : box12271_10_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram55_run (by decide +kernel)

def box12271_10_gram53 : Tree 12 := .split 2 0x512050b8 3 11 (-111643260755696) box12271_10_gram54 box12271_10_gram55
private theorem box12271_10_gram53_checked : box12271_10_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram53_run box12271_10_gram53_left_eq box12271_10_gram53_right_eq box12271_10_gram54_checked box12271_10_gram55_checked

private def box12271_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram52_right.bind (run row12271Orientation.signs 19 0x10a3a0b1a031a19491b0b120b285903182b591a4a15351b05120b21090b850b8a0b3b130b120))).map Grid.toRows)
private def box12271_10_gram56_run0 : Option (Grid 12) := box12271_10_gram56_run0Rows.map Grid.ofRows
private theorem box12271_10_gram56_run0_eq : (box12271_10_gram52_right.bind (run row12271Orientation.signs 19 0x10a3a0b1a031a19491b0b120b285903182b591a4a15351b05120b21090b850b8a0b3b130b120)) = box12271_10_gram56_run0 := by decide +kernel

private theorem box12271_10_gram56_run : box12271_10_gram52_right.bind (run row12271Orientation.signs 19 0x10a3a0b1a031a19491b0b120b285903182b591a4a15351b05120b21090b850b8a0b3b130b120) = box12271_10_gram56_run0 :=
  box12271_10_gram56_run0_eq

def box12271_10_gram56 : Tree 12 := .close 19 0x10a3a0b1a031a19491b0b120b285903182b591a4a15351b05120b21090b850b8a0b3b130b120
private theorem box12271_10_gram56_checked : box12271_10_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram56_run (by decide +kernel)

def box12271_10_gram52 : Tree 12 := .split 4 0xa9b3a5b353b8a3b7 0 11 (88682765231437) box12271_10_gram53 box12271_10_gram56
private theorem box12271_10_gram52_checked : box12271_10_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram52_run box12271_10_gram52_left_eq box12271_10_gram52_right_eq box12271_10_gram53_checked box12271_10_gram56_checked

private def box12271_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7))).map Grid.toRows)
private def box12271_10_gram57_run0 : Option (Grid 12) := box12271_10_gram57_run0Rows.map Grid.ofRows
private theorem box12271_10_gram57_run0_eq : (box12271_10_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7)) = box12271_10_gram57_run0 := by decide +kernel

private theorem box12271_10_gram57_run : box12271_10_gram51_right.bind (run row12271Orientation.signs 3 0x906393b863b7) = box12271_10_gram57_run0 :=
  box12271_10_gram57_run0_eq

def box12271_10_gram57 : Tree 12 := .close 3 0x906393b863b7
private theorem box12271_10_gram57_checked : box12271_10_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram57_run (by decide +kernel)

def box12271_10_gram51 : Tree 12 := .split 1 0xb120 3 11 (-92645274295808) box12271_10_gram52 box12271_10_gram57
private theorem box12271_10_gram51_checked : box12271_10_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram51_run box12271_10_gram51_left_eq box12271_10_gram51_right_eq box12271_10_gram52_checked box12271_10_gram57_checked

def box12271_10_gram43 : Tree 12 := .split 5 0xb38693b863b893b763b7 0 11 (64848982654770) box12271_10_gram44 box12271_10_gram51
private theorem box12271_10_gram43_checked : box12271_10_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram43_run box12271_10_gram43_left_eq box12271_10_gram43_right_eq box12271_10_gram44_checked box12271_10_gram51_checked

def box12271_10_gram27 : Tree 12 := .split 0 0x0 3 11 (-130641247215583) box12271_10_gram28 box12271_10_gram43
private theorem box12271_10_gram27_checked : box12271_10_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram27_run box12271_10_gram27_left_eq box12271_10_gram27_right_eq box12271_10_gram28_checked box12271_10_gram43_checked

private def box12271_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram26_right.bind (run row12271Orientation.signs 32 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b0869783867390319170b31070b993b893b763b7b08697838673b31093b863b7b0868673b31063b7b086918386738170b31070b993b863b7b086b31090b886b790b687b0b120))).map Grid.toRows)
private def box12271_10_gram58_run0 : Option (Grid 12) := box12271_10_gram58_run0Rows.map Grid.ofRows
private theorem box12271_10_gram58_run0_eq : (box12271_10_gram26_right.bind (run row12271Orientation.signs 32 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b0869783867390319170b31070b993b893b763b7b08697838673b31093b863b7b0868673b31063b7b086918386738170b31070b993b863b7b086b31090b886b790b687b0b120)) = box12271_10_gram58_run0 := by decide +kernel

private def box12271_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram58_run0.bind (run row12271Orientation.signs 29 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b08697838673))).map Grid.toRows)
private def box12271_10_gram58_run32 : Option (Grid 12) := box12271_10_gram58_run32Rows.map Grid.ofRows
private theorem box12271_10_gram58_run32_eq : (box12271_10_gram58_run0.bind (run row12271Orientation.signs 29 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b08697838673)) = box12271_10_gram58_run32 := by decide +kernel

private theorem box12271_10_gram58_run : box12271_10_gram26_right.bind (run row12271Orientation.signs 61 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b0869783867390319170b31070b993b893b763b7b08697838673b31093b863b7b0868673b31063b7b086918386738170b31070b993b863b7b086b31090b886b790b687b0b120) = box12271_10_gram58_run32 :=
  run_from_eq row12271Orientation.signs 32 29 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b0869783867390319170b31070b993b893b763b7b08697838673b31093b863b7b0868673b31063b7b086918386738170b31070b993b863b7b086b31090b886b790b687b0b120 box12271_10_gram58_run0_eq (box12271_10_gram58_run32_eq)

private def box12271_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram58_run32 0 0 0 11 (152379137136933) false).map Grid.toRows)
private def box12271_10_gram58_left : Option (Grid 12) := box12271_10_gram58_leftRows.map Grid.ofRows
private theorem box12271_10_gram58_left_eq : splitChild? row12271Orientation.signs box12271_10_gram58_run32 0 0 0 11 (152379137136933) false = box12271_10_gram58_left := by decide +kernel

private def box12271_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram58_run32 0 0 0 11 (152379137136933) true).map Grid.toRows)
private def box12271_10_gram58_right : Option (Grid 12) := box12271_10_gram58_rightRows.map Grid.ofRows
private theorem box12271_10_gram58_right_eq : splitChild? row12271Orientation.signs box12271_10_gram58_run32 0 0 0 11 (152379137136933) true = box12271_10_gram58_right := by decide +kernel

private def box12271_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram58_left.bind (run row12271Orientation.signs 25 0x90737091903191309710931070b991a4a9b39783a1839031913093b8b398a3b793b7b38691a4a9b3a183903191708170b310))).map Grid.toRows)
private def box12271_10_gram59_run0 : Option (Grid 12) := box12271_10_gram59_run0Rows.map Grid.ofRows
private theorem box12271_10_gram59_run0_eq : (box12271_10_gram58_left.bind (run row12271Orientation.signs 25 0x90737091903191309710931070b991a4a9b39783a1839031913093b8b398a3b793b7b38691a4a9b3a183903191708170b310)) = box12271_10_gram59_run0 := by decide +kernel

private theorem box12271_10_gram59_run : box12271_10_gram58_left.bind (run row12271Orientation.signs 25 0x90737091903191309710931070b991a4a9b39783a1839031913093b8b398a3b793b7b38691a4a9b3a183903191708170b310) = box12271_10_gram59_run0 :=
  box12271_10_gram59_run0_eq

def box12271_10_gram59 : Tree 12 := .close 25 0x90737091903191309710931070b991a4a9b39783a1839031913093b8b398a3b793b7b38691a4a9b3a183903191708170b310
private theorem box12271_10_gram59_checked : box12271_10_gram59.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram59_run (by decide +kernel)

private def box12271_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram58_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_10_gram60_run0 : Option (Grid 12) := box12271_10_gram60_run0Rows.map Grid.ofRows
private theorem box12271_10_gram60_run0_eq : (box12271_10_gram58_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_10_gram60_run0 := by decide +kernel

private theorem box12271_10_gram60_run : box12271_10_gram58_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_10_gram60_run0 :=
  box12271_10_gram60_run0_eq

def box12271_10_gram60 : Tree 12 := .close 1 0xb130
private theorem box12271_10_gram60_checked : box12271_10_gram60.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram60_run (by decide +kernel)

def box12271_10_gram58 : Tree 12 := .split 61 0x70b993b893b763b790319170b310b386b0869783867390319170903191709031917093b893b763b7978390319170b31093b893b7b0869783867390319170b31070b993b893b763b7b08697838673b31093b863b7b0868673b31063b7b086918386738170b31070b993b863b7b086b31090b886b790b687b0b120 0 11 (152379137136933) box12271_10_gram59 box12271_10_gram60
private theorem box12271_10_gram58_checked : box12271_10_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram58_run box12271_10_gram58_left_eq box12271_10_gram58_right_eq box12271_10_gram59_checked box12271_10_gram60_checked

def box12271_10_gram26 : Tree 12 := .split 1 0x90b8 0 11 (112516547808105) box12271_10_gram27 box12271_10_gram58
theorem box12271_10_gram26_checked : box12271_10_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram26_run box12271_10_gram26_left_eq box12271_10_gram26_right_eq box12271_10_gram27_checked box12271_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
