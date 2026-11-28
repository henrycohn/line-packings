module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box15.Bounds

/-! # Gram checks for row 12263 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_15_gram1_run : box12263_15_gram0_left.bind (run row12263Orientation.signs 0 0x0) = box12263_15_gram0_left :=
  run_from_zero row12263Orientation.signs 0 box12263_15_gram0_left

private def box12263_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_left 0 0 8 11 (-119787614801521) false).map Grid.toRows)
private def box12263_15_gram1_left : Option (Grid 12) := box12263_15_gram1_leftRows.map Grid.ofRows
private theorem box12263_15_gram1_left_eq : splitChild? row12263Orientation.signs box12263_15_gram0_left 0 0 8 11 (-119787614801521) false = box12263_15_gram1_left := by decide +kernel

private def box12263_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram0_left 0 0 8 11 (-119787614801521) true).map Grid.toRows)
private def box12263_15_gram1_right : Option (Grid 12) := box12263_15_gram1_rightRows.map Grid.ofRows
private theorem box12263_15_gram1_right_eq : splitChild? row12263Orientation.signs box12263_15_gram0_left 0 0 8 11 (-119787614801521) true = box12263_15_gram1_right := by decide +kernel

private def box12263_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram1_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_15_gram2_run0 : Option (Grid 12) := box12263_15_gram2_run0Rows.map Grid.ofRows
private theorem box12263_15_gram2_run0_eq : (box12263_15_gram1_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_15_gram2_run0 := by decide +kernel

private theorem box12263_15_gram2_run : box12263_15_gram1_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_15_gram2_run0 :=
  box12263_15_gram2_run0_eq

private def box12263_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram2_run0 0 0 6 8 (-164743236225480) false).map Grid.toRows)
private def box12263_15_gram2_left : Option (Grid 12) := box12263_15_gram2_leftRows.map Grid.ofRows
private theorem box12263_15_gram2_left_eq : splitChild? row12263Orientation.signs box12263_15_gram2_run0 0 0 6 8 (-164743236225480) false = box12263_15_gram2_left := by decide +kernel

private def box12263_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram2_run0 0 0 6 8 (-164743236225480) true).map Grid.toRows)
private def box12263_15_gram2_right : Option (Grid 12) := box12263_15_gram2_rightRows.map Grid.ofRows
private theorem box12263_15_gram2_right_eq : splitChild? row12263Orientation.signs box12263_15_gram2_run0 0 0 6 8 (-164743236225480) true = box12263_15_gram2_right := by decide +kernel

private def box12263_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram2_left.bind (run row12263Orientation.signs 1 0x8063))).map Grid.toRows)
private def box12263_15_gram3_run0 : Option (Grid 12) := box12263_15_gram3_run0Rows.map Grid.ofRows
private theorem box12263_15_gram3_run0_eq : (box12263_15_gram2_left.bind (run row12263Orientation.signs 1 0x8063)) = box12263_15_gram3_run0 := by decide +kernel

private theorem box12263_15_gram3_run : box12263_15_gram2_left.bind (run row12263Orientation.signs 1 0x8063) = box12263_15_gram3_run0 :=
  box12263_15_gram3_run0_eq

def box12263_15_gram3 : Tree 12 := .close 1 0x8063
private theorem box12263_15_gram3_checked : box12263_15_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram3_run (by decide +kernel)

private def box12263_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram2_right.bind (run row12263Orientation.signs 1 0x8296))).map Grid.toRows)
private def box12263_15_gram4_run0 : Option (Grid 12) := box12263_15_gram4_run0Rows.map Grid.ofRows
private theorem box12263_15_gram4_run0_eq : (box12263_15_gram2_right.bind (run row12263Orientation.signs 1 0x8296)) = box12263_15_gram4_run0 := by decide +kernel

private theorem box12263_15_gram4_run : box12263_15_gram2_right.bind (run row12263Orientation.signs 1 0x8296) = box12263_15_gram4_run0 :=
  box12263_15_gram4_run0_eq

private def box12263_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram4_run0 0 0 8 11 (-164743236225480) false).map Grid.toRows)
private def box12263_15_gram4_left : Option (Grid 12) := box12263_15_gram4_leftRows.map Grid.ofRows
private theorem box12263_15_gram4_left_eq : splitChild? row12263Orientation.signs box12263_15_gram4_run0 0 0 8 11 (-164743236225480) false = box12263_15_gram4_left := by decide +kernel

private def box12263_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram4_run0 0 0 8 11 (-164743236225480) true).map Grid.toRows)
private def box12263_15_gram4_right : Option (Grid 12) := box12263_15_gram4_rightRows.map Grid.ofRows
private theorem box12263_15_gram4_right_eq : splitChild? row12263Orientation.signs box12263_15_gram4_run0 0 0 8 11 (-164743236225480) true = box12263_15_gram4_right := by decide +kernel

private def box12263_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram4_left.bind (run row12263Orientation.signs 14 0x72b6a276b28572b682b5b285638787b682b67296b386928682b5b285))).map Grid.toRows)
private def box12263_15_gram5_run0 : Option (Grid 12) := box12263_15_gram5_run0Rows.map Grid.ofRows
private theorem box12263_15_gram5_run0_eq : (box12263_15_gram4_left.bind (run row12263Orientation.signs 14 0x72b6a276b28572b682b5b285638787b682b67296b386928682b5b285)) = box12263_15_gram5_run0 := by decide +kernel

private theorem box12263_15_gram5_run : box12263_15_gram4_left.bind (run row12263Orientation.signs 14 0x72b6a276b28572b682b5b285638787b682b67296b386928682b5b285) = box12263_15_gram5_run0 :=
  box12263_15_gram5_run0_eq

private def box12263_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram5_run0 0 0 6 8 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram5_left : Option (Grid 12) := box12263_15_gram5_leftRows.map Grid.ofRows
private theorem box12263_15_gram5_left_eq : splitChild? row12263Orientation.signs box12263_15_gram5_run0 0 0 6 8 (-142265425513501) false = box12263_15_gram5_left := by decide +kernel

private def box12263_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram5_run0 0 0 6 8 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram5_right : Option (Grid 12) := box12263_15_gram5_rightRows.map Grid.ofRows
private theorem box12263_15_gram5_right_eq : splitChild? row12263Orientation.signs box12263_15_gram5_run0 0 0 6 8 (-142265425513501) true = box12263_15_gram5_right := by decide +kernel

private def box12263_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram5_left.bind (run row12263Orientation.signs 12 0x91a491749172a962213032a8a3b7a8b682b6b3869286a863))).map Grid.toRows)
private def box12263_15_gram6_run0 : Option (Grid 12) := box12263_15_gram6_run0Rows.map Grid.ofRows
private theorem box12263_15_gram6_run0_eq : (box12263_15_gram5_left.bind (run row12263Orientation.signs 12 0x91a491749172a962213032a8a3b7a8b682b6b3869286a863)) = box12263_15_gram6_run0 := by decide +kernel

private theorem box12263_15_gram6_run : box12263_15_gram5_left.bind (run row12263Orientation.signs 12 0x91a491749172a962213032a8a3b7a8b682b6b3869286a863) = box12263_15_gram6_run0 :=
  box12263_15_gram6_run0_eq

def box12263_15_gram6 : Tree 12 := .close 12 0x91a491749172a962213032a8a3b7a8b682b6b3869286a863
private theorem box12263_15_gram6_checked : box12263_15_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram6_run (by decide +kernel)

private def box12263_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram5_right.bind (run row12263Orientation.signs 19 0x91a4917491722170a1b77194b1a2917221707031a1947194b183708381739172a96287b69286))).map Grid.toRows)
private def box12263_15_gram7_run0 : Option (Grid 12) := box12263_15_gram7_run0Rows.map Grid.ofRows
private theorem box12263_15_gram7_run0_eq : (box12263_15_gram5_right.bind (run row12263Orientation.signs 19 0x91a4917491722170a1b77194b1a2917221707031a1947194b183708381739172a96287b69286)) = box12263_15_gram7_run0 := by decide +kernel

private theorem box12263_15_gram7_run : box12263_15_gram5_right.bind (run row12263Orientation.signs 19 0x91a4917491722170a1b77194b1a2917221707031a1947194b183708381739172a96287b69286) = box12263_15_gram7_run0 :=
  box12263_15_gram7_run0_eq

def box12263_15_gram7 : Tree 12 := .close 19 0x91a4917491722170a1b77194b1a2917221707031a1947194b183708381739172a96287b69286
private theorem box12263_15_gram7_checked : box12263_15_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram7_run (by decide +kernel)

def box12263_15_gram5 : Tree 12 := .split 14 0x72b6a276b28572b682b5b285638787b682b67296b386928682b5b285 6 8 (-142265425513501) box12263_15_gram6 box12263_15_gram7
private theorem box12263_15_gram5_checked : box12263_15_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram5_run box12263_15_gram5_left_eq box12263_15_gram5_right_eq box12263_15_gram6_checked box12263_15_gram7_checked

private def box12263_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram4_right.bind (run row12263Orientation.signs 2 0x638787b6))).map Grid.toRows)
private def box12263_15_gram8_run0 : Option (Grid 12) := box12263_15_gram8_run0Rows.map Grid.ofRows
private theorem box12263_15_gram8_run0_eq : (box12263_15_gram4_right.bind (run row12263Orientation.signs 2 0x638787b6)) = box12263_15_gram8_run0 := by decide +kernel

private theorem box12263_15_gram8_run : box12263_15_gram4_right.bind (run row12263Orientation.signs 2 0x638787b6) = box12263_15_gram8_run0 :=
  box12263_15_gram8_run0_eq

private def box12263_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram8_run0 0 0 6 8 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram8_left : Option (Grid 12) := box12263_15_gram8_leftRows.map Grid.ofRows
private theorem box12263_15_gram8_left_eq : splitChild? row12263Orientation.signs box12263_15_gram8_run0 0 0 6 8 (-142265425513501) false = box12263_15_gram8_left := by decide +kernel

private def box12263_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram8_run0 0 0 6 8 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram8_right : Option (Grid 12) := box12263_15_gram8_rightRows.map Grid.ofRows
private theorem box12263_15_gram8_right_eq : splitChild? row12263Orientation.signs box12263_15_gram8_run0 0 0 6 8 (-142265425513501) true = box12263_15_gram8_right := by decide +kernel

private def box12263_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram8_left.bind (run row12263Orientation.signs 13 0xa896a962a276427672b6b285817384968296729642969286a863))).map Grid.toRows)
private def box12263_15_gram9_run0 : Option (Grid 12) := box12263_15_gram9_run0Rows.map Grid.ofRows
private theorem box12263_15_gram9_run0_eq : (box12263_15_gram8_left.bind (run row12263Orientation.signs 13 0xa896a962a276427672b6b285817384968296729642969286a863)) = box12263_15_gram9_run0 := by decide +kernel

private theorem box12263_15_gram9_run : box12263_15_gram8_left.bind (run row12263Orientation.signs 13 0xa896a962a276427672b6b285817384968296729642969286a863) = box12263_15_gram9_run0 :=
  box12263_15_gram9_run0_eq

private def box12263_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram9_run0 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram9_left : Option (Grid 12) := box12263_15_gram9_leftRows.map Grid.ofRows
private theorem box12263_15_gram9_left_eq : splitChild? row12263Orientation.signs box12263_15_gram9_run0 0 0 8 11 (-142265425513501) false = box12263_15_gram9_left := by decide +kernel

private def box12263_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram9_run0 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram9_right : Option (Grid 12) := box12263_15_gram9_rightRows.map Grid.ofRows
private theorem box12263_15_gram9_right_eq : splitChild? row12263Orientation.signs box12263_15_gram9_run0 0 0 8 11 (-142265425513501) true = box12263_15_gram9_right := by decide +kernel

private def box12263_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram9_left.bind (run row12263Orientation.signs 14 0x21a7219791a4a1947194a18381739172a96287b672b6928682b5b285))).map Grid.toRows)
private def box12263_15_gram10_run0 : Option (Grid 12) := box12263_15_gram10_run0Rows.map Grid.ofRows
private theorem box12263_15_gram10_run0_eq : (box12263_15_gram9_left.bind (run row12263Orientation.signs 14 0x21a7219791a4a1947194a18381739172a96287b672b6928682b5b285)) = box12263_15_gram10_run0 := by decide +kernel

private theorem box12263_15_gram10_run : box12263_15_gram9_left.bind (run row12263Orientation.signs 14 0x21a7219791a4a1947194a18381739172a96287b672b6928682b5b285) = box12263_15_gram10_run0 :=
  box12263_15_gram10_run0_eq

def box12263_15_gram10 : Tree 12 := .close 14 0x21a7219791a4a1947194a18381739172a96287b672b6928682b5b285
private theorem box12263_15_gram10_checked : box12263_15_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram10_run (by decide +kernel)

private def box12263_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram9_right.bind (run row12263Orientation.signs 9 0xa241213042a832a88497a187a8b687b682b6))).map Grid.toRows)
private def box12263_15_gram11_run0 : Option (Grid 12) := box12263_15_gram11_run0Rows.map Grid.ofRows
private theorem box12263_15_gram11_run0_eq : (box12263_15_gram9_right.bind (run row12263Orientation.signs 9 0xa241213042a832a88497a187a8b687b682b6)) = box12263_15_gram11_run0 := by decide +kernel

private theorem box12263_15_gram11_run : box12263_15_gram9_right.bind (run row12263Orientation.signs 9 0xa241213042a832a88497a187a8b687b682b6) = box12263_15_gram11_run0 :=
  box12263_15_gram11_run0_eq

def box12263_15_gram11 : Tree 12 := .close 9 0xa241213042a832a88497a187a8b687b682b6
private theorem box12263_15_gram11_checked : box12263_15_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram11_run (by decide +kernel)

def box12263_15_gram9 : Tree 12 := .split 13 0xa896a962a276427672b6b285817384968296729642969286a863 8 11 (-142265425513501) box12263_15_gram10 box12263_15_gram11
private theorem box12263_15_gram9_checked : box12263_15_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram9_run box12263_15_gram9_left_eq box12263_15_gram9_right_eq box12263_15_gram10_checked box12263_15_gram11_checked

private def box12263_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box12263_15_gram12_run0 : Option (Grid 12) := box12263_15_gram12_run0Rows.map Grid.ofRows
private theorem box12263_15_gram12_run0_eq : (box12263_15_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7)) = box12263_15_gram12_run0 := by decide +kernel

private theorem box12263_15_gram12_run : box12263_15_gram8_right.bind (run row12263Orientation.signs 1 0xa8b7) = box12263_15_gram12_run0 :=
  box12263_15_gram12_run0_eq

private def box12263_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram12_run0 0 0 8 11 (-142265425513501) false).map Grid.toRows)
private def box12263_15_gram12_left : Option (Grid 12) := box12263_15_gram12_leftRows.map Grid.ofRows
private theorem box12263_15_gram12_left_eq : splitChild? row12263Orientation.signs box12263_15_gram12_run0 0 0 8 11 (-142265425513501) false = box12263_15_gram12_left := by decide +kernel

private def box12263_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram12_run0 0 0 8 11 (-142265425513501) true).map Grid.toRows)
private def box12263_15_gram12_right : Option (Grid 12) := box12263_15_gram12_rightRows.map Grid.ofRows
private theorem box12263_15_gram12_right_eq : splitChild? row12263Orientation.signs box12263_15_gram12_run0 0 0 8 11 (-142265425513501) true = box12263_15_gram12_right := by decide +kernel

private def box12263_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram12_left.bind (run row12263Orientation.signs 10 0xa982a2768173a8b687b672b67296928682b5b285))).map Grid.toRows)
private def box12263_15_gram13_run0 : Option (Grid 12) := box12263_15_gram13_run0Rows.map Grid.ofRows
private theorem box12263_15_gram13_run0_eq : (box12263_15_gram12_left.bind (run row12263Orientation.signs 10 0xa982a2768173a8b687b672b67296928682b5b285)) = box12263_15_gram13_run0 := by decide +kernel

private theorem box12263_15_gram13_run : box12263_15_gram12_left.bind (run row12263Orientation.signs 10 0xa982a2768173a8b687b672b67296928682b5b285) = box12263_15_gram13_run0 :=
  box12263_15_gram13_run0_eq

private def box12263_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram13_run0 0 0 6 8 (-131026520157511) false).map Grid.toRows)
private def box12263_15_gram13_left : Option (Grid 12) := box12263_15_gram13_leftRows.map Grid.ofRows
private theorem box12263_15_gram13_left_eq : splitChild? row12263Orientation.signs box12263_15_gram13_run0 0 0 6 8 (-131026520157511) false = box12263_15_gram13_left := by decide +kernel

private def box12263_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram13_run0 0 0 6 8 (-131026520157511) true).map Grid.toRows)
private def box12263_15_gram13_right : Option (Grid 12) := box12263_15_gram13_rightRows.map Grid.ofRows
private theorem box12263_15_gram13_right_eq : splitChild? row12263Orientation.signs box12263_15_gram13_run0 0 0 6 8 (-131026520157511) true = box12263_15_gram13_right := by decide +kernel

private def box12263_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram13_left.bind (run row12263Orientation.signs 10 0x719491749183817393b7b38787b6b9a697a6a986))).map Grid.toRows)
private def box12263_15_gram14_run0 : Option (Grid 12) := box12263_15_gram14_run0Rows.map Grid.ofRows
private theorem box12263_15_gram14_run0_eq : (box12263_15_gram13_left.bind (run row12263Orientation.signs 10 0x719491749183817393b7b38787b6b9a697a6a986)) = box12263_15_gram14_run0 := by decide +kernel

private theorem box12263_15_gram14_run : box12263_15_gram13_left.bind (run row12263Orientation.signs 10 0x719491749183817393b7b38787b6b9a697a6a986) = box12263_15_gram14_run0 :=
  box12263_15_gram14_run0_eq

def box12263_15_gram14 : Tree 12 := .close 10 0x719491749183817393b7b38787b6b9a697a6a986
private theorem box12263_15_gram14_checked : box12263_15_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram14_run (by decide +kernel)

private def box12263_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram13_right.bind (run row12263Orientation.signs 21 0x81b6b896b1968196b986b1a491a461a4a1949183617364a993b763b7b387a187a8b687b6b9a6a896a986))).map Grid.toRows)
private def box12263_15_gram15_run0 : Option (Grid 12) := box12263_15_gram15_run0Rows.map Grid.ofRows
private theorem box12263_15_gram15_run0_eq : (box12263_15_gram13_right.bind (run row12263Orientation.signs 21 0x81b6b896b1968196b986b1a491a461a4a1949183617364a993b763b7b387a187a8b687b6b9a6a896a986)) = box12263_15_gram15_run0 := by decide +kernel

private theorem box12263_15_gram15_run : box12263_15_gram13_right.bind (run row12263Orientation.signs 21 0x81b6b896b1968196b986b1a491a461a4a1949183617364a993b763b7b387a187a8b687b6b9a6a896a986) = box12263_15_gram15_run0 :=
  box12263_15_gram15_run0_eq

def box12263_15_gram15 : Tree 12 := .close 21 0x81b6b896b1968196b986b1a491a461a4a1949183617364a993b763b7b387a187a8b687b6b9a6a896a986
private theorem box12263_15_gram15_checked : box12263_15_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram15_run (by decide +kernel)

def box12263_15_gram13 : Tree 12 := .split 10 0xa982a2768173a8b687b672b67296928682b5b285 6 8 (-131026520157511) box12263_15_gram14 box12263_15_gram15
private theorem box12263_15_gram13_checked : box12263_15_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram13_run box12263_15_gram13_left_eq box12263_15_gram13_right_eq box12263_15_gram14_checked box12263_15_gram15_checked

private def box12263_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram12_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6))).map Grid.toRows)
private def box12263_15_gram16_run0 : Option (Grid 12) := box12263_15_gram16_run0Rows.map Grid.ofRows
private theorem box12263_15_gram16_run0_eq : (box12263_15_gram12_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6)) = box12263_15_gram16_run0 := by decide +kernel

private theorem box12263_15_gram16_run : box12263_15_gram12_right.bind (run row12263Orientation.signs 8 0xb896b986b9859587958675b865b887b6) = box12263_15_gram16_run0 :=
  box12263_15_gram16_run0_eq

def box12263_15_gram16 : Tree 12 := .close 8 0xb896b986b9859587958675b865b887b6
private theorem box12263_15_gram16_checked : box12263_15_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram16_run (by decide +kernel)

def box12263_15_gram12 : Tree 12 := .split 1 0xa8b7 8 11 (-142265425513501) box12263_15_gram13 box12263_15_gram16
private theorem box12263_15_gram12_checked : box12263_15_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram12_run box12263_15_gram12_left_eq box12263_15_gram12_right_eq box12263_15_gram13_checked box12263_15_gram16_checked

def box12263_15_gram8 : Tree 12 := .split 2 0x638787b6 6 8 (-142265425513501) box12263_15_gram9 box12263_15_gram12
private theorem box12263_15_gram8_checked : box12263_15_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram8_run box12263_15_gram8_left_eq box12263_15_gram8_right_eq box12263_15_gram9_checked box12263_15_gram12_checked

def box12263_15_gram4 : Tree 12 := .split 1 0x8296 8 11 (-164743236225480) box12263_15_gram5 box12263_15_gram8
private theorem box12263_15_gram4_checked : box12263_15_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram4_run box12263_15_gram4_left_eq box12263_15_gram4_right_eq box12263_15_gram5_checked box12263_15_gram8_checked

def box12263_15_gram2 : Tree 12 := .split 1 0x82b5 6 8 (-164743236225480) box12263_15_gram3 box12263_15_gram4
private theorem box12263_15_gram2_checked : box12263_15_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram2_run box12263_15_gram2_left_eq box12263_15_gram2_right_eq box12263_15_gram3_checked box12263_15_gram4_checked

private def box12263_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7))).map Grid.toRows)
private def box12263_15_gram17_run0 : Option (Grid 12) := box12263_15_gram17_run0Rows.map Grid.ofRows
private theorem box12263_15_gram17_run0_eq : (box12263_15_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7)) = box12263_15_gram17_run0 := by decide +kernel

private theorem box12263_15_gram17_run : box12263_15_gram1_right.bind (run row12263Orientation.signs 2 0x829686b7) = box12263_15_gram17_run0 :=
  box12263_15_gram17_run0_eq

private def box12263_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram17_run0 0 0 8 11 (-74831993377562) false).map Grid.toRows)
private def box12263_15_gram17_left : Option (Grid 12) := box12263_15_gram17_leftRows.map Grid.ofRows
private theorem box12263_15_gram17_left_eq : splitChild? row12263Orientation.signs box12263_15_gram17_run0 0 0 8 11 (-74831993377562) false = box12263_15_gram17_left := by decide +kernel

private def box12263_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram17_run0 0 0 8 11 (-74831993377562) true).map Grid.toRows)
private def box12263_15_gram17_right : Option (Grid 12) := box12263_15_gram17_rightRows.map Grid.ofRows
private theorem box12263_15_gram17_right_eq : splitChild? row12263Orientation.signs box12263_15_gram17_run0 0 0 8 11 (-74831993377562) true = box12263_15_gram17_right := by decide +kernel

private def box12263_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram17_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_15_gram18_run0 : Option (Grid 12) := box12263_15_gram18_run0Rows.map Grid.ofRows
private theorem box12263_15_gram18_run0_eq : (box12263_15_gram17_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_15_gram18_run0 := by decide +kernel

private theorem box12263_15_gram18_run : box12263_15_gram17_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_15_gram18_run0 :=
  box12263_15_gram18_run0_eq

private def box12263_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram18_run0 0 0 6 8 (-148673932109273) false).map Grid.toRows)
private def box12263_15_gram18_left : Option (Grid 12) := box12263_15_gram18_leftRows.map Grid.ofRows
private theorem box12263_15_gram18_left_eq : splitChild? row12263Orientation.signs box12263_15_gram18_run0 0 0 6 8 (-148673932109273) false = box12263_15_gram18_left := by decide +kernel

private def box12263_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_15_gram18_run0 0 0 6 8 (-148673932109273) true).map Grid.toRows)
private def box12263_15_gram18_right : Option (Grid 12) := box12263_15_gram18_rightRows.map Grid.ofRows
private theorem box12263_15_gram18_right_eq : splitChild? row12263Orientation.signs box12263_15_gram18_run0 0 0 6 8 (-148673932109273) true = box12263_15_gram18_right := by decide +kernel

private def box12263_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram18_left.bind (run row12263Orientation.signs 15 0x61b7b1a761a7b1876187a1947194a9849184b18381738497a8b687b68496))).map Grid.toRows)
private def box12263_15_gram19_run0 : Option (Grid 12) := box12263_15_gram19_run0Rows.map Grid.ofRows
private theorem box12263_15_gram19_run0_eq : (box12263_15_gram18_left.bind (run row12263Orientation.signs 15 0x61b7b1a761a7b1876187a1947194a9849184b18381738497a8b687b68496)) = box12263_15_gram19_run0 := by decide +kernel

private theorem box12263_15_gram19_run : box12263_15_gram18_left.bind (run row12263Orientation.signs 15 0x61b7b1a761a7b1876187a1947194a9849184b18381738497a8b687b68496) = box12263_15_gram19_run0 :=
  box12263_15_gram19_run0_eq

def box12263_15_gram19 : Tree 12 := .close 15 0x61b7b1a761a7b1876187a1947194a9849184b18381738497a8b687b68496
private theorem box12263_15_gram19_checked : box12263_15_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box12263_15_gram19_run (by decide +kernel)

private def box12263_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram18_right.bind (run row12263Orientation.signs 7 0x812082a9a9b692b6a896b9869286))).map Grid.toRows)
private def box12263_15_gram20_run0 : Option (Grid 12) := box12263_15_gram20_run0Rows.map Grid.ofRows
private theorem box12263_15_gram20_run0_eq : (box12263_15_gram18_right.bind (run row12263Orientation.signs 7 0x812082a9a9b692b6a896b9869286)) = box12263_15_gram20_run0 := by decide +kernel

private theorem box12263_15_gram20_run : box12263_15_gram18_right.bind (run row12263Orientation.signs 7 0x812082a9a9b692b6a896b9869286) = box12263_15_gram20_run0 :=
  box12263_15_gram20_run0_eq

def box12263_15_gram20 : Tree 12 := .close 7 0x812082a9a9b692b6a896b9869286
private theorem box12263_15_gram20_checked : box12263_15_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram20_run (by decide +kernel)

def box12263_15_gram18 : Tree 12 := .split 2 0xa8b787b6 6 8 (-148673932109273) box12263_15_gram19 box12263_15_gram20
private theorem box12263_15_gram18_checked : box12263_15_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram18_run box12263_15_gram18_left_eq box12263_15_gram18_right_eq box12263_15_gram19_checked box12263_15_gram20_checked

private def box12263_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_15_gram17_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986))).map Grid.toRows)
private def box12263_15_gram21_run0 : Option (Grid 12) := box12263_15_gram21_run0Rows.map Grid.ofRows
private theorem box12263_15_gram21_run0_eq : (box12263_15_gram17_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986)) = box12263_15_gram21_run0 := by decide +kernel

private theorem box12263_15_gram21_run : box12263_15_gram17_right.bind (run row12263Orientation.signs 5 0x749884b7b49787b6b986) = box12263_15_gram21_run0 :=
  box12263_15_gram21_run0_eq

def box12263_15_gram21 : Tree 12 := .close 5 0x749884b7b49787b6b986
private theorem box12263_15_gram21_checked : box12263_15_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box12263_15_gram21_run (by decide +kernel)

def box12263_15_gram17 : Tree 12 := .split 2 0x829686b7 8 11 (-74831993377562) box12263_15_gram18 box12263_15_gram21
private theorem box12263_15_gram17_checked : box12263_15_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12263_15_gram17_run box12263_15_gram17_left_eq box12263_15_gram17_right_eq box12263_15_gram18_checked box12263_15_gram21_checked

def box12263_15_gram1 : Tree 12 := .split 0 0x0 8 11 (-119787614801521) box12263_15_gram2 box12263_15_gram17
theorem box12263_15_gram1_checked : box12263_15_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_15_gram1_run box12263_15_gram1_left_eq box12263_15_gram1_right_eq box12263_15_gram2_checked box12263_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
