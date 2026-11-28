module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_12_gram1_run : box27758_12_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram0_left

private def box27758_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_left 0 0 1 9 (131919912123289) false).map Grid.toRows)
private def box27758_12_gram1_left : Option (Grid 12) := box27758_12_gram1_leftRows.map Grid.ofRows
private theorem box27758_12_gram1_left_eq : splitChild? row27758Orientation.signs box27758_12_gram0_left 0 0 1 9 (131919912123289) false = box27758_12_gram1_left := by decide +kernel

private def box27758_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram0_left 0 0 1 9 (131919912123289) true).map Grid.toRows)
private def box27758_12_gram1_right : Option (Grid 12) := box27758_12_gram1_rightRows.map Grid.ofRows
private theorem box27758_12_gram1_right_eq : splitChild? row27758Orientation.signs box27758_12_gram0_left 0 0 1 9 (131919912123289) true = box27758_12_gram1_right := by decide +kernel

private def box27758_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram1_left.bind (run row27758Orientation.signs 4 0x9053954090535091))).map Grid.toRows)
private def box27758_12_gram2_run0 : Option (Grid 12) := box27758_12_gram2_run0Rows.map Grid.ofRows
private theorem box27758_12_gram2_run0_eq : (box27758_12_gram1_left.bind (run row27758Orientation.signs 4 0x9053954090535091)) = box27758_12_gram2_run0 := by decide +kernel

private theorem box27758_12_gram2_run : box27758_12_gram1_left.bind (run row27758Orientation.signs 4 0x9053954090535091) = box27758_12_gram2_run0 :=
  box27758_12_gram2_run0_eq

private def box27758_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram2_run0 0 0 4 6 (-164106066822922) false).map Grid.toRows)
private def box27758_12_gram2_left : Option (Grid 12) := box27758_12_gram2_leftRows.map Grid.ofRows
private theorem box27758_12_gram2_left_eq : splitChild? row27758Orientation.signs box27758_12_gram2_run0 0 0 4 6 (-164106066822922) false = box27758_12_gram2_left := by decide +kernel

private def box27758_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram2_run0 0 0 4 6 (-164106066822922) true).map Grid.toRows)
private def box27758_12_gram2_right : Option (Grid 12) := box27758_12_gram2_rightRows.map Grid.ofRows
private theorem box27758_12_gram2_right_eq : splitChild? row27758Orientation.signs box27758_12_gram2_run0 0 0 4 6 (-164106066822922) true = box27758_12_gram2_right := by decide +kernel

private def box27758_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram2_left.bind (run row27758Orientation.signs 14 0x6195916561a465946194a184a154819395409140a465406565946094))).map Grid.toRows)
private def box27758_12_gram3_run0 : Option (Grid 12) := box27758_12_gram3_run0Rows.map Grid.ofRows
private theorem box27758_12_gram3_run0_eq : (box27758_12_gram2_left.bind (run row27758Orientation.signs 14 0x6195916561a465946194a184a154819395409140a465406565946094)) = box27758_12_gram3_run0 := by decide +kernel

private theorem box27758_12_gram3_run : box27758_12_gram2_left.bind (run row27758Orientation.signs 14 0x6195916561a465946194a184a154819395409140a465406565946094) = box27758_12_gram3_run0 :=
  box27758_12_gram3_run0_eq

def box27758_12_gram3 : Tree 12 := .close 14 0x6195916561a465946194a184a154819395409140a465406565946094
private theorem box27758_12_gram3_checked : box27758_12_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram3_run (by decide +kernel)

private def box27758_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram2_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_12_gram4_run0 : Option (Grid 12) := box27758_12_gram4_run0Rows.map Grid.ofRows
private theorem box27758_12_gram4_run0_eq : (box27758_12_gram2_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_12_gram4_run0 := by decide +kernel

private theorem box27758_12_gram4_run : box27758_12_gram2_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_12_gram4_run0 :=
  box27758_12_gram4_run0_eq

private def box27758_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram4_run0 0 0 1 9 (93584593220613) false).map Grid.toRows)
private def box27758_12_gram4_left : Option (Grid 12) := box27758_12_gram4_leftRows.map Grid.ofRows
private theorem box27758_12_gram4_left_eq : splitChild? row27758Orientation.signs box27758_12_gram4_run0 0 0 1 9 (93584593220613) false = box27758_12_gram4_left := by decide +kernel

private def box27758_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram4_run0 0 0 1 9 (93584593220613) true).map Grid.toRows)
private def box27758_12_gram4_right : Option (Grid 12) := box27758_12_gram4_rightRows.map Grid.ofRows
private theorem box27758_12_gram4_right_eq : splitChild? row27758Orientation.signs box27758_12_gram4_run0 0 0 1 9 (93584593220613) true = box27758_12_gram4_right := by decide +kernel

private def box27758_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram4_left.bind (run row27758Orientation.signs 5 0x70627694709460949741))).map Grid.toRows)
private def box27758_12_gram5_run0 : Option (Grid 12) := box27758_12_gram5_run0Rows.map Grid.ofRows
private theorem box27758_12_gram5_run0_eq : (box27758_12_gram4_left.bind (run row27758Orientation.signs 5 0x70627694709460949741)) = box27758_12_gram5_run0 := by decide +kernel

private theorem box27758_12_gram5_run : box27758_12_gram4_left.bind (run row27758Orientation.signs 5 0x70627694709460949741) = box27758_12_gram5_run0 :=
  box27758_12_gram5_run0_eq

def box27758_12_gram5 : Tree 12 := .close 5 0x70627694709460949741
private theorem box27758_12_gram5_checked : box27758_12_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram5_run (by decide +kernel)

private def box27758_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram4_right.bind (run row27758Orientation.signs 32 0x769460727062974176947194976497417620719497647054607275907620976470547591762097647054607275917620976470547591762097646072762070547591976476206072706260947054905353414031769475914391509197419541))).map Grid.toRows)
private def box27758_12_gram6_run0 : Option (Grid 12) := box27758_12_gram6_run0Rows.map Grid.ofRows
private theorem box27758_12_gram6_run0_eq : (box27758_12_gram4_right.bind (run row27758Orientation.signs 32 0x769460727062974176947194976497417620719497647054607275907620976470547591762097647054607275917620976470547591762097646072762070547591976476206072706260947054905353414031769475914391509197419541)) = box27758_12_gram6_run0 := by decide +kernel

private def box27758_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram6_run0.bind (run row27758Orientation.signs 16 0x7694607270629741769471949764974176207194976470546072759076209764))).map Grid.toRows)
private def box27758_12_gram6_run32 : Option (Grid 12) := box27758_12_gram6_run32Rows.map Grid.ofRows
private theorem box27758_12_gram6_run32_eq : (box27758_12_gram6_run0.bind (run row27758Orientation.signs 16 0x7694607270629741769471949764974176207194976470546072759076209764)) = box27758_12_gram6_run32 := by decide +kernel

private theorem box27758_12_gram6_run : box27758_12_gram4_right.bind (run row27758Orientation.signs 48 0x769460727062974176947194976497417620719497647054607275907620976470547591762097647054607275917620976470547591762097646072762070547591976476206072706260947054905353414031769475914391509197419541) = box27758_12_gram6_run32 :=
  run_from_eq row27758Orientation.signs 32 16 0x769460727062974176947194976497417620719497647054607275907620976470547591762097647054607275917620976470547591762097646072762070547591976476206072706260947054905353414031769475914391509197419541 box27758_12_gram6_run0_eq (box27758_12_gram6_run32_eq)

private def box27758_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram6_run32 0 0 4 6 (-141863825270063) false).map Grid.toRows)
private def box27758_12_gram6_left : Option (Grid 12) := box27758_12_gram6_leftRows.map Grid.ofRows
private theorem box27758_12_gram6_left_eq : splitChild? row27758Orientation.signs box27758_12_gram6_run32 0 0 4 6 (-141863825270063) false = box27758_12_gram6_left := by decide +kernel

private def box27758_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram6_run32 0 0 4 6 (-141863825270063) true).map Grid.toRows)
private def box27758_12_gram6_right : Option (Grid 12) := box27758_12_gram6_rightRows.map Grid.ofRows
private theorem box27758_12_gram6_right_eq : splitChild? row27758Orientation.signs box27758_12_gram6_run32 0 0 4 6 (-141863825270063) true = box27758_12_gram6_right := by decide +kernel

private def box27758_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram6_left.bind (run row27758Orientation.signs 7 0x7054506360727062769465946094))).map Grid.toRows)
private def box27758_12_gram7_run0 : Option (Grid 12) := box27758_12_gram7_run0Rows.map Grid.ofRows
private theorem box27758_12_gram7_run0_eq : (box27758_12_gram6_left.bind (run row27758Orientation.signs 7 0x7054506360727062769465946094)) = box27758_12_gram7_run0 := by decide +kernel

private theorem box27758_12_gram7_run : box27758_12_gram6_left.bind (run row27758Orientation.signs 7 0x7054506360727062769465946094) = box27758_12_gram7_run0 :=
  box27758_12_gram7_run0_eq

def box27758_12_gram7 : Tree 12 := .close 7 0x7054506360727062769465946094
private theorem box27758_12_gram7_checked : box27758_12_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram7_run (by decide +kernel)

private def box27758_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram6_right.bind (run row27758Orientation.signs 23 0x91749710719491749764706276207694607270627091974176947194976497417620719460949764607270627620))).map Grid.toRows)
private def box27758_12_gram8_run0 : Option (Grid 12) := box27758_12_gram8_run0Rows.map Grid.ofRows
private theorem box27758_12_gram8_run0_eq : (box27758_12_gram6_right.bind (run row27758Orientation.signs 23 0x91749710719491749764706276207694607270627091974176947194976497417620719460949764607270627620)) = box27758_12_gram8_run0 := by decide +kernel

private theorem box27758_12_gram8_run : box27758_12_gram6_right.bind (run row27758Orientation.signs 23 0x91749710719491749764706276207694607270627091974176947194976497417620719460949764607270627620) = box27758_12_gram8_run0 :=
  box27758_12_gram8_run0_eq

def box27758_12_gram8 : Tree 12 := .close 23 0x91749710719491749764706276207694607270627091974176947194976497417620719460949764607270627620
private theorem box27758_12_gram8_checked : box27758_12_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram8_run (by decide +kernel)

def box27758_12_gram6 : Tree 12 := .split 48 0x769460727062974176947194976497417620719497647054607275907620976470547591762097647054607275917620976470547591762097646072762070547591976476206072706260947054905353414031769475914391509197419541 4 6 (-141863825270063) box27758_12_gram7 box27758_12_gram8
private theorem box27758_12_gram6_checked : box27758_12_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram6_run box27758_12_gram6_left_eq box27758_12_gram6_right_eq box27758_12_gram7_checked box27758_12_gram8_checked

def box27758_12_gram4 : Tree 12 := .split 1 0x9764 1 9 (93584593220613) box27758_12_gram5 box27758_12_gram6
private theorem box27758_12_gram4_checked : box27758_12_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram4_run box27758_12_gram4_left_eq box27758_12_gram4_right_eq box27758_12_gram5_checked box27758_12_gram6_checked

def box27758_12_gram2 : Tree 12 := .split 4 0x9053954090535091 4 6 (-164106066822922) box27758_12_gram3 box27758_12_gram4
private theorem box27758_12_gram2_checked : box27758_12_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram2_run box27758_12_gram2_left_eq box27758_12_gram2_right_eq box27758_12_gram3_checked box27758_12_gram4_checked

private theorem box27758_12_gram9_run : box27758_12_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram1_right

private def box27758_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram1_right 0 0 4 6 (-164106066822922) false).map Grid.toRows)
private def box27758_12_gram9_left : Option (Grid 12) := box27758_12_gram9_leftRows.map Grid.ofRows
private theorem box27758_12_gram9_left_eq : splitChild? row27758Orientation.signs box27758_12_gram1_right 0 0 4 6 (-164106066822922) false = box27758_12_gram9_left := by decide +kernel

private def box27758_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram1_right 0 0 4 6 (-164106066822922) true).map Grid.toRows)
private def box27758_12_gram9_right : Option (Grid 12) := box27758_12_gram9_rightRows.map Grid.ofRows
private theorem box27758_12_gram9_right_eq : splitChild? row27758Orientation.signs box27758_12_gram1_right 0 0 4 6 (-164106066822922) true = box27758_12_gram9_right := by decide +kernel

private def box27758_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram9_left.bind (run row27758Orientation.signs 5 0xa841a184a154a4656594))).map Grid.toRows)
private def box27758_12_gram10_run0 : Option (Grid 12) := box27758_12_gram10_run0Rows.map Grid.ofRows
private theorem box27758_12_gram10_run0_eq : (box27758_12_gram9_left.bind (run row27758Orientation.signs 5 0xa841a184a154a4656594)) = box27758_12_gram10_run0 := by decide +kernel

private theorem box27758_12_gram10_run : box27758_12_gram9_left.bind (run row27758Orientation.signs 5 0xa841a184a154a4656594) = box27758_12_gram10_run0 :=
  box27758_12_gram10_run0_eq

private def box27758_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram10_run0 0 0 1 9 (170255231025964) false).map Grid.toRows)
private def box27758_12_gram10_left : Option (Grid 12) := box27758_12_gram10_leftRows.map Grid.ofRows
private theorem box27758_12_gram10_left_eq : splitChild? row27758Orientation.signs box27758_12_gram10_run0 0 0 1 9 (170255231025964) false = box27758_12_gram10_left := by decide +kernel

private def box27758_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram10_run0 0 0 1 9 (170255231025964) true).map Grid.toRows)
private def box27758_12_gram10_right : Option (Grid 12) := box27758_12_gram10_rightRows.map Grid.ofRows
private theorem box27758_12_gram10_right_eq : splitChild? row27758Orientation.signs box27758_12_gram10_run0 0 0 1 9 (170255231025964) true = box27758_12_gram10_right := by decide +kernel

private def box27758_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram10_left.bind (run row27758Orientation.signs 6 0x41a5a18484a1a481a1848193))).map Grid.toRows)
private def box27758_12_gram11_run0 : Option (Grid 12) := box27758_12_gram11_run0Rows.map Grid.ofRows
private theorem box27758_12_gram11_run0_eq : (box27758_12_gram10_left.bind (run row27758Orientation.signs 6 0x41a5a18484a1a481a1848193)) = box27758_12_gram11_run0 := by decide +kernel

private theorem box27758_12_gram11_run : box27758_12_gram10_left.bind (run row27758Orientation.signs 6 0x41a5a18484a1a481a1848193) = box27758_12_gram11_run0 :=
  box27758_12_gram11_run0_eq

def box27758_12_gram11 : Tree 12 := .close 6 0x41a5a18484a1a481a1848193
private theorem box27758_12_gram11_checked : box27758_12_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram11_run (by decide +kernel)

private def box27758_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram10_right.bind (run row27758Orientation.signs 24 0x4185849085bab5634081a84185418490b6a8b39886a44081a84180318490b9a865948193809380434391a94195419031))).map Grid.toRows)
private def box27758_12_gram12_run0 : Option (Grid 12) := box27758_12_gram12_run0Rows.map Grid.ofRows
private theorem box27758_12_gram12_run0_eq : (box27758_12_gram10_right.bind (run row27758Orientation.signs 24 0x4185849085bab5634081a84185418490b6a8b39886a44081a84180318490b9a865948193809380434391a94195419031)) = box27758_12_gram12_run0 := by decide +kernel

private theorem box27758_12_gram12_run : box27758_12_gram10_right.bind (run row27758Orientation.signs 24 0x4185849085bab5634081a84185418490b6a8b39886a44081a84180318490b9a865948193809380434391a94195419031) = box27758_12_gram12_run0 :=
  box27758_12_gram12_run0_eq

def box27758_12_gram12 : Tree 12 := .close 24 0x4185849085bab5634081a84185418490b6a8b39886a44081a84180318490b9a865948193809380434391a94195419031
private theorem box27758_12_gram12_checked : box27758_12_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram12_run (by decide +kernel)

def box27758_12_gram10 : Tree 12 := .split 5 0xa841a184a154a4656594 1 9 (170255231025964) box27758_12_gram11 box27758_12_gram12
private theorem box27758_12_gram10_checked : box27758_12_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram10_run box27758_12_gram10_left_eq box27758_12_gram10_right_eq box27758_12_gram11_checked box27758_12_gram12_checked

private theorem box27758_12_gram13_run : box27758_12_gram9_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram9_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram9_right

private def box27758_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram9_right 0 0 1 9 (170255231025964) false).map Grid.toRows)
private def box27758_12_gram13_left : Option (Grid 12) := box27758_12_gram13_leftRows.map Grid.ofRows
private theorem box27758_12_gram13_left_eq : splitChild? row27758Orientation.signs box27758_12_gram9_right 0 0 1 9 (170255231025964) false = box27758_12_gram13_left := by decide +kernel

private def box27758_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram9_right 0 0 1 9 (170255231025964) true).map Grid.toRows)
private def box27758_12_gram13_right : Option (Grid 12) := box27758_12_gram13_rightRows.map Grid.ofRows
private theorem box27758_12_gram13_right_eq : splitChild? row27758Orientation.signs box27758_12_gram9_right 0 0 1 9 (170255231025964) true = box27758_12_gram13_right := by decide +kernel

private def box27758_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram13_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_12_gram14_run0 : Option (Grid 12) := box27758_12_gram14_run0Rows.map Grid.ofRows
private theorem box27758_12_gram14_run0_eq : (box27758_12_gram13_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_12_gram14_run0 := by decide +kernel

private theorem box27758_12_gram14_run : box27758_12_gram13_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_12_gram14_run0 :=
  box27758_12_gram14_run0_eq

private def box27758_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram14_run0 0 0 4 6 (-141863825270063) false).map Grid.toRows)
private def box27758_12_gram14_left : Option (Grid 12) := box27758_12_gram14_leftRows.map Grid.ofRows
private theorem box27758_12_gram14_left_eq : splitChild? row27758Orientation.signs box27758_12_gram14_run0 0 0 4 6 (-141863825270063) false = box27758_12_gram14_left := by decide +kernel

private def box27758_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram14_run0 0 0 4 6 (-141863825270063) true).map Grid.toRows)
private def box27758_12_gram14_right : Option (Grid 12) := box27758_12_gram14_rightRows.map Grid.ofRows
private theorem box27758_12_gram14_right_eq : splitChild? row27758Orientation.signs box27758_12_gram14_run0 0 0 4 6 (-141863825270063) true = box27758_12_gram14_right := by decide +kernel

private theorem box27758_12_gram15_run : box27758_12_gram14_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram14_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram14_left

private def box27758_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram14_left 0 0 1 9 (151087571574626) false).map Grid.toRows)
private def box27758_12_gram15_left : Option (Grid 12) := box27758_12_gram15_leftRows.map Grid.ofRows
private theorem box27758_12_gram15_left_eq : splitChild? row27758Orientation.signs box27758_12_gram14_left 0 0 1 9 (151087571574626) false = box27758_12_gram15_left := by decide +kernel

private def box27758_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram14_left 0 0 1 9 (151087571574626) true).map Grid.toRows)
private def box27758_12_gram15_right : Option (Grid 12) := box27758_12_gram15_rightRows.map Grid.ofRows
private theorem box27758_12_gram15_right_eq : splitChild? row27758Orientation.signs box27758_12_gram14_left 0 0 1 9 (151087571574626) true = box27758_12_gram15_right := by decide +kernel

private def box27758_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram15_left.bind (run row27758Orientation.signs 12 0x409660727081874176414031619460948193439180919031))).map Grid.toRows)
private def box27758_12_gram16_run0 : Option (Grid 12) := box27758_12_gram16_run0Rows.map Grid.ofRows
private theorem box27758_12_gram16_run0_eq : (box27758_12_gram15_left.bind (run row27758Orientation.signs 12 0x409660727081874176414031619460948193439180919031)) = box27758_12_gram16_run0 := by decide +kernel

private theorem box27758_12_gram16_run : box27758_12_gram15_left.bind (run row27758Orientation.signs 12 0x409660727081874176414031619460948193439180919031) = box27758_12_gram16_run0 :=
  box27758_12_gram16_run0_eq

def box27758_12_gram16 : Tree 12 := .close 12 0x409660727081874176414031619460948193439180919031
private theorem box27758_12_gram16_checked : box27758_12_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram16_run (by decide +kernel)

private def box27758_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031))).map Grid.toRows)
private def box27758_12_gram17_run0 : Option (Grid 12) := box27758_12_gram17_run0Rows.map Grid.ofRows
private theorem box27758_12_gram17_run0_eq : (box27758_12_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031)) = box27758_12_gram17_run0 := by decide +kernel

private theorem box27758_12_gram17_run : box27758_12_gram15_right.bind (run row27758Orientation.signs 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031) = box27758_12_gram17_run0 :=
  box27758_12_gram17_run0_eq

def box27758_12_gram17 : Tree 12 := .close 21 0x8541849085bab5634081b671a841764153418031b1a5a465a16565946194849381934391809195419031
private theorem box27758_12_gram17_checked : box27758_12_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram17_run (by decide +kernel)

def box27758_12_gram15 : Tree 12 := .split 0 0x0 1 9 (151087571574626) box27758_12_gram16 box27758_12_gram17
private theorem box27758_12_gram15_checked : box27758_12_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram15_run box27758_12_gram15_left_eq box27758_12_gram15_right_eq box27758_12_gram16_checked box27758_12_gram17_checked

private def box27758_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram14_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_12_gram18_run0 : Option (Grid 12) := box27758_12_gram18_run0Rows.map Grid.ofRows
private theorem box27758_12_gram18_run0_eq : (box27758_12_gram14_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_12_gram18_run0 := by decide +kernel

private theorem box27758_12_gram18_run : box27758_12_gram14_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_12_gram18_run0 :=
  box27758_12_gram18_run0_eq

private def box27758_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram18_run0 0 0 1 9 (151087571574626) false).map Grid.toRows)
private def box27758_12_gram18_left : Option (Grid 12) := box27758_12_gram18_leftRows.map Grid.ofRows
private theorem box27758_12_gram18_left_eq : splitChild? row27758Orientation.signs box27758_12_gram18_run0 0 0 1 9 (151087571574626) false = box27758_12_gram18_left := by decide +kernel

private def box27758_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram18_run0 0 0 1 9 (151087571574626) true).map Grid.toRows)
private def box27758_12_gram18_right : Option (Grid 12) := box27758_12_gram18_rightRows.map Grid.ofRows
private theorem box27758_12_gram18_right_eq : splitChild? row27758Orientation.signs box27758_12_gram18_run0 0 0 1 9 (151087571574626) true = box27758_12_gram18_right := by decide +kernel

private def box27758_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram18_left.bind (run row27758Orientation.signs 16 0x7054403175909740706280914381764180314031619460948193439150919031))).map Grid.toRows)
private def box27758_12_gram19_run0 : Option (Grid 12) := box27758_12_gram19_run0Rows.map Grid.ofRows
private theorem box27758_12_gram19_run0_eq : (box27758_12_gram18_left.bind (run row27758Orientation.signs 16 0x7054403175909740706280914381764180314031619460948193439150919031)) = box27758_12_gram19_run0 := by decide +kernel

private theorem box27758_12_gram19_run : box27758_12_gram18_left.bind (run row27758Orientation.signs 16 0x7054403175909740706280914381764180314031619460948193439150919031) = box27758_12_gram19_run0 :=
  box27758_12_gram19_run0_eq

private def box27758_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram19_run0 0 0 4 6 (-130742704493634) false).map Grid.toRows)
private def box27758_12_gram19_left : Option (Grid 12) := box27758_12_gram19_leftRows.map Grid.ofRows
private theorem box27758_12_gram19_left_eq : splitChild? row27758Orientation.signs box27758_12_gram19_run0 0 0 4 6 (-130742704493634) false = box27758_12_gram19_left := by decide +kernel

private def box27758_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram19_run0 0 0 4 6 (-130742704493634) true).map Grid.toRows)
private def box27758_12_gram19_right : Option (Grid 12) := box27758_12_gram19_rightRows.map Grid.ofRows
private theorem box27758_12_gram19_right_eq : splitChild? row27758Orientation.signs box27758_12_gram19_run0 0 0 4 6 (-130742704493634) true = box27758_12_gram19_right := by decide +kernel

private def box27758_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641))).map Grid.toRows)
private def box27758_12_gram20_run0 : Option (Grid 12) := box27758_12_gram20_run0Rows.map Grid.ofRows
private theorem box27758_12_gram20_run0_eq : (box27758_12_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641)) = box27758_12_gram20_run0 := by decide +kernel

private theorem box27758_12_gram20_run : box27758_12_gram19_left.bind (run row27758Orientation.signs 3 0x409660727641) = box27758_12_gram20_run0 :=
  box27758_12_gram20_run0_eq

def box27758_12_gram20 : Tree 12 := .close 3 0x409660727641
private theorem box27758_12_gram20_checked : box27758_12_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram20_run (by decide +kernel)

private def box27758_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram19_right.bind (run row27758Orientation.signs 17 0x70627081807160718741764171906170971087107610607270627641762061946094))).map Grid.toRows)
private def box27758_12_gram21_run0 : Option (Grid 12) := box27758_12_gram21_run0Rows.map Grid.ofRows
private theorem box27758_12_gram21_run0_eq : (box27758_12_gram19_right.bind (run row27758Orientation.signs 17 0x70627081807160718741764171906170971087107610607270627641762061946094)) = box27758_12_gram21_run0 := by decide +kernel

private theorem box27758_12_gram21_run : box27758_12_gram19_right.bind (run row27758Orientation.signs 17 0x70627081807160718741764171906170971087107610607270627641762061946094) = box27758_12_gram21_run0 :=
  box27758_12_gram21_run0_eq

def box27758_12_gram21 : Tree 12 := .close 17 0x70627081807160718741764171906170971087107610607270627641762061946094
private theorem box27758_12_gram21_checked : box27758_12_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram21_run (by decide +kernel)

def box27758_12_gram19 : Tree 12 := .split 16 0x7054403175909740706280914381764180314031619460948193439150919031 4 6 (-130742704493634) box27758_12_gram20 box27758_12_gram21
private theorem box27758_12_gram19_checked : box27758_12_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram19_run box27758_12_gram19_left_eq box27758_12_gram19_right_eq box27758_12_gram20_checked box27758_12_gram21_checked

private def box27758_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram18_right.bind (run row27758Orientation.signs 32 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984b0834081526150418490b48021607620b3986094b9844081534184908643b072438170814081a46187418031a165659461948493819343918091509195419031))).map Grid.toRows)
private def box27758_12_gram22_run0 : Option (Grid 12) := box27758_12_gram22_run0Rows.map Grid.ofRows
private theorem box27758_12_gram22_run0_eq : (box27758_12_gram18_right.bind (run row27758Orientation.signs 32 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984b0834081526150418490b48021607620b3986094b9844081534184908643b072438170814081a46187418031a165659461948493819343918091509195419031)) = box27758_12_gram22_run0 := by decide +kernel

private def box27758_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram22_run0.bind (run row27758Orientation.signs 32 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984))).map Grid.toRows)
private def box27758_12_gram22_run32 : Option (Grid 12) := box27758_12_gram22_run32Rows.map Grid.ofRows
private theorem box27758_12_gram22_run32_eq : (box27758_12_gram22_run0.bind (run row27758Orientation.signs 32 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984)) = box27758_12_gram22_run32 := by decide +kernel

private def box27758_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram22_run32.bind (run row27758Orientation.signs 5 0x85baa82121808271a261))).map Grid.toRows)
private def box27758_12_gram22_run64 : Option (Grid 12) := box27758_12_gram22_run64Rows.map Grid.ofRows
private theorem box27758_12_gram22_run64_eq : (box27758_12_gram22_run32.bind (run row27758Orientation.signs 5 0x85baa82121808271a261)) = box27758_12_gram22_run64 := by decide +kernel

private theorem box27758_12_gram22_run : box27758_12_gram18_right.bind (run row27758Orientation.signs 69 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984b0834081526150418490b48021607620b3986094b9844081534184908643b072438170814081a46187418031a165659461948493819343918091509195419031) = box27758_12_gram22_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984b0834081526150418490b48021607620b3986094b9844081534184908643b072438170814081a46187418031a165659461948493819343918091509195419031 box27758_12_gram22_run0_eq (run_from_eq row27758Orientation.signs 32 5 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984 box27758_12_gram22_run32_eq (box27758_12_gram22_run64_eq))

def box27758_12_gram22 : Tree 12 := .close 69 0x85baa82121808271a261826121808261829692649253526032105274428150814260216085ba75946094b593b39882534081a841854150418490b980b9849764b083b4805260b398b984b0834081526150418490b48021607620b3986094b9844081534184908643b072438170814081a46187418031a165659461948493819343918091509195419031
private theorem box27758_12_gram22_checked : box27758_12_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram22_run (by decide +kernel)

def box27758_12_gram18 : Tree 12 := .split 1 0x9764 1 9 (151087571574626) box27758_12_gram19 box27758_12_gram22
private theorem box27758_12_gram18_checked : box27758_12_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram18_run box27758_12_gram18_left_eq box27758_12_gram18_right_eq box27758_12_gram19_checked box27758_12_gram22_checked

def box27758_12_gram14 : Tree 12 := .split 4 0x4031438181934391 4 6 (-141863825270063) box27758_12_gram15 box27758_12_gram18
private theorem box27758_12_gram14_checked : box27758_12_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram14_run box27758_12_gram14_left_eq box27758_12_gram14_right_eq box27758_12_gram15_checked box27758_12_gram18_checked

private def box27758_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram13_right.bind (run row27758Orientation.signs 10 0x8490408180318490819380938043439195419031))).map Grid.toRows)
private def box27758_12_gram23_run0 : Option (Grid 12) := box27758_12_gram23_run0Rows.map Grid.ofRows
private theorem box27758_12_gram23_run0_eq : (box27758_12_gram13_right.bind (run row27758Orientation.signs 10 0x8490408180318490819380938043439195419031)) = box27758_12_gram23_run0 := by decide +kernel

private theorem box27758_12_gram23_run : box27758_12_gram13_right.bind (run row27758Orientation.signs 10 0x8490408180318490819380938043439195419031) = box27758_12_gram23_run0 :=
  box27758_12_gram23_run0_eq

private def box27758_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram23_run0 0 0 4 6 (-141863825270063) false).map Grid.toRows)
private def box27758_12_gram23_left : Option (Grid 12) := box27758_12_gram23_leftRows.map Grid.ofRows
private theorem box27758_12_gram23_left_eq : splitChild? row27758Orientation.signs box27758_12_gram23_run0 0 0 4 6 (-141863825270063) false = box27758_12_gram23_left := by decide +kernel

private def box27758_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram23_run0 0 0 4 6 (-141863825270063) true).map Grid.toRows)
private def box27758_12_gram23_right : Option (Grid 12) := box27758_12_gram23_rightRows.map Grid.ofRows
private theorem box27758_12_gram23_right_eq : splitChild? row27758Orientation.signs box27758_12_gram23_run0 0 0 4 6 (-141863825270063) true = box27758_12_gram23_right := by decide +kernel

private def box27758_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram23_left.bind (run row27758Orientation.signs 3 0xa184a4656594))).map Grid.toRows)
private def box27758_12_gram24_run0 : Option (Grid 12) := box27758_12_gram24_run0Rows.map Grid.ofRows
private theorem box27758_12_gram24_run0_eq : (box27758_12_gram23_left.bind (run row27758Orientation.signs 3 0xa184a4656594)) = box27758_12_gram24_run0 := by decide +kernel

private theorem box27758_12_gram24_run : box27758_12_gram23_left.bind (run row27758Orientation.signs 3 0xa184a4656594) = box27758_12_gram24_run0 :=
  box27758_12_gram24_run0_eq

private def box27758_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram24_run0 0 0 1 9 (189422890477302) false).map Grid.toRows)
private def box27758_12_gram24_left : Option (Grid 12) := box27758_12_gram24_leftRows.map Grid.ofRows
private theorem box27758_12_gram24_left_eq : splitChild? row27758Orientation.signs box27758_12_gram24_run0 0 0 1 9 (189422890477302) false = box27758_12_gram24_left := by decide +kernel

private def box27758_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram24_run0 0 0 1 9 (189422890477302) true).map Grid.toRows)
private def box27758_12_gram24_right : Option (Grid 12) := box27758_12_gram24_rightRows.map Grid.ofRows
private theorem box27758_12_gram24_right_eq : splitChild? row27758Orientation.signs box27758_12_gram24_run0 0 0 1 9 (189422890477302) true = box27758_12_gram24_right := by decide +kernel

private def box27758_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram24_left.bind (run row27758Orientation.signs 32 0x85bab563b67176416120b398b1a5b1a46094b984a184a451854153418490b480b584a184b083b072438170814081a8418741854180318490a465a1656594619481938093439195419031))).map Grid.toRows)
private def box27758_12_gram25_run0 : Option (Grid 12) := box27758_12_gram25_run0Rows.map Grid.ofRows
private theorem box27758_12_gram25_run0_eq : (box27758_12_gram24_left.bind (run row27758Orientation.signs 32 0x85bab563b67176416120b398b1a5b1a46094b984a184a451854153418490b480b584a184b083b072438170814081a8418741854180318490a465a1656594619481938093439195419031)) = box27758_12_gram25_run0 := by decide +kernel

private def box27758_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram25_run0.bind (run row27758Orientation.signs 5 0x85bab563b67176416120))).map Grid.toRows)
private def box27758_12_gram25_run32 : Option (Grid 12) := box27758_12_gram25_run32Rows.map Grid.ofRows
private theorem box27758_12_gram25_run32_eq : (box27758_12_gram25_run0.bind (run row27758Orientation.signs 5 0x85bab563b67176416120)) = box27758_12_gram25_run32 := by decide +kernel

private theorem box27758_12_gram25_run : box27758_12_gram24_left.bind (run row27758Orientation.signs 37 0x85bab563b67176416120b398b1a5b1a46094b984a184a451854153418490b480b584a184b083b072438170814081a8418741854180318490a465a1656594619481938093439195419031) = box27758_12_gram25_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x85bab563b67176416120b398b1a5b1a46094b984a184a451854153418490b480b584a184b083b072438170814081a8418741854180318490a465a1656594619481938093439195419031 box27758_12_gram25_run0_eq (box27758_12_gram25_run32_eq)

def box27758_12_gram25 : Tree 12 := .close 37 0x85bab563b67176416120b398b1a5b1a46094b984a184a451854153418490b480b584a184b083b072438170814081a8418741854180318490a465a1656594619481938093439195419031
private theorem box27758_12_gram25_checked : box27758_12_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram25_run (by decide +kernel)

private def box27758_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram24_right.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043b0724381b6713261a4518741854153417041849021606120b398b1a46094b984a18443814081a841803176218490b1a5a465a165659461948193809395419031))).map Grid.toRows)
private def box27758_12_gram26_run0 : Option (Grid 12) := box27758_12_gram26_run0Rows.map Grid.ofRows
private theorem box27758_12_gram26_run0_eq : (box27758_12_gram24_right.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043b0724381b6713261a4518741854153417041849021606120b398b1a46094b984a18443814081a841803176218490b1a5a465a165659461948193809395419031)) = box27758_12_gram26_run0 := by decide +kernel

private def box27758_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram26_run0.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043))).map Grid.toRows)
private def box27758_12_gram26_run32 : Option (Grid 12) := box27758_12_gram26_run32Rows.map Grid.ofRows
private theorem box27758_12_gram26_run32_eq : (box27758_12_gram26_run0.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043)) = box27758_12_gram26_run32 := by decide +kernel

private def box27758_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram26_run32.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a451))).map Grid.toRows)
private def box27758_12_gram26_run64 : Option (Grid 12) := box27758_12_gram26_run64Rows.map Grid.ofRows
private theorem box27758_12_gram26_run64_eq : (box27758_12_gram26_run32.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a451)) = box27758_12_gram26_run64 := by decide +kernel

private def box27758_12_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram26_run64.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984))).map Grid.toRows)
private def box27758_12_gram26_run96 : Option (Grid 12) := box27758_12_gram26_run96Rows.map Grid.ofRows
private theorem box27758_12_gram26_run96_eq : (box27758_12_gram26_run64.bind (run row27758Orientation.signs 32 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984)) = box27758_12_gram26_run96 := by decide +kernel

private def box27758_12_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram26_run96.bind (run row27758Orientation.signs 27 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b671))).map Grid.toRows)
private def box27758_12_gram26_run128 : Option (Grid 12) := box27758_12_gram26_run128Rows.map Grid.ofRows
private theorem box27758_12_gram26_run128_eq : (box27758_12_gram26_run96.bind (run row27758Orientation.signs 27 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b671)) = box27758_12_gram26_run128 := by decide +kernel

private theorem box27758_12_gram26_run : box27758_12_gram24_right.bind (run row27758Orientation.signs 155 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043b0724381b6713261a4518741854153417041849021606120b398b1a46094b984a18443814081a841803176218490b1a5a465a165659461948193809395419031) = box27758_12_gram26_run128 :=
  run_from_eq row27758Orientation.signs 32 123 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043b0724381b6713261a4518741854153417041849021606120b398b1a46094b984a18443814081a841803176218490b1a5a465a165659461948193809395419031 box27758_12_gram26_run0_eq (run_from_eq row27758Orientation.signs 32 91 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043 box27758_12_gram26_run32_eq (run_from_eq row27758Orientation.signs 32 59 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a451 box27758_12_gram26_run64_eq (run_from_eq row27758Orientation.signs 32 27 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984 box27758_12_gram26_run96_eq (box27758_12_gram26_run128_eq))))

def box27758_12_gram26 : Tree 12 := .close 155 0x90b8b0855084b593b983b0725381b28150818261b32121808640321085bab398b287b1a5a184a1547054b983b5635381b2815081b67187617561b36182613261a8418231762160212130321085bab398b1a5a485b1a4b984a184a154b563b671326121808230321085bab4a8b398b1a5a485b1a4b984a184b563b671826182302130321085bab4a8b398b1a5a485b1a4b984b563b6713261b4802130321085bab4a8b398b1a5b1a4b984a184b083b563b6713261a45121303210b4a8b398b1a5b1a4b984a184b563b6713261a45121303210b4a8b398b1a5b1a4b984a1843261a4515341b48021303210b4a8a184b083b56386435043b0724381b6713261a4518741854153417041849021606120b398b1a46094b984a18443814081a841803176218490b1a5a465a165659461948193809395419031
private theorem box27758_12_gram26_checked : box27758_12_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram26_run (by decide +kernel)

def box27758_12_gram24 : Tree 12 := .split 3 0xa184a4656594 1 9 (189422890477302) box27758_12_gram25 box27758_12_gram26
private theorem box27758_12_gram24_checked : box27758_12_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram24_run box27758_12_gram24_left_eq box27758_12_gram24_right_eq box27758_12_gram25_checked box27758_12_gram26_checked

private theorem box27758_12_gram27_run : box27758_12_gram23_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram23_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram23_right

private def box27758_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram23_right 0 0 1 9 (189422890477302) false).map Grid.toRows)
private def box27758_12_gram27_left : Option (Grid 12) := box27758_12_gram27_leftRows.map Grid.ofRows
private theorem box27758_12_gram27_left_eq : splitChild? row27758Orientation.signs box27758_12_gram23_right 0 0 1 9 (189422890477302) false = box27758_12_gram27_left := by decide +kernel

private def box27758_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram23_right 0 0 1 9 (189422890477302) true).map Grid.toRows)
private def box27758_12_gram27_right : Option (Grid 12) := box27758_12_gram27_rightRows.map Grid.ofRows
private theorem box27758_12_gram27_right_eq : splitChild? row27758Orientation.signs box27758_12_gram23_right 0 0 1 9 (189422890477302) true = box27758_12_gram27_right := by decide +kernel

private def box27758_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram27_left.bind (run row27758Orientation.signs 29 0xb0838230b398b98432615341b4802140b0838541504184904260b3986094b984438140818490b072708140818741803184906194819395419031))).map Grid.toRows)
private def box27758_12_gram28_run0 : Option (Grid 12) := box27758_12_gram28_run0Rows.map Grid.ofRows
private theorem box27758_12_gram28_run0_eq : (box27758_12_gram27_left.bind (run row27758Orientation.signs 29 0xb0838230b398b98432615341b4802140b0838541504184904260b3986094b984438140818490b072708140818741803184906194819395419031)) = box27758_12_gram28_run0 := by decide +kernel

private theorem box27758_12_gram28_run : box27758_12_gram27_left.bind (run row27758Orientation.signs 29 0xb0838230b398b98432615341b4802140b0838541504184904260b3986094b984438140818490b072708140818741803184906194819395419031) = box27758_12_gram28_run0 :=
  box27758_12_gram28_run0_eq

private def box27758_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram28_run0 0 0 4 6 (-130742704493634) false).map Grid.toRows)
private def box27758_12_gram28_left : Option (Grid 12) := box27758_12_gram28_leftRows.map Grid.ofRows
private theorem box27758_12_gram28_left_eq : splitChild? row27758Orientation.signs box27758_12_gram28_run0 0 0 4 6 (-130742704493634) false = box27758_12_gram28_left := by decide +kernel

private def box27758_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram28_run0 0 0 4 6 (-130742704493634) true).map Grid.toRows)
private def box27758_12_gram28_right : Option (Grid 12) := box27758_12_gram28_rightRows.map Grid.ofRows
private theorem box27758_12_gram28_right_eq : splitChild? row27758Orientation.signs box27758_12_gram28_run0 0 0 4 6 (-130742704493634) true = box27758_12_gram28_right := by decide +kernel

private def box27758_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram28_left.bind (run row27758Orientation.signs 20 0x85bab563b671a841b1a5a184b164b563b671a461a841b398b1a5a465a16565946194b984b184b480))).map Grid.toRows)
private def box27758_12_gram29_run0 : Option (Grid 12) := box27758_12_gram29_run0Rows.map Grid.ofRows
private theorem box27758_12_gram29_run0_eq : (box27758_12_gram28_left.bind (run row27758Orientation.signs 20 0x85bab563b671a841b1a5a184b164b563b671a461a841b398b1a5a465a16565946194b984b184b480)) = box27758_12_gram29_run0 := by decide +kernel

private theorem box27758_12_gram29_run : box27758_12_gram28_left.bind (run row27758Orientation.signs 20 0x85bab563b671a841b1a5a184b164b563b671a461a841b398b1a5a465a16565946194b984b184b480) = box27758_12_gram29_run0 :=
  box27758_12_gram29_run0_eq

def box27758_12_gram29 : Tree 12 := .close 20 0x85bab563b671a841b1a5a184b164b563b671a461a841b398b1a5a465a16565946194b984b184b480
private theorem box27758_12_gram29_checked : box27758_12_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram29_run (by decide +kernel)

private def box27758_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram28_right.bind (run row27758Orientation.signs 32 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b480218085bab563b0727081b671a861826187418231a82121803210a08471648271a461a26176212180b1a5a16582613261a351864165412180a1656194a06482618641))).map Grid.toRows)
private def box27758_12_gram30_run0 : Option (Grid 12) := box27758_12_gram30_run0Rows.map Grid.ofRows
private theorem box27758_12_gram30_run0_eq : (box27758_12_gram28_right.bind (run row27758Orientation.signs 32 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b480218085bab563b0727081b671a861826187418231a82121803210a08471648271a461a26176212180b1a5a16582613261a351864165412180a1656194a06482618641)) = box27758_12_gram30_run0 := by decide +kernel

private def box27758_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram30_run0.bind (run row27758Orientation.signs 25 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b4802180))).map Grid.toRows)
private def box27758_12_gram30_run32 : Option (Grid 12) := box27758_12_gram30_run32Rows.map Grid.ofRows
private theorem box27758_12_gram30_run32_eq : (box27758_12_gram30_run0.bind (run row27758Orientation.signs 25 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b4802180)) = box27758_12_gram30_run32 := by decide +kernel

private theorem box27758_12_gram30_run : box27758_12_gram28_right.bind (run row27758Orientation.signs 57 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b480218085bab563b0727081b671a861826187418231a82121803210a08471648271a461a26176212180b1a5a16582613261a351864165412180a1656194a06482618641) = box27758_12_gram30_run32 :=
  run_from_eq row27758Orientation.signs 32 25 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b480218085bab563b0727081b671a861826187418231a82121803210a08471648271a461a26176212180b1a5a16582613261a351864165412180a1656194a06482618641 box27758_12_gram30_run0_eq (box27758_12_gram30_run32_eq)

def box27758_12_gram30 : Tree 12 := .close 57 0x85bab563b671a84176212180b1a5b184a1847164b563a45382317621a321a3403210b398a085b98450845081a261b480218085bab563b0727081b671a861826187418231a82121803210a08471648271a461a26176212180b1a5a16582613261a351864165412180a1656194a06482618641
private theorem box27758_12_gram30_checked : box27758_12_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram30_run (by decide +kernel)

def box27758_12_gram28 : Tree 12 := .split 29 0xb0838230b398b98432615341b4802140b0838541504184904260b3986094b984438140818490b072708140818741803184906194819395419031 4 6 (-130742704493634) box27758_12_gram29 box27758_12_gram30
private theorem box27758_12_gram28_checked : box27758_12_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram28_run box27758_12_gram28_left_eq box27758_12_gram28_right_eq box27758_12_gram29_checked box27758_12_gram30_checked

private def box27758_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram27_right.bind (run row27758Orientation.signs 19 0x8541534184906094b08343814281408182718261803121608640619460948193809395419031))).map Grid.toRows)
private def box27758_12_gram31_run0 : Option (Grid 12) := box27758_12_gram31_run0Rows.map Grid.ofRows
private theorem box27758_12_gram31_run0_eq : (box27758_12_gram27_right.bind (run row27758Orientation.signs 19 0x8541534184906094b08343814281408182718261803121608640619460948193809395419031)) = box27758_12_gram31_run0 := by decide +kernel

private theorem box27758_12_gram31_run : box27758_12_gram27_right.bind (run row27758Orientation.signs 19 0x8541534184906094b08343814281408182718261803121608640619460948193809395419031) = box27758_12_gram31_run0 :=
  box27758_12_gram31_run0_eq

private def box27758_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram31_run0 0 0 4 6 (-130742704493634) false).map Grid.toRows)
private def box27758_12_gram31_left : Option (Grid 12) := box27758_12_gram31_leftRows.map Grid.ofRows
private theorem box27758_12_gram31_left_eq : splitChild? row27758Orientation.signs box27758_12_gram31_run0 0 0 4 6 (-130742704493634) false = box27758_12_gram31_left := by decide +kernel

private def box27758_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram31_run0 0 0 4 6 (-130742704493634) true).map Grid.toRows)
private def box27758_12_gram31_right : Option (Grid 12) := box27758_12_gram31_rightRows.map Grid.ofRows
private theorem box27758_12_gram31_right_eq : splitChild? row27758Orientation.signs box27758_12_gram31_run0 0 0 4 6 (-130742704493634) true = box27758_12_gram31_right := by decide +kernel

private def box27758_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram31_left.bind (run row27758Orientation.signs 32 0x85bab574b48075949764b083b08282618231762121803210b398b287b98482618231b48021803210b0828261a8418231218082303210a184826132612180a465a16565946194826442608640))).map Grid.toRows)
private def box27758_12_gram32_run0 : Option (Grid 12) := box27758_12_gram32_run0Rows.map Grid.ofRows
private theorem box27758_12_gram32_run0_eq : (box27758_12_gram31_left.bind (run row27758Orientation.signs 32 0x85bab574b48075949764b083b08282618231762121803210b398b287b98482618231b48021803210b0828261a8418231218082303210a184826132612180a465a16565946194826442608640)) = box27758_12_gram32_run0 := by decide +kernel

private def box27758_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram32_run0.bind (run row27758Orientation.signs 6 0x85bab574b48075949764b083))).map Grid.toRows)
private def box27758_12_gram32_run32 : Option (Grid 12) := box27758_12_gram32_run32Rows.map Grid.ofRows
private theorem box27758_12_gram32_run32_eq : (box27758_12_gram32_run0.bind (run row27758Orientation.signs 6 0x85bab574b48075949764b083)) = box27758_12_gram32_run32 := by decide +kernel

private theorem box27758_12_gram32_run : box27758_12_gram31_left.bind (run row27758Orientation.signs 38 0x85bab574b48075949764b083b08282618231762121803210b398b287b98482618231b48021803210b0828261a8418231218082303210a184826132612180a465a16565946194826442608640) = box27758_12_gram32_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x85bab574b48075949764b083b08282618231762121803210b398b287b98482618231b48021803210b0828261a8418231218082303210a184826132612180a465a16565946194826442608640 box27758_12_gram32_run0_eq (box27758_12_gram32_run32_eq)

def box27758_12_gram32 : Tree 12 := .close 38 0x85bab574b48075949764b083b08282618231762121803210b398b287b98482618231b48021803210b0828261a8418231218082303210a184826132612180a465a16565946194826442608640
private theorem box27758_12_gram32_checked : box27758_12_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram32_run (by decide +kernel)

private def box27758_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram31_right.bind (run row27758Orientation.signs 32 0x85bab593a861a821b9802180b398b083b082a26182618231b98021803210b398b984b083b08282618231b48021803210b398b984b0828261823121803210826186412180a1656594619482644281826186414260))).map Grid.toRows)
private def box27758_12_gram33_run0 : Option (Grid 12) := box27758_12_gram33_run0Rows.map Grid.ofRows
private theorem box27758_12_gram33_run0_eq : (box27758_12_gram31_right.bind (run row27758Orientation.signs 32 0x85bab593a861a821b9802180b398b083b082a26182618231b98021803210b398b984b083b08282618231b48021803210b398b984b0828261823121803210826186412180a1656594619482644281826186414260)) = box27758_12_gram33_run0 := by decide +kernel

private def box27758_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram33_run0.bind (run row27758Orientation.signs 10 0x85bab593a861a821b9802180b398b083b082a261))).map Grid.toRows)
private def box27758_12_gram33_run32 : Option (Grid 12) := box27758_12_gram33_run32Rows.map Grid.ofRows
private theorem box27758_12_gram33_run32_eq : (box27758_12_gram33_run0.bind (run row27758Orientation.signs 10 0x85bab593a861a821b9802180b398b083b082a261)) = box27758_12_gram33_run32 := by decide +kernel

private theorem box27758_12_gram33_run : box27758_12_gram31_right.bind (run row27758Orientation.signs 42 0x85bab593a861a821b9802180b398b083b082a26182618231b98021803210b398b984b083b08282618231b48021803210b398b984b0828261823121803210826186412180a1656594619482644281826186414260) = box27758_12_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 10 0x85bab593a861a821b9802180b398b083b082a26182618231b98021803210b398b984b083b08282618231b48021803210b398b984b0828261823121803210826186412180a1656594619482644281826186414260 box27758_12_gram33_run0_eq (box27758_12_gram33_run32_eq)

def box27758_12_gram33 : Tree 12 := .close 42 0x85bab593a861a821b9802180b398b083b082a26182618231b98021803210b398b984b083b08282618231b48021803210b398b984b0828261823121803210826186412180a1656594619482644281826186414260
private theorem box27758_12_gram33_checked : box27758_12_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram33_run (by decide +kernel)

def box27758_12_gram31 : Tree 12 := .split 19 0x8541534184906094b08343814281408182718261803121608640619460948193809395419031 4 6 (-130742704493634) box27758_12_gram32 box27758_12_gram33
private theorem box27758_12_gram31_checked : box27758_12_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram31_run box27758_12_gram31_left_eq box27758_12_gram31_right_eq box27758_12_gram32_checked box27758_12_gram33_checked

def box27758_12_gram27 : Tree 12 := .split 0 0x0 1 9 (189422890477302) box27758_12_gram28 box27758_12_gram31
private theorem box27758_12_gram27_checked : box27758_12_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram27_run box27758_12_gram27_left_eq box27758_12_gram27_right_eq box27758_12_gram28_checked box27758_12_gram31_checked

def box27758_12_gram23 : Tree 12 := .split 10 0x8490408180318490819380938043439195419031 4 6 (-141863825270063) box27758_12_gram24 box27758_12_gram27
private theorem box27758_12_gram23_checked : box27758_12_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram23_run box27758_12_gram23_left_eq box27758_12_gram23_right_eq box27758_12_gram24_checked box27758_12_gram27_checked

def box27758_12_gram13 : Tree 12 := .split 0 0x0 1 9 (170255231025964) box27758_12_gram14 box27758_12_gram23
private theorem box27758_12_gram13_checked : box27758_12_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram13_run box27758_12_gram13_left_eq box27758_12_gram13_right_eq box27758_12_gram14_checked box27758_12_gram23_checked

def box27758_12_gram9 : Tree 12 := .split 0 0x0 4 6 (-164106066822922) box27758_12_gram10 box27758_12_gram13
private theorem box27758_12_gram9_checked : box27758_12_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram9_run box27758_12_gram9_left_eq box27758_12_gram9_right_eq box27758_12_gram10_checked box27758_12_gram13_checked

def box27758_12_gram1 : Tree 12 := .split 0 0x0 1 9 (131919912123289) box27758_12_gram2 box27758_12_gram9
theorem box27758_12_gram1_checked : box27758_12_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram1_run box27758_12_gram1_left_eq box27758_12_gram1_right_eq box27758_12_gram2_checked box27758_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
