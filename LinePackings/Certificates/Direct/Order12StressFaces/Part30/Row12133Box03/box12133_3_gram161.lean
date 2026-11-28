module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_3_gram161_run : box12133_3_gram160_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram160_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram160_left

private def box12133_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_left 0 0 4 8 (95205771870564) false).map Grid.toRows)
private def box12133_3_gram161_left : Option (Grid 12) := box12133_3_gram161_leftRows.map Grid.ofRows
private theorem box12133_3_gram161_left_eq : splitChild? row12133Orientation.signs box12133_3_gram160_left 0 0 4 8 (95205771870564) false = box12133_3_gram161_left := by decide +kernel

private def box12133_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram160_left 0 0 4 8 (95205771870564) true).map Grid.toRows)
private def box12133_3_gram161_right : Option (Grid 12) := box12133_3_gram161_rightRows.map Grid.ofRows
private theorem box12133_3_gram161_right_eq : splitChild? row12133Orientation.signs box12133_3_gram160_left 0 0 4 8 (95205771870564) true = box12133_3_gram161_right := by decide +kernel

private def box12133_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram161_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_3_gram162_run0 : Option (Grid 12) := box12133_3_gram162_run0Rows.map Grid.ofRows
private theorem box12133_3_gram162_run0_eq : (box12133_3_gram161_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_3_gram162_run0 := by decide +kernel

private theorem box12133_3_gram162_run : box12133_3_gram161_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_3_gram162_run0 :=
  box12133_3_gram162_run0_eq

private def box12133_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram162_run0 0 0 1 10 (158156286363844) false).map Grid.toRows)
private def box12133_3_gram162_left : Option (Grid 12) := box12133_3_gram162_leftRows.map Grid.ofRows
private theorem box12133_3_gram162_left_eq : splitChild? row12133Orientation.signs box12133_3_gram162_run0 0 0 1 10 (158156286363844) false = box12133_3_gram162_left := by decide +kernel

private def box12133_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram162_run0 0 0 1 10 (158156286363844) true).map Grid.toRows)
private def box12133_3_gram162_right : Option (Grid 12) := box12133_3_gram162_rightRows.map Grid.ofRows
private theorem box12133_3_gram162_right_eq : splitChild? row12133Orientation.signs box12133_3_gram162_run0 0 0 1 10 (158156286363844) true = box12133_3_gram162_right := by decide +kernel

private theorem box12133_3_gram163_run : box12133_3_gram162_left.bind (run row12133Orientation.signs 0 0x0) = box12133_3_gram162_left :=
  run_from_zero row12133Orientation.signs 0 box12133_3_gram162_left

private def box12133_3_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram162_left 0 0 1 8 (67434296973385) false).map Grid.toRows)
private def box12133_3_gram163_left : Option (Grid 12) := box12133_3_gram163_leftRows.map Grid.ofRows
private theorem box12133_3_gram163_left_eq : splitChild? row12133Orientation.signs box12133_3_gram162_left 0 0 1 8 (67434296973385) false = box12133_3_gram163_left := by decide +kernel

private def box12133_3_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram162_left 0 0 1 8 (67434296973385) true).map Grid.toRows)
private def box12133_3_gram163_right : Option (Grid 12) := box12133_3_gram163_rightRows.map Grid.ofRows
private theorem box12133_3_gram163_right_eq : splitChild? row12133Orientation.signs box12133_3_gram162_left 0 0 1 8 (67434296973385) true = box12133_3_gram163_right := by decide +kernel

private def box12133_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram163_left.bind (run row12133Orientation.signs 2 0x61838731))).map Grid.toRows)
private def box12133_3_gram164_run0 : Option (Grid 12) := box12133_3_gram164_run0Rows.map Grid.ofRows
private theorem box12133_3_gram164_run0_eq : (box12133_3_gram163_left.bind (run row12133Orientation.signs 2 0x61838731)) = box12133_3_gram164_run0 := by decide +kernel

private theorem box12133_3_gram164_run : box12133_3_gram163_left.bind (run row12133Orientation.signs 2 0x61838731) = box12133_3_gram164_run0 :=
  box12133_3_gram164_run0_eq

private def box12133_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram164_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram164_left : Option (Grid 12) := box12133_3_gram164_leftRows.map Grid.ofRows
private theorem box12133_3_gram164_left_eq : splitChild? row12133Orientation.signs box12133_3_gram164_run0 0 0 4 8 (56017018513603) false = box12133_3_gram164_left := by decide +kernel

private def box12133_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram164_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram164_right : Option (Grid 12) := box12133_3_gram164_rightRows.map Grid.ofRows
private theorem box12133_3_gram164_right_eq : splitChild? row12133Orientation.signs box12133_3_gram164_run0 0 0 4 8 (56017018513603) true = box12133_3_gram164_right := by decide +kernel

private def box12133_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram164_left.bind (run row12133Orientation.signs 6 0xb498a984918490844081a841))).map Grid.toRows)
private def box12133_3_gram165_run0 : Option (Grid 12) := box12133_3_gram165_run0Rows.map Grid.ofRows
private theorem box12133_3_gram165_run0_eq : (box12133_3_gram164_left.bind (run row12133Orientation.signs 6 0xb498a984918490844081a841)) = box12133_3_gram165_run0 := by decide +kernel

private theorem box12133_3_gram165_run : box12133_3_gram164_left.bind (run row12133Orientation.signs 6 0xb498a984918490844081a841) = box12133_3_gram165_run0 :=
  box12133_3_gram165_run0_eq

private def box12133_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram165_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram165_left : Option (Grid 12) := box12133_3_gram165_leftRows.map Grid.ofRows
private theorem box12133_3_gram165_left_eq : splitChild? row12133Orientation.signs box12133_3_gram165_run0 0 0 1 10 (134601616162643) false = box12133_3_gram165_left := by decide +kernel

private def box12133_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram165_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram165_right : Option (Grid 12) := box12133_3_gram165_rightRows.map Grid.ofRows
private theorem box12133_3_gram165_right_eq : splitChild? row12133Orientation.signs box12133_3_gram165_run0 0 0 1 10 (134601616162643) true = box12133_3_gram165_right := by decide +kernel

private def box12133_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram165_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_3_gram166_run0 : Option (Grid 12) := box12133_3_gram166_run0Rows.map Grid.ofRows
private theorem box12133_3_gram166_run0_eq : (box12133_3_gram165_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_3_gram166_run0 := by decide +kernel

private theorem box12133_3_gram166_run : box12133_3_gram165_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_3_gram166_run0 :=
  box12133_3_gram166_run0_eq

private def box12133_3_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram166_run0 0 0 1 8 (44462408674575) false).map Grid.toRows)
private def box12133_3_gram166_left : Option (Grid 12) := box12133_3_gram166_leftRows.map Grid.ofRows
private theorem box12133_3_gram166_left_eq : splitChild? row12133Orientation.signs box12133_3_gram166_run0 0 0 1 8 (44462408674575) false = box12133_3_gram166_left := by decide +kernel

private def box12133_3_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram166_run0 0 0 1 8 (44462408674575) true).map Grid.toRows)
private def box12133_3_gram166_right : Option (Grid 12) := box12133_3_gram166_rightRows.map Grid.ofRows
private theorem box12133_3_gram166_right_eq : splitChild? row12133Orientation.signs box12133_3_gram166_run0 0 0 1 8 (44462408674575) true = box12133_3_gram166_right := by decide +kernel

private def box12133_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram166_left.bind (run row12133Orientation.signs 23 0xb062b27121a0b2808240213042103210b0846084b781a0814081867142a021a0a8406487b183a081a84180418731))).map Grid.toRows)
private def box12133_3_gram167_run0 : Option (Grid 12) := box12133_3_gram167_run0Rows.map Grid.ofRows
private theorem box12133_3_gram167_run0_eq : (box12133_3_gram166_left.bind (run row12133Orientation.signs 23 0xb062b27121a0b2808240213042103210b0846084b781a0814081867142a021a0a8406487b183a081a84180418731)) = box12133_3_gram167_run0 := by decide +kernel

private theorem box12133_3_gram167_run : box12133_3_gram166_left.bind (run row12133Orientation.signs 23 0xb062b27121a0b2808240213042103210b0846084b781a0814081867142a021a0a8406487b183a081a84180418731) = box12133_3_gram167_run0 :=
  box12133_3_gram167_run0_eq

def box12133_3_gram167 : Tree 12 := .close 23 0xb062b27121a0b2808240213042103210b0846084b781a0814081867142a021a0a8406487b183a081a84180418731
private theorem box12133_3_gram167_checked : box12133_3_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram167_run (by decide +kernel)

private def box12133_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram166_right.bind (run row12133Orientation.signs 31 0x40b3b062b2a0b480ba406084b062b2a16420ba85a28560848671b5808240642050a942a0ba40a940ba81a04190414210b198b08443814081a84187318031))).map Grid.toRows)
private def box12133_3_gram168_run0 : Option (Grid 12) := box12133_3_gram168_run0Rows.map Grid.ofRows
private theorem box12133_3_gram168_run0_eq : (box12133_3_gram166_right.bind (run row12133Orientation.signs 31 0x40b3b062b2a0b480ba406084b062b2a16420ba85a28560848671b5808240642050a942a0ba40a940ba81a04190414210b198b08443814081a84187318031)) = box12133_3_gram168_run0 := by decide +kernel

private theorem box12133_3_gram168_run : box12133_3_gram166_right.bind (run row12133Orientation.signs 31 0x40b3b062b2a0b480ba406084b062b2a16420ba85a28560848671b5808240642050a942a0ba40a940ba81a04190414210b198b08443814081a84187318031) = box12133_3_gram168_run0 :=
  box12133_3_gram168_run0_eq

def box12133_3_gram168 : Tree 12 := .close 31 0x40b3b062b2a0b480ba406084b062b2a16420ba85a28560848671b5808240642050a942a0ba40a940ba81a04190414210b198b08443814081a84187318031
private theorem box12133_3_gram168_checked : box12133_3_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram168_run (by decide +kernel)

def box12133_3_gram166 : Tree 12 := .split 1 0xa041 1 8 (44462408674575) box12133_3_gram167 box12133_3_gram168
private theorem box12133_3_gram166_checked : box12133_3_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram166_run box12133_3_gram166_left_eq box12133_3_gram166_right_eq box12133_3_gram167_checked box12133_3_gram168_checked

private def box12133_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram165_right.bind (run row12133Orientation.signs 8 0x5490a94050989041a840b19891a4a041))).map Grid.toRows)
private def box12133_3_gram169_run0 : Option (Grid 12) := box12133_3_gram169_run0Rows.map Grid.ofRows
private theorem box12133_3_gram169_run0_eq : (box12133_3_gram165_right.bind (run row12133Orientation.signs 8 0x5490a94050989041a840b19891a4a041)) = box12133_3_gram169_run0 := by decide +kernel

private theorem box12133_3_gram169_run : box12133_3_gram165_right.bind (run row12133Orientation.signs 8 0x5490a94050989041a840b19891a4a041) = box12133_3_gram169_run0 :=
  box12133_3_gram169_run0_eq

private def box12133_3_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram169_run0 0 0 1 8 (44462408674575) false).map Grid.toRows)
private def box12133_3_gram169_left : Option (Grid 12) := box12133_3_gram169_leftRows.map Grid.ofRows
private theorem box12133_3_gram169_left_eq : splitChild? row12133Orientation.signs box12133_3_gram169_run0 0 0 1 8 (44462408674575) false = box12133_3_gram169_left := by decide +kernel

private def box12133_3_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram169_run0 0 0 1 8 (44462408674575) true).map Grid.toRows)
private def box12133_3_gram169_right : Option (Grid 12) := box12133_3_gram169_rightRows.map Grid.ofRows
private theorem box12133_3_gram169_right_eq : splitChild? row12133Orientation.signs box12133_3_gram169_run0 0 0 1 8 (44462408674575) true = box12133_3_gram169_right := by decide +kernel

private def box12133_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram169_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba85b084908460844081867190418431b580a940a84064204310421050a9b076b0849084b183ba81b781a0817081408180418731))).map Grid.toRows)
private def box12133_3_gram170_run0 : Option (Grid 12) := box12133_3_gram170_run0Rows.map Grid.ofRows
private theorem box12133_3_gram170_run0_eq : (box12133_3_gram169_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba85b084908460844081867190418431b580a940a84064204310421050a9b076b0849084b183ba81b781a0817081408180418731)) = box12133_3_gram170_run0 := by decide +kernel

private def box12133_3_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram170_run0.bind (run row12133Orientation.signs 3 0xb0626052b2a1))).map Grid.toRows)
private def box12133_3_gram170_run32 : Option (Grid 12) := box12133_3_gram170_run32Rows.map Grid.ofRows
private theorem box12133_3_gram170_run32_eq : (box12133_3_gram170_run0.bind (run row12133Orientation.signs 3 0xb0626052b2a1)) = box12133_3_gram170_run32 := by decide +kernel

private theorem box12133_3_gram170_run : box12133_3_gram169_left.bind (run row12133Orientation.signs 35 0xb0626052b2a1a250ba4050a9b4985098a095ba85b084908460844081867190418431b580a940a84064204310421050a9b076b0849084b183ba81b781a0817081408180418731) = box12133_3_gram170_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb0626052b2a1a250ba4050a9b4985098a095ba85b084908460844081867190418431b580a940a84064204310421050a9b076b0849084b183ba81b781a0817081408180418731 box12133_3_gram170_run0_eq (box12133_3_gram170_run32_eq)

def box12133_3_gram170 : Tree 12 := .close 35 0xb0626052b2a1a250ba4050a9b4985098a095ba85b084908460844081867190418431b580a940a84064204310421050a9b076b0849084b183ba81b781a0817081408180418731
private theorem box12133_3_gram170_checked : box12133_3_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram169_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram170_run (by decide +kernel)

private def box12133_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram169_right.bind (run row12133Orientation.signs 32 0xa052a2b1b2a1b1a021a0ba40213032baa095ba85a285b052b580a940a840824050a9509842a5a09550a4ba81a341a04190415490a94043104210b198509850a4b0849084438190814081a8418031))).map Grid.toRows)
private def box12133_3_gram171_run0 : Option (Grid 12) := box12133_3_gram171_run0Rows.map Grid.ofRows
private theorem box12133_3_gram171_run0_eq : (box12133_3_gram169_right.bind (run row12133Orientation.signs 32 0xa052a2b1b2a1b1a021a0ba40213032baa095ba85a285b052b580a940a840824050a9509842a5a09550a4ba81a341a04190415490a94043104210b198509850a4b0849084438190814081a8418031)) = box12133_3_gram171_run0 := by decide +kernel

private def box12133_3_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram171_run0.bind (run row12133Orientation.signs 7 0xa052a2b1b2a1b1a021a0ba402130))).map Grid.toRows)
private def box12133_3_gram171_run32 : Option (Grid 12) := box12133_3_gram171_run32Rows.map Grid.ofRows
private theorem box12133_3_gram171_run32_eq : (box12133_3_gram171_run0.bind (run row12133Orientation.signs 7 0xa052a2b1b2a1b1a021a0ba402130)) = box12133_3_gram171_run32 := by decide +kernel

private theorem box12133_3_gram171_run : box12133_3_gram169_right.bind (run row12133Orientation.signs 39 0xa052a2b1b2a1b1a021a0ba40213032baa095ba85a285b052b580a940a840824050a9509842a5a09550a4ba81a341a04190415490a94043104210b198509850a4b0849084438190814081a8418031) = box12133_3_gram171_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xa052a2b1b2a1b1a021a0ba40213032baa095ba85a285b052b580a940a840824050a9509842a5a09550a4ba81a341a04190415490a94043104210b198509850a4b0849084438190814081a8418031 box12133_3_gram171_run0_eq (box12133_3_gram171_run32_eq)

def box12133_3_gram171 : Tree 12 := .close 39 0xa052a2b1b2a1b1a021a0ba40213032baa095ba85a285b052b580a940a840824050a9509842a5a09550a4ba81a341a04190415490a94043104210b198509850a4b0849084438190814081a8418031
private theorem box12133_3_gram171_checked : box12133_3_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram169_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram171_run (by decide +kernel)

def box12133_3_gram169 : Tree 12 := .split 8 0x5490a94050989041a840b19891a4a041 1 8 (44462408674575) box12133_3_gram170 box12133_3_gram171
private theorem box12133_3_gram169_checked : box12133_3_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram165_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram169_run box12133_3_gram169_left_eq box12133_3_gram169_right_eq box12133_3_gram170_checked box12133_3_gram171_checked

def box12133_3_gram165 : Tree 12 := .split 6 0xb498a984918490844081a841 1 10 (134601616162643) box12133_3_gram166 box12133_3_gram169
private theorem box12133_3_gram165_checked : box12133_3_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram164_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram165_run box12133_3_gram165_left_eq box12133_3_gram165_right_eq box12133_3_gram166_checked box12133_3_gram169_checked

private def box12133_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram164_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b280b076b084608486718041873170314031431064a771b361b37483b73140314310b498b1989184438170814081))).map Grid.toRows)
private def box12133_3_gram172_run0 : Option (Grid 12) := box12133_3_gram172_run0Rows.map Grid.ofRows
private theorem box12133_3_gram172_run0_eq : (box12133_3_gram164_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b280b076b084608486718041873170314031431064a771b361b37483b73140314310b498b1989184438170814081)) = box12133_3_gram172_run0 := by decide +kernel

private theorem box12133_3_gram172_run : box12133_3_gram164_right.bind (run row12133Orientation.signs 26 0xb062b27121b0b280b076b084608486718041873170314031431064a771b361b37483b73140314310b498b1989184438170814081) = box12133_3_gram172_run0 :=
  box12133_3_gram172_run0_eq

def box12133_3_gram172 : Tree 12 := .close 26 0xb062b27121b0b280b076b084608486718041873170314031431064a771b361b37483b73140314310b498b1989184438170814081
private theorem box12133_3_gram172_checked : box12133_3_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram172_run (by decide +kernel)

def box12133_3_gram164 : Tree 12 := .split 2 0x61838731 4 8 (56017018513603) box12133_3_gram165 box12133_3_gram172
private theorem box12133_3_gram164_checked : box12133_3_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram163_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram164_run box12133_3_gram164_left_eq box12133_3_gram164_right_eq box12133_3_gram165_checked box12133_3_gram172_checked

private def box12133_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram163_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_3_gram173_run0 : Option (Grid 12) := box12133_3_gram173_run0Rows.map Grid.ofRows
private theorem box12133_3_gram173_run0_eq : (box12133_3_gram163_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_3_gram173_run0 := by decide +kernel

private theorem box12133_3_gram173_run : box12133_3_gram163_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_3_gram173_run0 :=
  box12133_3_gram173_run0_eq

private def box12133_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram173_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram173_left : Option (Grid 12) := box12133_3_gram173_leftRows.map Grid.ofRows
private theorem box12133_3_gram173_left_eq : splitChild? row12133Orientation.signs box12133_3_gram173_run0 0 0 4 8 (56017018513603) false = box12133_3_gram173_left := by decide +kernel

private def box12133_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram173_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram173_right : Option (Grid 12) := box12133_3_gram173_rightRows.map Grid.ofRows
private theorem box12133_3_gram173_right_eq : splitChild? row12133Orientation.signs box12133_3_gram173_run0 0 0 4 8 (56017018513603) true = box12133_3_gram173_right := by decide +kernel

private def box12133_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram173_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_3_gram174_run0 : Option (Grid 12) := box12133_3_gram174_run0Rows.map Grid.ofRows
private theorem box12133_3_gram174_run0_eq : (box12133_3_gram173_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_3_gram174_run0 := by decide +kernel

private theorem box12133_3_gram174_run : box12133_3_gram173_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_3_gram174_run0 :=
  box12133_3_gram174_run0_eq

private def box12133_3_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram174_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram174_left : Option (Grid 12) := box12133_3_gram174_leftRows.map Grid.ofRows
private theorem box12133_3_gram174_left_eq : splitChild? row12133Orientation.signs box12133_3_gram174_run0 0 0 1 10 (134601616162643) false = box12133_3_gram174_left := by decide +kernel

private def box12133_3_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram174_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram174_right : Option (Grid 12) := box12133_3_gram174_rightRows.map Grid.ofRows
private theorem box12133_3_gram174_right_eq : splitChild? row12133Orientation.signs box12133_3_gram174_run0 0 0 1 10 (134601616162643) true = box12133_3_gram174_right := by decide +kernel

private def box12133_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram174_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_3_gram175_run0 : Option (Grid 12) := box12133_3_gram175_run0Rows.map Grid.ofRows
private theorem box12133_3_gram175_run0_eq : (box12133_3_gram174_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_3_gram175_run0 := by decide +kernel

private theorem box12133_3_gram175_run : box12133_3_gram174_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_3_gram175_run0 :=
  box12133_3_gram175_run0_eq

private def box12133_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram175_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram175_left : Option (Grid 12) := box12133_3_gram175_leftRows.map Grid.ofRows
private theorem box12133_3_gram175_left_eq : splitChild? row12133Orientation.signs box12133_3_gram175_run0 0 0 1 8 (90406185272195) false = box12133_3_gram175_left := by decide +kernel

private def box12133_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram175_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram175_right : Option (Grid 12) := box12133_3_gram175_rightRows.map Grid.ofRows
private theorem box12133_3_gram175_right_eq : splitChild? row12133Orientation.signs box12133_3_gram175_run0 0 0 1 8 (90406185272195) true = box12133_3_gram175_right := by decide +kernel

private def box12133_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram175_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031))).map Grid.toRows)
private def box12133_3_gram176_run0 : Option (Grid 12) := box12133_3_gram176_run0Rows.map Grid.ofRows
private theorem box12133_3_gram176_run0_eq : (box12133_3_gram175_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031)) = box12133_3_gram176_run0 := by decide +kernel

private theorem box12133_3_gram176_run : box12133_3_gram175_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031) = box12133_3_gram176_run0 :=
  box12133_3_gram176_run0_eq

private def box12133_3_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram176_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram176_left : Option (Grid 12) := box12133_3_gram176_leftRows.map Grid.ofRows
private theorem box12133_3_gram176_left_eq : splitChild? row12133Orientation.signs box12133_3_gram176_run0 0 0 4 8 (36422641835122) false = box12133_3_gram176_left := by decide +kernel

private def box12133_3_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram176_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram176_right : Option (Grid 12) := box12133_3_gram176_rightRows.map Grid.ofRows
private theorem box12133_3_gram176_right_eq : splitChild? row12133Orientation.signs box12133_3_gram176_run0 0 0 4 8 (36422641835122) true = box12133_3_gram176_right := by decide +kernel

private def box12133_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram176_left.bind (run row12133Orientation.signs 22 0x321032ba21baba85a285b580a840824050a942a5b084a341a94054b8b498b19882a591849084ba814381a841))).map Grid.toRows)
private def box12133_3_gram177_run0 : Option (Grid 12) := box12133_3_gram177_run0Rows.map Grid.ofRows
private theorem box12133_3_gram177_run0_eq : (box12133_3_gram176_left.bind (run row12133Orientation.signs 22 0x321032ba21baba85a285b580a840824050a942a5b084a341a94054b8b498b19882a591849084ba814381a841)) = box12133_3_gram177_run0 := by decide +kernel

private theorem box12133_3_gram177_run : box12133_3_gram176_left.bind (run row12133Orientation.signs 22 0x321032ba21baba85a285b580a840824050a942a5b084a341a94054b8b498b19882a591849084ba814381a841) = box12133_3_gram177_run0 :=
  box12133_3_gram177_run0_eq

def box12133_3_gram177 : Tree 12 := .close 22 0x321032ba21baba85a285b580a840824050a942a5b084a341a94054b8b498b19882a591849084ba814381a841
private theorem box12133_3_gram177_checked : box12133_3_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram176_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram177_run (by decide +kernel)

private def box12133_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram176_right.bind (run row12133Orientation.signs 22 0x10b3b052b5a1b2a15180ba4051a950a9b498b398b1985098ba85a28593849184b0849084ba8143814081a840))).map Grid.toRows)
private def box12133_3_gram178_run0 : Option (Grid 12) := box12133_3_gram178_run0Rows.map Grid.ofRows
private theorem box12133_3_gram178_run0_eq : (box12133_3_gram176_right.bind (run row12133Orientation.signs 22 0x10b3b052b5a1b2a15180ba4051a950a9b498b398b1985098ba85a28593849184b0849084ba8143814081a840)) = box12133_3_gram178_run0 := by decide +kernel

private theorem box12133_3_gram178_run : box12133_3_gram176_right.bind (run row12133Orientation.signs 22 0x10b3b052b5a1b2a15180ba4051a950a9b498b398b1985098ba85a28593849184b0849084ba8143814081a840) = box12133_3_gram178_run0 :=
  box12133_3_gram178_run0_eq

def box12133_3_gram178 : Tree 12 := .close 22 0x10b3b052b5a1b2a15180ba4051a950a9b498b398b1985098ba85a28593849184b0849084ba8143814081a840
private theorem box12133_3_gram178_checked : box12133_3_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram176_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram178_run (by decide +kernel)

def box12133_3_gram176 : Tree 12 := .split 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031 4 8 (36422641835122) box12133_3_gram177 box12133_3_gram178
private theorem box12133_3_gram176_checked : box12133_3_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram175_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram176_run box12133_3_gram176_left_eq box12133_3_gram176_right_eq box12133_3_gram177_checked box12133_3_gram178_checked

private def box12133_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram175_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_3_gram179_run0 : Option (Grid 12) := box12133_3_gram179_run0Rows.map Grid.ofRows
private theorem box12133_3_gram179_run0_eq : (box12133_3_gram175_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031)) = box12133_3_gram179_run0 := by decide +kernel

private theorem box12133_3_gram179_run : box12133_3_gram175_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031) = box12133_3_gram179_run0 :=
  box12133_3_gram179_run0_eq

private def box12133_3_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram179_run0 0 0 4 8 (36422641835122) false).map Grid.toRows)
private def box12133_3_gram179_left : Option (Grid 12) := box12133_3_gram179_leftRows.map Grid.ofRows
private theorem box12133_3_gram179_left_eq : splitChild? row12133Orientation.signs box12133_3_gram179_run0 0 0 4 8 (36422641835122) false = box12133_3_gram179_left := by decide +kernel

private def box12133_3_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram179_run0 0 0 4 8 (36422641835122) true).map Grid.toRows)
private def box12133_3_gram179_right : Option (Grid 12) := box12133_3_gram179_rightRows.map Grid.ofRows
private theorem box12133_3_gram179_right_eq : splitChild? row12133Orientation.signs box12133_3_gram179_run0 0 0 4 8 (36422641835122) true = box12133_3_gram179_right := by decide +kernel

private def box12133_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram179_left.bind (run row12133Orientation.signs 21 0x80b990b8b052b2a1b58151a950a9ba8551a4a9415490b58051b8b098a285b18491849084ba81a081a841))).map Grid.toRows)
private def box12133_3_gram180_run0 : Option (Grid 12) := box12133_3_gram180_run0Rows.map Grid.ofRows
private theorem box12133_3_gram180_run0_eq : (box12133_3_gram179_left.bind (run row12133Orientation.signs 21 0x80b990b8b052b2a1b58151a950a9ba8551a4a9415490b58051b8b098a285b18491849084ba81a081a841)) = box12133_3_gram180_run0 := by decide +kernel

private theorem box12133_3_gram180_run : box12133_3_gram179_left.bind (run row12133Orientation.signs 21 0x80b990b8b052b2a1b58151a950a9ba8551a4a9415490b58051b8b098a285b18491849084ba81a081a841) = box12133_3_gram180_run0 :=
  box12133_3_gram180_run0_eq

def box12133_3_gram180 : Tree 12 := .close 21 0x80b990b8b052b2a1b58151a950a9ba8551a4a9415490b58051b8b098a285b18491849084ba81a081a841
private theorem box12133_3_gram180_checked : box12133_3_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram179_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram180_run (by decide +kernel)

private def box12133_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram179_right.bind (run row12133Orientation.signs 26 0xa052a2b1b2a1a251a05150a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b198ba8591849084ba814081a841a840))).map Grid.toRows)
private def box12133_3_gram181_run0 : Option (Grid 12) := box12133_3_gram181_run0Rows.map Grid.ofRows
private theorem box12133_3_gram181_run0_eq : (box12133_3_gram179_right.bind (run row12133Orientation.signs 26 0xa052a2b1b2a1a251a05150a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b198ba8591849084ba814081a841a840)) = box12133_3_gram181_run0 := by decide +kernel

private theorem box12133_3_gram181_run : box12133_3_gram179_right.bind (run row12133Orientation.signs 26 0xa052a2b1b2a1a251a05150a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b198ba8591849084ba814081a841a840) = box12133_3_gram181_run0 :=
  box12133_3_gram181_run0_eq

def box12133_3_gram181 : Tree 12 := .close 26 0xa052a2b1b2a1a251a05150a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b198ba8591849084ba814081a841a840
private theorem box12133_3_gram181_checked : box12133_3_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram179_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram181_run (by decide +kernel)

def box12133_3_gram179 : Tree 12 := .split 11 0x51a4a0415490b580b198b09850989084908140818031 4 8 (36422641835122) box12133_3_gram180 box12133_3_gram181
private theorem box12133_3_gram179_checked : box12133_3_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram175_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram179_run box12133_3_gram179_left_eq box12133_3_gram179_right_eq box12133_3_gram180_checked box12133_3_gram181_checked

def box12133_3_gram175 : Tree 12 := .split 1 0xa941 1 8 (90406185272195) box12133_3_gram176 box12133_3_gram179
private theorem box12133_3_gram175_checked : box12133_3_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram174_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram175_run box12133_3_gram175_left_eq box12133_3_gram175_right_eq box12133_3_gram176_checked box12133_3_gram179_checked

private def box12133_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram174_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_3_gram182_run0 : Option (Grid 12) := box12133_3_gram182_run0Rows.map Grid.ofRows
private theorem box12133_3_gram182_run0_eq : (box12133_3_gram174_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_3_gram182_run0 := by decide +kernel

private theorem box12133_3_gram182_run : box12133_3_gram174_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_3_gram182_run0 :=
  box12133_3_gram182_run0_eq

private def box12133_3_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram182_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram182_left : Option (Grid 12) := box12133_3_gram182_leftRows.map Grid.ofRows
private theorem box12133_3_gram182_left_eq : splitChild? row12133Orientation.signs box12133_3_gram182_run0 0 0 1 8 (90406185272195) false = box12133_3_gram182_left := by decide +kernel

private def box12133_3_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram182_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram182_right : Option (Grid 12) := box12133_3_gram182_rightRows.map Grid.ofRows
private theorem box12133_3_gram182_right_eq : splitChild? row12133Orientation.signs box12133_3_gram182_run0 0 0 1 8 (90406185272195) true = box12133_3_gram182_right := by decide +kernel

private def box12133_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram182_left.bind (run row12133Orientation.signs 21 0xb09890a5a095b052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031))).map Grid.toRows)
private def box12133_3_gram183_run0 : Option (Grid 12) := box12133_3_gram183_run0Rows.map Grid.ofRows
private theorem box12133_3_gram183_run0_eq : (box12133_3_gram182_left.bind (run row12133Orientation.signs 21 0xb09890a5a095b052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031)) = box12133_3_gram183_run0 := by decide +kernel

private theorem box12133_3_gram183_run : box12133_3_gram182_left.bind (run row12133Orientation.signs 21 0xb09890a5a095b052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031) = box12133_3_gram183_run0 :=
  box12133_3_gram183_run0_eq

def box12133_3_gram183 : Tree 12 := .close 21 0xb09890a5a095b052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031
private theorem box12133_3_gram183_checked : box12133_3_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram182_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram183_run (by decide +kernel)

private def box12133_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram182_right.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b098509890814081a8418031))).map Grid.toRows)
private def box12133_3_gram184_run0 : Option (Grid 12) := box12133_3_gram184_run0Rows.map Grid.ofRows
private theorem box12133_3_gram184_run0_eq : (box12133_3_gram182_right.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b098509890814081a8418031)) = box12133_3_gram184_run0 := by decide +kernel

private theorem box12133_3_gram184_run : box12133_3_gram182_right.bind (run row12133Orientation.signs 19 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b098509890814081a8418031) = box12133_3_gram184_run0 :=
  box12133_3_gram184_run0_eq

def box12133_3_gram184 : Tree 12 := .close 19 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b098509890814081a8418031
private theorem box12133_3_gram184_checked : box12133_3_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram182_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram184_run (by decide +kernel)

def box12133_3_gram182 : Tree 12 := .split 2 0xa94191a4 1 8 (90406185272195) box12133_3_gram183 box12133_3_gram184
private theorem box12133_3_gram182_checked : box12133_3_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram174_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram182_run box12133_3_gram182_left_eq box12133_3_gram182_right_eq box12133_3_gram183_checked box12133_3_gram184_checked

def box12133_3_gram174 : Tree 12 := .split 2 0xb4989184 1 10 (134601616162643) box12133_3_gram175 box12133_3_gram182
private theorem box12133_3_gram174_checked : box12133_3_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram173_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram174_run box12133_3_gram174_left_eq box12133_3_gram174_right_eq box12133_3_gram175_checked box12133_3_gram182_checked

private def box12133_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram173_right.bind (run row12133Orientation.signs 13 0x51a454b8ba85b580a840b084a0419041b498b19891844081a841))).map Grid.toRows)
private def box12133_3_gram185_run0 : Option (Grid 12) := box12133_3_gram185_run0Rows.map Grid.ofRows
private theorem box12133_3_gram185_run0_eq : (box12133_3_gram173_right.bind (run row12133Orientation.signs 13 0x51a454b8ba85b580a840b084a0419041b498b19891844081a841)) = box12133_3_gram185_run0 := by decide +kernel

private theorem box12133_3_gram185_run : box12133_3_gram173_right.bind (run row12133Orientation.signs 13 0x51a454b8ba85b580a840b084a0419041b498b19891844081a841) = box12133_3_gram185_run0 :=
  box12133_3_gram185_run0_eq

private def box12133_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram185_run0 0 0 1 10 (134601616162643) false).map Grid.toRows)
private def box12133_3_gram185_left : Option (Grid 12) := box12133_3_gram185_leftRows.map Grid.ofRows
private theorem box12133_3_gram185_left_eq : splitChild? row12133Orientation.signs box12133_3_gram185_run0 0 0 1 10 (134601616162643) false = box12133_3_gram185_left := by decide +kernel

private def box12133_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram185_run0 0 0 1 10 (134601616162643) true).map Grid.toRows)
private def box12133_3_gram185_right : Option (Grid 12) := box12133_3_gram185_rightRows.map Grid.ofRows
private theorem box12133_3_gram185_right_eq : splitChild? row12133Orientation.signs box12133_3_gram185_run0 0 0 1 10 (134601616162643) true = box12133_3_gram185_right := by decide +kernel

private def box12133_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram185_left.bind (run row12133Orientation.signs 7 0xa9b4ba41ba81b1a4ba85ba81a841))).map Grid.toRows)
private def box12133_3_gram186_run0 : Option (Grid 12) := box12133_3_gram186_run0Rows.map Grid.ofRows
private theorem box12133_3_gram186_run0_eq : (box12133_3_gram185_left.bind (run row12133Orientation.signs 7 0xa9b4ba41ba81b1a4ba85ba81a841)) = box12133_3_gram186_run0 := by decide +kernel

private theorem box12133_3_gram186_run : box12133_3_gram185_left.bind (run row12133Orientation.signs 7 0xa9b4ba41ba81b1a4ba85ba81a841) = box12133_3_gram186_run0 :=
  box12133_3_gram186_run0_eq

private def box12133_3_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram186_run0 0 0 1 8 (90406185272195) false).map Grid.toRows)
private def box12133_3_gram186_left : Option (Grid 12) := box12133_3_gram186_leftRows.map Grid.ofRows
private theorem box12133_3_gram186_left_eq : splitChild? row12133Orientation.signs box12133_3_gram186_run0 0 0 1 8 (90406185272195) false = box12133_3_gram186_left := by decide +kernel

private def box12133_3_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram186_run0 0 0 1 8 (90406185272195) true).map Grid.toRows)
private def box12133_3_gram186_right : Option (Grid 12) := box12133_3_gram186_rightRows.map Grid.ofRows
private theorem box12133_3_gram186_right_eq : splitChild? row12133Orientation.signs box12133_3_gram186_run0 0 0 1 8 (90406185272195) true = box12133_3_gram186_right := by decide +kernel

private def box12133_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram186_left.bind (run row12133Orientation.signs 20 0x509890a5a095a08550a45094905454a095805480a950a9405098a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_3_gram187_run0 : Option (Grid 12) := box12133_3_gram187_run0Rows.map Grid.ofRows
private theorem box12133_3_gram187_run0_eq : (box12133_3_gram186_left.bind (run row12133Orientation.signs 20 0x509890a5a095a08550a45094905454a095805480a950a9405098a0b4b0849084a0814081a8418031)) = box12133_3_gram187_run0 := by decide +kernel

private theorem box12133_3_gram187_run : box12133_3_gram186_left.bind (run row12133Orientation.signs 20 0x509890a5a095a08550a45094905454a095805480a950a9405098a0b4b0849084a0814081a8418031) = box12133_3_gram187_run0 :=
  box12133_3_gram187_run0_eq

def box12133_3_gram187 : Tree 12 := .close 20 0x509890a5a095a08550a45094905454a095805480a950a9405098a0b4b0849084a0814081a8418031
private theorem box12133_3_gram187_checked : box12133_3_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram186_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram187_run (by decide +kernel)

private def box12133_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram186_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b2a1ba81a251b73121a0a84051b8ba85a085b1a451a471b3a0415480a840b1985098ba8591849084b5814081a8418031))).map Grid.toRows)
private def box12133_3_gram188_run0 : Option (Grid 12) := box12133_3_gram188_run0Rows.map Grid.ofRows
private theorem box12133_3_gram188_run0_eq : (box12133_3_gram186_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b2a1ba81a251b73121a0a84051b8ba85a085b1a451a471b3a0415480a840b1985098ba8591849084b5814081a8418031)) = box12133_3_gram188_run0 := by decide +kernel

private theorem box12133_3_gram188_run : box12133_3_gram186_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b2a1ba81a251b73121a0a84051b8ba85a085b1a451a471b3a0415480a840b1985098ba8591849084b5814081a8418031) = box12133_3_gram188_run0 :=
  box12133_3_gram188_run0_eq

def box12133_3_gram188 : Tree 12 := .close 27 0xa072a2b172b1b2a1ba81a251b73121a0a84051b8ba85a085b1a451a471b3a0415480a840b1985098ba8591849084b5814081a8418031
private theorem box12133_3_gram188_checked : box12133_3_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram186_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram188_run (by decide +kernel)

def box12133_3_gram186 : Tree 12 := .split 7 0xa9b4ba41ba81b1a4ba85ba81a841 1 8 (90406185272195) box12133_3_gram187 box12133_3_gram188
private theorem box12133_3_gram186_checked : box12133_3_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram185_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram186_run box12133_3_gram186_left_eq box12133_3_gram186_right_eq box12133_3_gram187_checked box12133_3_gram188_checked

private def box12133_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram185_right.bind (run row12133Orientation.signs 12 0xb581b1a451a454b8ba85b581a840b1a451a4ba81a841a041))).map Grid.toRows)
private def box12133_3_gram189_run0 : Option (Grid 12) := box12133_3_gram189_run0Rows.map Grid.ofRows
private theorem box12133_3_gram189_run0_eq : (box12133_3_gram185_right.bind (run row12133Orientation.signs 12 0xb581b1a451a454b8ba85b581a840b1a451a4ba81a841a041)) = box12133_3_gram189_run0 := by decide +kernel

private theorem box12133_3_gram189_run : box12133_3_gram185_right.bind (run row12133Orientation.signs 12 0xb581b1a451a454b8ba85b581a840b1a451a4ba81a841a041) = box12133_3_gram189_run0 :=
  box12133_3_gram189_run0_eq

def box12133_3_gram189 : Tree 12 := .close 12 0xb581b1a451a454b8ba85b581a840b1a451a4ba81a841a041
private theorem box12133_3_gram189_checked : box12133_3_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram185_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram189_run (by decide +kernel)

def box12133_3_gram185 : Tree 12 := .split 13 0x51a454b8ba85b580a840b084a0419041b498b19891844081a841 1 10 (134601616162643) box12133_3_gram186 box12133_3_gram189
private theorem box12133_3_gram185_checked : box12133_3_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram185_run box12133_3_gram185_left_eq box12133_3_gram185_right_eq box12133_3_gram186_checked box12133_3_gram189_checked

def box12133_3_gram173 : Tree 12 := .split 3 0x904140818031 4 8 (56017018513603) box12133_3_gram174 box12133_3_gram185
private theorem box12133_3_gram173_checked : box12133_3_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram163_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram173_run box12133_3_gram173_left_eq box12133_3_gram173_right_eq box12133_3_gram174_checked box12133_3_gram185_checked

def box12133_3_gram163 : Tree 12 := .split 0 0x0 1 8 (67434296973385) box12133_3_gram164 box12133_3_gram173
private theorem box12133_3_gram163_checked : box12133_3_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram162_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram163_run box12133_3_gram163_left_eq box12133_3_gram163_right_eq box12133_3_gram164_checked box12133_3_gram173_checked

private def box12133_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram162_right.bind (run row12133Orientation.signs 3 0x91a4a041a031))).map Grid.toRows)
private def box12133_3_gram190_run0 : Option (Grid 12) := box12133_3_gram190_run0Rows.map Grid.ofRows
private theorem box12133_3_gram190_run0_eq : (box12133_3_gram162_right.bind (run row12133Orientation.signs 3 0x91a4a041a031)) = box12133_3_gram190_run0 := by decide +kernel

private theorem box12133_3_gram190_run : box12133_3_gram162_right.bind (run row12133Orientation.signs 3 0x91a4a041a031) = box12133_3_gram190_run0 :=
  box12133_3_gram190_run0_eq

private def box12133_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram190_run0 0 0 1 8 (67434296973385) false).map Grid.toRows)
private def box12133_3_gram190_left : Option (Grid 12) := box12133_3_gram190_leftRows.map Grid.ofRows
private theorem box12133_3_gram190_left_eq : splitChild? row12133Orientation.signs box12133_3_gram190_run0 0 0 1 8 (67434296973385) false = box12133_3_gram190_left := by decide +kernel

private def box12133_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram190_run0 0 0 1 8 (67434296973385) true).map Grid.toRows)
private def box12133_3_gram190_right : Option (Grid 12) := box12133_3_gram190_rightRows.map Grid.ofRows
private theorem box12133_3_gram190_right_eq : splitChild? row12133Orientation.signs box12133_3_gram190_run0 0 0 1 8 (67434296973385) true = box12133_3_gram190_right := by decide +kernel

private def box12133_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram190_left.bind (run row12133Orientation.signs 5 0x43104381708140818731))).map Grid.toRows)
private def box12133_3_gram191_run0 : Option (Grid 12) := box12133_3_gram191_run0Rows.map Grid.ofRows
private theorem box12133_3_gram191_run0_eq : (box12133_3_gram190_left.bind (run row12133Orientation.signs 5 0x43104381708140818731)) = box12133_3_gram191_run0 := by decide +kernel

private theorem box12133_3_gram191_run : box12133_3_gram190_left.bind (run row12133Orientation.signs 5 0x43104381708140818731) = box12133_3_gram191_run0 :=
  box12133_3_gram191_run0_eq

private def box12133_3_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram191_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram191_left : Option (Grid 12) := box12133_3_gram191_leftRows.map Grid.ofRows
private theorem box12133_3_gram191_left_eq : splitChild? row12133Orientation.signs box12133_3_gram191_run0 0 0 4 8 (56017018513603) false = box12133_3_gram191_left := by decide +kernel

private def box12133_3_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram191_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram191_right : Option (Grid 12) := box12133_3_gram191_rightRows.map Grid.ofRows
private theorem box12133_3_gram191_right_eq : splitChild? row12133Orientation.signs box12133_3_gram191_run0 0 0 4 8 (56017018513603) true = box12133_3_gram191_right := by decide +kernel

private def box12133_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram191_left.bind (run row12133Orientation.signs 31 0xa430a310431040a5a09550a4a043408190415490a9405098908591a450a48073a043a34190415490a9404310509891a490a470a4a9849084a0434081a841))).map Grid.toRows)
private def box12133_3_gram192_run0 : Option (Grid 12) := box12133_3_gram192_run0Rows.map Grid.ofRows
private theorem box12133_3_gram192_run0_eq : (box12133_3_gram191_left.bind (run row12133Orientation.signs 31 0xa430a310431040a5a09550a4a043408190415490a9405098908591a450a48073a043a34190415490a9404310509891a490a470a4a9849084a0434081a841)) = box12133_3_gram192_run0 := by decide +kernel

private theorem box12133_3_gram192_run : box12133_3_gram191_left.bind (run row12133Orientation.signs 31 0xa430a310431040a5a09550a4a043408190415490a9405098908591a450a48073a043a34190415490a9404310509891a490a470a4a9849084a0434081a841) = box12133_3_gram192_run0 :=
  box12133_3_gram192_run0_eq

def box12133_3_gram192 : Tree 12 := .close 31 0xa430a310431040a5a09550a4a043408190415490a9405098908591a450a48073a043a34190415490a9404310509891a490a470a4a9849084a0434081a841
private theorem box12133_3_gram192_checked : box12133_3_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram191_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram192_run (by decide +kernel)

private def box12133_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram191_right.bind (run row12133Orientation.signs 22 0x40a5a0959085a9b450a49084ba43a043a341ba31403154804310b498b1985098918490844381408190418041))).map Grid.toRows)
private def box12133_3_gram193_run0 : Option (Grid 12) := box12133_3_gram193_run0Rows.map Grid.ofRows
private theorem box12133_3_gram193_run0_eq : (box12133_3_gram191_right.bind (run row12133Orientation.signs 22 0x40a5a0959085a9b450a49084ba43a043a341ba31403154804310b498b1985098918490844381408190418041)) = box12133_3_gram193_run0 := by decide +kernel

private theorem box12133_3_gram193_run : box12133_3_gram191_right.bind (run row12133Orientation.signs 22 0x40a5a0959085a9b450a49084ba43a043a341ba31403154804310b498b1985098918490844381408190418041) = box12133_3_gram193_run0 :=
  box12133_3_gram193_run0_eq

def box12133_3_gram193 : Tree 12 := .close 22 0x40a5a0959085a9b450a49084ba43a043a341ba31403154804310b498b1985098918490844381408190418041
private theorem box12133_3_gram193_checked : box12133_3_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram191_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram193_run (by decide +kernel)

def box12133_3_gram191 : Tree 12 := .split 5 0x43104381708140818731 4 8 (56017018513603) box12133_3_gram192 box12133_3_gram193
private theorem box12133_3_gram191_checked : box12133_3_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram190_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram191_run box12133_3_gram191_left_eq box12133_3_gram191_right_eq box12133_3_gram192_checked box12133_3_gram193_checked

private def box12133_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram190_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031))).map Grid.toRows)
private def box12133_3_gram194_run0 : Option (Grid 12) := box12133_3_gram194_run0Rows.map Grid.ofRows
private theorem box12133_3_gram194_run0_eq : (box12133_3_gram190_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031)) = box12133_3_gram194_run0 := by decide +kernel

private theorem box12133_3_gram194_run : box12133_3_gram190_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031) = box12133_3_gram194_run0 :=
  box12133_3_gram194_run0_eq

private def box12133_3_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram194_run0 0 0 4 8 (56017018513603) false).map Grid.toRows)
private def box12133_3_gram194_left : Option (Grid 12) := box12133_3_gram194_leftRows.map Grid.ofRows
private theorem box12133_3_gram194_left_eq : splitChild? row12133Orientation.signs box12133_3_gram194_run0 0 0 4 8 (56017018513603) false = box12133_3_gram194_left := by decide +kernel

private def box12133_3_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_3_gram194_run0 0 0 4 8 (56017018513603) true).map Grid.toRows)
private def box12133_3_gram194_right : Option (Grid 12) := box12133_3_gram194_rightRows.map Grid.ofRows
private theorem box12133_3_gram194_right_eq : splitChild? row12133Orientation.signs box12133_3_gram194_run0 0 0 4 8 (56017018513603) true = box12133_3_gram194_right := by decide +kernel

private def box12133_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram194_left.bind (run row12133Orientation.signs 32 0x10b3b052b581b2312130321050a42153a05151a450a454a154b8b1985198b098509891a451a454a1b58154b851a4b5819081a94154b8b1985198b58191a451a4b184a9415490b498b198509891a4918490849081a941))).map Grid.toRows)
private def box12133_3_gram195_run0 : Option (Grid 12) := box12133_3_gram195_run0Rows.map Grid.ofRows
private theorem box12133_3_gram195_run0_eq : (box12133_3_gram194_left.bind (run row12133Orientation.signs 32 0x10b3b052b581b2312130321050a42153a05151a450a454a154b8b1985198b098509891a451a454a1b58154b851a4b5819081a94154b8b1985198b58191a451a4b184a9415490b498b198509891a4918490849081a941)) = box12133_3_gram195_run0 := by decide +kernel

private def box12133_3_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram195_run0.bind (run row12133Orientation.signs 11 0x10b3b052b581b2312130321050a42153a05151a450a4))).map Grid.toRows)
private def box12133_3_gram195_run32 : Option (Grid 12) := box12133_3_gram195_run32Rows.map Grid.ofRows
private theorem box12133_3_gram195_run32_eq : (box12133_3_gram195_run0.bind (run row12133Orientation.signs 11 0x10b3b052b581b2312130321050a42153a05151a450a4)) = box12133_3_gram195_run32 := by decide +kernel

private theorem box12133_3_gram195_run : box12133_3_gram194_left.bind (run row12133Orientation.signs 43 0x10b3b052b581b2312130321050a42153a05151a450a454a154b8b1985198b098509891a451a454a1b58154b851a4b5819081a94154b8b1985198b58191a451a4b184a9415490b498b198509891a4918490849081a941) = box12133_3_gram195_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x10b3b052b581b2312130321050a42153a05151a450a454a154b8b1985198b098509891a451a454a1b58154b851a4b5819081a94154b8b1985198b58191a451a4b184a9415490b498b198509891a4918490849081a941 box12133_3_gram195_run0_eq (box12133_3_gram195_run32_eq)

def box12133_3_gram195 : Tree 12 := .close 43 0x10b3b052b581b2312130321050a42153a05151a450a454a154b8b1985198b098509891a451a454a1b58154b851a4b5819081a94154b8b1985198b58191a451a4b184a9415490b498b198509891a4918490849081a941
private theorem box12133_3_gram195_checked : box12133_3_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram194_left = true :=
  Tree.checkToFrom_close_eq box12133_3_gram195_run (by decide +kernel)

private def box12133_3_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram194_right.bind (run row12133Orientation.signs 32 0xb052b581b271b7312150b1989185b1a451a450a471b3ba8154b85198ba85b1a4b581ba319580b1a451a4ba8154b8ba85b1a4ba81b580ba85b184b084a840b54054b8b498b19850989184b08490844081a841))).map Grid.toRows)
private def box12133_3_gram196_run0 : Option (Grid 12) := box12133_3_gram196_run0Rows.map Grid.ofRows
private theorem box12133_3_gram196_run0_eq : (box12133_3_gram194_right.bind (run row12133Orientation.signs 32 0xb052b581b271b7312150b1989185b1a451a450a471b3ba8154b85198ba85b1a4b581ba319580b1a451a4ba8154b8ba85b1a4ba81b580ba85b184b084a840b54054b8b498b19850989184b08490844081a841)) = box12133_3_gram196_run0 := by decide +kernel

private def box12133_3_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram196_run0.bind (run row12133Orientation.signs 9 0xb052b581b271b7312150b1989185b1a451a4))).map Grid.toRows)
private def box12133_3_gram196_run32 : Option (Grid 12) := box12133_3_gram196_run32Rows.map Grid.ofRows
private theorem box12133_3_gram196_run32_eq : (box12133_3_gram196_run0.bind (run row12133Orientation.signs 9 0xb052b581b271b7312150b1989185b1a451a4)) = box12133_3_gram196_run32 := by decide +kernel

private theorem box12133_3_gram196_run : box12133_3_gram194_right.bind (run row12133Orientation.signs 41 0xb052b581b271b7312150b1989185b1a451a450a471b3ba8154b85198ba85b1a4b581ba319580b1a451a4ba8154b8ba85b1a4ba81b580ba85b184b084a840b54054b8b498b19850989184b08490844081a841) = box12133_3_gram196_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb052b581b271b7312150b1989185b1a451a450a471b3ba8154b85198ba85b1a4b581ba319580b1a451a4ba8154b8ba85b1a4ba81b580ba85b184b084a840b54054b8b498b19850989184b08490844081a841 box12133_3_gram196_run0_eq (box12133_3_gram196_run32_eq)

def box12133_3_gram196 : Tree 12 := .close 41 0xb052b581b271b7312150b1989185b1a451a450a471b3ba8154b85198ba85b1a4b581ba319580b1a451a4ba8154b8ba85b1a4ba81b580ba85b184b084a840b54054b8b498b19850989184b08490844081a841
private theorem box12133_3_gram196_checked : box12133_3_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram194_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram196_run (by decide +kernel)

def box12133_3_gram194 : Tree 12 := .split 8 0x91a4a941904191a4a941918440818031 4 8 (56017018513603) box12133_3_gram195 box12133_3_gram196
private theorem box12133_3_gram194_checked : box12133_3_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram190_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram194_run box12133_3_gram194_left_eq box12133_3_gram194_right_eq box12133_3_gram195_checked box12133_3_gram196_checked

def box12133_3_gram190 : Tree 12 := .split 3 0x91a4a041a031 1 8 (67434296973385) box12133_3_gram191 box12133_3_gram194
private theorem box12133_3_gram190_checked : box12133_3_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram162_right = true :=
  Tree.checkToFrom_split_eq box12133_3_gram190_run box12133_3_gram190_left_eq box12133_3_gram190_right_eq box12133_3_gram191_checked box12133_3_gram194_checked

def box12133_3_gram162 : Tree 12 := .split 1 0xb498 1 10 (158156286363844) box12133_3_gram163 box12133_3_gram190
private theorem box12133_3_gram162_checked : box12133_3_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram162_run box12133_3_gram162_left_eq box12133_3_gram162_right_eq box12133_3_gram163_checked box12133_3_gram190_checked

private def box12133_3_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram161_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381))).map Grid.toRows)
private def box12133_3_gram197_run0 : Option (Grid 12) := box12133_3_gram197_run0Rows.map Grid.ofRows
private theorem box12133_3_gram197_run0_eq : (box12133_3_gram161_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381)) = box12133_3_gram197_run0 := by decide +kernel

private def box12133_3_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram197_run0.bind (run row12133Orientation.signs 6 0xa1959185a9b481b451b451a4))).map Grid.toRows)
private def box12133_3_gram197_run32 : Option (Grid 12) := box12133_3_gram197_run32Rows.map Grid.ofRows
private theorem box12133_3_gram197_run32_eq : (box12133_3_gram197_run0.bind (run row12133Orientation.signs 6 0xa1959185a9b481b451b451a4)) = box12133_3_gram197_run32 := by decide +kernel

private theorem box12133_3_gram197_run : box12133_3_gram161_right.bind (run row12133Orientation.signs 38 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381) = box12133_3_gram197_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381 box12133_3_gram197_run0_eq (box12133_3_gram197_run32_eq)

def box12133_3_gram197 : Tree 12 := .close 38 0xa1959185a9b481b451b451a4a154ba41958054b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381
private theorem box12133_3_gram197_checked : box12133_3_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram197_run (by decide +kernel)

def box12133_3_gram161 : Tree 12 := .split 0 0x0 4 8 (95205771870564) box12133_3_gram162 box12133_3_gram197
theorem box12133_3_gram161_checked : box12133_3_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_3_gram161_run box12133_3_gram161_left_eq box12133_3_gram161_right_eq box12133_3_gram162_checked box12133_3_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
