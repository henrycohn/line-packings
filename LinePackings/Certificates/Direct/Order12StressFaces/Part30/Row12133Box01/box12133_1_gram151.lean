module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box01.Bounds

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_1_gram151_run : box12133_1_gram150_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram150_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram150_left

private def box12133_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_left 0 0 4 8 (93639293047800) false).map Grid.toRows)
private def box12133_1_gram151_left : Option (Grid 12) := box12133_1_gram151_leftRows.map Grid.ofRows
private theorem box12133_1_gram151_left_eq : splitChild? row12133Orientation.signs box12133_1_gram150_left 0 0 4 8 (93639293047800) false = box12133_1_gram151_left := by decide +kernel

private def box12133_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_left 0 0 4 8 (93639293047800) true).map Grid.toRows)
private def box12133_1_gram151_right : Option (Grid 12) := box12133_1_gram151_rightRows.map Grid.ofRows
private theorem box12133_1_gram151_right_eq : splitChild? row12133Orientation.signs box12133_1_gram150_left 0 0 4 8 (93639293047800) true = box12133_1_gram151_right := by decide +kernel

private theorem box12133_1_gram152_run : box12133_1_gram151_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram151_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram151_left

private def box12133_1_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram151_left 0 0 1 10 (157065249771694) false).map Grid.toRows)
private def box12133_1_gram152_left : Option (Grid 12) := box12133_1_gram152_leftRows.map Grid.ofRows
private theorem box12133_1_gram152_left_eq : splitChild? row12133Orientation.signs box12133_1_gram151_left 0 0 1 10 (157065249771694) false = box12133_1_gram152_left := by decide +kernel

private def box12133_1_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram151_left 0 0 1 10 (157065249771694) true).map Grid.toRows)
private def box12133_1_gram152_right : Option (Grid 12) := box12133_1_gram152_rightRows.map Grid.ofRows
private theorem box12133_1_gram152_right_eq : splitChild? row12133Orientation.signs box12133_1_gram151_left 0 0 1 10 (157065249771694) true = box12133_1_gram152_right := by decide +kernel

private theorem box12133_1_gram153_run : box12133_1_gram152_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram152_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram152_left

private def box12133_1_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram152_left 0 0 1 8 (65744366799136) false).map Grid.toRows)
private def box12133_1_gram153_left : Option (Grid 12) := box12133_1_gram153_leftRows.map Grid.ofRows
private theorem box12133_1_gram153_left_eq : splitChild? row12133Orientation.signs box12133_1_gram152_left 0 0 1 8 (65744366799136) false = box12133_1_gram153_left := by decide +kernel

private def box12133_1_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram152_left 0 0 1 8 (65744366799136) true).map Grid.toRows)
private def box12133_1_gram153_right : Option (Grid 12) := box12133_1_gram153_rightRows.map Grid.ofRows
private theorem box12133_1_gram153_right_eq : splitChild? row12133Orientation.signs box12133_1_gram152_left 0 0 1 8 (65744366799136) true = box12133_1_gram153_right := by decide +kernel

private def box12133_1_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram153_left.bind (run row12133Orientation.signs 3 0xb18361838731))).map Grid.toRows)
private def box12133_1_gram154_run0 : Option (Grid 12) := box12133_1_gram154_run0Rows.map Grid.ofRows
private theorem box12133_1_gram154_run0_eq : (box12133_1_gram153_left.bind (run row12133Orientation.signs 3 0xb18361838731)) = box12133_1_gram154_run0 := by decide +kernel

private theorem box12133_1_gram154_run : box12133_1_gram153_left.bind (run row12133Orientation.signs 3 0xb18361838731) = box12133_1_gram154_run0 :=
  box12133_1_gram154_run0_eq

private def box12133_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram154_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram154_left : Option (Grid 12) := box12133_1_gram154_leftRows.map Grid.ofRows
private theorem box12133_1_gram154_left_eq : splitChild? row12133Orientation.signs box12133_1_gram154_run0 0 0 4 8 (54160013638720) false = box12133_1_gram154_left := by decide +kernel

private def box12133_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram154_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram154_right : Option (Grid 12) := box12133_1_gram154_rightRows.map Grid.ofRows
private theorem box12133_1_gram154_right_eq : splitChild? row12133Orientation.signs box12133_1_gram154_run0 0 0 4 8 (54160013638720) true = box12133_1_gram154_right := by decide +kernel

private def box12133_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram154_left.bind (run row12133Orientation.signs 6 0x9041b498a98490844081a841))).map Grid.toRows)
private def box12133_1_gram155_run0 : Option (Grid 12) := box12133_1_gram155_run0Rows.map Grid.ofRows
private theorem box12133_1_gram155_run0_eq : (box12133_1_gram154_left.bind (run row12133Orientation.signs 6 0x9041b498a98490844081a841)) = box12133_1_gram155_run0 := by decide +kernel

private theorem box12133_1_gram155_run : box12133_1_gram154_left.bind (run row12133Orientation.signs 6 0x9041b498a98490844081a841) = box12133_1_gram155_run0 :=
  box12133_1_gram155_run0_eq

private def box12133_1_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram155_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram155_left : Option (Grid 12) := box12133_1_gram155_leftRows.map Grid.ofRows
private theorem box12133_1_gram155_left_eq : splitChild? row12133Orientation.signs box12133_1_gram155_run0 0 0 1 10 (133334497181351) false = box12133_1_gram155_left := by decide +kernel

private def box12133_1_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram155_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram155_right : Option (Grid 12) := box12133_1_gram155_rightRows.map Grid.ofRows
private theorem box12133_1_gram155_right_eq : splitChild? row12133Orientation.signs box12133_1_gram155_run0 0 0 1 10 (133334497181351) true = box12133_1_gram155_right := by decide +kernel

private def box12133_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram155_left.bind (run row12133Orientation.signs 2 0xa940a041))).map Grid.toRows)
private def box12133_1_gram156_run0 : Option (Grid 12) := box12133_1_gram156_run0Rows.map Grid.ofRows
private theorem box12133_1_gram156_run0_eq : (box12133_1_gram155_left.bind (run row12133Orientation.signs 2 0xa940a041)) = box12133_1_gram156_run0 := by decide +kernel

private theorem box12133_1_gram156_run : box12133_1_gram155_left.bind (run row12133Orientation.signs 2 0xa940a041) = box12133_1_gram156_run0 :=
  box12133_1_gram156_run0_eq

private def box12133_1_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram156_run0 0 0 1 8 (42613968773595) false).map Grid.toRows)
private def box12133_1_gram156_left : Option (Grid 12) := box12133_1_gram156_leftRows.map Grid.ofRows
private theorem box12133_1_gram156_left_eq : splitChild? row12133Orientation.signs box12133_1_gram156_run0 0 0 1 8 (42613968773595) false = box12133_1_gram156_left := by decide +kernel

private def box12133_1_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram156_run0 0 0 1 8 (42613968773595) true).map Grid.toRows)
private def box12133_1_gram156_right : Option (Grid 12) := box12133_1_gram156_rightRows.map Grid.ofRows
private theorem box12133_1_gram156_right_eq : splitChild? row12133Orientation.signs box12133_1_gram156_run0 0 0 1 8 (42613968773595) true = box12133_1_gram156_right := by decide +kernel

private def box12133_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram156_left.bind (run row12133Orientation.signs 30 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b084b183ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_1_gram157_run0 : Option (Grid 12) := box12133_1_gram157_run0Rows.map Grid.ofRows
private theorem box12133_1_gram157_run0_eq : (box12133_1_gram156_left.bind (run row12133Orientation.signs 30 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b084b183ba81b7814381a081708140818671a84180418731)) = box12133_1_gram157_run0 := by decide +kernel

private theorem box12133_1_gram157_run : box12133_1_gram156_left.bind (run row12133Orientation.signs 30 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b084b183ba81b7814381a081708140818671a84180418731) = box12133_1_gram157_run0 :=
  box12133_1_gram157_run0_eq

def box12133_1_gram157 : Tree 12 := .close 30 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b084b183ba81b7814381a081708140818671a84180418731
private theorem box12133_1_gram157_checked : box12133_1_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram156_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram157_run (by decide +kernel)

private def box12133_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram156_right.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba85a2856084b580824064206084867142a0ba40a840642050a9a041904143104210b198b0849084ba8143814081a84187318031))).map Grid.toRows)
private def box12133_1_gram158_run0 : Option (Grid 12) := box12133_1_gram158_run0Rows.map Grid.ofRows
private theorem box12133_1_gram158_run0_eq : (box12133_1_gram156_right.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba85a2856084b580824064206084867142a0ba40a840642050a9a041904143104210b198b0849084ba8143814081a84187318031)) = box12133_1_gram158_run0 := by decide +kernel

private theorem box12133_1_gram158_run : box12133_1_gram156_right.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba85a2856084b580824064206084867142a0ba40a840642050a9a041904143104210b198b0849084ba8143814081a84187318031) = box12133_1_gram158_run0 :=
  box12133_1_gram158_run0_eq

def box12133_1_gram158 : Tree 12 := .close 29 0x40b3b062b2a1ba85a2856084b580824064206084867142a0ba40a840642050a9a041904143104210b198b0849084ba8143814081a84187318031
private theorem box12133_1_gram158_checked : box12133_1_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram156_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram158_run (by decide +kernel)

def box12133_1_gram156 : Tree 12 := .split 2 0xa940a041 1 8 (42613968773595) box12133_1_gram157 box12133_1_gram158
private theorem box12133_1_gram156_checked : box12133_1_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram155_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram156_run box12133_1_gram156_left_eq box12133_1_gram156_right_eq box12133_1_gram157_checked box12133_1_gram158_checked

private def box12133_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram155_right.bind (run row12133Orientation.signs 6 0x5490a9405098904191a4a041))).map Grid.toRows)
private def box12133_1_gram159_run0 : Option (Grid 12) := box12133_1_gram159_run0Rows.map Grid.ofRows
private theorem box12133_1_gram159_run0_eq : (box12133_1_gram155_right.bind (run row12133Orientation.signs 6 0x5490a9405098904191a4a041)) = box12133_1_gram159_run0 := by decide +kernel

private theorem box12133_1_gram159_run : box12133_1_gram155_right.bind (run row12133Orientation.signs 6 0x5490a9405098904191a4a041) = box12133_1_gram159_run0 :=
  box12133_1_gram159_run0_eq

private def box12133_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram159_run0 0 0 1 8 (42613968773595) false).map Grid.toRows)
private def box12133_1_gram159_left : Option (Grid 12) := box12133_1_gram159_leftRows.map Grid.ofRows
private theorem box12133_1_gram159_left_eq : splitChild? row12133Orientation.signs box12133_1_gram159_run0 0 0 1 8 (42613968773595) false = box12133_1_gram159_left := by decide +kernel

private def box12133_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram159_run0 0 0 1 8 (42613968773595) true).map Grid.toRows)
private def box12133_1_gram159_right : Option (Grid 12) := box12133_1_gram159_rightRows.map Grid.ofRows
private theorem box12133_1_gram159_right_eq : splitChild? row12133Orientation.signs box12133_1_gram159_run0 0 0 1 8 (42613968773595) true = box12133_1_gram159_right := by decide +kernel

private def box12133_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram159_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba85b08490846084408190418431b580a940a84064204310421050a9b0849084b183ba81a08140818671a84180418731))).map Grid.toRows)
private def box12133_1_gram160_run0 : Option (Grid 12) := box12133_1_gram160_run0Rows.map Grid.ofRows
private theorem box12133_1_gram160_run0_eq : (box12133_1_gram159_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba85b08490846084408190418431b580a940a84064204310421050a9b0849084b183ba81a08140818671a84180418731)) = box12133_1_gram160_run0 := by decide +kernel

private def box12133_1_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram160_run0.bind (run row12133Orientation.signs 1 0xb062))).map Grid.toRows)
private def box12133_1_gram160_run32 : Option (Grid 12) := box12133_1_gram160_run32Rows.map Grid.ofRows
private theorem box12133_1_gram160_run32_eq : (box12133_1_gram160_run0.bind (run row12133Orientation.signs 1 0xb062)) = box12133_1_gram160_run32 := by decide +kernel

private theorem box12133_1_gram160_run : box12133_1_gram159_left.bind (run row12133Orientation.signs 33 0xb0626052b2a1a250ba4050a9b4985098a095ba85b08490846084408190418431b580a940a84064204310421050a9b0849084b183ba81a08140818671a84180418731) = box12133_1_gram160_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb0626052b2a1a250ba4050a9b4985098a095ba85b08490846084408190418431b580a940a84064204310421050a9b0849084b183ba81a08140818671a84180418731 box12133_1_gram160_run0_eq (box12133_1_gram160_run32_eq)

def box12133_1_gram160 : Tree 12 := .close 33 0xb0626052b2a1a250ba4050a9b4985098a095ba85b08490846084408190418431b580a940a84064204310421050a9b0849084b183ba81a08140818671a84180418731
private theorem box12133_1_gram160_checked : box12133_1_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram159_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram160_run (by decide +kernel)

private def box12133_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram159_right.bind (run row12133Orientation.signs 32 0x321032ba21ba21a992b882a5ba85a28592a4b243ba81b580a940a8408240324050a942a5a09550a4a341a0415490a94043104210b198509850a4b08490844381908140818031))).map Grid.toRows)
private def box12133_1_gram161_run0 : Option (Grid 12) := box12133_1_gram161_run0Rows.map Grid.ofRows
private theorem box12133_1_gram161_run0_eq : (box12133_1_gram159_right.bind (run row12133Orientation.signs 32 0x321032ba21ba21a992b882a5ba85a28592a4b243ba81b580a940a8408240324050a942a5a09550a4a341a0415490a94043104210b198509850a4b08490844381908140818031)) = box12133_1_gram161_run0 := by decide +kernel

private def box12133_1_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram161_run0.bind (run row12133Orientation.signs 3 0x321032ba21ba))).map Grid.toRows)
private def box12133_1_gram161_run32 : Option (Grid 12) := box12133_1_gram161_run32Rows.map Grid.ofRows
private theorem box12133_1_gram161_run32_eq : (box12133_1_gram161_run0.bind (run row12133Orientation.signs 3 0x321032ba21ba)) = box12133_1_gram161_run32 := by decide +kernel

private theorem box12133_1_gram161_run : box12133_1_gram159_right.bind (run row12133Orientation.signs 35 0x321032ba21ba21a992b882a5ba85a28592a4b243ba81b580a940a8408240324050a942a5a09550a4a341a0415490a94043104210b198509850a4b08490844381908140818031) = box12133_1_gram161_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x321032ba21ba21a992b882a5ba85a28592a4b243ba81b580a940a8408240324050a942a5a09550a4a341a0415490a94043104210b198509850a4b08490844381908140818031 box12133_1_gram161_run0_eq (box12133_1_gram161_run32_eq)

def box12133_1_gram161 : Tree 12 := .close 35 0x321032ba21ba21a992b882a5ba85a28592a4b243ba81b580a940a8408240324050a942a5a09550a4a341a0415490a94043104210b198509850a4b08490844381908140818031
private theorem box12133_1_gram161_checked : box12133_1_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram159_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram161_run (by decide +kernel)

def box12133_1_gram159 : Tree 12 := .split 6 0x5490a9405098904191a4a041 1 8 (42613968773595) box12133_1_gram160 box12133_1_gram161
private theorem box12133_1_gram159_checked : box12133_1_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram155_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram159_run box12133_1_gram159_left_eq box12133_1_gram159_right_eq box12133_1_gram160_checked box12133_1_gram161_checked

def box12133_1_gram155 : Tree 12 := .split 6 0x9041b498a98490844081a841 1 10 (133334497181351) box12133_1_gram156 box12133_1_gram159
private theorem box12133_1_gram155_checked : box12133_1_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram154_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram155_run box12133_1_gram155_left_eq box12133_1_gram155_right_eq box12133_1_gram156_checked box12133_1_gram159_checked

private def box12133_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram154_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081))).map Grid.toRows)
private def box12133_1_gram162_run0 : Option (Grid 12) := box12133_1_gram162_run0Rows.map Grid.ofRows
private theorem box12133_1_gram162_run0_eq : (box12133_1_gram154_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081)) = box12133_1_gram162_run0 := by decide +kernel

private theorem box12133_1_gram162_run : box12133_1_gram154_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081) = box12133_1_gram162_run0 :=
  box12133_1_gram162_run0_eq

def box12133_1_gram162 : Tree 12 := .close 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081
private theorem box12133_1_gram162_checked : box12133_1_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram162_run (by decide +kernel)

def box12133_1_gram154 : Tree 12 := .split 3 0xb18361838731 4 8 (54160013638720) box12133_1_gram155 box12133_1_gram162
private theorem box12133_1_gram154_checked : box12133_1_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram153_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram154_run box12133_1_gram154_left_eq box12133_1_gram154_right_eq box12133_1_gram155_checked box12133_1_gram162_checked

private def box12133_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram153_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_1_gram163_run0 : Option (Grid 12) := box12133_1_gram163_run0Rows.map Grid.ofRows
private theorem box12133_1_gram163_run0_eq : (box12133_1_gram153_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_1_gram163_run0 := by decide +kernel

private theorem box12133_1_gram163_run : box12133_1_gram153_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_1_gram163_run0 :=
  box12133_1_gram163_run0_eq

private def box12133_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram163_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram163_left : Option (Grid 12) := box12133_1_gram163_leftRows.map Grid.ofRows
private theorem box12133_1_gram163_left_eq : splitChild? row12133Orientation.signs box12133_1_gram163_run0 0 0 4 8 (54160013638720) false = box12133_1_gram163_left := by decide +kernel

private def box12133_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram163_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram163_right : Option (Grid 12) := box12133_1_gram163_rightRows.map Grid.ofRows
private theorem box12133_1_gram163_right_eq : splitChild? row12133Orientation.signs box12133_1_gram163_run0 0 0 4 8 (54160013638720) true = box12133_1_gram163_right := by decide +kernel

private def box12133_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram163_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_1_gram164_run0 : Option (Grid 12) := box12133_1_gram164_run0Rows.map Grid.ofRows
private theorem box12133_1_gram164_run0_eq : (box12133_1_gram163_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_1_gram164_run0 := by decide +kernel

private theorem box12133_1_gram164_run : box12133_1_gram163_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_1_gram164_run0 :=
  box12133_1_gram164_run0_eq

private def box12133_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram164_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram164_left : Option (Grid 12) := box12133_1_gram164_leftRows.map Grid.ofRows
private theorem box12133_1_gram164_left_eq : splitChild? row12133Orientation.signs box12133_1_gram164_run0 0 0 1 10 (133334497181351) false = box12133_1_gram164_left := by decide +kernel

private def box12133_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram164_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram164_right : Option (Grid 12) := box12133_1_gram164_rightRows.map Grid.ofRows
private theorem box12133_1_gram164_right_eq : splitChild? row12133Orientation.signs box12133_1_gram164_run0 0 0 1 10 (133334497181351) true = box12133_1_gram164_right := by decide +kernel

private def box12133_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram164_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_1_gram165_run0 : Option (Grid 12) := box12133_1_gram165_run0Rows.map Grid.ofRows
private theorem box12133_1_gram165_run0_eq : (box12133_1_gram164_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_1_gram165_run0 := by decide +kernel

private theorem box12133_1_gram165_run : box12133_1_gram164_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_1_gram165_run0 :=
  box12133_1_gram165_run0_eq

private def box12133_1_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram165_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram165_left : Option (Grid 12) := box12133_1_gram165_leftRows.map Grid.ofRows
private theorem box12133_1_gram165_left_eq : splitChild? row12133Orientation.signs box12133_1_gram165_run0 0 0 1 8 (88874764824676) false = box12133_1_gram165_left := by decide +kernel

private def box12133_1_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram165_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram165_right : Option (Grid 12) := box12133_1_gram165_rightRows.map Grid.ofRows
private theorem box12133_1_gram165_right_eq : splitChild? row12133Orientation.signs box12133_1_gram165_run0 0 0 1 8 (88874764824676) true = box12133_1_gram165_right := by decide +kernel

private def box12133_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram165_left.bind (run row12133Orientation.signs 17 0x42a551a454b8b58050a9a940a0414210b198509882a5b084908490814081a8418031))).map Grid.toRows)
private def box12133_1_gram166_run0 : Option (Grid 12) := box12133_1_gram166_run0Rows.map Grid.ofRows
private theorem box12133_1_gram166_run0_eq : (box12133_1_gram165_left.bind (run row12133Orientation.signs 17 0x42a551a454b8b58050a9a940a0414210b198509882a5b084908490814081a8418031)) = box12133_1_gram166_run0 := by decide +kernel

private theorem box12133_1_gram166_run : box12133_1_gram165_left.bind (run row12133Orientation.signs 17 0x42a551a454b8b58050a9a940a0414210b198509882a5b084908490814081a8418031) = box12133_1_gram166_run0 :=
  box12133_1_gram166_run0_eq

private def box12133_1_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram166_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram166_left : Option (Grid 12) := box12133_1_gram166_leftRows.map Grid.ofRows
private theorem box12133_1_gram166_left_eq : splitChild? row12133Orientation.signs box12133_1_gram166_run0 0 0 4 8 (34420373934180) false = box12133_1_gram166_left := by decide +kernel

private def box12133_1_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram166_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram166_right : Option (Grid 12) := box12133_1_gram166_rightRows.map Grid.ofRows
private theorem box12133_1_gram166_right_eq : splitChild? row12133Orientation.signs box12133_1_gram166_run0 0 0 4 8 (34420373934180) true = box12133_1_gram166_right := by decide +kernel

private def box12133_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram166_left.bind (run row12133Orientation.signs 26 0xb052b580b24050a942a5a095b084b052b2a142a0b580a94054b8b498b198a095ba85a285a9849184b0849084ba81a841a8408240))).map Grid.toRows)
private def box12133_1_gram167_run0 : Option (Grid 12) := box12133_1_gram167_run0Rows.map Grid.ofRows
private theorem box12133_1_gram167_run0_eq : (box12133_1_gram166_left.bind (run row12133Orientation.signs 26 0xb052b580b24050a942a5a095b084b052b2a142a0b580a94054b8b498b198a095ba85a285a9849184b0849084ba81a841a8408240)) = box12133_1_gram167_run0 := by decide +kernel

private theorem box12133_1_gram167_run : box12133_1_gram166_left.bind (run row12133Orientation.signs 26 0xb052b580b24050a942a5a095b084b052b2a142a0b580a94054b8b498b198a095ba85a285a9849184b0849084ba81a841a8408240) = box12133_1_gram167_run0 :=
  box12133_1_gram167_run0_eq

def box12133_1_gram167 : Tree 12 := .close 26 0xb052b580b24050a942a5a095b084b052b2a142a0b580a94054b8b498b198a095ba85a285a9849184b0849084ba81a841a8408240
private theorem box12133_1_gram167_checked : box12133_1_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram167_run (by decide +kernel)

private def box12133_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram166_right.bind (run row12133Orientation.signs 15 0xb052b2a1b58151a950a9b198b0985098ba85a28591849084ba814081a841))).map Grid.toRows)
private def box12133_1_gram168_run0 : Option (Grid 12) := box12133_1_gram168_run0Rows.map Grid.ofRows
private theorem box12133_1_gram168_run0_eq : (box12133_1_gram166_right.bind (run row12133Orientation.signs 15 0xb052b2a1b58151a950a9b198b0985098ba85a28591849084ba814081a841)) = box12133_1_gram168_run0 := by decide +kernel

private theorem box12133_1_gram168_run : box12133_1_gram166_right.bind (run row12133Orientation.signs 15 0xb052b2a1b58151a950a9b198b0985098ba85a28591849084ba814081a841) = box12133_1_gram168_run0 :=
  box12133_1_gram168_run0_eq

def box12133_1_gram168 : Tree 12 := .close 15 0xb052b2a1b58151a950a9b198b0985098ba85a28591849084ba814081a841
private theorem box12133_1_gram168_checked : box12133_1_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram168_run (by decide +kernel)

def box12133_1_gram166 : Tree 12 := .split 17 0x42a551a454b8b58050a9a940a0414210b198509882a5b084908490814081a8418031 4 8 (34420373934180) box12133_1_gram167 box12133_1_gram168
private theorem box12133_1_gram166_checked : box12133_1_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram166_run box12133_1_gram166_left_eq box12133_1_gram166_right_eq box12133_1_gram167_checked box12133_1_gram168_checked

private def box12133_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram165_right.bind (run row12133Orientation.signs 13 0xba8551a4a0415490b580b198b0985098908490814081a8418031))).map Grid.toRows)
private def box12133_1_gram169_run0 : Option (Grid 12) := box12133_1_gram169_run0Rows.map Grid.ofRows
private theorem box12133_1_gram169_run0_eq : (box12133_1_gram165_right.bind (run row12133Orientation.signs 13 0xba8551a4a0415490b580b198b0985098908490814081a8418031)) = box12133_1_gram169_run0 := by decide +kernel

private theorem box12133_1_gram169_run : box12133_1_gram165_right.bind (run row12133Orientation.signs 13 0xba8551a4a0415490b580b198b0985098908490814081a8418031) = box12133_1_gram169_run0 :=
  box12133_1_gram169_run0_eq

private def box12133_1_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram169_run0 0 0 4 8 (34420373934180) false).map Grid.toRows)
private def box12133_1_gram169_left : Option (Grid 12) := box12133_1_gram169_leftRows.map Grid.ofRows
private theorem box12133_1_gram169_left_eq : splitChild? row12133Orientation.signs box12133_1_gram169_run0 0 0 4 8 (34420373934180) false = box12133_1_gram169_left := by decide +kernel

private def box12133_1_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram169_run0 0 0 4 8 (34420373934180) true).map Grid.toRows)
private def box12133_1_gram169_right : Option (Grid 12) := box12133_1_gram169_rightRows.map Grid.ofRows
private theorem box12133_1_gram169_right_eq : splitChild? row12133Orientation.signs box12133_1_gram169_run0 0 0 4 8 (34420373934180) true = box12133_1_gram169_right := by decide +kernel

private def box12133_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram169_left.bind (run row12133Orientation.signs 10 0x108551a454b8b5a151b8b498b1989184ba81a841))).map Grid.toRows)
private def box12133_1_gram170_run0 : Option (Grid 12) := box12133_1_gram170_run0Rows.map Grid.ofRows
private theorem box12133_1_gram170_run0_eq : (box12133_1_gram169_left.bind (run row12133Orientation.signs 10 0x108551a454b8b5a151b8b498b1989184ba81a841)) = box12133_1_gram170_run0 := by decide +kernel

private theorem box12133_1_gram170_run : box12133_1_gram169_left.bind (run row12133Orientation.signs 10 0x108551a454b8b5a151b8b498b1989184ba81a841) = box12133_1_gram170_run0 :=
  box12133_1_gram170_run0_eq

def box12133_1_gram170 : Tree 12 := .close 10 0x108551a454b8b5a151b8b498b1989184ba81a841
private theorem box12133_1_gram170_checked : box12133_1_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram169_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram170_run (by decide +kernel)

private def box12133_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram169_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840))).map Grid.toRows)
private def box12133_1_gram171_run0 : Option (Grid 12) := box12133_1_gram171_run0Rows.map Grid.ofRows
private theorem box12133_1_gram171_run0_eq : (box12133_1_gram169_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840)) = box12133_1_gram171_run0 := by decide +kernel

private theorem box12133_1_gram171_run : box12133_1_gram169_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840) = box12133_1_gram171_run0 :=
  box12133_1_gram171_run0_eq

def box12133_1_gram171 : Tree 12 := .close 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840
private theorem box12133_1_gram171_checked : box12133_1_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram169_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram171_run (by decide +kernel)

def box12133_1_gram169 : Tree 12 := .split 13 0xba8551a4a0415490b580b198b0985098908490814081a8418031 4 8 (34420373934180) box12133_1_gram170 box12133_1_gram171
private theorem box12133_1_gram169_checked : box12133_1_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram165_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram169_run box12133_1_gram169_left_eq box12133_1_gram169_right_eq box12133_1_gram170_checked box12133_1_gram171_checked

def box12133_1_gram165 : Tree 12 := .split 1 0xa941 1 8 (88874764824676) box12133_1_gram166 box12133_1_gram169
private theorem box12133_1_gram165_checked : box12133_1_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram164_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram165_run box12133_1_gram165_left_eq box12133_1_gram165_right_eq box12133_1_gram166_checked box12133_1_gram169_checked

private def box12133_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram164_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_1_gram172_run0 : Option (Grid 12) := box12133_1_gram172_run0Rows.map Grid.ofRows
private theorem box12133_1_gram172_run0_eq : (box12133_1_gram164_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_1_gram172_run0 := by decide +kernel

private theorem box12133_1_gram172_run : box12133_1_gram164_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_1_gram172_run0 :=
  box12133_1_gram172_run0_eq

private def box12133_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram172_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram172_left : Option (Grid 12) := box12133_1_gram172_leftRows.map Grid.ofRows
private theorem box12133_1_gram172_left_eq : splitChild? row12133Orientation.signs box12133_1_gram172_run0 0 0 1 8 (88874764824676) false = box12133_1_gram172_left := by decide +kernel

private def box12133_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram172_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram172_right : Option (Grid 12) := box12133_1_gram172_rightRows.map Grid.ofRows
private theorem box12133_1_gram172_right_eq : splitChild? row12133Orientation.signs box12133_1_gram172_run0 0 0 1 8 (88874764824676) true = box12133_1_gram172_right := by decide +kernel

private def box12133_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram172_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031))).map Grid.toRows)
private def box12133_1_gram173_run0 : Option (Grid 12) := box12133_1_gram173_run0Rows.map Grid.ofRows
private theorem box12133_1_gram173_run0_eq : (box12133_1_gram172_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031)) = box12133_1_gram173_run0 := by decide +kernel

private theorem box12133_1_gram173_run : box12133_1_gram172_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031) = box12133_1_gram173_run0 :=
  box12133_1_gram173_run0_eq

def box12133_1_gram173 : Tree 12 := .close 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031
private theorem box12133_1_gram173_checked : box12133_1_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram172_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram173_run (by decide +kernel)

private def box12133_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram172_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031))).map Grid.toRows)
private def box12133_1_gram174_run0 : Option (Grid 12) := box12133_1_gram174_run0Rows.map Grid.ofRows
private theorem box12133_1_gram174_run0_eq : (box12133_1_gram172_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031)) = box12133_1_gram174_run0 := by decide +kernel

private theorem box12133_1_gram174_run : box12133_1_gram172_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031) = box12133_1_gram174_run0 :=
  box12133_1_gram174_run0_eq

def box12133_1_gram174 : Tree 12 := .close 6 0x108551a45480509890818031
private theorem box12133_1_gram174_checked : box12133_1_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram174_run (by decide +kernel)

def box12133_1_gram172 : Tree 12 := .split 1 0x91a4 1 8 (88874764824676) box12133_1_gram173 box12133_1_gram174
private theorem box12133_1_gram172_checked : box12133_1_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram164_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram172_run box12133_1_gram172_left_eq box12133_1_gram172_right_eq box12133_1_gram173_checked box12133_1_gram174_checked

def box12133_1_gram164 : Tree 12 := .split 2 0xb4989184 1 10 (133334497181351) box12133_1_gram165 box12133_1_gram172
private theorem box12133_1_gram164_checked : box12133_1_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram163_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram164_run box12133_1_gram164_left_eq box12133_1_gram164_right_eq box12133_1_gram165_checked box12133_1_gram172_checked

private def box12133_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram163_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841))).map Grid.toRows)
private def box12133_1_gram175_run0 : Option (Grid 12) := box12133_1_gram175_run0Rows.map Grid.ofRows
private theorem box12133_1_gram175_run0_eq : (box12133_1_gram163_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841)) = box12133_1_gram175_run0 := by decide +kernel

private theorem box12133_1_gram175_run : box12133_1_gram163_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841) = box12133_1_gram175_run0 :=
  box12133_1_gram175_run0_eq

private def box12133_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram175_run0 0 0 1 10 (133334497181351) false).map Grid.toRows)
private def box12133_1_gram175_left : Option (Grid 12) := box12133_1_gram175_leftRows.map Grid.ofRows
private theorem box12133_1_gram175_left_eq : splitChild? row12133Orientation.signs box12133_1_gram175_run0 0 0 1 10 (133334497181351) false = box12133_1_gram175_left := by decide +kernel

private def box12133_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram175_run0 0 0 1 10 (133334497181351) true).map Grid.toRows)
private def box12133_1_gram175_right : Option (Grid 12) := box12133_1_gram175_rightRows.map Grid.ofRows
private theorem box12133_1_gram175_right_eq : splitChild? row12133Orientation.signs box12133_1_gram175_run0 0 0 1 10 (133334497181351) true = box12133_1_gram175_right := by decide +kernel

private def box12133_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram175_left.bind (run row12133Orientation.signs 8 0xba41ba81b1a4ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_1_gram176_run0 : Option (Grid 12) := box12133_1_gram176_run0Rows.map Grid.ofRows
private theorem box12133_1_gram176_run0_eq : (box12133_1_gram175_left.bind (run row12133Orientation.signs 8 0xba41ba81b1a4ba85ba81a941a841a041)) = box12133_1_gram176_run0 := by decide +kernel

private theorem box12133_1_gram176_run : box12133_1_gram175_left.bind (run row12133Orientation.signs 8 0xba41ba81b1a4ba85ba81a941a841a041) = box12133_1_gram176_run0 :=
  box12133_1_gram176_run0_eq

private def box12133_1_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram176_run0 0 0 1 8 (88874764824676) false).map Grid.toRows)
private def box12133_1_gram176_left : Option (Grid 12) := box12133_1_gram176_leftRows.map Grid.ofRows
private theorem box12133_1_gram176_left_eq : splitChild? row12133Orientation.signs box12133_1_gram176_run0 0 0 1 8 (88874764824676) false = box12133_1_gram176_left := by decide +kernel

private def box12133_1_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram176_run0 0 0 1 8 (88874764824676) true).map Grid.toRows)
private def box12133_1_gram176_right : Option (Grid 12) := box12133_1_gram176_rightRows.map Grid.ofRows
private theorem box12133_1_gram176_right_eq : splitChild? row12133Orientation.signs box12133_1_gram176_run0 0 0 1 8 (88874764824676) true = box12133_1_gram176_right := by decide +kernel

private def box12133_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram176_left.bind (run row12133Orientation.signs 15 0x90a5a085908550945084905454a0a940a8405098a0b49084a08140818031))).map Grid.toRows)
private def box12133_1_gram177_run0 : Option (Grid 12) := box12133_1_gram177_run0Rows.map Grid.ofRows
private theorem box12133_1_gram177_run0_eq : (box12133_1_gram176_left.bind (run row12133Orientation.signs 15 0x90a5a085908550945084905454a0a940a8405098a0b49084a08140818031)) = box12133_1_gram177_run0 := by decide +kernel

private theorem box12133_1_gram177_run : box12133_1_gram176_left.bind (run row12133Orientation.signs 15 0x90a5a085908550945084905454a0a940a8405098a0b49084a08140818031) = box12133_1_gram177_run0 :=
  box12133_1_gram177_run0_eq

def box12133_1_gram177 : Tree 12 := .close 15 0x90a5a085908550945084905454a0a940a8405098a0b49084a08140818031
private theorem box12133_1_gram177_checked : box12133_1_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram176_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram177_run (by decide +kernel)

private def box12133_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram176_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1ba81a25121b021a0a84051b8ba85a085b1a451a4b243b052b5a14250ba40a840421054b8b19851985098ba859184b0849084b58143814081a8418031))).map Grid.toRows)
private def box12133_1_gram178_run0 : Option (Grid 12) := box12133_1_gram178_run0Rows.map Grid.ofRows
private theorem box12133_1_gram178_run0_eq : (box12133_1_gram176_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1ba81a25121b021a0a84051b8ba85a085b1a451a4b243b052b5a14250ba40a840421054b8b19851985098ba859184b0849084b58143814081a8418031)) = box12133_1_gram178_run0 := by decide +kernel

private theorem box12133_1_gram178_run : box12133_1_gram176_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1ba81a25121b021a0a84051b8ba85a085b1a451a4b243b052b5a14250ba40a840421054b8b19851985098ba859184b0849084b58143814081a8418031) = box12133_1_gram178_run0 :=
  box12133_1_gram178_run0_eq

def box12133_1_gram178 : Tree 12 := .close 32 0xa2b1b2a1ba81a25121b021a0a84051b8ba85a085b1a451a4b243b052b5a14250ba40a840421054b8b19851985098ba859184b0849084b58143814081a8418031
private theorem box12133_1_gram178_checked : box12133_1_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram176_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram178_run (by decide +kernel)

def box12133_1_gram176 : Tree 12 := .split 8 0xba41ba81b1a4ba85ba81a941a841a041 1 8 (88874764824676) box12133_1_gram177 box12133_1_gram178
private theorem box12133_1_gram176_checked : box12133_1_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram175_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram176_run box12133_1_gram176_left_eq box12133_1_gram176_right_eq box12133_1_gram177_checked box12133_1_gram178_checked

private def box12133_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram175_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81))).map Grid.toRows)
private def box12133_1_gram179_run0 : Option (Grid 12) := box12133_1_gram179_run0Rows.map Grid.ofRows
private theorem box12133_1_gram179_run0_eq : (box12133_1_gram175_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81)) = box12133_1_gram179_run0 := by decide +kernel

private theorem box12133_1_gram179_run : box12133_1_gram175_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81) = box12133_1_gram179_run0 :=
  box12133_1_gram179_run0_eq

def box12133_1_gram179 : Tree 12 := .close 8 0x108551a454b8b598b581b1a451a4ba81
private theorem box12133_1_gram179_checked : box12133_1_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram175_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram179_run (by decide +kernel)

def box12133_1_gram175 : Tree 12 := .split 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841 1 10 (133334497181351) box12133_1_gram176 box12133_1_gram179
private theorem box12133_1_gram175_checked : box12133_1_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram163_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram175_run box12133_1_gram175_left_eq box12133_1_gram175_right_eq box12133_1_gram176_checked box12133_1_gram179_checked

def box12133_1_gram163 : Tree 12 := .split 3 0x904140818031 4 8 (54160013638720) box12133_1_gram164 box12133_1_gram175
private theorem box12133_1_gram163_checked : box12133_1_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram153_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram163_run box12133_1_gram163_left_eq box12133_1_gram163_right_eq box12133_1_gram164_checked box12133_1_gram175_checked

def box12133_1_gram153 : Tree 12 := .split 0 0x0 1 8 (65744366799136) box12133_1_gram154 box12133_1_gram163
private theorem box12133_1_gram153_checked : box12133_1_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram152_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram153_run box12133_1_gram153_left_eq box12133_1_gram153_right_eq box12133_1_gram154_checked box12133_1_gram163_checked

private def box12133_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram152_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_1_gram180_run0 : Option (Grid 12) := box12133_1_gram180_run0Rows.map Grid.ofRows
private theorem box12133_1_gram180_run0_eq : (box12133_1_gram152_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_1_gram180_run0 := by decide +kernel

private theorem box12133_1_gram180_run : box12133_1_gram152_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_1_gram180_run0 :=
  box12133_1_gram180_run0_eq

private def box12133_1_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram180_run0 0 0 1 8 (65744366799136) false).map Grid.toRows)
private def box12133_1_gram180_left : Option (Grid 12) := box12133_1_gram180_leftRows.map Grid.ofRows
private theorem box12133_1_gram180_left_eq : splitChild? row12133Orientation.signs box12133_1_gram180_run0 0 0 1 8 (65744366799136) false = box12133_1_gram180_left := by decide +kernel

private def box12133_1_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram180_run0 0 0 1 8 (65744366799136) true).map Grid.toRows)
private def box12133_1_gram180_right : Option (Grid 12) := box12133_1_gram180_rightRows.map Grid.ofRows
private theorem box12133_1_gram180_right_eq : splitChild? row12133Orientation.signs box12133_1_gram180_run0 0 0 1 8 (65744366799136) true = box12133_1_gram180_right := by decide +kernel

private def box12133_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram180_left.bind (run row12133Orientation.signs 4 0x91a4431043814081))).map Grid.toRows)
private def box12133_1_gram181_run0 : Option (Grid 12) := box12133_1_gram181_run0Rows.map Grid.ofRows
private theorem box12133_1_gram181_run0_eq : (box12133_1_gram180_left.bind (run row12133Orientation.signs 4 0x91a4431043814081)) = box12133_1_gram181_run0 := by decide +kernel

private theorem box12133_1_gram181_run : box12133_1_gram180_left.bind (run row12133Orientation.signs 4 0x91a4431043814081) = box12133_1_gram181_run0 :=
  box12133_1_gram181_run0_eq

private def box12133_1_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram181_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram181_left : Option (Grid 12) := box12133_1_gram181_leftRows.map Grid.ofRows
private theorem box12133_1_gram181_left_eq : splitChild? row12133Orientation.signs box12133_1_gram181_run0 0 0 4 8 (54160013638720) false = box12133_1_gram181_left := by decide +kernel

private def box12133_1_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram181_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram181_right : Option (Grid 12) := box12133_1_gram181_rightRows.map Grid.ofRows
private theorem box12133_1_gram181_right_eq : splitChild? row12133Orientation.signs box12133_1_gram181_run0 0 0 4 8 (54160013638720) true = box12133_1_gram181_right := by decide +kernel

private def box12133_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram181_left.bind (run row12133Orientation.signs 21 0xa095908590a450a45490a950a9405098908550a4a043904154904310509891a490a4a98490844081a841))).map Grid.toRows)
private def box12133_1_gram182_run0 : Option (Grid 12) := box12133_1_gram182_run0Rows.map Grid.ofRows
private theorem box12133_1_gram182_run0_eq : (box12133_1_gram181_left.bind (run row12133Orientation.signs 21 0xa095908590a450a45490a950a9405098908550a4a043904154904310509891a490a4a98490844081a841)) = box12133_1_gram182_run0 := by decide +kernel

private theorem box12133_1_gram182_run : box12133_1_gram181_left.bind (run row12133Orientation.signs 21 0xa095908590a450a45490a950a9405098908550a4a043904154904310509891a490a4a98490844081a841) = box12133_1_gram182_run0 :=
  box12133_1_gram182_run0_eq

def box12133_1_gram182 : Tree 12 := .close 21 0xa095908590a450a45490a950a9405098908550a4a043904154904310509891a490a4a98490844081a841
private theorem box12133_1_gram182_checked : box12133_1_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram181_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram182_run (by decide +kernel)

private def box12133_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram181_right.bind (run row12133Orientation.signs 14 0x4095908550a4403154a05480431050989084a0434381408190418041))).map Grid.toRows)
private def box12133_1_gram183_run0 : Option (Grid 12) := box12133_1_gram183_run0Rows.map Grid.ofRows
private theorem box12133_1_gram183_run0_eq : (box12133_1_gram181_right.bind (run row12133Orientation.signs 14 0x4095908550a4403154a05480431050989084a0434381408190418041)) = box12133_1_gram183_run0 := by decide +kernel

private theorem box12133_1_gram183_run : box12133_1_gram181_right.bind (run row12133Orientation.signs 14 0x4095908550a4403154a05480431050989084a0434381408190418041) = box12133_1_gram183_run0 :=
  box12133_1_gram183_run0_eq

def box12133_1_gram183 : Tree 12 := .close 14 0x4095908550a4403154a05480431050989084a0434381408190418041
private theorem box12133_1_gram183_checked : box12133_1_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram181_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram183_run (by decide +kernel)

def box12133_1_gram181 : Tree 12 := .split 4 0x91a4431043814081 4 8 (54160013638720) box12133_1_gram182 box12133_1_gram183
private theorem box12133_1_gram181_checked : box12133_1_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram180_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram181_run box12133_1_gram181_left_eq box12133_1_gram181_right_eq box12133_1_gram182_checked box12133_1_gram183_checked

private def box12133_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram180_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031))).map Grid.toRows)
private def box12133_1_gram184_run0 : Option (Grid 12) := box12133_1_gram184_run0Rows.map Grid.ofRows
private theorem box12133_1_gram184_run0_eq : (box12133_1_gram180_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031)) = box12133_1_gram184_run0 := by decide +kernel

private theorem box12133_1_gram184_run : box12133_1_gram180_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031) = box12133_1_gram184_run0 :=
  box12133_1_gram184_run0_eq

private def box12133_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram184_run0 0 0 4 8 (54160013638720) false).map Grid.toRows)
private def box12133_1_gram184_left : Option (Grid 12) := box12133_1_gram184_leftRows.map Grid.ofRows
private theorem box12133_1_gram184_left_eq : splitChild? row12133Orientation.signs box12133_1_gram184_run0 0 0 4 8 (54160013638720) false = box12133_1_gram184_left := by decide +kernel

private def box12133_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram184_run0 0 0 4 8 (54160013638720) true).map Grid.toRows)
private def box12133_1_gram184_right : Option (Grid 12) := box12133_1_gram184_rightRows.map Grid.ofRows
private theorem box12133_1_gram184_right_eq : splitChild? row12133Orientation.signs box12133_1_gram184_run0 0 0 4 8 (54160013638720) true = box12133_1_gram184_right := by decide +kernel

private def box12133_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram184_left.bind (run row12133Orientation.signs 32 0xa095908550a4a051a94195b854b851985098918551a450a454a1b5819081a05154b8509891a451a4b5819081a94154b851a454a1b5815490b1985198509891a451a49081a9415490b498509891a4918490849081a941))).map Grid.toRows)
private def box12133_1_gram185_run0 : Option (Grid 12) := box12133_1_gram185_run0Rows.map Grid.ofRows
private theorem box12133_1_gram185_run0_eq : (box12133_1_gram184_left.bind (run row12133Orientation.signs 32 0xa095908550a4a051a94195b854b851985098918551a450a454a1b5819081a05154b8509891a451a4b5819081a94154b851a454a1b5815490b1985198509891a451a49081a9415490b498509891a4918490849081a941)) = box12133_1_gram185_run0 := by decide +kernel

private def box12133_1_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram185_run0.bind (run row12133Orientation.signs 11 0xa095908550a4a051a94195b854b851985098918551a4))).map Grid.toRows)
private def box12133_1_gram185_run32 : Option (Grid 12) := box12133_1_gram185_run32Rows.map Grid.ofRows
private theorem box12133_1_gram185_run32_eq : (box12133_1_gram185_run0.bind (run row12133Orientation.signs 11 0xa095908550a4a051a94195b854b851985098918551a4)) = box12133_1_gram185_run32 := by decide +kernel

private theorem box12133_1_gram185_run : box12133_1_gram184_left.bind (run row12133Orientation.signs 43 0xa095908550a4a051a94195b854b851985098918551a450a454a1b5819081a05154b8509891a451a4b5819081a94154b851a454a1b5815490b1985198509891a451a49081a9415490b498509891a4918490849081a941) = box12133_1_gram185_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xa095908550a4a051a94195b854b851985098918551a450a454a1b5819081a05154b8509891a451a4b5819081a94154b851a454a1b5815490b1985198509891a451a49081a9415490b498509891a4918490849081a941 box12133_1_gram185_run0_eq (box12133_1_gram185_run32_eq)

def box12133_1_gram185 : Tree 12 := .close 43 0xa095908550a4a051a94195b854b851985098918551a450a454a1b5819081a05154b8509891a451a4b5819081a94154b851a454a1b5815490b1985198509891a451a49081a9415490b498509891a4918490849081a941
private theorem box12133_1_gram185_checked : box12133_1_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_1_gram185_run (by decide +kernel)

private def box12133_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram184_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841))).map Grid.toRows)
private def box12133_1_gram186_run0 : Option (Grid 12) := box12133_1_gram186_run0Rows.map Grid.ofRows
private theorem box12133_1_gram186_run0_eq : (box12133_1_gram184_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841)) = box12133_1_gram186_run0 := by decide +kernel

private theorem box12133_1_gram186_run : box12133_1_gram184_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841) = box12133_1_gram186_run0 :=
  box12133_1_gram186_run0_eq

def box12133_1_gram186 : Tree 12 := .close 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841
private theorem box12133_1_gram186_checked : box12133_1_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram186_run (by decide +kernel)

def box12133_1_gram184 : Tree 12 := .split 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031 4 8 (54160013638720) box12133_1_gram185 box12133_1_gram186
private theorem box12133_1_gram184_checked : box12133_1_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram180_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram184_run box12133_1_gram184_left_eq box12133_1_gram184_right_eq box12133_1_gram185_checked box12133_1_gram186_checked

def box12133_1_gram180 : Tree 12 := .split 1 0xa041 1 8 (65744366799136) box12133_1_gram181 box12133_1_gram184
private theorem box12133_1_gram180_checked : box12133_1_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram152_right = true :=
  Tree.checkToFrom_split_eq box12133_1_gram180_run box12133_1_gram180_left_eq box12133_1_gram180_right_eq box12133_1_gram181_checked box12133_1_gram184_checked

def box12133_1_gram152 : Tree 12 := .split 0 0x0 1 10 (157065249771694) box12133_1_gram153 box12133_1_gram180
private theorem box12133_1_gram152_checked : box12133_1_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram152_run box12133_1_gram152_left_eq box12133_1_gram152_right_eq box12133_1_gram153_checked box12133_1_gram180_checked

private def box12133_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram151_right.bind (run row12133Orientation.signs 32 0x541040a550b451a450a4a154a073b0524081703154b8b598519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_1_gram187_run0 : Option (Grid 12) := box12133_1_gram187_run0Rows.map Grid.ofRows
private theorem box12133_1_gram187_run0_eq : (box12133_1_gram151_right.bind (run row12133Orientation.signs 32 0x541040a550b451a450a4a154a073b0524081703154b8b598519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381)) = box12133_1_gram187_run0 := by decide +kernel

private def box12133_1_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram187_run0.bind (run row12133Orientation.signs 7 0x541040a550b451a450a4a154a073))).map Grid.toRows)
private def box12133_1_gram187_run32 : Option (Grid 12) := box12133_1_gram187_run32Rows.map Grid.ofRows
private theorem box12133_1_gram187_run32_eq : (box12133_1_gram187_run0.bind (run row12133Orientation.signs 7 0x541040a550b451a450a4a154a073)) = box12133_1_gram187_run32 := by decide +kernel

private theorem box12133_1_gram187_run : box12133_1_gram151_right.bind (run row12133Orientation.signs 39 0x541040a550b451a450a4a154a073b0524081703154b8b598519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381) = box12133_1_gram187_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x541040a550b451a450a4a154a073b0524081703154b8b598519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381 box12133_1_gram187_run0_eq (box12133_1_gram187_run32_eq)

def box12133_1_gram187 : Tree 12 := .close 39 0x541040a550b451a450a4a154a073b0524081703154b8b598519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381
private theorem box12133_1_gram187_checked : box12133_1_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram151_right = true :=
  Tree.checkToFrom_close_eq box12133_1_gram187_run (by decide +kernel)

def box12133_1_gram151 : Tree 12 := .split 0 0x0 4 8 (93639293047800) box12133_1_gram152 box12133_1_gram187
theorem box12133_1_gram151_checked : box12133_1_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_1_gram150_left = true :=
  Tree.checkToFrom_split_eq box12133_1_gram151_run box12133_1_gram151_left_eq box12133_1_gram151_right_eq box12133_1_gram152_checked box12133_1_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
