module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_2_gram159_run : box12133_2_gram158_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram158_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram158_left

private def box12133_2_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram158_left 0 0 4 8 (94421953301955) false).map Grid.toRows)
private def box12133_2_gram159_left : Option (Grid 12) := box12133_2_gram159_leftRows.map Grid.ofRows
private theorem box12133_2_gram159_left_eq : splitChild? row12133Orientation.signs box12133_2_gram158_left 0 0 4 8 (94421953301955) false = box12133_2_gram159_left := by decide +kernel

private def box12133_2_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram158_left 0 0 4 8 (94421953301955) true).map Grid.toRows)
private def box12133_2_gram159_right : Option (Grid 12) := box12133_2_gram159_rightRows.map Grid.ofRows
private theorem box12133_2_gram159_right_eq : splitChild? row12133Orientation.signs box12133_2_gram158_left 0 0 4 8 (94421953301955) true = box12133_2_gram159_right := by decide +kernel

private theorem box12133_2_gram160_run : box12133_2_gram159_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram159_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram159_left

private def box12133_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram159_left 0 0 1 10 (157610525625455) false).map Grid.toRows)
private def box12133_2_gram160_left : Option (Grid 12) := box12133_2_gram160_leftRows.map Grid.ofRows
private theorem box12133_2_gram160_left_eq : splitChild? row12133Orientation.signs box12133_2_gram159_left 0 0 1 10 (157610525625455) false = box12133_2_gram160_left := by decide +kernel

private def box12133_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram159_left 0 0 1 10 (157610525625455) true).map Grid.toRows)
private def box12133_2_gram160_right : Option (Grid 12) := box12133_2_gram160_rightRows.map Grid.ofRows
private theorem box12133_2_gram160_right_eq : splitChild? row12133Orientation.signs box12133_2_gram159_left 0 0 1 10 (157610525625455) true = box12133_2_gram160_right := by decide +kernel

private theorem box12133_2_gram161_run : box12133_2_gram160_left.bind (run row12133Orientation.signs 0 0x0) = box12133_2_gram160_left :=
  run_from_zero row12133Orientation.signs 0 box12133_2_gram160_left

private def box12133_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram160_left 0 0 1 8 (66588335732533) false).map Grid.toRows)
private def box12133_2_gram161_left : Option (Grid 12) := box12133_2_gram161_leftRows.map Grid.ofRows
private theorem box12133_2_gram161_left_eq : splitChild? row12133Orientation.signs box12133_2_gram160_left 0 0 1 8 (66588335732533) false = box12133_2_gram161_left := by decide +kernel

private def box12133_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram160_left 0 0 1 8 (66588335732533) true).map Grid.toRows)
private def box12133_2_gram161_right : Option (Grid 12) := box12133_2_gram161_rightRows.map Grid.ofRows
private theorem box12133_2_gram161_right_eq : splitChild? row12133Orientation.signs box12133_2_gram160_left 0 0 1 8 (66588335732533) true = box12133_2_gram161_right := by decide +kernel

private def box12133_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram161_left.bind (run row12133Orientation.signs 5 0xa0416183b78140818731))).map Grid.toRows)
private def box12133_2_gram162_run0 : Option (Grid 12) := box12133_2_gram162_run0Rows.map Grid.ofRows
private theorem box12133_2_gram162_run0_eq : (box12133_2_gram161_left.bind (run row12133Orientation.signs 5 0xa0416183b78140818731)) = box12133_2_gram162_run0 := by decide +kernel

private theorem box12133_2_gram162_run : box12133_2_gram161_left.bind (run row12133Orientation.signs 5 0xa0416183b78140818731) = box12133_2_gram162_run0 :=
  box12133_2_gram162_run0_eq

private def box12133_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram162_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram162_left : Option (Grid 12) := box12133_2_gram162_leftRows.map Grid.ofRows
private theorem box12133_2_gram162_left_eq : splitChild? row12133Orientation.signs box12133_2_gram162_run0 0 0 4 8 (55087741612920) false = box12133_2_gram162_left := by decide +kernel

private def box12133_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram162_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram162_right : Option (Grid 12) := box12133_2_gram162_rightRows.map Grid.ofRows
private theorem box12133_2_gram162_right_eq : splitChild? row12133Orientation.signs box12133_2_gram162_run0 0 0 4 8 (55087741612920) true = box12133_2_gram162_right := by decide +kernel

private def box12133_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram162_left.bind (run row12133Orientation.signs 3 0xb49890844081))).map Grid.toRows)
private def box12133_2_gram163_run0 : Option (Grid 12) := box12133_2_gram163_run0Rows.map Grid.ofRows
private theorem box12133_2_gram163_run0_eq : (box12133_2_gram162_left.bind (run row12133Orientation.signs 3 0xb49890844081)) = box12133_2_gram163_run0 := by decide +kernel

private theorem box12133_2_gram163_run : box12133_2_gram162_left.bind (run row12133Orientation.signs 3 0xb49890844081) = box12133_2_gram163_run0 :=
  box12133_2_gram163_run0_eq

private def box12133_2_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram163_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram163_left : Option (Grid 12) := box12133_2_gram163_leftRows.map Grid.ofRows
private theorem box12133_2_gram163_left_eq : splitChild? row12133Orientation.signs box12133_2_gram163_run0 0 0 1 10 (133967693008527) false = box12133_2_gram163_left := by decide +kernel

private def box12133_2_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram163_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram163_right : Option (Grid 12) := box12133_2_gram163_rightRows.map Grid.ofRows
private theorem box12133_2_gram163_right_eq : splitChild? row12133Orientation.signs box12133_2_gram163_run0 0 0 1 10 (133967693008527) true = box12133_2_gram163_right := by decide +kernel

private def box12133_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram163_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_2_gram164_run0 : Option (Grid 12) := box12133_2_gram164_run0Rows.map Grid.ofRows
private theorem box12133_2_gram164_run0_eq : (box12133_2_gram163_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_2_gram164_run0 := by decide +kernel

private theorem box12133_2_gram164_run : box12133_2_gram163_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_2_gram164_run0 :=
  box12133_2_gram164_run0_eq

private def box12133_2_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram164_run0 0 0 1 8 (43537026544736) false).map Grid.toRows)
private def box12133_2_gram164_left : Option (Grid 12) := box12133_2_gram164_leftRows.map Grid.ofRows
private theorem box12133_2_gram164_left_eq : splitChild? row12133Orientation.signs box12133_2_gram164_run0 0 0 1 8 (43537026544736) false = box12133_2_gram164_left := by decide +kernel

private def box12133_2_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram164_run0 0 0 1 8 (43537026544736) true).map Grid.toRows)
private def box12133_2_gram164_right : Option (Grid 12) := box12133_2_gram164_rightRows.map Grid.ofRows
private theorem box12133_2_gram164_right_eq : splitChild? row12133Orientation.signs box12133_2_gram164_run0 0 0 1 8 (43537026544736) true = box12133_2_gram164_right := by decide +kernel

private def box12133_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram164_left.bind (run row12133Orientation.signs 21 0xb062b27121303210b0846084b243b78142a021a0431042106487b1834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_2_gram165_run0 : Option (Grid 12) := box12133_2_gram165_run0Rows.map Grid.ofRows
private theorem box12133_2_gram165_run0_eq : (box12133_2_gram164_left.bind (run row12133Orientation.signs 21 0xb062b27121303210b0846084b243b78142a021a0431042106487b1834381a08140818671a84180418731)) = box12133_2_gram165_run0 := by decide +kernel

private theorem box12133_2_gram165_run : box12133_2_gram164_left.bind (run row12133Orientation.signs 21 0xb062b27121303210b0846084b243b78142a021a0431042106487b1834381a08140818671a84180418731) = box12133_2_gram165_run0 :=
  box12133_2_gram165_run0_eq

def box12133_2_gram165 : Tree 12 := .close 21 0xb062b27121303210b0846084b243b78142a021a0431042106487b1834381a08140818671a84180418731
private theorem box12133_2_gram165_checked : box12133_2_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram164_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram165_run (by decide +kernel)

private def box12133_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram164_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b062b2a1ba85a2856084b5808240642050a9608442a0ba40a940a8406420ba81a041904143104210b198b08440818671a84187318031))).map Grid.toRows)
private def box12133_2_gram166_run0 : Option (Grid 12) := box12133_2_gram166_run0Rows.map Grid.ofRows
private theorem box12133_2_gram166_run0_eq : (box12133_2_gram164_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b062b2a1ba85a2856084b5808240642050a9608442a0ba40a940a8406420ba81a041904143104210b198b08440818671a84187318031)) = box12133_2_gram166_run0 := by decide +kernel

private theorem box12133_2_gram166_run : box12133_2_gram164_right.bind (run row12133Orientation.signs 32 0x31b0b180b340b140b430b062b2a1ba85a2856084b5808240642050a9608442a0ba40a940a8406420ba81a041904143104210b198b08440818671a84187318031) = box12133_2_gram166_run0 :=
  box12133_2_gram166_run0_eq

def box12133_2_gram166 : Tree 12 := .close 32 0x31b0b180b340b140b430b062b2a1ba85a2856084b5808240642050a9608442a0ba40a940a8406420ba81a041904143104210b198b08440818671a84187318031
private theorem box12133_2_gram166_checked : box12133_2_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram166_run (by decide +kernel)

def box12133_2_gram164 : Tree 12 := .split 1 0xa041 1 8 (43537026544736) box12133_2_gram165 box12133_2_gram166
private theorem box12133_2_gram164_checked : box12133_2_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram163_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram164_run box12133_2_gram164_left_eq box12133_2_gram164_right_eq box12133_2_gram165_checked box12133_2_gram166_checked

private def box12133_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram163_right.bind (run row12133Orientation.signs 7 0x549050989041a840b19891a4a041))).map Grid.toRows)
private def box12133_2_gram167_run0 : Option (Grid 12) := box12133_2_gram167_run0Rows.map Grid.ofRows
private theorem box12133_2_gram167_run0_eq : (box12133_2_gram163_right.bind (run row12133Orientation.signs 7 0x549050989041a840b19891a4a041)) = box12133_2_gram167_run0 := by decide +kernel

private theorem box12133_2_gram167_run : box12133_2_gram163_right.bind (run row12133Orientation.signs 7 0x549050989041a840b19891a4a041) = box12133_2_gram167_run0 :=
  box12133_2_gram167_run0_eq

private def box12133_2_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram167_run0 0 0 1 8 (43537026544736) false).map Grid.toRows)
private def box12133_2_gram167_left : Option (Grid 12) := box12133_2_gram167_leftRows.map Grid.ofRows
private theorem box12133_2_gram167_left_eq : splitChild? row12133Orientation.signs box12133_2_gram167_run0 0 0 1 8 (43537026544736) false = box12133_2_gram167_left := by decide +kernel

private def box12133_2_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram167_run0 0 0 1 8 (43537026544736) true).map Grid.toRows)
private def box12133_2_gram167_right : Option (Grid 12) := box12133_2_gram167_rightRows.map Grid.ofRows
private theorem box12133_2_gram167_right_eq : splitChild? row12133Orientation.signs box12133_2_gram167_run0 0 0 1 8 (43537026544736) true = box12133_2_gram167_right := by decide +kernel

private def box12133_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram167_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba8590846084867190418431b580a940a840642043104210b07650a4b0849084b183ba81a0817081408180418731))).map Grid.toRows)
private def box12133_2_gram168_run0 : Option (Grid 12) := box12133_2_gram168_run0Rows.map Grid.ofRows
private theorem box12133_2_gram168_run0_eq : (box12133_2_gram167_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba8590846084867190418431b580a940a840642043104210b07650a4b0849084b183ba81a0817081408180418731)) = box12133_2_gram168_run0 := by decide +kernel

private theorem box12133_2_gram168_run : box12133_2_gram167_left.bind (run row12133Orientation.signs 32 0xb0626052b2a1a250ba4050a9b4985098a095ba8590846084867190418431b580a940a840642043104210b07650a4b0849084b183ba81a0817081408180418731) = box12133_2_gram168_run0 :=
  box12133_2_gram168_run0_eq

def box12133_2_gram168 : Tree 12 := .close 32 0xb0626052b2a1a250ba4050a9b4985098a095ba8590846084867190418431b580a940a840642043104210b07650a4b0849084b183ba81a0817081408180418731
private theorem box12133_2_gram168_checked : box12133_2_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram168_run (by decide +kernel)

private def box12133_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram167_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1213032ba50a9a095ba85a285b580a940a840824042a550a4ba81a341a041549043104210b1985098b084438190814081a8418031))).map Grid.toRows)
private def box12133_2_gram169_run0 : Option (Grid 12) := box12133_2_gram169_run0Rows.map Grid.ofRows
private theorem box12133_2_gram169_run0_eq : (box12133_2_gram167_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1213032ba50a9a095ba85a285b580a940a840824042a550a4ba81a341a041549043104210b1985098b084438190814081a8418031)) = box12133_2_gram169_run0 := by decide +kernel

private theorem box12133_2_gram169_run : box12133_2_gram167_right.bind (run row12133Orientation.signs 29 0xa052a2b1b2a1213032ba50a9a095ba85a285b580a940a840824042a550a4ba81a341a041549043104210b1985098b084438190814081a8418031) = box12133_2_gram169_run0 :=
  box12133_2_gram169_run0_eq

def box12133_2_gram169 : Tree 12 := .close 29 0xa052a2b1b2a1213032ba50a9a095ba85a285b580a940a840824042a550a4ba81a341a041549043104210b1985098b084438190814081a8418031
private theorem box12133_2_gram169_checked : box12133_2_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram169_run (by decide +kernel)

def box12133_2_gram167 : Tree 12 := .split 7 0x549050989041a840b19891a4a041 1 8 (43537026544736) box12133_2_gram168 box12133_2_gram169
private theorem box12133_2_gram167_checked : box12133_2_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram163_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram167_run box12133_2_gram167_left_eq box12133_2_gram167_right_eq box12133_2_gram168_checked box12133_2_gram169_checked

def box12133_2_gram163 : Tree 12 := .split 3 0xb49890844081 1 10 (133967693008527) box12133_2_gram164 box12133_2_gram167
private theorem box12133_2_gram163_checked : box12133_2_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram162_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram163_run box12133_2_gram163_left_eq box12133_2_gram163_right_eq box12133_2_gram164_checked box12133_2_gram167_checked

private def box12133_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram162_right.bind (run row12133Orientation.signs 32 0x304140bab076ba85a085ba847031a850a840b5405098b07670b4b084908471b37483a081a04190418041b7314031a840431054b8b498b198b07691844381708140818041))).map Grid.toRows)
private def box12133_2_gram170_run0 : Option (Grid 12) := box12133_2_gram170_run0Rows.map Grid.ofRows
private theorem box12133_2_gram170_run0_eq : (box12133_2_gram162_right.bind (run row12133Orientation.signs 32 0x304140bab076ba85a085ba847031a850a840b5405098b07670b4b084908471b37483a081a04190418041b7314031a840431054b8b498b198b07691844381708140818041)) = box12133_2_gram170_run0 := by decide +kernel

private def box12133_2_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram170_run0.bind (run row12133Orientation.signs 2 0x304140ba))).map Grid.toRows)
private def box12133_2_gram170_run32 : Option (Grid 12) := box12133_2_gram170_run32Rows.map Grid.ofRows
private theorem box12133_2_gram170_run32_eq : (box12133_2_gram170_run0.bind (run row12133Orientation.signs 2 0x304140ba)) = box12133_2_gram170_run32 := by decide +kernel

private theorem box12133_2_gram170_run : box12133_2_gram162_right.bind (run row12133Orientation.signs 34 0x304140bab076ba85a085ba847031a850a840b5405098b07670b4b084908471b37483a081a04190418041b7314031a840431054b8b498b198b07691844381708140818041) = box12133_2_gram170_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x304140bab076ba85a085ba847031a850a840b5405098b07670b4b084908471b37483a081a04190418041b7314031a840431054b8b498b198b07691844381708140818041 box12133_2_gram170_run0_eq (box12133_2_gram170_run32_eq)

def box12133_2_gram170 : Tree 12 := .close 34 0x304140bab076ba85a085ba847031a850a840b5405098b07670b4b084908471b37483a081a04190418041b7314031a840431054b8b498b198b07691844381708140818041
private theorem box12133_2_gram170_checked : box12133_2_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram170_run (by decide +kernel)

def box12133_2_gram162 : Tree 12 := .split 5 0xa0416183b78140818731 4 8 (55087741612920) box12133_2_gram163 box12133_2_gram170
private theorem box12133_2_gram162_checked : box12133_2_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram162_run box12133_2_gram162_left_eq box12133_2_gram162_right_eq box12133_2_gram163_checked box12133_2_gram170_checked

private def box12133_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram161_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_2_gram171_run0 : Option (Grid 12) := box12133_2_gram171_run0Rows.map Grid.ofRows
private theorem box12133_2_gram171_run0_eq : (box12133_2_gram161_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_2_gram171_run0 := by decide +kernel

private theorem box12133_2_gram171_run : box12133_2_gram161_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_2_gram171_run0 :=
  box12133_2_gram171_run0_eq

private def box12133_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram171_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram171_left : Option (Grid 12) := box12133_2_gram171_leftRows.map Grid.ofRows
private theorem box12133_2_gram171_left_eq : splitChild? row12133Orientation.signs box12133_2_gram171_run0 0 0 4 8 (55087741612920) false = box12133_2_gram171_left := by decide +kernel

private def box12133_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram171_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram171_right : Option (Grid 12) := box12133_2_gram171_rightRows.map Grid.ofRows
private theorem box12133_2_gram171_right_eq : splitChild? row12133Orientation.signs box12133_2_gram171_run0 0 0 4 8 (55087741612920) true = box12133_2_gram171_right := by decide +kernel

private def box12133_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram171_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_2_gram172_run0 : Option (Grid 12) := box12133_2_gram172_run0Rows.map Grid.ofRows
private theorem box12133_2_gram172_run0_eq : (box12133_2_gram171_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_2_gram172_run0 := by decide +kernel

private theorem box12133_2_gram172_run : box12133_2_gram171_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_2_gram172_run0 :=
  box12133_2_gram172_run0_eq

private def box12133_2_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram172_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram172_left : Option (Grid 12) := box12133_2_gram172_leftRows.map Grid.ofRows
private theorem box12133_2_gram172_left_eq : splitChild? row12133Orientation.signs box12133_2_gram172_run0 0 0 1 10 (133967693008527) false = box12133_2_gram172_left := by decide +kernel

private def box12133_2_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram172_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram172_right : Option (Grid 12) := box12133_2_gram172_rightRows.map Grid.ofRows
private theorem box12133_2_gram172_right_eq : splitChild? row12133Orientation.signs box12133_2_gram172_run0 0 0 1 10 (133967693008527) true = box12133_2_gram172_right := by decide +kernel

private def box12133_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram172_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_2_gram173_run0 : Option (Grid 12) := box12133_2_gram173_run0Rows.map Grid.ofRows
private theorem box12133_2_gram173_run0_eq : (box12133_2_gram172_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_2_gram173_run0 := by decide +kernel

private theorem box12133_2_gram173_run : box12133_2_gram172_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_2_gram173_run0 :=
  box12133_2_gram173_run0_eq

private def box12133_2_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram173_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram173_left : Option (Grid 12) := box12133_2_gram173_leftRows.map Grid.ofRows
private theorem box12133_2_gram173_left_eq : splitChild? row12133Orientation.signs box12133_2_gram173_run0 0 0 1 8 (89639644920329) false = box12133_2_gram173_left := by decide +kernel

private def box12133_2_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram173_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram173_right : Option (Grid 12) := box12133_2_gram173_rightRows.map Grid.ofRows
private theorem box12133_2_gram173_right_eq : splitChild? row12133Orientation.signs box12133_2_gram173_run0 0 0 1 8 (89639644920329) true = box12133_2_gram173_right := by decide +kernel

private def box12133_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram173_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031))).map Grid.toRows)
private def box12133_2_gram174_run0 : Option (Grid 12) := box12133_2_gram174_run0Rows.map Grid.ofRows
private theorem box12133_2_gram174_run0_eq : (box12133_2_gram173_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031)) = box12133_2_gram174_run0 := by decide +kernel

private theorem box12133_2_gram174_run : box12133_2_gram173_left.bind (run row12133Orientation.signs 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031) = box12133_2_gram174_run0 :=
  box12133_2_gram174_run0_eq

private def box12133_2_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram174_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram174_left : Option (Grid 12) := box12133_2_gram174_leftRows.map Grid.ofRows
private theorem box12133_2_gram174_left_eq : splitChild? row12133Orientation.signs box12133_2_gram174_run0 0 0 4 8 (35420635768403) false = box12133_2_gram174_left := by decide +kernel

private def box12133_2_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram174_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram174_right : Option (Grid 12) := box12133_2_gram174_rightRows.map Grid.ofRows
private theorem box12133_2_gram174_right_eq : splitChild? row12133Orientation.signs box12133_2_gram174_run0 0 0 4 8 (35420635768403) true = box12133_2_gram174_right := by decide +kernel

private def box12133_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram174_left.bind (run row12133Orientation.signs 19 0x321032ba21baba85a285b580824042a5b084a34150a954b8b49882a59084ba814381a841a840))).map Grid.toRows)
private def box12133_2_gram175_run0 : Option (Grid 12) := box12133_2_gram175_run0Rows.map Grid.ofRows
private theorem box12133_2_gram175_run0_eq : (box12133_2_gram174_left.bind (run row12133Orientation.signs 19 0x321032ba21baba85a285b580824042a5b084a34150a954b8b49882a59084ba814381a841a840)) = box12133_2_gram175_run0 := by decide +kernel

private theorem box12133_2_gram175_run : box12133_2_gram174_left.bind (run row12133Orientation.signs 19 0x321032ba21baba85a285b580824042a5b084a34150a954b8b49882a59084ba814381a841a840) = box12133_2_gram175_run0 :=
  box12133_2_gram175_run0_eq

def box12133_2_gram175 : Tree 12 := .close 19 0x321032ba21baba85a285b580824042a5b084a34150a954b8b49882a59084ba814381a841a840
private theorem box12133_2_gram175_checked : box12133_2_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram175_run (by decide +kernel)

private def box12133_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram174_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a15180ba4051a950a9b498b198b0985098ba85a2859184b0849084ba814081a840))).map Grid.toRows)
private def box12133_2_gram176_run0 : Option (Grid 12) := box12133_2_gram176_run0Rows.map Grid.ofRows
private theorem box12133_2_gram176_run0_eq : (box12133_2_gram174_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a15180ba4051a950a9b498b198b0985098ba85a2859184b0849084ba814081a840)) = box12133_2_gram176_run0 := by decide +kernel

private theorem box12133_2_gram176_run : box12133_2_gram174_right.bind (run row12133Orientation.signs 19 0xb052b5a1b2a15180ba4051a950a9b498b198b0985098ba85a2859184b0849084ba814081a840) = box12133_2_gram176_run0 :=
  box12133_2_gram176_run0_eq

def box12133_2_gram176 : Tree 12 := .close 19 0xb052b5a1b2a15180ba4051a950a9b498b198b0985098ba85a2859184b0849084ba814081a840
private theorem box12133_2_gram176_checked : box12133_2_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram174_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram176_run (by decide +kernel)

def box12133_2_gram174 : Tree 12 := .split 13 0x51a454b8b58050a9a940a0414210b198b0849084908140818031 4 8 (35420635768403) box12133_2_gram175 box12133_2_gram176
private theorem box12133_2_gram174_checked : box12133_2_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram173_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram174_run box12133_2_gram174_left_eq box12133_2_gram174_right_eq box12133_2_gram175_checked box12133_2_gram176_checked

private def box12133_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram173_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_2_gram177_run0 : Option (Grid 12) := box12133_2_gram177_run0Rows.map Grid.ofRows
private theorem box12133_2_gram177_run0_eq : (box12133_2_gram173_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031)) = box12133_2_gram177_run0 := by decide +kernel

private theorem box12133_2_gram177_run : box12133_2_gram173_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031) = box12133_2_gram177_run0 :=
  box12133_2_gram177_run0_eq

private def box12133_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram177_run0 0 0 4 8 (35420635768403) false).map Grid.toRows)
private def box12133_2_gram177_left : Option (Grid 12) := box12133_2_gram177_leftRows.map Grid.ofRows
private theorem box12133_2_gram177_left_eq : splitChild? row12133Orientation.signs box12133_2_gram177_run0 0 0 4 8 (35420635768403) false = box12133_2_gram177_left := by decide +kernel

private def box12133_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram177_run0 0 0 4 8 (35420635768403) true).map Grid.toRows)
private def box12133_2_gram177_right : Option (Grid 12) := box12133_2_gram177_rightRows.map Grid.ofRows
private theorem box12133_2_gram177_right_eq : splitChild? row12133Orientation.signs box12133_2_gram177_run0 0 0 4 8 (35420635768403) true = box12133_2_gram177_right := by decide +kernel

private def box12133_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram177_left.bind (run row12133Orientation.signs 19 0x90b8b052b2a1b58151a950a9ba8551a4a9415490b580b198b098a28591849084ba81a081a841))).map Grid.toRows)
private def box12133_2_gram178_run0 : Option (Grid 12) := box12133_2_gram178_run0Rows.map Grid.ofRows
private theorem box12133_2_gram178_run0_eq : (box12133_2_gram177_left.bind (run row12133Orientation.signs 19 0x90b8b052b2a1b58151a950a9ba8551a4a9415490b580b198b098a28591849084ba81a081a841)) = box12133_2_gram178_run0 := by decide +kernel

private theorem box12133_2_gram178_run : box12133_2_gram177_left.bind (run row12133Orientation.signs 19 0x90b8b052b2a1b58151a950a9ba8551a4a9415490b580b198b098a28591849084ba81a081a841) = box12133_2_gram178_run0 :=
  box12133_2_gram178_run0_eq

def box12133_2_gram178 : Tree 12 := .close 19 0x90b8b052b2a1b58151a950a9ba8551a4a9415490b580b198b098a28591849084ba81a081a841
private theorem box12133_2_gram178_checked : box12133_2_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram177_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram178_run (by decide +kernel)

private def box12133_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram177_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840))).map Grid.toRows)
private def box12133_2_gram179_run0 : Option (Grid 12) := box12133_2_gram179_run0Rows.map Grid.ofRows
private theorem box12133_2_gram179_run0_eq : (box12133_2_gram177_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840)) = box12133_2_gram179_run0 := by decide +kernel

private theorem box12133_2_gram179_run : box12133_2_gram177_right.bind (run row12133Orientation.signs 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840) = box12133_2_gram179_run0 :=
  box12133_2_gram179_run0_eq

def box12133_2_gram179 : Tree 12 := .close 25 0xb2a0a25050a9a095ba85a0b4b084b052b5a1b2a1ba41a941a041b498b19851985098ba85a28591849084ba814081a841a840
private theorem box12133_2_gram179_checked : box12133_2_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram177_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram179_run (by decide +kernel)

def box12133_2_gram177 : Tree 12 := .split 11 0x51a4a0415490b580b198b09850989084908140818031 4 8 (35420635768403) box12133_2_gram178 box12133_2_gram179
private theorem box12133_2_gram177_checked : box12133_2_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram173_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram177_run box12133_2_gram177_left_eq box12133_2_gram177_right_eq box12133_2_gram178_checked box12133_2_gram179_checked

def box12133_2_gram173 : Tree 12 := .split 1 0xa941 1 8 (89639644920329) box12133_2_gram174 box12133_2_gram177
private theorem box12133_2_gram173_checked : box12133_2_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram172_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram173_run box12133_2_gram173_left_eq box12133_2_gram173_right_eq box12133_2_gram174_checked box12133_2_gram177_checked

private def box12133_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram172_right.bind (run row12133Orientation.signs 2 0xa94191a4))).map Grid.toRows)
private def box12133_2_gram180_run0 : Option (Grid 12) := box12133_2_gram180_run0Rows.map Grid.ofRows
private theorem box12133_2_gram180_run0_eq : (box12133_2_gram172_right.bind (run row12133Orientation.signs 2 0xa94191a4)) = box12133_2_gram180_run0 := by decide +kernel

private theorem box12133_2_gram180_run : box12133_2_gram172_right.bind (run row12133Orientation.signs 2 0xa94191a4) = box12133_2_gram180_run0 :=
  box12133_2_gram180_run0_eq

private def box12133_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram180_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram180_left : Option (Grid 12) := box12133_2_gram180_leftRows.map Grid.ofRows
private theorem box12133_2_gram180_left_eq : splitChild? row12133Orientation.signs box12133_2_gram180_run0 0 0 1 8 (89639644920329) false = box12133_2_gram180_left := by decide +kernel

private def box12133_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram180_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram180_right : Option (Grid 12) := box12133_2_gram180_rightRows.map Grid.ofRows
private theorem box12133_2_gram180_right_eq : splitChild? row12133Orientation.signs box12133_2_gram180_run0 0 0 1 8 (89639644920329) true = box12133_2_gram180_right := by decide +kernel

private def box12133_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram180_left.bind (run row12133Orientation.signs 18 0xb052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031))).map Grid.toRows)
private def box12133_2_gram181_run0 : Option (Grid 12) := box12133_2_gram181_run0Rows.map Grid.ofRows
private theorem box12133_2_gram181_run0_eq : (box12133_2_gram180_left.bind (run row12133Orientation.signs 18 0xb052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031)) = box12133_2_gram181_run0 := by decide +kernel

private theorem box12133_2_gram181_run : box12133_2_gram180_left.bind (run row12133Orientation.signs 18 0xb052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031) = box12133_2_gram181_run0 :=
  box12133_2_gram181_run0_eq

def box12133_2_gram181 : Tree 12 := .close 18 0xb052b581b280824050a942a551a450a4a04154904210b198b09850989084908140818031
private theorem box12133_2_gram181_checked : box12133_2_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram180_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram181_run (by decide +kernel)

private def box12133_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram180_right.bind (run row12133Orientation.signs 18 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b09850989081a8418031))).map Grid.toRows)
private def box12133_2_gram182_run0 : Option (Grid 12) := box12133_2_gram182_run0Rows.map Grid.ofRows
private theorem box12133_2_gram182_run0_eq : (box12133_2_gram180_right.bind (run row12133Orientation.signs 18 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b09850989081a8418031)) = box12133_2_gram182_run0 := by decide +kernel

private theorem box12133_2_gram182_run : box12133_2_gram180_right.bind (run row12133Orientation.signs 18 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b09850989081a8418031) = box12133_2_gram182_run0 :=
  box12133_2_gram182_run0_eq

def box12133_2_gram182 : Tree 12 := .close 18 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b5805480b09850989081a8418031
private theorem box12133_2_gram182_checked : box12133_2_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram180_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram182_run (by decide +kernel)

def box12133_2_gram180 : Tree 12 := .split 2 0xa94191a4 1 8 (89639644920329) box12133_2_gram181 box12133_2_gram182
private theorem box12133_2_gram180_checked : box12133_2_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram172_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram180_run box12133_2_gram180_left_eq box12133_2_gram180_right_eq box12133_2_gram181_checked box12133_2_gram182_checked

def box12133_2_gram172 : Tree 12 := .split 2 0xb4989184 1 10 (133967693008527) box12133_2_gram173 box12133_2_gram180
private theorem box12133_2_gram172_checked : box12133_2_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram171_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram172_run box12133_2_gram172_left_eq box12133_2_gram172_right_eq box12133_2_gram173_checked box12133_2_gram180_checked

private def box12133_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram171_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841))).map Grid.toRows)
private def box12133_2_gram183_run0 : Option (Grid 12) := box12133_2_gram183_run0Rows.map Grid.ofRows
private theorem box12133_2_gram183_run0_eq : (box12133_2_gram171_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841)) = box12133_2_gram183_run0 := by decide +kernel

private theorem box12133_2_gram183_run : box12133_2_gram171_right.bind (run row12133Orientation.signs 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841) = box12133_2_gram183_run0 :=
  box12133_2_gram183_run0_eq

private def box12133_2_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram183_run0 0 0 1 10 (133967693008527) false).map Grid.toRows)
private def box12133_2_gram183_left : Option (Grid 12) := box12133_2_gram183_leftRows.map Grid.ofRows
private theorem box12133_2_gram183_left_eq : splitChild? row12133Orientation.signs box12133_2_gram183_run0 0 0 1 10 (133967693008527) false = box12133_2_gram183_left := by decide +kernel

private def box12133_2_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram183_run0 0 0 1 10 (133967693008527) true).map Grid.toRows)
private def box12133_2_gram183_right : Option (Grid 12) := box12133_2_gram183_rightRows.map Grid.ofRows
private theorem box12133_2_gram183_right_eq : splitChild? row12133Orientation.signs box12133_2_gram183_run0 0 0 1 10 (133967693008527) true = box12133_2_gram183_right := by decide +kernel

private def box12133_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram183_left.bind (run row12133Orientation.signs 7 0xba41ba81b1a4ba85ba81a941a841))).map Grid.toRows)
private def box12133_2_gram184_run0 : Option (Grid 12) := box12133_2_gram184_run0Rows.map Grid.ofRows
private theorem box12133_2_gram184_run0_eq : (box12133_2_gram183_left.bind (run row12133Orientation.signs 7 0xba41ba81b1a4ba85ba81a941a841)) = box12133_2_gram184_run0 := by decide +kernel

private theorem box12133_2_gram184_run : box12133_2_gram183_left.bind (run row12133Orientation.signs 7 0xba41ba81b1a4ba85ba81a941a841) = box12133_2_gram184_run0 :=
  box12133_2_gram184_run0_eq

private def box12133_2_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram184_run0 0 0 1 8 (89639644920329) false).map Grid.toRows)
private def box12133_2_gram184_left : Option (Grid 12) := box12133_2_gram184_leftRows.map Grid.ofRows
private theorem box12133_2_gram184_left_eq : splitChild? row12133Orientation.signs box12133_2_gram184_run0 0 0 1 8 (89639644920329) false = box12133_2_gram184_left := by decide +kernel

private def box12133_2_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram184_run0 0 0 1 8 (89639644920329) true).map Grid.toRows)
private def box12133_2_gram184_right : Option (Grid 12) := box12133_2_gram184_rightRows.map Grid.ofRows
private theorem box12133_2_gram184_right_eq : splitChild? row12133Orientation.signs box12133_2_gram184_run0 0 0 1 8 (89639644920329) true = box12133_2_gram184_right := by decide +kernel

private def box12133_2_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram184_left.bind (run row12133Orientation.signs 17 0x90a5a085908550a45094905454a095805480a940a8405098a0b49084a08140818031))).map Grid.toRows)
private def box12133_2_gram185_run0 : Option (Grid 12) := box12133_2_gram185_run0Rows.map Grid.ofRows
private theorem box12133_2_gram185_run0_eq : (box12133_2_gram184_left.bind (run row12133Orientation.signs 17 0x90a5a085908550a45094905454a095805480a940a8405098a0b49084a08140818031)) = box12133_2_gram185_run0 := by decide +kernel

private theorem box12133_2_gram185_run : box12133_2_gram184_left.bind (run row12133Orientation.signs 17 0x90a5a085908550a45094905454a095805480a940a8405098a0b49084a08140818031) = box12133_2_gram185_run0 :=
  box12133_2_gram185_run0_eq

def box12133_2_gram185 : Tree 12 := .close 17 0x90a5a085908550a45094905454a095805480a940a8405098a0b49084a08140818031
private theorem box12133_2_gram185_checked : box12133_2_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram185_run (by decide +kernel)

private def box12133_2_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram184_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a251b1a451a450a4a04154b851985098ba85b084b58140818031))).map Grid.toRows)
private def box12133_2_gram186_run0 : Option (Grid 12) := box12133_2_gram186_run0Rows.map Grid.ofRows
private theorem box12133_2_gram186_run0_eq : (box12133_2_gram184_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a251b1a451a450a4a04154b851985098ba85b084b58140818031)) = box12133_2_gram186_run0 := by decide +kernel

private theorem box12133_2_gram186_run : box12133_2_gram184_right.bind (run row12133Orientation.signs 16 0xb052b2a1b581a251b1a451a450a4a04154b851985098ba85b084b58140818031) = box12133_2_gram186_run0 :=
  box12133_2_gram186_run0_eq

def box12133_2_gram186 : Tree 12 := .close 16 0xb052b2a1b581a251b1a451a450a4a04154b851985098ba85b084b58140818031
private theorem box12133_2_gram186_checked : box12133_2_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram186_run (by decide +kernel)

def box12133_2_gram184 : Tree 12 := .split 7 0xba41ba81b1a4ba85ba81a941a841 1 8 (89639644920329) box12133_2_gram185 box12133_2_gram186
private theorem box12133_2_gram184_checked : box12133_2_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram183_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram184_run box12133_2_gram184_left_eq box12133_2_gram184_right_eq box12133_2_gram185_checked box12133_2_gram186_checked

private def box12133_2_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram183_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81))).map Grid.toRows)
private def box12133_2_gram187_run0 : Option (Grid 12) := box12133_2_gram187_run0Rows.map Grid.ofRows
private theorem box12133_2_gram187_run0_eq : (box12133_2_gram183_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81)) = box12133_2_gram187_run0 := by decide +kernel

private theorem box12133_2_gram187_run : box12133_2_gram183_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81) = box12133_2_gram187_run0 :=
  box12133_2_gram187_run0_eq

def box12133_2_gram187 : Tree 12 := .close 8 0x108551a454b8b598b581b1a451a4ba81
private theorem box12133_2_gram187_checked : box12133_2_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram183_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram187_run (by decide +kernel)

def box12133_2_gram183 : Tree 12 := .split 15 0xb1a451a454b8ba85b5809580a840b0849084a0419041b49891844081a841 1 10 (133967693008527) box12133_2_gram184 box12133_2_gram187
private theorem box12133_2_gram183_checked : box12133_2_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram171_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram183_run box12133_2_gram183_left_eq box12133_2_gram183_right_eq box12133_2_gram184_checked box12133_2_gram187_checked

def box12133_2_gram171 : Tree 12 := .split 3 0x904140818031 4 8 (55087741612920) box12133_2_gram172 box12133_2_gram183
private theorem box12133_2_gram171_checked : box12133_2_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram161_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram171_run box12133_2_gram171_left_eq box12133_2_gram171_right_eq box12133_2_gram172_checked box12133_2_gram183_checked

def box12133_2_gram161 : Tree 12 := .split 0 0x0 1 8 (66588335732533) box12133_2_gram162 box12133_2_gram171
private theorem box12133_2_gram161_checked : box12133_2_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram161_run box12133_2_gram161_left_eq box12133_2_gram161_right_eq box12133_2_gram162_checked box12133_2_gram171_checked

private def box12133_2_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram160_right.bind (run row12133Orientation.signs 3 0x91a4a041a031))).map Grid.toRows)
private def box12133_2_gram188_run0 : Option (Grid 12) := box12133_2_gram188_run0Rows.map Grid.ofRows
private theorem box12133_2_gram188_run0_eq : (box12133_2_gram160_right.bind (run row12133Orientation.signs 3 0x91a4a041a031)) = box12133_2_gram188_run0 := by decide +kernel

private theorem box12133_2_gram188_run : box12133_2_gram160_right.bind (run row12133Orientation.signs 3 0x91a4a041a031) = box12133_2_gram188_run0 :=
  box12133_2_gram188_run0_eq

private def box12133_2_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram188_run0 0 0 1 8 (66588335732533) false).map Grid.toRows)
private def box12133_2_gram188_left : Option (Grid 12) := box12133_2_gram188_leftRows.map Grid.ofRows
private theorem box12133_2_gram188_left_eq : splitChild? row12133Orientation.signs box12133_2_gram188_run0 0 0 1 8 (66588335732533) false = box12133_2_gram188_left := by decide +kernel

private def box12133_2_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram188_run0 0 0 1 8 (66588335732533) true).map Grid.toRows)
private def box12133_2_gram188_right : Option (Grid 12) := box12133_2_gram188_rightRows.map Grid.ofRows
private theorem box12133_2_gram188_right_eq : splitChild? row12133Orientation.signs box12133_2_gram188_run0 0 0 1 8 (66588335732533) true = box12133_2_gram188_right := by decide +kernel

private def box12133_2_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram188_left.bind (run row12133Orientation.signs 5 0x43104381708140818731))).map Grid.toRows)
private def box12133_2_gram189_run0 : Option (Grid 12) := box12133_2_gram189_run0Rows.map Grid.ofRows
private theorem box12133_2_gram189_run0_eq : (box12133_2_gram188_left.bind (run row12133Orientation.signs 5 0x43104381708140818731)) = box12133_2_gram189_run0 := by decide +kernel

private theorem box12133_2_gram189_run : box12133_2_gram188_left.bind (run row12133Orientation.signs 5 0x43104381708140818731) = box12133_2_gram189_run0 :=
  box12133_2_gram189_run0_eq

private def box12133_2_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram189_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram189_left : Option (Grid 12) := box12133_2_gram189_leftRows.map Grid.ofRows
private theorem box12133_2_gram189_left_eq : splitChild? row12133Orientation.signs box12133_2_gram189_run0 0 0 4 8 (55087741612920) false = box12133_2_gram189_left := by decide +kernel

private def box12133_2_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram189_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram189_right : Option (Grid 12) := box12133_2_gram189_rightRows.map Grid.ofRows
private theorem box12133_2_gram189_right_eq : splitChild? row12133Orientation.signs box12133_2_gram189_run0 0 0 4 8 (55087741612920) true = box12133_2_gram189_right := by decide +kernel

private def box12133_2_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram189_left.bind (run row12133Orientation.signs 24 0x90a590a450a440815490a950a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841))).map Grid.toRows)
private def box12133_2_gram190_run0 : Option (Grid 12) := box12133_2_gram190_run0Rows.map Grid.ofRows
private theorem box12133_2_gram190_run0_eq : (box12133_2_gram189_left.bind (run row12133Orientation.signs 24 0x90a590a450a440815490a950a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841)) = box12133_2_gram190_run0 := by decide +kernel

private theorem box12133_2_gram190_run : box12133_2_gram189_left.bind (run row12133Orientation.signs 24 0x90a590a450a440815490a950a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841) = box12133_2_gram190_run0 :=
  box12133_2_gram190_run0_eq

def box12133_2_gram190 : Tree 12 := .close 24 0x90a590a450a440815490a950a9405098908550a48073a043a341904154904310509891a490a470a4a98490844081a841
private theorem box12133_2_gram190_checked : box12133_2_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram189_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram190_run (by decide +kernel)

private def box12133_2_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram189_right.bind (run row12133Orientation.signs 16 0x4095908550a4a043403154a095805480431050989084a0434381408190418041))).map Grid.toRows)
private def box12133_2_gram191_run0 : Option (Grid 12) := box12133_2_gram191_run0Rows.map Grid.ofRows
private theorem box12133_2_gram191_run0_eq : (box12133_2_gram189_right.bind (run row12133Orientation.signs 16 0x4095908550a4a043403154a095805480431050989084a0434381408190418041)) = box12133_2_gram191_run0 := by decide +kernel

private theorem box12133_2_gram191_run : box12133_2_gram189_right.bind (run row12133Orientation.signs 16 0x4095908550a4a043403154a095805480431050989084a0434381408190418041) = box12133_2_gram191_run0 :=
  box12133_2_gram191_run0_eq

def box12133_2_gram191 : Tree 12 := .close 16 0x4095908550a4a043403154a095805480431050989084a0434381408190418041
private theorem box12133_2_gram191_checked : box12133_2_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram189_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram191_run (by decide +kernel)

def box12133_2_gram189 : Tree 12 := .split 5 0x43104381708140818731 4 8 (55087741612920) box12133_2_gram190 box12133_2_gram191
private theorem box12133_2_gram189_checked : box12133_2_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram189_run box12133_2_gram189_left_eq box12133_2_gram189_right_eq box12133_2_gram190_checked box12133_2_gram191_checked

private def box12133_2_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram188_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031))).map Grid.toRows)
private def box12133_2_gram192_run0 : Option (Grid 12) := box12133_2_gram192_run0Rows.map Grid.ofRows
private theorem box12133_2_gram192_run0_eq : (box12133_2_gram188_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031)) = box12133_2_gram192_run0 := by decide +kernel

private theorem box12133_2_gram192_run : box12133_2_gram188_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031) = box12133_2_gram192_run0 :=
  box12133_2_gram192_run0_eq

private def box12133_2_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram192_run0 0 0 4 8 (55087741612920) false).map Grid.toRows)
private def box12133_2_gram192_left : Option (Grid 12) := box12133_2_gram192_leftRows.map Grid.ofRows
private theorem box12133_2_gram192_left_eq : splitChild? row12133Orientation.signs box12133_2_gram192_run0 0 0 4 8 (55087741612920) false = box12133_2_gram192_left := by decide +kernel

private def box12133_2_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_2_gram192_run0 0 0 4 8 (55087741612920) true).map Grid.toRows)
private def box12133_2_gram192_right : Option (Grid 12) := box12133_2_gram192_rightRows.map Grid.ofRows
private theorem box12133_2_gram192_right_eq : splitChild? row12133Orientation.signs box12133_2_gram192_run0 0 0 4 8 (55087741612920) true = box12133_2_gram192_right := by decide +kernel

private def box12133_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram192_left.bind (run row12133Orientation.signs 32 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b5819081a051a94154b851a450a454a1b58154b8b1985198509891a451a454a1b5819081a9415490b1985198509891a451a49081a9415490b4985098918490849081))).map Grid.toRows)
private def box12133_2_gram193_run0 : Option (Grid 12) := box12133_2_gram193_run0Rows.map Grid.ofRows
private theorem box12133_2_gram193_run0_eq : (box12133_2_gram192_left.bind (run row12133Orientation.signs 32 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b5819081a051a94154b851a450a454a1b58154b8b1985198509891a451a454a1b5819081a9415490b1985198509891a451a49081a9415490b4985098918490849081)) = box12133_2_gram193_run0 := by decide +kernel

private def box12133_2_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram193_run0.bind (run row12133Orientation.signs 27 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b581))).map Grid.toRows)
private def box12133_2_gram193_run32 : Option (Grid 12) := box12133_2_gram193_run32Rows.map Grid.ofRows
private theorem box12133_2_gram193_run32_eq : (box12133_2_gram193_run0.bind (run row12133Orientation.signs 27 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b581)) = box12133_2_gram193_run32 := by decide +kernel

private theorem box12133_2_gram193_run : box12133_2_gram192_left.bind (run row12133Orientation.signs 59 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b5819081a051a94154b851a450a454a1b58154b8b1985198509891a451a454a1b5819081a9415490b1985198509891a451a49081a9415490b4985098918490849081) = box12133_2_gram193_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b5819081a051a94154b851a450a454a1b58154b8b1985198509891a451a454a1b5819081a9415490b1985198509891a451a49081a9415490b4985098918490849081 box12133_2_gram193_run0_eq (box12133_2_gram193_run32_eq)

def box12133_2_gram193 : Tree 12 := .close 59 0x918591a451a4a19454a1a941a95095b8519850989185908551a450a454a1b5819081a05195b854b85198509891a451a450a454a1b5819081a051a94154b851a450a454a1b58154b8b1985198509891a451a454a1b5819081a9415490b1985198509891a451a49081a9415490b4985098918490849081
private theorem box12133_2_gram193_checked : box12133_2_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram192_left = true :=
  Tree.checkToFrom_close_eq box12133_2_gram193_run (by decide +kernel)

private def box12133_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram192_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841))).map Grid.toRows)
private def box12133_2_gram194_run0 : Option (Grid 12) := box12133_2_gram194_run0Rows.map Grid.ofRows
private theorem box12133_2_gram194_run0_eq : (box12133_2_gram192_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841)) = box12133_2_gram194_run0 := by decide +kernel

private theorem box12133_2_gram194_run : box12133_2_gram192_right.bind (run row12133Orientation.signs 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841) = box12133_2_gram194_run0 :=
  box12133_2_gram194_run0_eq

def box12133_2_gram194 : Tree 12 := .close 17 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084a840b498b1984081a841
private theorem box12133_2_gram194_checked : box12133_2_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram192_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram194_run (by decide +kernel)

def box12133_2_gram192 : Tree 12 := .split 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031 4 8 (55087741612920) box12133_2_gram193 box12133_2_gram194
private theorem box12133_2_gram192_checked : box12133_2_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram188_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram192_run box12133_2_gram192_left_eq box12133_2_gram192_right_eq box12133_2_gram193_checked box12133_2_gram194_checked

def box12133_2_gram188 : Tree 12 := .split 3 0x91a4a041a031 1 8 (66588335732533) box12133_2_gram189 box12133_2_gram192
private theorem box12133_2_gram188_checked : box12133_2_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_2_gram188_run box12133_2_gram188_left_eq box12133_2_gram188_right_eq box12133_2_gram189_checked box12133_2_gram192_checked

def box12133_2_gram160 : Tree 12 := .split 0 0x0 1 10 (157610525625455) box12133_2_gram161 box12133_2_gram188
private theorem box12133_2_gram160_checked : box12133_2_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram159_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram160_run box12133_2_gram160_left_eq box12133_2_gram160_right_eq box12133_2_gram161_checked box12133_2_gram188_checked

private def box12133_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram159_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a49184a154ba41958084b954b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381))).map Grid.toRows)
private def box12133_2_gram195_run0 : Option (Grid 12) := box12133_2_gram195_run0Rows.map Grid.ofRows
private theorem box12133_2_gram195_run0_eq : (box12133_2_gram159_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a49184a154ba41958084b954b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381)) = box12133_2_gram195_run0 := by decide +kernel

private def box12133_2_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram195_run0.bind (run row12133Orientation.signs 8 0xa1959185a9b481b451b451a49184a154))).map Grid.toRows)
private def box12133_2_gram195_run32 : Option (Grid 12) := box12133_2_gram195_run32Rows.map Grid.ofRows
private theorem box12133_2_gram195_run32_eq : (box12133_2_gram195_run0.bind (run row12133Orientation.signs 8 0xa1959185a9b481b451b451a49184a154)) = box12133_2_gram195_run32 := by decide +kernel

private theorem box12133_2_gram195_run : box12133_2_gram159_right.bind (run row12133Orientation.signs 40 0xa1959185a9b481b451b451a49184a154ba41958084b954b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381) = box12133_2_gram195_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xa1959185a9b481b451b451a49184a154ba41958084b954b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381 box12133_2_gram195_run0_eq (box12133_2_gram195_run32_eq)

def box12133_2_gram195 : Tree 12 := .close 40 0xa1959185a9b481b451b451a49184a154ba41958084b954b8b598b498519881b4ba84b1849184908440819580b54084b954b8b498509881b4b084908484b9b498b19840819041403184b9b49891844381
private theorem box12133_2_gram195_checked : box12133_2_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram159_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram195_run (by decide +kernel)

def box12133_2_gram159 : Tree 12 := .split 0 0x0 4 8 (94421953301955) box12133_2_gram160 box12133_2_gram195
theorem box12133_2_gram159_checked : box12133_2_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram158_left = true :=
  Tree.checkToFrom_split_eq box12133_2_gram159_run box12133_2_gram159_left_eq box12133_2_gram159_right_eq box12133_2_gram160_checked box12133_2_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
