module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram2_left.bind (run row27704Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27704_15_gram3_run0 : Option (Grid 12) := box27704_15_gram3_run0Rows.map Grid.ofRows
private theorem box27704_15_gram3_run0_eq : (box27704_15_gram2_left.bind (run row27704Orientation.signs 1 0xb083)) = box27704_15_gram3_run0 := by decide +kernel

private theorem box27704_15_gram3_run : box27704_15_gram2_left.bind (run row27704Orientation.signs 1 0xb083) = box27704_15_gram3_run0 :=
  box27704_15_gram3_run0_eq

private def box27704_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram3_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box27704_15_gram3_left : Option (Grid 12) := box27704_15_gram3_leftRows.map Grid.ofRows
private theorem box27704_15_gram3_left_eq : splitChild? row27704Orientation.signs box27704_15_gram3_run0 0 0 2 3 (61567976857384) false = box27704_15_gram3_left := by decide +kernel

private def box27704_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram3_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box27704_15_gram3_right : Option (Grid 12) := box27704_15_gram3_rightRows.map Grid.ofRows
private theorem box27704_15_gram3_right_eq : splitChild? row27704Orientation.signs box27704_15_gram3_run0 0 0 2 3 (61567976857384) true = box27704_15_gram3_right := by decide +kernel

private def box27704_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram3_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_15_gram4_run0 : Option (Grid 12) := box27704_15_gram4_run0Rows.map Grid.ofRows
private theorem box27704_15_gram4_run0_eq : (box27704_15_gram3_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_15_gram4_run0 := by decide +kernel

private theorem box27704_15_gram4_run : box27704_15_gram3_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_15_gram4_run0 :=
  box27704_15_gram4_run0_eq

private def box27704_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram4_run0 0 0 0 8 (55747005335960) false).map Grid.toRows)
private def box27704_15_gram4_left : Option (Grid 12) := box27704_15_gram4_leftRows.map Grid.ofRows
private theorem box27704_15_gram4_left_eq : splitChild? row27704Orientation.signs box27704_15_gram4_run0 0 0 0 8 (55747005335960) false = box27704_15_gram4_left := by decide +kernel

private def box27704_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram4_run0 0 0 0 8 (55747005335960) true).map Grid.toRows)
private def box27704_15_gram4_right : Option (Grid 12) := box27704_15_gram4_rightRows.map Grid.ofRows
private theorem box27704_15_gram4_right_eq : splitChild? row27704Orientation.signs box27704_15_gram4_run0 0 0 0 8 (55747005335960) true = box27704_15_gram4_right := by decide +kernel

private def box27704_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram4_left.bind (run row27704Orientation.signs 16 0xb45154314380b48140818490a2876193908361b2a38240818721849091808230))).map Grid.toRows)
private def box27704_15_gram5_run0 : Option (Grid 12) := box27704_15_gram5_run0Rows.map Grid.ofRows
private theorem box27704_15_gram5_run0_eq : (box27704_15_gram4_left.bind (run row27704Orientation.signs 16 0xb45154314380b48140818490a2876193908361b2a38240818721849091808230)) = box27704_15_gram5_run0 := by decide +kernel

private theorem box27704_15_gram5_run : box27704_15_gram4_left.bind (run row27704Orientation.signs 16 0xb45154314380b48140818490a2876193908361b2a38240818721849091808230) = box27704_15_gram5_run0 :=
  box27704_15_gram5_run0_eq

private def box27704_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram5_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram5_left : Option (Grid 12) := box27704_15_gram5_leftRows.map Grid.ofRows
private theorem box27704_15_gram5_left_eq : splitChild? row27704Orientation.signs box27704_15_gram5_run0 0 0 2 3 (45722174405493) false = box27704_15_gram5_left := by decide +kernel

private def box27704_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram5_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram5_right : Option (Grid 12) := box27704_15_gram5_rightRows.map Grid.ofRows
private theorem box27704_15_gram5_right_eq : splitChild? row27704Orientation.signs box27704_15_gram5_run0 0 0 2 3 (45722174405493) true = box27704_15_gram5_right := by decide +kernel

private def box27704_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram5_left.bind (run row27704Orientation.signs 24 0x82969286928386b982969283864264b042b0b980b480b94092b8b09882b6b984b263b432b03260329231423182302130))).map Grid.toRows)
private def box27704_15_gram6_run0 : Option (Grid 12) := box27704_15_gram6_run0Rows.map Grid.ofRows
private theorem box27704_15_gram6_run0_eq : (box27704_15_gram5_left.bind (run row27704Orientation.signs 24 0x82969286928386b982969283864264b042b0b980b480b94092b8b09882b6b984b263b432b03260329231423182302130)) = box27704_15_gram6_run0 := by decide +kernel

private theorem box27704_15_gram6_run : box27704_15_gram5_left.bind (run row27704Orientation.signs 24 0x82969286928386b982969283864264b042b0b980b480b94092b8b09882b6b984b263b432b03260329231423182302130) = box27704_15_gram6_run0 :=
  box27704_15_gram6_run0_eq

def box27704_15_gram6 : Tree 12 := .close 24 0x82969286928386b982969283864264b042b0b980b480b94092b8b09882b6b984b263b432b03260329231423182302130
private theorem box27704_15_gram6_checked : box27704_15_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram6_run (by decide +kernel)

private def box27704_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram5_right.bind (run row27704Orientation.signs 32 0x53425432432142a752b352a1a4804280a2b88296a1b59283a0828632a08140819231ba2186219180a2b88296a1b58193b2639163ba32b132613292318621a321823052302130))).map Grid.toRows)
private def box27704_15_gram7_run0 : Option (Grid 12) := box27704_15_gram7_run0Rows.map Grid.ofRows
private theorem box27704_15_gram7_run0_eq : (box27704_15_gram5_right.bind (run row27704Orientation.signs 32 0x53425432432142a752b352a1a4804280a2b88296a1b59283a0828632a08140819231ba2186219180a2b88296a1b58193b2639163ba32b132613292318621a321823052302130)) = box27704_15_gram7_run0 := by decide +kernel

private def box27704_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram7_run0.bind (run row27704Orientation.signs 3 0x534254324321))).map Grid.toRows)
private def box27704_15_gram7_run32 : Option (Grid 12) := box27704_15_gram7_run32Rows.map Grid.ofRows
private theorem box27704_15_gram7_run32_eq : (box27704_15_gram7_run0.bind (run row27704Orientation.signs 3 0x534254324321)) = box27704_15_gram7_run32 := by decide +kernel

private theorem box27704_15_gram7_run : box27704_15_gram5_right.bind (run row27704Orientation.signs 35 0x53425432432142a752b352a1a4804280a2b88296a1b59283a0828632a08140819231ba2186219180a2b88296a1b58193b2639163ba32b132613292318621a321823052302130) = box27704_15_gram7_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x53425432432142a752b352a1a4804280a2b88296a1b59283a0828632a08140819231ba2186219180a2b88296a1b58193b2639163ba32b132613292318621a321823052302130 box27704_15_gram7_run0_eq (box27704_15_gram7_run32_eq)

def box27704_15_gram7 : Tree 12 := .close 35 0x53425432432142a752b352a1a4804280a2b88296a1b59283a0828632a08140819231ba2186219180a2b88296a1b58193b2639163ba32b132613292318621a321823052302130
private theorem box27704_15_gram7_checked : box27704_15_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram7_run (by decide +kernel)

def box27704_15_gram5 : Tree 12 := .split 16 0xb45154314380b48140818490a2876193908361b2a38240818721849091808230 2 3 (45722174405493) box27704_15_gram6 box27704_15_gram7
private theorem box27704_15_gram5_checked : box27704_15_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram5_run box27704_15_gram5_left_eq box27704_15_gram5_right_eq box27704_15_gram6_checked box27704_15_gram7_checked

private def box27704_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram4_right.bind (run row27704Orientation.signs 10 0x408184904380b48140818490b098908340818130))).map Grid.toRows)
private def box27704_15_gram8_run0 : Option (Grid 12) := box27704_15_gram8_run0Rows.map Grid.ofRows
private theorem box27704_15_gram8_run0_eq : (box27704_15_gram4_right.bind (run row27704Orientation.signs 10 0x408184904380b48140818490b098908340818130)) = box27704_15_gram8_run0 := by decide +kernel

private theorem box27704_15_gram8_run : box27704_15_gram4_right.bind (run row27704Orientation.signs 10 0x408184904380b48140818490b098908340818130) = box27704_15_gram8_run0 :=
  box27704_15_gram8_run0_eq

private def box27704_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram8_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box27704_15_gram8_left : Option (Grid 12) := box27704_15_gram8_leftRows.map Grid.ofRows
private theorem box27704_15_gram8_left_eq : splitChild? row27704Orientation.signs box27704_15_gram8_run0 0 0 2 3 (45722174405493) false = box27704_15_gram8_left := by decide +kernel

private def box27704_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram8_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box27704_15_gram8_right : Option (Grid 12) := box27704_15_gram8_rightRows.map Grid.ofRows
private theorem box27704_15_gram8_right_eq : splitChild? row27704Orientation.signs box27704_15_gram8_run0 0 0 2 3 (45722174405493) true = box27704_15_gram8_right := by decide +kernel

private def box27704_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram8_left.bind (run row27704Orientation.signs 32 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a882969283738286325281a081b451854142b0829692b354a1a48186b9a0b9a1b5ba90b490b980b940b132b032a032a0817321a1b5b263b4827182b432b13242318721923082302130))).map Grid.toRows)
private def box27704_15_gram9_run0 : Option (Grid 12) := box27704_15_gram9_run0Rows.map Grid.ofRows
private theorem box27704_15_gram9_run0_eq : (box27704_15_gram8_left.bind (run row27704Orientation.signs 32 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a882969283738286325281a081b451854142b0829692b354a1a48186b9a0b9a1b5ba90b490b980b940b132b032a032a0817321a1b5b263b4827182b432b13242318721923082302130)) = box27704_15_gram9_run0 := by decide +kernel

private def box27704_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram9_run0.bind (run row27704Orientation.signs 30 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a88296928373828632))).map Grid.toRows)
private def box27704_15_gram9_run32 : Option (Grid 12) := box27704_15_gram9_run32Rows.map Grid.ofRows
private theorem box27704_15_gram9_run32_eq : (box27704_15_gram9_run0.bind (run row27704Orientation.signs 30 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a88296928373828632)) = box27704_15_gram9_run32 := by decide +kernel

private theorem box27704_15_gram9_run : box27704_15_gram8_left.bind (run row27704Orientation.signs 62 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a882969283738286325281a081b451854142b0829692b354a1a48186b9a0b9a1b5ba90b490b980b940b132b032a032a0817321a1b5b263b4827182b432b13242318721923082302130) = box27704_15_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 30 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a882969283738286325281a081b451854142b0829692b354a1a48186b9a0b9a1b5ba90b490b980b940b132b032a032a0817321a1b5b263b4827182b432b13242318721923082302130 box27704_15_gram9_run0_eq (box27704_15_gram9_run32_eq)

def box27704_15_gram9 : Tree 12 := .close 62 0x5284825485b254b042b052a742a7a287829652b39283b482863275325032a480a2b852b842a752b6829665b3928365b8a2b8b0a882969283738286325281a081b451854142b0829692b354a1a48186b9a0b9a1b5ba90b490b980b940b132b032a032a0817321a1b5b263b4827182b432b13242318721923082302130
private theorem box27704_15_gram9_checked : box27704_15_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram9_run (by decide +kernel)

private def box27704_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram8_right.bind (run row27704Orientation.signs 27 0xa2b8a1b554a1a481ba21a1b5ba21a1b5ba21a1b5ba21a1b5ba21a1b5a032ba21a1b5ba21a287a1b5b132ba81b263b132872182302130))).map Grid.toRows)
private def box27704_15_gram10_run0 : Option (Grid 12) := box27704_15_gram10_run0Rows.map Grid.ofRows
private theorem box27704_15_gram10_run0_eq : (box27704_15_gram8_right.bind (run row27704Orientation.signs 27 0xa2b8a1b554a1a481ba21a1b5ba21a1b5ba21a1b5ba21a1b5ba21a1b5a032ba21a1b5ba21a287a1b5b132ba81b263b132872182302130)) = box27704_15_gram10_run0 := by decide +kernel

private theorem box27704_15_gram10_run : box27704_15_gram8_right.bind (run row27704Orientation.signs 27 0xa2b8a1b554a1a481ba21a1b5ba21a1b5ba21a1b5ba21a1b5ba21a1b5a032ba21a1b5ba21a287a1b5b132ba81b263b132872182302130) = box27704_15_gram10_run0 :=
  box27704_15_gram10_run0_eq

private def box27704_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram10_run0 0 0 0 8 (66743566215494) false).map Grid.toRows)
private def box27704_15_gram10_left : Option (Grid 12) := box27704_15_gram10_leftRows.map Grid.ofRows
private theorem box27704_15_gram10_left_eq : splitChild? row27704Orientation.signs box27704_15_gram10_run0 0 0 0 8 (66743566215494) false = box27704_15_gram10_left := by decide +kernel

private def box27704_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram10_run0 0 0 0 8 (66743566215494) true).map Grid.toRows)
private def box27704_15_gram10_right : Option (Grid 12) := box27704_15_gram10_rightRows.map Grid.ofRows
private theorem box27704_15_gram10_right_eq : splitChild? row27704Orientation.signs box27704_15_gram10_run0 0 0 0 8 (66743566215494) true = box27704_15_gram10_right := by decide +kernel

private def box27704_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram10_left.bind (run row27704Orientation.signs 23 0x42b842a7b4a554b3b482a472b451a480438054b8a2b842a7b48254a1a4814281a0814081b4518541849082308130))).map Grid.toRows)
private def box27704_15_gram11_run0 : Option (Grid 12) := box27704_15_gram11_run0Rows.map Grid.ofRows
private theorem box27704_15_gram11_run0_eq : (box27704_15_gram10_left.bind (run row27704Orientation.signs 23 0x42b842a7b4a554b3b482a472b451a480438054b8a2b842a7b48254a1a4814281a0814081b4518541849082308130)) = box27704_15_gram11_run0 := by decide +kernel

private theorem box27704_15_gram11_run : box27704_15_gram10_left.bind (run row27704Orientation.signs 23 0x42b842a7b4a554b3b482a472b451a480438054b8a2b842a7b48254a1a4814281a0814081b4518541849082308130) = box27704_15_gram11_run0 :=
  box27704_15_gram11_run0_eq

def box27704_15_gram11 : Tree 12 := .close 23 0x42b842a7b4a554b3b482a472b451a480438054b8a2b842a7b48254a1a4814281a0814081b4518541849082308130
private theorem box27704_15_gram11_checked : box27704_15_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram11_run (by decide +kernel)

private def box27704_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram10_right.bind (run row27704Orientation.signs 29 0x825454b352b3b26385b2b482b3825281b451854153415421849043802180824042a752b39083b263b38252a1a481a28142814081849082308130))).map Grid.toRows)
private def box27704_15_gram12_run0 : Option (Grid 12) := box27704_15_gram12_run0Rows.map Grid.ofRows
private theorem box27704_15_gram12_run0_eq : (box27704_15_gram10_right.bind (run row27704Orientation.signs 29 0x825454b352b3b26385b2b482b3825281b451854153415421849043802180824042a752b39083b263b38252a1a481a28142814081849082308130)) = box27704_15_gram12_run0 := by decide +kernel

private theorem box27704_15_gram12_run : box27704_15_gram10_right.bind (run row27704Orientation.signs 29 0x825454b352b3b26385b2b482b3825281b451854153415421849043802180824042a752b39083b263b38252a1a481a28142814081849082308130) = box27704_15_gram12_run0 :=
  box27704_15_gram12_run0_eq

def box27704_15_gram12 : Tree 12 := .close 29 0x825454b352b3b26385b2b482b3825281b451854153415421849043802180824042a752b39083b263b38252a1a481a28142814081849082308130
private theorem box27704_15_gram12_checked : box27704_15_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram12_run (by decide +kernel)

def box27704_15_gram10 : Tree 12 := .split 27 0xa2b8a1b554a1a481ba21a1b5ba21a1b5ba21a1b5ba21a1b5ba21a1b5a032ba21a1b5ba21a287a1b5b132ba81b263b132872182302130 0 8 (66743566215494) box27704_15_gram11 box27704_15_gram12
private theorem box27704_15_gram10_checked : box27704_15_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram10_run box27704_15_gram10_left_eq box27704_15_gram10_right_eq box27704_15_gram11_checked box27704_15_gram12_checked

def box27704_15_gram8 : Tree 12 := .split 10 0x408184904380b48140818490b098908340818130 2 3 (45722174405493) box27704_15_gram9 box27704_15_gram10
private theorem box27704_15_gram8_checked : box27704_15_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram8_run box27704_15_gram8_left_eq box27704_15_gram8_right_eq box27704_15_gram9_checked box27704_15_gram10_checked

def box27704_15_gram4 : Tree 12 := .split 3 0xb132b2632130 0 8 (55747005335960) box27704_15_gram5 box27704_15_gram8
private theorem box27704_15_gram4_checked : box27704_15_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram4_run box27704_15_gram4_left_eq box27704_15_gram4_right_eq box27704_15_gram5_checked box27704_15_gram8_checked

private def box27704_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram3_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_15_gram13_run0 : Option (Grid 12) := box27704_15_gram13_run0Rows.map Grid.ofRows
private theorem box27704_15_gram13_run0_eq : (box27704_15_gram3_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_15_gram13_run0 := by decide +kernel

private theorem box27704_15_gram13_run : box27704_15_gram3_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_15_gram13_run0 :=
  box27704_15_gram13_run0_eq

private def box27704_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram13_run0 0 0 0 8 (55747005335960) false).map Grid.toRows)
private def box27704_15_gram13_left : Option (Grid 12) := box27704_15_gram13_leftRows.map Grid.ofRows
private theorem box27704_15_gram13_left_eq : splitChild? row27704Orientation.signs box27704_15_gram13_run0 0 0 0 8 (55747005335960) false = box27704_15_gram13_left := by decide +kernel

private def box27704_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram13_run0 0 0 0 8 (55747005335960) true).map Grid.toRows)
private def box27704_15_gram13_right : Option (Grid 12) := box27704_15_gram13_rightRows.map Grid.ofRows
private theorem box27704_15_gram13_right_eq : splitChild? row27704Orientation.signs box27704_15_gram13_run0 0 0 0 8 (55747005335960) true = box27704_15_gram13_right := by decide +kernel

private def box27704_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram13_left.bind (run row27704Orientation.signs 5 0x40818490918090834081))).map Grid.toRows)
private def box27704_15_gram14_run0 : Option (Grid 12) := box27704_15_gram14_run0Rows.map Grid.ofRows
private theorem box27704_15_gram14_run0_eq : (box27704_15_gram13_left.bind (run row27704Orientation.signs 5 0x40818490918090834081)) = box27704_15_gram14_run0 := by decide +kernel

private theorem box27704_15_gram14_run : box27704_15_gram13_left.bind (run row27704Orientation.signs 5 0x40818490918090834081) = box27704_15_gram14_run0 :=
  box27704_15_gram14_run0_eq

private def box27704_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram14_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box27704_15_gram14_left : Option (Grid 12) := box27704_15_gram14_leftRows.map Grid.ofRows
private theorem box27704_15_gram14_left_eq : splitChild? row27704Orientation.signs box27704_15_gram14_run0 0 0 2 3 (77413779309275) false = box27704_15_gram14_left := by decide +kernel

private def box27704_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram14_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box27704_15_gram14_right : Option (Grid 12) := box27704_15_gram14_rightRows.map Grid.ofRows
private theorem box27704_15_gram14_right_eq : splitChild? row27704Orientation.signs box27704_15_gram14_run0 0 0 2 3 (77413779309275) true = box27704_15_gram14_right := by decide +kernel

private def box27704_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram14_left.bind (run row27704Orientation.signs 7 0x613261b2b132b263b29692312130))).map Grid.toRows)
private def box27704_15_gram15_run0 : Option (Grid 12) := box27704_15_gram15_run0Rows.map Grid.ofRows
private theorem box27704_15_gram15_run0_eq : (box27704_15_gram14_left.bind (run row27704Orientation.signs 7 0x613261b2b132b263b29692312130)) = box27704_15_gram15_run0 := by decide +kernel

private theorem box27704_15_gram15_run : box27704_15_gram14_left.bind (run row27704Orientation.signs 7 0x613261b2b132b263b29692312130) = box27704_15_gram15_run0 :=
  box27704_15_gram15_run0_eq

private def box27704_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram15_run0 0 0 0 8 (44750444456426) false).map Grid.toRows)
private def box27704_15_gram15_left : Option (Grid 12) := box27704_15_gram15_leftRows.map Grid.ofRows
private theorem box27704_15_gram15_left_eq : splitChild? row27704Orientation.signs box27704_15_gram15_run0 0 0 0 8 (44750444456426) false = box27704_15_gram15_left := by decide +kernel

private def box27704_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram15_run0 0 0 0 8 (44750444456426) true).map Grid.toRows)
private def box27704_15_gram15_right : Option (Grid 12) := box27704_15_gram15_rightRows.map Grid.ofRows
private theorem box27704_15_gram15_right_eq : splitChild? row27704Orientation.signs box27704_15_gram15_run0 0 0 0 8 (44750444456426) true = box27704_15_gram15_right := by decide +kernel

private def box27704_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram15_left.bind (run row27704Orientation.signs 15 0x42a7a4804280a2b88296a082ba81a0814081923186218490918082308130))).map Grid.toRows)
private def box27704_15_gram16_run0 : Option (Grid 12) := box27704_15_gram16_run0Rows.map Grid.ofRows
private theorem box27704_15_gram16_run0_eq : (box27704_15_gram15_left.bind (run row27704Orientation.signs 15 0x42a7a4804280a2b88296a082ba81a0814081923186218490918082308130)) = box27704_15_gram16_run0 := by decide +kernel

private theorem box27704_15_gram16_run : box27704_15_gram15_left.bind (run row27704Orientation.signs 15 0x42a7a4804280a2b88296a082ba81a0814081923186218490918082308130) = box27704_15_gram16_run0 :=
  box27704_15_gram16_run0_eq

def box27704_15_gram16 : Tree 12 := .close 15 0x42a7a4804280a2b88296a082ba81a0814081923186218490918082308130
private theorem box27704_15_gram16_checked : box27704_15_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram16_run (by decide +kernel)

private def box27704_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram15_right.bind (run row27704Orientation.signs 32 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a765b35043428140818490a480438065b8a2b881936193a082a081408185415431ba21849043809180a2b8a287a1b59083b182ba81408187218621849082308130))).map Grid.toRows)
private def box27704_15_gram17_run0 : Option (Grid 12) := box27704_15_gram17_run0Rows.map Grid.ofRows
private theorem box27704_15_gram17_run0_eq : (box27704_15_gram15_right.bind (run row27704Orientation.signs 32 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a765b35043428140818490a480438065b8a2b881936193a082a081408185415431ba21849043809180a2b8a287a1b59083b182ba81408187218621849082308130)) = box27704_15_gram17_run0 := by decide +kernel

private def box27704_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram17_run0.bind (run row27704Orientation.signs 18 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a7))).map Grid.toRows)
private def box27704_15_gram17_run32 : Option (Grid 12) := box27704_15_gram17_run32Rows.map Grid.ofRows
private theorem box27704_15_gram17_run32_eq : (box27704_15_gram17_run0.bind (run row27704Orientation.signs 18 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a7)) = box27704_15_gram17_run32 := by decide +kernel

private theorem box27704_15_gram17_run : box27704_15_gram15_right.bind (run row27704Orientation.signs 50 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a765b35043428140818490a480438065b8a2b881936193a082a081408185415431ba21849043809180a2b8a287a1b59083b182ba81408187218621849082308130) = box27704_15_gram17_run32 :=
  run_from_eq row27704Orientation.signs 32 18 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a765b35043428140818490a480438065b8a2b881936193a082a081408185415431ba21849043809180a2b8a287a1b59083b182ba81408187218621849082308130 box27704_15_gram17_run0_eq (box27704_15_gram17_run32_eq)

def box27704_15_gram17 : Tree 12 := .close 50 0xb28585b452b4b28454b3b4535243b48254325261b45185415431849052808240432042a765b35043428140818490a480438065b8a2b881936193a082a081408185415431ba21849043809180a2b8a287a1b59083b182ba81408187218621849082308130
private theorem box27704_15_gram17_checked : box27704_15_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram17_run (by decide +kernel)

def box27704_15_gram15 : Tree 12 := .split 7 0x613261b2b132b263b29692312130 0 8 (44750444456426) box27704_15_gram16 box27704_15_gram17
private theorem box27704_15_gram15_checked : box27704_15_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram15_run box27704_15_gram15_left_eq box27704_15_gram15_right_eq box27704_15_gram16_checked box27704_15_gram17_checked

private def box27704_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram14_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_15_gram18_run0 : Option (Grid 12) := box27704_15_gram18_run0Rows.map Grid.ofRows
private theorem box27704_15_gram18_run0_eq : (box27704_15_gram14_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_15_gram18_run0 := by decide +kernel

private theorem box27704_15_gram18_run : box27704_15_gram14_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_15_gram18_run0 :=
  box27704_15_gram18_run0_eq

private def box27704_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram18_run0 0 0 0 8 (44750444456426) false).map Grid.toRows)
private def box27704_15_gram18_left : Option (Grid 12) := box27704_15_gram18_leftRows.map Grid.ofRows
private theorem box27704_15_gram18_left_eq : splitChild? row27704Orientation.signs box27704_15_gram18_run0 0 0 0 8 (44750444456426) false = box27704_15_gram18_left := by decide +kernel

private def box27704_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram18_run0 0 0 0 8 (44750444456426) true).map Grid.toRows)
private def box27704_15_gram18_right : Option (Grid 12) := box27704_15_gram18_rightRows.map Grid.ofRows
private theorem box27704_15_gram18_right_eq : splitChild? row27704Orientation.signs box27704_15_gram18_run0 0 0 0 8 (44750444456426) true = box27704_15_gram18_right := by decide +kernel

private def box27704_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram18_left.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082854186206098829654b3b482b451b431862161b2b1824380b26350435431923184904380b296b19361939183908343814281a081408192318490918082308130))).map Grid.toRows)
private def box27704_15_gram19_run0 : Option (Grid 12) := box27704_15_gram19_run0Rows.map Grid.ofRows
private theorem box27704_15_gram19_run0_eq : (box27704_15_gram18_left.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082854186206098829654b3b482b451b431862161b2b1824380b26350435431923184904380b296b19361939183908343814281a081408192318490918082308130)) = box27704_15_gram19_run0 := by decide +kernel

private def box27704_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram19_run0.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082))).map Grid.toRows)
private def box27704_15_gram19_run32 : Option (Grid 12) := box27704_15_gram19_run32Rows.map Grid.ofRows
private theorem box27704_15_gram19_run32_eq : (box27704_15_gram19_run0.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082)) = box27704_15_gram19_run32 := by decide +kernel

private def box27704_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram19_run32.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a274))).map Grid.toRows)
private def box27704_15_gram19_run64 : Option (Grid 12) := box27704_15_gram19_run64Rows.map Grid.ofRows
private theorem box27704_15_gram19_run64_eq : (box27704_15_gram19_run32.bind (run row27704Orientation.signs 32 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a274)) = box27704_15_gram19_run64 := by decide +kernel

private def box27704_15_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram19_run64.bind (run row27704Orientation.signs 4 0xa6b8a095a165a082))).map Grid.toRows)
private def box27704_15_gram19_run96 : Option (Grid 12) := box27704_15_gram19_run96Rows.map Grid.ofRows
private theorem box27704_15_gram19_run96_eq : (box27704_15_gram19_run64.bind (run row27704Orientation.signs 4 0xa6b8a095a165a082)) = box27704_15_gram19_run96 := by decide +kernel

private theorem box27704_15_gram19_run : box27704_15_gram18_left.bind (run row27704Orientation.signs 100 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082854186206098829654b3b482b451b431862161b2b1824380b26350435431923184904380b296b19361939183908343814281a081408192318490918082308130) = box27704_15_gram19_run96 :=
  run_from_eq row27704Orientation.signs 32 68 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082854186206098829654b3b482b451b431862161b2b1824380b26350435431923184904380b296b19361939183908343814281a081408192318490918082308130 box27704_15_gram19_run0_eq (run_from_eq row27704Orientation.signs 32 36 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082 box27704_15_gram19_run32_eq (run_from_eq row27704Orientation.signs 32 4 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a274 box27704_15_gram19_run64_eq (box27704_15_gram19_run96_eq)))

private def box27704_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram19_run96 0 0 2 3 (85336680535221) false).map Grid.toRows)
private def box27704_15_gram19_left : Option (Grid 12) := box27704_15_gram19_leftRows.map Grid.ofRows
private theorem box27704_15_gram19_left_eq : splitChild? row27704Orientation.signs box27704_15_gram19_run96 0 0 2 3 (85336680535221) false = box27704_15_gram19_left := by decide +kernel

private def box27704_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram19_run96 0 0 2 3 (85336680535221) true).map Grid.toRows)
private def box27704_15_gram19_right : Option (Grid 12) := box27704_15_gram19_rightRows.map Grid.ofRows
private theorem box27704_15_gram19_right_eq : splitChild? row27704Orientation.signs box27704_15_gram19_run96 0 0 2 3 (85336680535221) true = box27704_15_gram19_right := by decide +kernel

private def box27704_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram19_left.bind (run row27704Orientation.signs 5 0x842142a7a261a4802130))).map Grid.toRows)
private def box27704_15_gram20_run0 : Option (Grid 12) := box27704_15_gram20_run0Rows.map Grid.ofRows
private theorem box27704_15_gram20_run0_eq : (box27704_15_gram19_left.bind (run row27704Orientation.signs 5 0x842142a7a261a4802130)) = box27704_15_gram20_run0 := by decide +kernel

private theorem box27704_15_gram20_run : box27704_15_gram19_left.bind (run row27704Orientation.signs 5 0x842142a7a261a4802130) = box27704_15_gram20_run0 :=
  box27704_15_gram20_run0_eq

def box27704_15_gram20 : Tree 12 := .close 5 0x842142a7a261a4802130
private theorem box27704_15_gram20_checked : box27704_15_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram20_run (by decide +kernel)

private def box27704_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram19_right.bind (run row27704Orientation.signs 6 0x42a74281a261a48082302130))).map Grid.toRows)
private def box27704_15_gram21_run0 : Option (Grid 12) := box27704_15_gram21_run0Rows.map Grid.ofRows
private theorem box27704_15_gram21_run0_eq : (box27704_15_gram19_right.bind (run row27704Orientation.signs 6 0x42a74281a261a48082302130)) = box27704_15_gram21_run0 := by decide +kernel

private theorem box27704_15_gram21_run : box27704_15_gram19_right.bind (run row27704Orientation.signs 6 0x42a74281a261a48082302130) = box27704_15_gram21_run0 :=
  box27704_15_gram21_run0_eq

def box27704_15_gram21 : Tree 12 := .close 6 0x42a74281a261a48082302130
private theorem box27704_15_gram21_checked : box27704_15_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram21_run (by decide +kernel)

def box27704_15_gram19 : Tree 12 := .split 100 0xa6b8a095a165a082a081a261ba21a62195215021a6b852b8a1658541ba21a6215480a6b8a165a2749541ba21a62185215021a480a6b852b8a1b5a08152618541ba218621a1b5a27454b36132b451ba21a48061206098a1b5a274b482b182a0824281a081ba21a480862060988296a1b5a27465b3b182a082ba814281a480862065b860988296a082854186206098829654b3b482b451b431862161b2b1824380b26350435431923184904380b296b19361939183908343814281a081408192318490918082308130 2 3 (85336680535221) box27704_15_gram20 box27704_15_gram21
private theorem box27704_15_gram19_checked : box27704_15_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram19_run box27704_15_gram19_left_eq box27704_15_gram19_right_eq box27704_15_gram20_checked box27704_15_gram21_checked

private def box27704_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram18_right.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba8142814081854154318490a4804380918061b5a2748193b182a082b1324281a08140818490a48091808193b263a081408184909180a287b29692839083a182a082408182308130))).map Grid.toRows)
private def box27704_15_gram22_run0 : Option (Grid 12) := box27704_15_gram22_run0Rows.map Grid.ofRows
private theorem box27704_15_gram22_run0_eq : (box27704_15_gram18_right.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba8142814081854154318490a4804380918061b5a2748193b182a082b1324281a08140818490a48091808193b263a081408184909180a287b29692839083a182a082408182308130)) = box27704_15_gram22_run0 := by decide +kernel

private def box27704_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram22_run0.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba81428140818541))).map Grid.toRows)
private def box27704_15_gram22_run32 : Option (Grid 12) := box27704_15_gram22_run32Rows.map Grid.ofRows
private theorem box27704_15_gram22_run32_eq : (box27704_15_gram22_run0.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba81428140818541)) = box27704_15_gram22_run32 := by decide +kernel

private def box27704_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram22_run32.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21))).map Grid.toRows)
private def box27704_15_gram22_run64 : Option (Grid 12) := box27704_15_gram22_run64Rows.map Grid.ofRows
private theorem box27704_15_gram22_run64_eq : (box27704_15_gram22_run32.bind (run row27704Orientation.signs 32 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21)) = box27704_15_gram22_run64 := by decide +kernel

private def box27704_15_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram22_run64.bind (run row27704Orientation.signs 10 0xa084a082a472a281a0818490a48042a7a165a274))).map Grid.toRows)
private def box27704_15_gram22_run96 : Option (Grid 12) := box27704_15_gram22_run96Rows.map Grid.ofRows
private theorem box27704_15_gram22_run96_eq : (box27704_15_gram22_run64.bind (run row27704Orientation.signs 10 0xa084a082a472a281a0818490a48042a7a165a274)) = box27704_15_gram22_run96 := by decide +kernel

private theorem box27704_15_gram22_run : box27704_15_gram18_right.bind (run row27704Orientation.signs 106 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba8142814081854154318490a4804380918061b5a2748193b182a082b1324281a08140818490a48091808193b263a081408184909180a287b29692839083a182a082408182308130) = box27704_15_gram22_run96 :=
  run_from_eq row27704Orientation.signs 32 74 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba8142814081854154318490a4804380918061b5a2748193b182a082b1324281a08140818490a48091808193b263a081408184909180a287b29692839083a182a082408182308130 box27704_15_gram22_run0_eq (run_from_eq row27704Orientation.signs 32 42 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba81428140818541 box27704_15_gram22_run32_eq (run_from_eq row27704Orientation.signs 32 10 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21 box27704_15_gram22_run64_eq (box27704_15_gram22_run96_eq)))

def box27704_15_gram22 : Tree 12 := .close 106 0xa084a082a472a281a0818490a48042a7a165a274a083a472a2814281a621a321a480a6b8a165a2748193a083a082a28142814081ba21a6218621a3218490a4809180a6b8a2b8a165a2748193a08242814081ba21a6218490a4809180a6b8a165a27465b38193a082ba8142814081a621a4809180a6b865b8a1b5a2748193a08286218490a480a274a0826132ba8142814081854154318490a4804380918061b5a2748193b182a082b1324281a08140818490a48091808193b263a081408184909180a287b29692839083a182a082408182308130
private theorem box27704_15_gram22_checked : box27704_15_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram22_run (by decide +kernel)

def box27704_15_gram18 : Tree 12 := .split 1 0x2130 0 8 (44750444456426) box27704_15_gram19 box27704_15_gram22
private theorem box27704_15_gram18_checked : box27704_15_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram18_run box27704_15_gram18_left_eq box27704_15_gram18_right_eq box27704_15_gram19_checked box27704_15_gram22_checked

def box27704_15_gram14 : Tree 12 := .split 5 0x40818490918090834081 2 3 (77413779309275) box27704_15_gram15 box27704_15_gram18
private theorem box27704_15_gram14_checked : box27704_15_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram14_run box27704_15_gram14_left_eq box27704_15_gram14_right_eq box27704_15_gram15_checked box27704_15_gram18_checked

private def box27704_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram13_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130))).map Grid.toRows)
private def box27704_15_gram23_run0 : Option (Grid 12) := box27704_15_gram23_run0Rows.map Grid.ofRows
private theorem box27704_15_gram23_run0_eq : (box27704_15_gram13_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130)) = box27704_15_gram23_run0 := by decide +kernel

private theorem box27704_15_gram23_run : box27704_15_gram13_right.bind (run row27704Orientation.signs 10 0x40818490b2964081923184909180908340818130) = box27704_15_gram23_run0 :=
  box27704_15_gram23_run0_eq

private def box27704_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram23_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box27704_15_gram23_left : Option (Grid 12) := box27704_15_gram23_leftRows.map Grid.ofRows
private theorem box27704_15_gram23_left_eq : splitChild? row27704Orientation.signs box27704_15_gram23_run0 0 0 2 3 (77413779309275) false = box27704_15_gram23_left := by decide +kernel

private def box27704_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram23_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box27704_15_gram23_right : Option (Grid 12) := box27704_15_gram23_rightRows.map Grid.ofRows
private theorem box27704_15_gram23_right_eq : splitChild? row27704Orientation.signs box27704_15_gram23_run0 0 0 2 3 (77413779309275) true = box27704_15_gram23_right := by decide +kernel

private def box27704_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram23_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130))).map Grid.toRows)
private def box27704_15_gram24_run0 : Option (Grid 12) := box27704_15_gram24_run0Rows.map Grid.ofRows
private theorem box27704_15_gram24_run0_eq : (box27704_15_gram23_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130)) = box27704_15_gram24_run0 := by decide +kernel

private theorem box27704_15_gram24_run : box27704_15_gram23_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130) = box27704_15_gram24_run0 :=
  box27704_15_gram24_run0_eq

private def box27704_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram24_run0 0 0 0 8 (66743566215494) false).map Grid.toRows)
private def box27704_15_gram24_left : Option (Grid 12) := box27704_15_gram24_leftRows.map Grid.ofRows
private theorem box27704_15_gram24_left_eq : splitChild? row27704Orientation.signs box27704_15_gram24_run0 0 0 0 8 (66743566215494) false = box27704_15_gram24_left := by decide +kernel

private def box27704_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram24_run0 0 0 0 8 (66743566215494) true).map Grid.toRows)
private def box27704_15_gram24_right : Option (Grid 12) := box27704_15_gram24_rightRows.map Grid.ofRows
private theorem box27704_15_gram24_right_eq : splitChild? row27704Orientation.signs box27704_15_gram24_run0 0 0 0 8 (66743566215494) true = box27704_15_gram24_right := by decide +kernel

private def box27704_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram24_left.bind (run row27704Orientation.signs 22 0x842042a7a281a480a1b5a082a281a0814081ba218490a287a1b59083b1828742428140818721849082308130))).map Grid.toRows)
private def box27704_15_gram25_run0 : Option (Grid 12) := box27704_15_gram25_run0Rows.map Grid.ofRows
private theorem box27704_15_gram25_run0_eq : (box27704_15_gram24_left.bind (run row27704Orientation.signs 22 0x842042a7a281a480a1b5a082a281a0814081ba218490a287a1b59083b1828742428140818721849082308130)) = box27704_15_gram25_run0 := by decide +kernel

private theorem box27704_15_gram25_run : box27704_15_gram24_left.bind (run row27704Orientation.signs 22 0x842042a7a281a480a1b5a082a281a0814081ba218490a287a1b59083b1828742428140818721849082308130) = box27704_15_gram25_run0 :=
  box27704_15_gram25_run0_eq

def box27704_15_gram25 : Tree 12 := .close 22 0x842042a7a281a480a1b5a082a281a0814081ba218490a287a1b59083b1828742428140818721849082308130
private theorem box27704_15_gram25_checked : box27704_15_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram25_run (by decide +kernel)

private def box27704_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram24_right.bind (run row27704Orientation.signs 22 0xa084a082a472a281849042a7a1b5a274a472ba81a481a281428140818490a287a1b59083b182874182308130))).map Grid.toRows)
private def box27704_15_gram26_run0 : Option (Grid 12) := box27704_15_gram26_run0Rows.map Grid.ofRows
private theorem box27704_15_gram26_run0_eq : (box27704_15_gram24_right.bind (run row27704Orientation.signs 22 0xa084a082a472a281849042a7a1b5a274a472ba81a481a281428140818490a287a1b59083b182874182308130)) = box27704_15_gram26_run0 := by decide +kernel

private theorem box27704_15_gram26_run : box27704_15_gram24_right.bind (run row27704Orientation.signs 22 0xa084a082a472a281849042a7a1b5a274a472ba81a481a281428140818490a287a1b59083b182874182308130) = box27704_15_gram26_run0 :=
  box27704_15_gram26_run0_eq

def box27704_15_gram26 : Tree 12 := .close 22 0xa084a082a472a281849042a7a1b5a274a472ba81a481a281428140818490a287a1b59083b182874182308130
private theorem box27704_15_gram26_checked : box27704_15_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram26_run (by decide +kernel)

def box27704_15_gram24 : Tree 12 := .split 4 0xba81b132b2632130 0 8 (66743566215494) box27704_15_gram25 box27704_15_gram26
private theorem box27704_15_gram24_checked : box27704_15_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram24_run box27704_15_gram24_left_eq box27704_15_gram24_right_eq box27704_15_gram25_checked box27704_15_gram26_checked

private def box27704_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram23_right.bind (run row27704Orientation.signs 6 0xb132b263b296928382302130))).map Grid.toRows)
private def box27704_15_gram27_run0 : Option (Grid 12) := box27704_15_gram27_run0Rows.map Grid.ofRows
private theorem box27704_15_gram27_run0_eq : (box27704_15_gram23_right.bind (run row27704Orientation.signs 6 0xb132b263b296928382302130)) = box27704_15_gram27_run0 := by decide +kernel

private theorem box27704_15_gram27_run : box27704_15_gram23_right.bind (run row27704Orientation.signs 6 0xb132b263b296928382302130) = box27704_15_gram27_run0 :=
  box27704_15_gram27_run0_eq

private def box27704_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram27_run0 0 0 0 8 (66743566215494) false).map Grid.toRows)
private def box27704_15_gram27_left : Option (Grid 12) := box27704_15_gram27_leftRows.map Grid.ofRows
private theorem box27704_15_gram27_left_eq : splitChild? row27704Orientation.signs box27704_15_gram27_run0 0 0 0 8 (66743566215494) false = box27704_15_gram27_left := by decide +kernel

private def box27704_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram27_run0 0 0 0 8 (66743566215494) true).map Grid.toRows)
private def box27704_15_gram27_right : Option (Grid 12) := box27704_15_gram27_rightRows.map Grid.ofRows
private theorem box27704_15_gram27_right_eq : splitChild? row27704Orientation.signs box27704_15_gram27_run0 0 0 0 8 (66743566215494) true = box27704_15_gram27_right := by decide +kernel

private def box27704_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram27_left.bind (run row27704Orientation.signs 27 0xa274a382a480a274a490a082a274a490a082a27442814081a4908490a480a082a2878742428140818490908361b2b182408182308130))).map Grid.toRows)
private def box27704_15_gram28_run0 : Option (Grid 12) := box27704_15_gram28_run0Rows.map Grid.ofRows
private theorem box27704_15_gram28_run0_eq : (box27704_15_gram27_left.bind (run row27704Orientation.signs 27 0xa274a382a480a274a490a082a274a490a082a27442814081a4908490a480a082a2878742428140818490908361b2b182408182308130)) = box27704_15_gram28_run0 := by decide +kernel

private theorem box27704_15_gram28_run : box27704_15_gram27_left.bind (run row27704Orientation.signs 27 0xa274a382a480a274a490a082a274a490a082a27442814081a4908490a480a082a2878742428140818490908361b2b182408182308130) = box27704_15_gram28_run0 :=
  box27704_15_gram28_run0_eq

private def box27704_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram28_run0 0 0 2 3 (85336680535221) false).map Grid.toRows)
private def box27704_15_gram28_left : Option (Grid 12) := box27704_15_gram28_leftRows.map Grid.ofRows
private theorem box27704_15_gram28_left_eq : splitChild? row27704Orientation.signs box27704_15_gram28_run0 0 0 2 3 (85336680535221) false = box27704_15_gram28_left := by decide +kernel

private def box27704_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram28_run0 0 0 2 3 (85336680535221) true).map Grid.toRows)
private def box27704_15_gram28_right : Option (Grid 12) := box27704_15_gram28_rightRows.map Grid.ofRows
private theorem box27704_15_gram28_right_eq : splitChild? row27704Orientation.signs box27704_15_gram28_run0 0 0 2 3 (85336680535221) true = box27704_15_gram28_right := by decide +kernel

private def box27704_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram28_left.bind (run row27704Orientation.signs 11 0xa284a274a472a281a1b5a274b182ba32428182302130))).map Grid.toRows)
private def box27704_15_gram29_run0 : Option (Grid 12) := box27704_15_gram29_run0Rows.map Grid.ofRows
private theorem box27704_15_gram29_run0_eq : (box27704_15_gram28_left.bind (run row27704Orientation.signs 11 0xa284a274a472a281a1b5a274b182ba32428182302130)) = box27704_15_gram29_run0 := by decide +kernel

private theorem box27704_15_gram29_run : box27704_15_gram28_left.bind (run row27704Orientation.signs 11 0xa284a274a472a281a1b5a274b182ba32428182302130) = box27704_15_gram29_run0 :=
  box27704_15_gram29_run0_eq

def box27704_15_gram29 : Tree 12 := .close 11 0xa284a274a472a281a1b5a274b182ba32428182302130
private theorem box27704_15_gram29_checked : box27704_15_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram29_run (by decide +kernel)

private def box27704_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram28_right.bind (run row27704Orientation.signs 16 0xb162b152b25152a8a297974285415421a27452b3928361324281523182302130))).map Grid.toRows)
private def box27704_15_gram30_run0 : Option (Grid 12) := box27704_15_gram30_run0Rows.map Grid.ofRows
private theorem box27704_15_gram30_run0_eq : (box27704_15_gram28_right.bind (run row27704Orientation.signs 16 0xb162b152b25152a8a297974285415421a27452b3928361324281523182302130)) = box27704_15_gram30_run0 := by decide +kernel

private theorem box27704_15_gram30_run : box27704_15_gram28_right.bind (run row27704Orientation.signs 16 0xb162b152b25152a8a297974285415421a27452b3928361324281523182302130) = box27704_15_gram30_run0 :=
  box27704_15_gram30_run0_eq

def box27704_15_gram30 : Tree 12 := .close 16 0xb162b152b25152a8a297974285415421a27452b3928361324281523182302130
private theorem box27704_15_gram30_checked : box27704_15_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram30_run (by decide +kernel)

def box27704_15_gram28 : Tree 12 := .split 27 0xa274a382a480a274a490a082a274a490a082a27442814081a4908490a480a082a2878742428140818490908361b2b182408182308130 2 3 (85336680535221) box27704_15_gram29 box27704_15_gram30
private theorem box27704_15_gram28_checked : box27704_15_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram28_run box27704_15_gram28_left_eq box27704_15_gram28_right_eq box27704_15_gram29_checked box27704_15_gram30_checked

private def box27704_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram27_right.bind (run row27704Orientation.signs 32 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490a4804280a274a08240818621a4908490a4804280a287a08287426132428140818490918061206098a2879283a083908387428632428140818741849082308130))).map Grid.toRows)
private def box27704_15_gram31_run0 : Option (Grid 12) := box27704_15_gram31_run0Rows.map Grid.ofRows
private theorem box27704_15_gram31_run0_eq : (box27704_15_gram27_right.bind (run row27704Orientation.signs 32 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490a4804280a274a08240818621a4908490a4804280a287a08287426132428140818490918061206098a2879283a083908387428632428140818741849082308130)) = box27704_15_gram31_run0 := by decide +kernel

private def box27704_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram31_run0.bind (run row27704Orientation.signs 32 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490))).map Grid.toRows)
private def box27704_15_gram31_run32 : Option (Grid 12) := box27704_15_gram31_run32Rows.map Grid.ofRows
private theorem box27704_15_gram31_run32_eq : (box27704_15_gram31_run0.bind (run row27704Orientation.signs 32 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490)) = box27704_15_gram31_run32 := by decide +kernel

private def box27704_15_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram31_run32.bind (run row27704Orientation.signs 13 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182))).map Grid.toRows)
private def box27704_15_gram31_run64 : Option (Grid 12) := box27704_15_gram31_run64Rows.map Grid.ofRows
private theorem box27704_15_gram31_run64_eq : (box27704_15_gram31_run32.bind (run row27704Orientation.signs 13 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182)) = box27704_15_gram31_run64 := by decide +kernel

private theorem box27704_15_gram31_run : box27704_15_gram27_right.bind (run row27704Orientation.signs 77 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490a4804280a274a08240818621a4908490a4804280a287a08287426132428140818490918061206098a2879283a083908387428632428140818741849082308130) = box27704_15_gram31_run64 :=
  run_from_eq row27704Orientation.signs 32 45 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490a4804280a274a08240818621a4908490a4804280a287a08287426132428140818490918061206098a2879283a083908387428632428140818741849082308130 box27704_15_gram31_run0_eq (run_from_eq row27704Orientation.signs 32 13 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490 box27704_15_gram31_run32_eq (box27704_15_gram31_run64_eq))

def box27704_15_gram31 : Tree 12 := .close 77 0x219661a5a18465b3a47265b1a281a621a490a1b5b1a5a274a182a082ba32a281a490a6b8a1b5a274a382a182a082ba32a681a490a274a382a082a490a480a274a082a490a4804280a274a0824081a4908490a480a274a082a490a4804280a274a08240818621a4908490a4804280a287a08287426132428140818490918061206098a2879283a083908387428632428140818741849082308130
private theorem box27704_15_gram31_checked : box27704_15_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram31_run (by decide +kernel)

def box27704_15_gram27 : Tree 12 := .split 6 0xb132b263b296928382302130 0 8 (66743566215494) box27704_15_gram28 box27704_15_gram31
private theorem box27704_15_gram27_checked : box27704_15_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram27_run box27704_15_gram27_left_eq box27704_15_gram27_right_eq box27704_15_gram28_checked box27704_15_gram31_checked

def box27704_15_gram23 : Tree 12 := .split 10 0x40818490b2964081923184909180908340818130 2 3 (77413779309275) box27704_15_gram24 box27704_15_gram27
private theorem box27704_15_gram23_checked : box27704_15_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram23_run box27704_15_gram23_left_eq box27704_15_gram23_right_eq box27704_15_gram24_checked box27704_15_gram27_checked

def box27704_15_gram13 : Tree 12 := .split 1 0x2130 0 8 (55747005335960) box27704_15_gram14 box27704_15_gram23
private theorem box27704_15_gram13_checked : box27704_15_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram13_run box27704_15_gram13_left_eq box27704_15_gram13_right_eq box27704_15_gram14_checked box27704_15_gram23_checked

def box27704_15_gram3 : Tree 12 := .split 1 0xb083 2 3 (61567976857384) box27704_15_gram4 box27704_15_gram13
theorem box27704_15_gram3_checked : box27704_15_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram3_run box27704_15_gram3_left_eq box27704_15_gram3_right_eq box27704_15_gram4_checked box27704_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
