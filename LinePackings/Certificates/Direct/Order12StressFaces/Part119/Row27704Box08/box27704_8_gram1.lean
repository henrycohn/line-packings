module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box08.Bounds

/-! # Gram checks for row 27704 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_8_gram1_run : box27704_8_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_8_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_8_gram0_left

private def box27704_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram0_left 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box27704_8_gram1_left : Option (Grid 12) := box27704_8_gram1_leftRows.map Grid.ofRows
private theorem box27704_8_gram1_left_eq : splitChild? row27704Orientation.signs box27704_8_gram0_left 0 0 2 3 (87516924182672) false = box27704_8_gram1_left := by decide +kernel

private def box27704_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram0_left 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box27704_8_gram1_right : Option (Grid 12) := box27704_8_gram1_rightRows.map Grid.ofRows
private theorem box27704_8_gram1_right_eq : splitChild? row27704Orientation.signs box27704_8_gram0_left 0 0 2 3 (87516924182672) true = box27704_8_gram1_right := by decide +kernel

private theorem box27704_8_gram2_run : box27704_8_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_8_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_8_gram1_left

private def box27704_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram1_left 0 0 0 8 (71693881273668) false).map Grid.toRows)
private def box27704_8_gram2_left : Option (Grid 12) := box27704_8_gram2_leftRows.map Grid.ofRows
private theorem box27704_8_gram2_left_eq : splitChild? row27704Orientation.signs box27704_8_gram1_left 0 0 0 8 (71693881273668) false = box27704_8_gram2_left := by decide +kernel

private def box27704_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram1_left 0 0 0 8 (71693881273668) true).map Grid.toRows)
private def box27704_8_gram2_right : Option (Grid 12) := box27704_8_gram2_rightRows.map Grid.ofRows
private theorem box27704_8_gram2_right_eq : splitChild? row27704Orientation.signs box27704_8_gram1_left 0 0 0 8 (71693881273668) true = box27704_8_gram2_right := by decide +kernel

private def box27704_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram2_left.bind (run row27704Orientation.signs 5 0x40818490b08340819180))).map Grid.toRows)
private def box27704_8_gram3_run0 : Option (Grid 12) := box27704_8_gram3_run0Rows.map Grid.ofRows
private theorem box27704_8_gram3_run0_eq : (box27704_8_gram2_left.bind (run row27704Orientation.signs 5 0x40818490b08340819180)) = box27704_8_gram3_run0 := by decide +kernel

private theorem box27704_8_gram3_run : box27704_8_gram2_left.bind (run row27704Orientation.signs 5 0x40818490b08340819180) = box27704_8_gram3_run0 :=
  box27704_8_gram3_run0_eq

private def box27704_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram3_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box27704_8_gram3_left : Option (Grid 12) := box27704_8_gram3_leftRows.map Grid.ofRows
private theorem box27704_8_gram3_left_eq : splitChild? row27704Orientation.signs box27704_8_gram3_run0 0 0 2 3 (54873979290382) false = box27704_8_gram3_left := by decide +kernel

private def box27704_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram3_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box27704_8_gram3_right : Option (Grid 12) := box27704_8_gram3_rightRows.map Grid.ofRows
private theorem box27704_8_gram3_right_eq : splitChild? row27704Orientation.signs box27704_8_gram3_run0 0 0 2 3 (54873979290382) true = box27704_8_gram3_right := by decide +kernel

private def box27704_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram3_left.bind (run row27704Orientation.signs 11 0x8532502152b3b132b032a032a28752b6b26382302130))).map Grid.toRows)
private def box27704_8_gram4_run0 : Option (Grid 12) := box27704_8_gram4_run0Rows.map Grid.ofRows
private theorem box27704_8_gram4_run0_eq : (box27704_8_gram3_left.bind (run row27704Orientation.signs 11 0x8532502152b3b132b032a032a28752b6b26382302130)) = box27704_8_gram4_run0 := by decide +kernel

private theorem box27704_8_gram4_run : box27704_8_gram3_left.bind (run row27704Orientation.signs 11 0x8532502152b3b132b032a032a28752b6b26382302130) = box27704_8_gram4_run0 :=
  box27704_8_gram4_run0_eq

private def box27704_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram4_run0 0 0 0 8 (49124060435795) false).map Grid.toRows)
private def box27704_8_gram4_left : Option (Grid 12) := box27704_8_gram4_leftRows.map Grid.ofRows
private theorem box27704_8_gram4_left_eq : splitChild? row27704Orientation.signs box27704_8_gram4_run0 0 0 0 8 (49124060435795) false = box27704_8_gram4_left := by decide +kernel

private def box27704_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram4_run0 0 0 0 8 (49124060435795) true).map Grid.toRows)
private def box27704_8_gram4_right : Option (Grid 12) := box27704_8_gram4_rightRows.map Grid.ofRows
private theorem box27704_8_gram4_right_eq : splitChild? row27704Orientation.signs box27704_8_gram4_run0 0 0 0 8 (49124060435795) true = box27704_8_gram4_right := by decide +kernel

private def box27704_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram4_left.bind (run row27704Orientation.signs 20 0x50b4b084508485b2b48285215021849054804280218052b882b552814081b4518541849054808230))).map Grid.toRows)
private def box27704_8_gram5_run0 : Option (Grid 12) := box27704_8_gram5_run0Rows.map Grid.ofRows
private theorem box27704_8_gram5_run0_eq : (box27704_8_gram4_left.bind (run row27704Orientation.signs 20 0x50b4b084508485b2b48285215021849054804280218052b882b552814081b4518541849054808230)) = box27704_8_gram5_run0 := by decide +kernel

private theorem box27704_8_gram5_run : box27704_8_gram4_left.bind (run row27704Orientation.signs 20 0x50b4b084508485b2b48285215021849054804280218052b882b552814081b4518541849054808230) = box27704_8_gram5_run0 :=
  box27704_8_gram5_run0_eq

def box27704_8_gram5 : Tree 12 := .close 20 0x50b4b084508485b2b48285215021849054804280218052b882b552814081b4518541849054808230
private theorem box27704_8_gram5_checked : box27704_8_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram5_run (by decide +kernel)

private def box27704_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram4_right.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a0814081854150415021849095802180b45095405410a1b5ba85b08481938253a352b481528140818541504184909580548091809083853252814081b4518541849054808130))).map Grid.toRows)
private def box27704_8_gram6_run0 : Option (Grid 12) := box27704_8_gram6_run0Rows.map Grid.ofRows
private theorem box27704_8_gram6_run0_eq : (box27704_8_gram4_right.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a0814081854150415021849095802180b45095405410a1b5ba85b08481938253a352b481528140818541504184909580548091809083853252814081b4518541849054808130)) = box27704_8_gram6_run0 := by decide +kernel

private def box27704_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram6_run0.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a08140818541))).map Grid.toRows)
private def box27704_8_gram6_run32 : Option (Grid 12) := box27704_8_gram6_run32Rows.map Grid.ofRows
private theorem box27704_8_gram6_run32_eq : (box27704_8_gram6_run0.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a08140818541)) = box27704_8_gram6_run32 := by decide +kernel

private def box27704_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram6_run32.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193))).map Grid.toRows)
private def box27704_8_gram6_run64 : Option (Grid 12) := box27704_8_gram6_run64Rows.map Grid.ofRows
private theorem box27704_8_gram6_run64_eq : (box27704_8_gram6_run32.bind (run row27704Orientation.signs 32 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193)) = box27704_8_gram6_run64 := by decide +kernel

private def box27704_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram6_run64.bind (run row27704Orientation.signs 10 0x825454b3524385b284b243b2b482b38252818541))).map Grid.toRows)
private def box27704_8_gram6_run96 : Option (Grid 12) := box27704_8_gram6_run96Rows.map Grid.ofRows
private theorem box27704_8_gram6_run96_eq : (box27704_8_gram6_run64.bind (run row27704Orientation.signs 10 0x825454b3524385b284b243b2b482b38252818541)) = box27704_8_gram6_run96 := by decide +kernel

private theorem box27704_8_gram6_run : box27704_8_gram4_right.bind (run row27704Orientation.signs 106 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a0814081854150415021849095802180b45095405410a1b5ba85b08481938253a352b481528140818541504184909580548091809083853252814081b4518541849054808130) = box27704_8_gram6_run96 :=
  run_from_eq row27704Orientation.signs 32 74 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a0814081854150415021849095802180b45095405410a1b5ba85b08481938253a352b481528140818541504184909580548091809083853252814081b4518541849054808130 box27704_8_gram6_run0_eq (run_from_eq row27704Orientation.signs 32 42 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a08140818541 box27704_8_gram6_run32_eq (run_from_eq row27704Orientation.signs 32 10 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193 box27704_8_gram6_run64_eq (box27704_8_gram6_run96_eq)))

def box27704_8_gram6 : Tree 12 := .close 106 0x825454b3524385b284b243b2b482b38252818541852154b043802180b450824042b842a782b4b08452b38193b453b48250324081a251534154b08490a480438091802180b45042a7a1b5a09582b4b08452b38193b482ba32b13250324281a081408195415341504154b08490a480438091802180b450954054b8a2b882b5a1b5a095b084b482a352ba3252814281a0814081854150415021849095802180b45095405410a1b5ba85b08481938253a352b481528140818541504184909580548091809083853252814081b4518541849054808130
private theorem box27704_8_gram6_checked : box27704_8_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram6_run (by decide +kernel)

def box27704_8_gram4 : Tree 12 := .split 11 0x8532502152b3b132b032a032a28752b6b26382302130 0 8 (49124060435795) box27704_8_gram5 box27704_8_gram6
private theorem box27704_8_gram4_checked : box27704_8_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram4_run box27704_8_gram4_left_eq box27704_8_gram4_right_eq box27704_8_gram5_checked box27704_8_gram6_checked

private def box27704_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram3_right.bind (run row27704Orientation.signs 12 0xba815021a1b5526361b2b13252b6b263b296613292312130))).map Grid.toRows)
private def box27704_8_gram7_run0 : Option (Grid 12) := box27704_8_gram7_run0Rows.map Grid.ofRows
private theorem box27704_8_gram7_run0_eq : (box27704_8_gram3_right.bind (run row27704Orientation.signs 12 0xba815021a1b5526361b2b13252b6b263b296613292312130)) = box27704_8_gram7_run0 := by decide +kernel

private theorem box27704_8_gram7_run : box27704_8_gram3_right.bind (run row27704Orientation.signs 12 0xba815021a1b5526361b2b13252b6b263b296613292312130) = box27704_8_gram7_run0 :=
  box27704_8_gram7_run0_eq

private def box27704_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram7_run0 0 0 0 8 (49124060435795) false).map Grid.toRows)
private def box27704_8_gram7_left : Option (Grid 12) := box27704_8_gram7_leftRows.map Grid.ofRows
private theorem box27704_8_gram7_left_eq : splitChild? row27704Orientation.signs box27704_8_gram7_run0 0 0 0 8 (49124060435795) false = box27704_8_gram7_left := by decide +kernel

private def box27704_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram7_run0 0 0 0 8 (49124060435795) true).map Grid.toRows)
private def box27704_8_gram7_right : Option (Grid 12) := box27704_8_gram7_rightRows.map Grid.ofRows
private theorem box27704_8_gram7_right_eq : splitChild? row27704Orientation.signs box27704_8_gram7_run0 0 0 0 8 (49124060435795) true = box27704_8_gram7_right := by decide +kernel

private def box27704_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram7_left.bind (run row27704Orientation.signs 26 0xa1b58193ba81a0814081a0515041849043809180a2878296a1b58193408192318721862184909180719490834081849091808230))).map Grid.toRows)
private def box27704_8_gram8_run0 : Option (Grid 12) := box27704_8_gram8_run0Rows.map Grid.ofRows
private theorem box27704_8_gram8_run0_eq : (box27704_8_gram7_left.bind (run row27704Orientation.signs 26 0xa1b58193ba81a0814081a0515041849043809180a2878296a1b58193408192318721862184909180719490834081849091808230)) = box27704_8_gram8_run0 := by decide +kernel

private theorem box27704_8_gram8_run : box27704_8_gram7_left.bind (run row27704Orientation.signs 26 0xa1b58193ba81a0814081a0515041849043809180a2878296a1b58193408192318721862184909180719490834081849091808230) = box27704_8_gram8_run0 :=
  box27704_8_gram8_run0_eq

private def box27704_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram8_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box27704_8_gram8_left : Option (Grid 12) := box27704_8_gram8_leftRows.map Grid.ofRows
private theorem box27704_8_gram8_left_eq : splitChild? row27704Orientation.signs box27704_8_gram8_run0 0 0 2 3 (71195451736527) false = box27704_8_gram8_left := by decide +kernel

private def box27704_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram8_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box27704_8_gram8_right : Option (Grid 12) := box27704_8_gram8_rightRows.map Grid.ofRows
private theorem box27704_8_gram8_right_eq : splitChild? row27704Orientation.signs box27704_8_gram8_run0 0 0 2 3 (71195451736527) true = box27704_8_gram8_right := by decide +kernel

private def box27704_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram8_left.bind (run row27704Orientation.signs 32 0xa472a48142818490a2b842a78296a1b5ba8581939283b18291628532408185419231ba218621a48054809180a2b852b8a2878296a1b5a0b5b0848193b26391628532b1326132b032b45185419231ba2187218621543082302130))).map Grid.toRows)
private def box27704_8_gram9_run0 : Option (Grid 12) := box27704_8_gram9_run0Rows.map Grid.ofRows
private theorem box27704_8_gram9_run0_eq : (box27704_8_gram8_left.bind (run row27704Orientation.signs 32 0xa472a48142818490a2b842a78296a1b5ba8581939283b18291628532408185419231ba218621a48054809180a2b852b8a2878296a1b5a0b5b0848193b26391628532b1326132b032b45185419231ba2187218621543082302130)) = box27704_8_gram9_run0 := by decide +kernel

private def box27704_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram9_run0.bind (run row27704Orientation.signs 13 0xa472a48142818490a2b842a78296a1b5ba8581939283b1829162))).map Grid.toRows)
private def box27704_8_gram9_run32 : Option (Grid 12) := box27704_8_gram9_run32Rows.map Grid.ofRows
private theorem box27704_8_gram9_run32_eq : (box27704_8_gram9_run0.bind (run row27704Orientation.signs 13 0xa472a48142818490a2b842a78296a1b5ba8581939283b1829162)) = box27704_8_gram9_run32 := by decide +kernel

private theorem box27704_8_gram9_run : box27704_8_gram8_left.bind (run row27704Orientation.signs 45 0xa472a48142818490a2b842a78296a1b5ba8581939283b18291628532408185419231ba218621a48054809180a2b852b8a2878296a1b5a0b5b0848193b26391628532b1326132b032b45185419231ba2187218621543082302130) = box27704_8_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0xa472a48142818490a2b842a78296a1b5ba8581939283b18291628532408185419231ba218621a48054809180a2b852b8a2878296a1b5a0b5b0848193b26391628532b1326132b032b45185419231ba2187218621543082302130 box27704_8_gram9_run0_eq (box27704_8_gram9_run32_eq)

def box27704_8_gram9 : Tree 12 := .close 45 0xa472a48142818490a2b842a78296a1b5ba8581939283b18291628532408185419231ba218621a48054809180a2b852b8a2878296a1b5a0b5b0848193b26391628532b1326132b032b45185419231ba2187218621543082302130
private theorem box27704_8_gram9_checked : box27704_8_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram9_run (by decide +kernel)

private def box27704_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram8_right.bind (run row27704Orientation.signs 31 0x42a74281a261a621a480a6b88296a1b5a0b5b084b132b032a081b451ba2186218296a1b5a274b263b132613242819231ba2186215021a480543082302130))).map Grid.toRows)
private def box27704_8_gram10_run0 : Option (Grid 12) := box27704_8_gram10_run0Rows.map Grid.ofRows
private theorem box27704_8_gram10_run0_eq : (box27704_8_gram8_right.bind (run row27704Orientation.signs 31 0x42a74281a261a621a480a6b88296a1b5a0b5b084b132b032a081b451ba2186218296a1b5a274b263b132613242819231ba2186215021a480543082302130)) = box27704_8_gram10_run0 := by decide +kernel

private theorem box27704_8_gram10_run : box27704_8_gram8_right.bind (run row27704Orientation.signs 31 0x42a74281a261a621a480a6b88296a1b5a0b5b084b132b032a081b451ba2186218296a1b5a274b263b132613242819231ba2186215021a480543082302130) = box27704_8_gram10_run0 :=
  box27704_8_gram10_run0_eq

def box27704_8_gram10 : Tree 12 := .close 31 0x42a74281a261a621a480a6b88296a1b5a0b5b084b132b032a081b451ba2186218296a1b5a274b263b132613242819231ba2186215021a480543082302130
private theorem box27704_8_gram10_checked : box27704_8_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram10_run (by decide +kernel)

def box27704_8_gram8 : Tree 12 := .split 26 0xa1b58193ba81a0814081a0515041849043809180a2878296a1b58193408192318721862184909180719490834081849091808230 2 3 (71195451736527) box27704_8_gram9 box27704_8_gram10
private theorem box27704_8_gram8_checked : box27704_8_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram8_run box27704_8_gram8_left_eq box27704_8_gram8_right_eq box27704_8_gram9_checked box27704_8_gram10_checked

private def box27704_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram7_right.bind (run row27704Orientation.signs 31 0xa0b5b0848193b4824281a0814081b45150418490918054108193408150418490918081934081849091808193b481408184909180b0989083408182308130))).map Grid.toRows)
private def box27704_8_gram11_run0 : Option (Grid 12) := box27704_8_gram11_run0Rows.map Grid.ofRows
private theorem box27704_8_gram11_run0_eq : (box27704_8_gram7_right.bind (run row27704Orientation.signs 31 0xa0b5b0848193b4824281a0814081b45150418490918054108193408150418490918081934081849091808193b481408184909180b0989083408182308130)) = box27704_8_gram11_run0 := by decide +kernel

private theorem box27704_8_gram11_run : box27704_8_gram7_right.bind (run row27704Orientation.signs 31 0xa0b5b0848193b4824281a0814081b45150418490918054108193408150418490918081934081849091808193b481408184909180b0989083408182308130) = box27704_8_gram11_run0 :=
  box27704_8_gram11_run0_eq

private def box27704_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram11_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box27704_8_gram11_left : Option (Grid 12) := box27704_8_gram11_leftRows.map Grid.ofRows
private theorem box27704_8_gram11_left_eq : splitChild? row27704Orientation.signs box27704_8_gram11_run0 0 0 2 3 (71195451736527) false = box27704_8_gram11_left := by decide +kernel

private def box27704_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram11_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box27704_8_gram11_right : Option (Grid 12) := box27704_8_gram11_rightRows.map Grid.ofRows
private theorem box27704_8_gram11_right_eq : splitChild? row27704Orientation.signs box27704_8_gram11_run0 0 0 2 3 (71195451736527) true = box27704_8_gram11_right := by decide +kernel

private def box27704_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram11_left.bind (run row27704Orientation.signs 23 0xa184a472a281a1b5a274b182ba21a480a1b5a0b5b084a274b263b482b132b0324281b45154215021a48082302130))).map Grid.toRows)
private def box27704_8_gram12_run0 : Option (Grid 12) := box27704_8_gram12_run0Rows.map Grid.ofRows
private theorem box27704_8_gram12_run0_eq : (box27704_8_gram11_left.bind (run row27704Orientation.signs 23 0xa184a472a281a1b5a274b182ba21a480a1b5a0b5b084a274b263b482b132b0324281b45154215021a48082302130)) = box27704_8_gram12_run0 := by decide +kernel

private theorem box27704_8_gram12_run : box27704_8_gram11_left.bind (run row27704Orientation.signs 23 0xa184a472a281a1b5a274b182ba21a480a1b5a0b5b084a274b263b482b132b0324281b45154215021a48082302130) = box27704_8_gram12_run0 :=
  box27704_8_gram12_run0_eq

def box27704_8_gram12 : Tree 12 := .close 23 0xa184a472a281a1b5a274b182ba21a480a1b5a0b5b084a274b263b482b132b0324281b45154215021a48082302130
private theorem box27704_8_gram12_checked : box27704_8_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram12_run (by decide +kernel)

private def box27704_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram11_right.bind (run row27704Orientation.signs 17 0x42a7a281a480a1b5a0959541ba2195215421a1b5a2749283b1324281a48082302130))).map Grid.toRows)
private def box27704_8_gram13_run0 : Option (Grid 12) := box27704_8_gram13_run0Rows.map Grid.ofRows
private theorem box27704_8_gram13_run0_eq : (box27704_8_gram11_right.bind (run row27704Orientation.signs 17 0x42a7a281a480a1b5a0959541ba2195215421a1b5a2749283b1324281a48082302130)) = box27704_8_gram13_run0 := by decide +kernel

private theorem box27704_8_gram13_run : box27704_8_gram11_right.bind (run row27704Orientation.signs 17 0x42a7a281a480a1b5a0959541ba2195215421a1b5a2749283b1324281a48082302130) = box27704_8_gram13_run0 :=
  box27704_8_gram13_run0_eq

def box27704_8_gram13 : Tree 12 := .close 17 0x42a7a281a480a1b5a0959541ba2195215421a1b5a2749283b1324281a48082302130
private theorem box27704_8_gram13_checked : box27704_8_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram13_run (by decide +kernel)

def box27704_8_gram11 : Tree 12 := .split 31 0xa0b5b0848193b4824281a0814081b45150418490918054108193408150418490918081934081849091808193b481408184909180b0989083408182308130 2 3 (71195451736527) box27704_8_gram12 box27704_8_gram13
private theorem box27704_8_gram11_checked : box27704_8_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram11_run box27704_8_gram11_left_eq box27704_8_gram11_right_eq box27704_8_gram12_checked box27704_8_gram13_checked

def box27704_8_gram7 : Tree 12 := .split 12 0xba815021a1b5526361b2b13252b6b263b296613292312130 0 8 (49124060435795) box27704_8_gram8 box27704_8_gram11
private theorem box27704_8_gram7_checked : box27704_8_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram7_run box27704_8_gram7_left_eq box27704_8_gram7_right_eq box27704_8_gram8_checked box27704_8_gram11_checked

def box27704_8_gram3 : Tree 12 := .split 5 0x40818490b08340819180 2 3 (54873979290382) box27704_8_gram4 box27704_8_gram7
private theorem box27704_8_gram3_checked : box27704_8_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram3_run box27704_8_gram3_left_eq box27704_8_gram3_right_eq box27704_8_gram4_checked box27704_8_gram7_checked

private def box27704_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_8_gram14_run0 : Option (Grid 12) := box27704_8_gram14_run0Rows.map Grid.ofRows
private theorem box27704_8_gram14_run0_eq : (box27704_8_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_8_gram14_run0 := by decide +kernel

private theorem box27704_8_gram14_run : box27704_8_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_8_gram14_run0 :=
  box27704_8_gram14_run0_eq

private def box27704_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram14_run0 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box27704_8_gram14_left : Option (Grid 12) := box27704_8_gram14_leftRows.map Grid.ofRows
private theorem box27704_8_gram14_left_eq : splitChild? row27704Orientation.signs box27704_8_gram14_run0 0 0 2 3 (54873979290382) false = box27704_8_gram14_left := by decide +kernel

private def box27704_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram14_run0 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box27704_8_gram14_right : Option (Grid 12) := box27704_8_gram14_rightRows.map Grid.ofRows
private theorem box27704_8_gram14_right_eq : splitChild? row27704Orientation.signs box27704_8_gram14_run0 0 0 2 3 (54873979290382) true = box27704_8_gram14_right := by decide +kernel

private def box27704_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram14_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_8_gram15_run0 : Option (Grid 12) := box27704_8_gram15_run0Rows.map Grid.ofRows
private theorem box27704_8_gram15_run0_eq : (box27704_8_gram14_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130)) = box27704_8_gram15_run0 := by decide +kernel

private theorem box27704_8_gram15_run : box27704_8_gram14_left.bind (run row27704Orientation.signs 7 0xba81502152b3b13252b6b2632130) = box27704_8_gram15_run0 :=
  box27704_8_gram15_run0_eq

private def box27704_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram15_run0 0 0 0 8 (94263702111541) false).map Grid.toRows)
private def box27704_8_gram15_left : Option (Grid 12) := box27704_8_gram15_leftRows.map Grid.ofRows
private theorem box27704_8_gram15_left_eq : splitChild? row27704Orientation.signs box27704_8_gram15_run0 0 0 0 8 (94263702111541) false = box27704_8_gram15_left := by decide +kernel

private def box27704_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram15_run0 0 0 0 8 (94263702111541) true).map Grid.toRows)
private def box27704_8_gram15_right : Option (Grid 12) := box27704_8_gram15_rightRows.map Grid.ofRows
private theorem box27704_8_gram15_right_eq : splitChild? row27704Orientation.signs box27704_8_gram15_run0 0 0 0 8 (94263702111541) true = box27704_8_gram15_right := by decide +kernel

private def box27704_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram15_left.bind (run row27704Orientation.signs 6 0x854184905410908340818130))).map Grid.toRows)
private def box27704_8_gram16_run0 : Option (Grid 12) := box27704_8_gram16_run0Rows.map Grid.ofRows
private theorem box27704_8_gram16_run0_eq : (box27704_8_gram15_left.bind (run row27704Orientation.signs 6 0x854184905410908340818130)) = box27704_8_gram16_run0 := by decide +kernel

private theorem box27704_8_gram16_run : box27704_8_gram15_left.bind (run row27704Orientation.signs 6 0x854184905410908340818130) = box27704_8_gram16_run0 :=
  box27704_8_gram16_run0_eq

private def box27704_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram16_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box27704_8_gram16_left : Option (Grid 12) := box27704_8_gram16_leftRows.map Grid.ofRows
private theorem box27704_8_gram16_left_eq : splitChild? row27704Orientation.signs box27704_8_gram16_run0 0 0 2 3 (38552506844237) false = box27704_8_gram16_left := by decide +kernel

private def box27704_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram16_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box27704_8_gram16_right : Option (Grid 12) := box27704_8_gram16_rightRows.map Grid.ofRows
private theorem box27704_8_gram16_right_eq : splitChild? row27704Orientation.signs box27704_8_gram16_run0 0 0 2 3 (38552506844237) true = box27704_8_gram16_right := by decide +kernel

private def box27704_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram16_left.bind (run row27704Orientation.signs 12 0x85b2528185418521541082b552b3b2635032823052302130))).map Grid.toRows)
private def box27704_8_gram17_run0 : Option (Grid 12) := box27704_8_gram17_run0Rows.map Grid.ofRows
private theorem box27704_8_gram17_run0_eq : (box27704_8_gram16_left.bind (run row27704Orientation.signs 12 0x85b2528185418521541082b552b3b2635032823052302130)) = box27704_8_gram17_run0 := by decide +kernel

private theorem box27704_8_gram17_run : box27704_8_gram16_left.bind (run row27704Orientation.signs 12 0x85b2528185418521541082b552b3b2635032823052302130) = box27704_8_gram17_run0 :=
  box27704_8_gram17_run0_eq

def box27704_8_gram17 : Tree 12 := .close 12 0x85b2528185418521541082b552b3b2635032823052302130
private theorem box27704_8_gram17_checked : box27704_8_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram17_run (by decide +kernel)

private def box27704_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram16_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130))).map Grid.toRows)
private def box27704_8_gram18_run0 : Option (Grid 12) := box27704_8_gram18_run0Rows.map Grid.ofRows
private theorem box27704_8_gram18_run0_eq : (box27704_8_gram16_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130)) = box27704_8_gram18_run0 := by decide +kernel

private theorem box27704_8_gram18_run : box27704_8_gram16_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b182428182302130) = box27704_8_gram18_run0 :=
  box27704_8_gram18_run0_eq

def box27704_8_gram18 : Tree 12 := .close 8 0x42a7a481a281a1b5b182428182302130
private theorem box27704_8_gram18_checked : box27704_8_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram18_run (by decide +kernel)

def box27704_8_gram16 : Tree 12 := .split 6 0x854184905410908340818130 2 3 (38552506844237) box27704_8_gram17 box27704_8_gram18
private theorem box27704_8_gram16_checked : box27704_8_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram16_run box27704_8_gram16_left_eq box27704_8_gram16_right_eq box27704_8_gram17_checked box27704_8_gram18_checked

private def box27704_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram15_right.bind (run row27704Orientation.signs 4 0x9083b48191808130))).map Grid.toRows)
private def box27704_8_gram19_run0 : Option (Grid 12) := box27704_8_gram19_run0Rows.map Grid.ofRows
private theorem box27704_8_gram19_run0_eq : (box27704_8_gram15_right.bind (run row27704Orientation.signs 4 0x9083b48191808130)) = box27704_8_gram19_run0 := by decide +kernel

private theorem box27704_8_gram19_run : box27704_8_gram15_right.bind (run row27704Orientation.signs 4 0x9083b48191808130) = box27704_8_gram19_run0 :=
  box27704_8_gram19_run0_eq

private def box27704_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram19_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box27704_8_gram19_left : Option (Grid 12) := box27704_8_gram19_leftRows.map Grid.ofRows
private theorem box27704_8_gram19_left_eq : splitChild? row27704Orientation.signs box27704_8_gram19_run0 0 0 2 3 (38552506844237) false = box27704_8_gram19_left := by decide +kernel

private def box27704_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram19_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box27704_8_gram19_right : Option (Grid 12) := box27704_8_gram19_rightRows.map Grid.ofRows
private theorem box27704_8_gram19_right_eq : splitChild? row27704Orientation.signs box27704_8_gram19_run0 0 0 2 3 (38552506844237) true = box27704_8_gram19_right := by decide +kernel

private def box27704_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram19_left.bind (run row27704Orientation.signs 32 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a25185415490b95042a782b5a1b5b132b0325032ba81a481b451a251b05185419521549095405410a1b552b3b2638532b13250329541952154219230823052302130))).map Grid.toRows)
private def box27704_8_gram20_run0 : Option (Grid 12) := box27704_8_gram20_run0Rows.map Grid.ofRows
private theorem box27704_8_gram20_run0_eq : (box27704_8_gram19_left.bind (run row27704Orientation.signs 32 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a25185415490b95042a782b5a1b5b132b0325032ba81a481b451a251b05185419521549095405410a1b552b3b2638532b13250329541952154219230823052302130)) = box27704_8_gram20_run0 := by decide +kernel

private def box27704_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram20_run0.bind (run row27704Orientation.signs 26 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a251))).map Grid.toRows)
private def box27704_8_gram20_run32 : Option (Grid 12) := box27704_8_gram20_run32Rows.map Grid.ofRows
private theorem box27704_8_gram20_run32_eq : (box27704_8_gram20_run0.bind (run row27704Orientation.signs 26 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a251)) = box27704_8_gram20_run32 := by decide +kernel

private theorem box27704_8_gram20_run : box27704_8_gram19_left.bind (run row27704Orientation.signs 58 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a25185415490b95042a782b5a1b5b132b0325032ba81a481b451a251b05185419521549095405410a1b552b3b2638532b13250329541952154219230823052302130) = box27704_8_gram20_run32 :=
  run_from_eq row27704Orientation.signs 32 26 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a25185415490b95042a782b5a1b5b132b0325032ba81a481b451a251b05185419521549095405410a1b552b3b2638532b13250329541952154219230823052302130 box27704_8_gram20_run0_eq (box27704_8_gram20_run32_eq)

def box27704_8_gram20 : Tree 12 := .close 58 0x42a7a287a28582b452b3b26385b2b482b382a481854154b042b0b450b09842a782b5a1b552b3b263b482b382b182ba81a481a25185415490b95042a782b5a1b5b132b0325032ba81a481b451a251b05185419521549095405410a1b552b3b2638532b13250329541952154219230823052302130
private theorem box27704_8_gram20_checked : box27704_8_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram20_run (by decide +kernel)

private def box27704_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram19_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130))).map Grid.toRows)
private def box27704_8_gram21_run0 : Option (Grid 12) := box27704_8_gram21_run0Rows.map Grid.ofRows
private theorem box27704_8_gram21_run0_eq : (box27704_8_gram19_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130)) = box27704_8_gram21_run0 := by decide +kernel

private theorem box27704_8_gram21_run : box27704_8_gram19_right.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130) = box27704_8_gram21_run0 :=
  box27704_8_gram21_run0_eq

def box27704_8_gram21 : Tree 12 := .close 8 0x42a7a481a281a1b5b132428182302130
private theorem box27704_8_gram21_checked : box27704_8_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram21_run (by decide +kernel)

def box27704_8_gram19 : Tree 12 := .split 4 0x9083b48191808130 2 3 (38552506844237) box27704_8_gram20 box27704_8_gram21
private theorem box27704_8_gram19_checked : box27704_8_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram19_run box27704_8_gram19_left_eq box27704_8_gram19_right_eq box27704_8_gram20_checked box27704_8_gram21_checked

def box27704_8_gram15 : Tree 12 := .split 7 0xba81502152b3b13252b6b2632130 0 8 (94263702111541) box27704_8_gram16 box27704_8_gram19
private theorem box27704_8_gram15_checked : box27704_8_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram15_run box27704_8_gram15_left_eq box27704_8_gram15_right_eq box27704_8_gram16_checked box27704_8_gram19_checked

private def box27704_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram14_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_8_gram22_run0 : Option (Grid 12) := box27704_8_gram22_run0Rows.map Grid.ofRows
private theorem box27704_8_gram22_run0_eq : (box27704_8_gram14_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_8_gram22_run0 := by decide +kernel

private theorem box27704_8_gram22_run : box27704_8_gram14_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_8_gram22_run0 :=
  box27704_8_gram22_run0_eq

private def box27704_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram22_run0 0 0 0 8 (94263702111541) false).map Grid.toRows)
private def box27704_8_gram22_left : Option (Grid 12) := box27704_8_gram22_leftRows.map Grid.ofRows
private theorem box27704_8_gram22_left_eq : splitChild? row27704Orientation.signs box27704_8_gram22_run0 0 0 0 8 (94263702111541) false = box27704_8_gram22_left := by decide +kernel

private def box27704_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram22_run0 0 0 0 8 (94263702111541) true).map Grid.toRows)
private def box27704_8_gram22_right : Option (Grid 12) := box27704_8_gram22_rightRows.map Grid.ofRows
private theorem box27704_8_gram22_right_eq : splitChild? row27704Orientation.signs box27704_8_gram22_run0 0 0 0 8 (94263702111541) true = box27704_8_gram22_right := by decide +kernel

private def box27704_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram22_left.bind (run row27704Orientation.signs 17 0xa490a08140818490a1b5ba8140818490b132b26340818490b2969283908382308130))).map Grid.toRows)
private def box27704_8_gram23_run0 : Option (Grid 12) := box27704_8_gram23_run0Rows.map Grid.ofRows
private theorem box27704_8_gram23_run0_eq : (box27704_8_gram22_left.bind (run row27704Orientation.signs 17 0xa490a08140818490a1b5ba8140818490b132b26340818490b2969283908382308130)) = box27704_8_gram23_run0 := by decide +kernel

private theorem box27704_8_gram23_run : box27704_8_gram22_left.bind (run row27704Orientation.signs 17 0xa490a08140818490a1b5ba8140818490b132b26340818490b2969283908382308130) = box27704_8_gram23_run0 :=
  box27704_8_gram23_run0_eq

private def box27704_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram23_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box27704_8_gram23_left : Option (Grid 12) := box27704_8_gram23_leftRows.map Grid.ofRows
private theorem box27704_8_gram23_left_eq : splitChild? row27704Orientation.signs box27704_8_gram23_run0 0 0 2 3 (71195451736527) false = box27704_8_gram23_left := by decide +kernel

private def box27704_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram23_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box27704_8_gram23_right : Option (Grid 12) := box27704_8_gram23_rightRows.map Grid.ofRows
private theorem box27704_8_gram23_right_eq : splitChild? row27704Orientation.signs box27704_8_gram23_run0 0 0 2 3 (71195451736527) true = box27704_8_gram23_right := by decide +kernel

private def box27704_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram23_left.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130))).map Grid.toRows)
private def box27704_8_gram24_run0 : Option (Grid 12) := box27704_8_gram24_run0Rows.map Grid.ofRows
private theorem box27704_8_gram24_run0_eq : (box27704_8_gram23_left.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130)) = box27704_8_gram24_run0 := by decide +kernel

private theorem box27704_8_gram24_run : box27704_8_gram23_left.bind (run row27704Orientation.signs 8 0x42a7a481a281a1b5b132428182302130) = box27704_8_gram24_run0 :=
  box27704_8_gram24_run0_eq

def box27704_8_gram24 : Tree 12 := .close 8 0x42a7a481a281a1b5b132428182302130
private theorem box27704_8_gram24_checked : box27704_8_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram24_run (by decide +kernel)

private def box27704_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram23_right.bind (run row27704Orientation.signs 13 0xa482a472a281824142a7a1b5a274a472b132a281428182302130))).map Grid.toRows)
private def box27704_8_gram25_run0 : Option (Grid 12) := box27704_8_gram25_run0Rows.map Grid.ofRows
private theorem box27704_8_gram25_run0_eq : (box27704_8_gram23_right.bind (run row27704Orientation.signs 13 0xa482a472a281824142a7a1b5a274a472b132a281428182302130)) = box27704_8_gram25_run0 := by decide +kernel

private theorem box27704_8_gram25_run : box27704_8_gram23_right.bind (run row27704Orientation.signs 13 0xa482a472a281824142a7a1b5a274a472b132a281428182302130) = box27704_8_gram25_run0 :=
  box27704_8_gram25_run0_eq

def box27704_8_gram25 : Tree 12 := .close 13 0xa482a472a281824142a7a1b5a274a472b132a281428182302130
private theorem box27704_8_gram25_checked : box27704_8_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram25_run (by decide +kernel)

def box27704_8_gram23 : Tree 12 := .split 17 0xa490a08140818490a1b5ba8140818490b132b26340818490b2969283908382308130 2 3 (71195451736527) box27704_8_gram24 box27704_8_gram25
private theorem box27704_8_gram23_checked : box27704_8_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram23_run box27704_8_gram23_left_eq box27704_8_gram23_right_eq box27704_8_gram24_checked box27704_8_gram25_checked

private def box27704_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram22_right.bind (run row27704Orientation.signs 11 0xa0818490a1b5ba81b132b263b283a083908382308130))).map Grid.toRows)
private def box27704_8_gram26_run0 : Option (Grid 12) := box27704_8_gram26_run0Rows.map Grid.ofRows
private theorem box27704_8_gram26_run0_eq : (box27704_8_gram22_right.bind (run row27704Orientation.signs 11 0xa0818490a1b5ba81b132b263b283a083908382308130)) = box27704_8_gram26_run0 := by decide +kernel

private theorem box27704_8_gram26_run : box27704_8_gram22_right.bind (run row27704Orientation.signs 11 0xa0818490a1b5ba81b132b263b283a083908382308130) = box27704_8_gram26_run0 :=
  box27704_8_gram26_run0_eq

private def box27704_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram26_run0 0 0 2 3 (71195451736527) false).map Grid.toRows)
private def box27704_8_gram26_left : Option (Grid 12) := box27704_8_gram26_leftRows.map Grid.ofRows
private theorem box27704_8_gram26_left_eq : splitChild? row27704Orientation.signs box27704_8_gram26_run0 0 0 2 3 (71195451736527) false = box27704_8_gram26_left := by decide +kernel

private def box27704_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram26_run0 0 0 2 3 (71195451736527) true).map Grid.toRows)
private def box27704_8_gram26_right : Option (Grid 12) := box27704_8_gram26_rightRows.map Grid.ofRows
private theorem box27704_8_gram26_right_eq : splitChild? row27704Orientation.signs box27704_8_gram26_run0 0 0 2 3 (71195451736527) true = box27704_8_gram26_right := by decide +kernel

private def box27704_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram26_left.bind (run row27704Orientation.signs 14 0x92809240824042a7a274a472a481a281a1b59283b132428182302130))).map Grid.toRows)
private def box27704_8_gram27_run0 : Option (Grid 12) := box27704_8_gram27_run0Rows.map Grid.ofRows
private theorem box27704_8_gram27_run0_eq : (box27704_8_gram26_left.bind (run row27704Orientation.signs 14 0x92809240824042a7a274a472a481a281a1b59283b132428182302130)) = box27704_8_gram27_run0 := by decide +kernel

private theorem box27704_8_gram27_run : box27704_8_gram26_left.bind (run row27704Orientation.signs 14 0x92809240824042a7a274a472a481a281a1b59283b132428182302130) = box27704_8_gram27_run0 :=
  box27704_8_gram27_run0_eq

def box27704_8_gram27 : Tree 12 := .close 14 0x92809240824042a7a274a472a481a281a1b59283b132428182302130
private theorem box27704_8_gram27_checked : box27704_8_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram27_run (by decide +kernel)

private def box27704_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram26_right.bind (run row27704Orientation.signs 15 0x924042a7a274a472a281a490a1b59283a082b132a2814281a28082302130))).map Grid.toRows)
private def box27704_8_gram28_run0 : Option (Grid 12) := box27704_8_gram28_run0Rows.map Grid.ofRows
private theorem box27704_8_gram28_run0_eq : (box27704_8_gram26_right.bind (run row27704Orientation.signs 15 0x924042a7a274a472a281a490a1b59283a082b132a2814281a28082302130)) = box27704_8_gram28_run0 := by decide +kernel

private theorem box27704_8_gram28_run : box27704_8_gram26_right.bind (run row27704Orientation.signs 15 0x924042a7a274a472a281a490a1b59283a082b132a2814281a28082302130) = box27704_8_gram28_run0 :=
  box27704_8_gram28_run0_eq

def box27704_8_gram28 : Tree 12 := .close 15 0x924042a7a274a472a281a490a1b59283a082b132a2814281a28082302130
private theorem box27704_8_gram28_checked : box27704_8_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram28_run (by decide +kernel)

def box27704_8_gram26 : Tree 12 := .split 11 0xa0818490a1b5ba81b132b263b283a083908382308130 2 3 (71195451736527) box27704_8_gram27 box27704_8_gram28
private theorem box27704_8_gram26_checked : box27704_8_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram26_run box27704_8_gram26_left_eq box27704_8_gram26_right_eq box27704_8_gram27_checked box27704_8_gram28_checked

def box27704_8_gram22 : Tree 12 := .split 1 0x2130 0 8 (94263702111541) box27704_8_gram23 box27704_8_gram26
private theorem box27704_8_gram22_checked : box27704_8_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram22_run box27704_8_gram22_left_eq box27704_8_gram22_right_eq box27704_8_gram23_checked box27704_8_gram26_checked

def box27704_8_gram14 : Tree 12 := .split 1 0xa083 2 3 (54873979290382) box27704_8_gram15 box27704_8_gram22
private theorem box27704_8_gram14_checked : box27704_8_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram14_run box27704_8_gram14_left_eq box27704_8_gram14_right_eq box27704_8_gram15_checked box27704_8_gram22_checked

def box27704_8_gram2 : Tree 12 := .split 0 0x0 0 8 (71693881273668) box27704_8_gram3 box27704_8_gram14
private theorem box27704_8_gram2_checked : box27704_8_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram2_run box27704_8_gram2_left_eq box27704_8_gram2_right_eq box27704_8_gram3_checked box27704_8_gram14_checked

private def box27704_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram1_right.bind (run row27704Orientation.signs 14 0x2130321021303210b021213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_8_gram29_run0 : Option (Grid 12) := box27704_8_gram29_run0Rows.map Grid.ofRows
private theorem box27704_8_gram29_run0_eq : (box27704_8_gram1_right.bind (run row27704Orientation.signs 14 0x2130321021303210b021213032102130321021303210213032102130)) = box27704_8_gram29_run0 := by decide +kernel

private theorem box27704_8_gram29_run : box27704_8_gram1_right.bind (run row27704Orientation.signs 14 0x2130321021303210b021213032102130321021303210213032102130) = box27704_8_gram29_run0 :=
  box27704_8_gram29_run0_eq

private def box27704_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram29_run0 0 0 0 8 (71693881273668) false).map Grid.toRows)
private def box27704_8_gram29_left : Option (Grid 12) := box27704_8_gram29_leftRows.map Grid.ofRows
private theorem box27704_8_gram29_left_eq : splitChild? row27704Orientation.signs box27704_8_gram29_run0 0 0 0 8 (71693881273668) false = box27704_8_gram29_left := by decide +kernel

private def box27704_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram29_run0 0 0 0 8 (71693881273668) true).map Grid.toRows)
private def box27704_8_gram29_right : Option (Grid 12) := box27704_8_gram29_rightRows.map Grid.ofRows
private theorem box27704_8_gram29_right_eq : splitChild? row27704Orientation.signs box27704_8_gram29_run0 0 0 0 8 (71693881273668) true = box27704_8_gram29_right := by decide +kernel

private def box27704_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram29_left.bind (run row27704Orientation.signs 1 0x4081))).map Grid.toRows)
private def box27704_8_gram30_run0 : Option (Grid 12) := box27704_8_gram30_run0Rows.map Grid.ofRows
private theorem box27704_8_gram30_run0_eq : (box27704_8_gram29_left.bind (run row27704Orientation.signs 1 0x4081)) = box27704_8_gram30_run0 := by decide +kernel

private theorem box27704_8_gram30_run : box27704_8_gram29_left.bind (run row27704Orientation.signs 1 0x4081) = box27704_8_gram30_run0 :=
  box27704_8_gram30_run0_eq

private def box27704_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram30_run0 0 0 0 8 (49124060435795) false).map Grid.toRows)
private def box27704_8_gram30_left : Option (Grid 12) := box27704_8_gram30_leftRows.map Grid.ofRows
private theorem box27704_8_gram30_left_eq : splitChild? row27704Orientation.signs box27704_8_gram30_run0 0 0 0 8 (49124060435795) false = box27704_8_gram30_left := by decide +kernel

private def box27704_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram30_run0 0 0 0 8 (49124060435795) true).map Grid.toRows)
private def box27704_8_gram30_right : Option (Grid 12) := box27704_8_gram30_rightRows.map Grid.ofRows
private theorem box27704_8_gram30_right_eq : splitChild? row27704Orientation.signs box27704_8_gram30_run0 0 0 0 8 (49124060435795) true = box27704_8_gram30_right := by decide +kernel

private def box27704_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram30_left.bind (run row27704Orientation.signs 17 0x854150415021849040815261613261b2b132b26354314380b2969231849091809083))).map Grid.toRows)
private def box27704_8_gram31_run0 : Option (Grid 12) := box27704_8_gram31_run0Rows.map Grid.ofRows
private theorem box27704_8_gram31_run0_eq : (box27704_8_gram30_left.bind (run row27704Orientation.signs 17 0x854150415021849040815261613261b2b132b26354314380b2969231849091809083)) = box27704_8_gram31_run0 := by decide +kernel

private theorem box27704_8_gram31_run : box27704_8_gram30_left.bind (run row27704Orientation.signs 17 0x854150415021849040815261613261b2b132b26354314380b2969231849091809083) = box27704_8_gram31_run0 :=
  box27704_8_gram31_run0_eq

private def box27704_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram31_run0 0 0 0 8 (37839150016858) false).map Grid.toRows)
private def box27704_8_gram31_left : Option (Grid 12) := box27704_8_gram31_leftRows.map Grid.ofRows
private theorem box27704_8_gram31_left_eq : splitChild? row27704Orientation.signs box27704_8_gram31_run0 0 0 0 8 (37839150016858) false = box27704_8_gram31_left := by decide +kernel

private def box27704_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram31_run0 0 0 0 8 (37839150016858) true).map Grid.toRows)
private def box27704_8_gram31_right : Option (Grid 12) := box27704_8_gram31_rightRows.map Grid.ofRows
private theorem box27704_8_gram31_right_eq : splitChild? row27704Orientation.signs box27704_8_gram31_run0 0 0 0 8 (37839150016858) true = box27704_8_gram31_right := by decide +kernel

private def box27704_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram31_left.bind (run row27704Orientation.signs 30 0xb162b1526152b25152a8a274428185418490a4805480a0b5b08490835043b482b182ba81b48143814281a0814081b451852184905480438082308130))).map Grid.toRows)
private def box27704_8_gram32_run0 : Option (Grid 12) := box27704_8_gram32_run0Rows.map Grid.ofRows
private theorem box27704_8_gram32_run0_eq : (box27704_8_gram31_left.bind (run row27704Orientation.signs 30 0xb162b1526152b25152a8a274428185418490a4805480a0b5b08490835043b482b182ba81b48143814281a0814081b451852184905480438082308130)) = box27704_8_gram32_run0 := by decide +kernel

private theorem box27704_8_gram32_run : box27704_8_gram31_left.bind (run row27704Orientation.signs 30 0xb162b1526152b25152a8a274428185418490a4805480a0b5b08490835043b482b182ba81b48143814281a0814081b451852184905480438082308130) = box27704_8_gram32_run0 :=
  box27704_8_gram32_run0_eq

def box27704_8_gram32 : Tree 12 := .close 30 0xb162b1526152b25152a8a274428185418490a4805480a0b5b08490835043b482b182ba81b48143814281a0814081b451852184905480438082308130
private theorem box27704_8_gram32_checked : box27704_8_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram32_run (by decide +kernel)

private def box27704_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram31_right.bind (run row27704Orientation.signs 23 0x428787a5759295418541952154218490918075a852a8a28792839083974287424281854154218490428082308130))).map Grid.toRows)
private def box27704_8_gram33_run0 : Option (Grid 12) := box27704_8_gram33_run0Rows.map Grid.ofRows
private theorem box27704_8_gram33_run0_eq : (box27704_8_gram31_right.bind (run row27704Orientation.signs 23 0x428787a5759295418541952154218490918075a852a8a28792839083974287424281854154218490428082308130)) = box27704_8_gram33_run0 := by decide +kernel

private theorem box27704_8_gram33_run : box27704_8_gram31_right.bind (run row27704Orientation.signs 23 0x428787a5759295418541952154218490918075a852a8a28792839083974287424281854154218490428082308130) = box27704_8_gram33_run0 :=
  box27704_8_gram33_run0_eq

def box27704_8_gram33 : Tree 12 := .close 23 0x428787a5759295418541952154218490918075a852a8a28792839083974287424281854154218490428082308130
private theorem box27704_8_gram33_checked : box27704_8_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram33_run (by decide +kernel)

def box27704_8_gram31 : Tree 12 := .split 17 0x854150415021849040815261613261b2b132b26354314380b2969231849091809083 0 8 (37839150016858) box27704_8_gram32 box27704_8_gram33
private theorem box27704_8_gram31_checked : box27704_8_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram31_run box27704_8_gram31_left_eq box27704_8_gram31_right_eq box27704_8_gram32_checked box27704_8_gram33_checked

private def box27704_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram30_right.bind (run row27704Orientation.signs 32 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a4908490a4804280a274819361b2b132b0324281a0814081a4908490a480428091808193b263a081408184909180b098b2969283a0839083a1824081849082308130))).map Grid.toRows)
private def box27704_8_gram34_run0 : Option (Grid 12) := box27704_8_gram34_run0Rows.map Grid.ofRows
private theorem box27704_8_gram34_run0_eq : (box27704_8_gram30_right.bind (run row27704Orientation.signs 32 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a4908490a4804280a274819361b2b132b0324281a0814081a4908490a480428091808193b263a081408184909180b098b2969283a0839083a1824081849082308130)) = box27704_8_gram34_run0 := by decide +kernel

private def box27704_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram34_run0.bind (run row27704Orientation.signs 32 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a490))).map Grid.toRows)
private def box27704_8_gram34_run32 : Option (Grid 12) := box27704_8_gram34_run32Rows.map Grid.ofRows
private theorem box27704_8_gram34_run32_eq : (box27704_8_gram34_run0.bind (run row27704Orientation.signs 32 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a490)) = box27704_8_gram34_run32 := by decide +kernel

private def box27704_8_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram34_run32.bind (run row27704Orientation.signs 19 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182))).map Grid.toRows)
private def box27704_8_gram34_run64 : Option (Grid 12) := box27704_8_gram34_run64Rows.map Grid.ofRows
private theorem box27704_8_gram34_run64_eq : (box27704_8_gram34_run32.bind (run row27704Orientation.signs 19 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182)) = box27704_8_gram34_run64 := by decide +kernel

private theorem box27704_8_gram34_run : box27704_8_gram30_right.bind (run row27704Orientation.signs 83 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a4908490a4804280a274819361b2b132b0324281a0814081a4908490a480428091808193b263a081408184909180b098b2969283a0839083a1824081849082308130) = box27704_8_gram34_run64 :=
  run_from_eq row27704Orientation.signs 32 51 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a4908490a4804280a274819361b2b132b0324281a0814081a4908490a480428091808193b263a081408184909180b098b2969283a0839083a1824081849082308130 box27704_8_gram34_run0_eq (run_from_eq row27704Orientation.signs 32 19 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a490 box27704_8_gram34_run32_eq (box27704_8_gram34_run64_eq))

def box27704_8_gram34 : Tree 12 := .close 83 0xa084a083a082a472a3525261a251532152a8a1b5a27465b3a182ba815321a49052a8a274a182a082428185415421a490a2748193a082a490a48042809180a0b5a274a08242815021a490a274a082408152615041a4908490a274a0826132ba8142814081a4908490a4804280a274819361b2b132b0324281a0814081a4908490a480428091808193b263a081408184909180b098b2969283a0839083a1824081849082308130
private theorem box27704_8_gram34_checked : box27704_8_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram34_run (by decide +kernel)

def box27704_8_gram30 : Tree 12 := .split 1 0x4081 0 8 (49124060435795) box27704_8_gram31 box27704_8_gram34
private theorem box27704_8_gram30_checked : box27704_8_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram30_run box27704_8_gram30_left_eq box27704_8_gram30_right_eq box27704_8_gram31_checked box27704_8_gram34_checked

private def box27704_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram29_right.bind (run row27704Orientation.signs 10 0x5261613261b2b1329283a0839083b263b2818230))).map Grid.toRows)
private def box27704_8_gram35_run0 : Option (Grid 12) := box27704_8_gram35_run0Rows.map Grid.ofRows
private theorem box27704_8_gram35_run0_eq : (box27704_8_gram29_right.bind (run row27704Orientation.signs 10 0x5261613261b2b1329283a0839083b263b2818230)) = box27704_8_gram35_run0 := by decide +kernel

private theorem box27704_8_gram35_run : box27704_8_gram29_right.bind (run row27704Orientation.signs 10 0x5261613261b2b1329283a0839083b263b2818230) = box27704_8_gram35_run0 :=
  box27704_8_gram35_run0_eq

private def box27704_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram35_run0 0 0 0 8 (94263702111541) false).map Grid.toRows)
private def box27704_8_gram35_left : Option (Grid 12) := box27704_8_gram35_leftRows.map Grid.ofRows
private theorem box27704_8_gram35_left_eq : splitChild? row27704Orientation.signs box27704_8_gram35_run0 0 0 0 8 (94263702111541) false = box27704_8_gram35_left := by decide +kernel

private def box27704_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_8_gram35_run0 0 0 0 8 (94263702111541) true).map Grid.toRows)
private def box27704_8_gram35_right : Option (Grid 12) := box27704_8_gram35_rightRows.map Grid.ofRows
private theorem box27704_8_gram35_right_eq : splitChild? row27704Orientation.signs box27704_8_gram35_run0 0 0 0 8 (94263702111541) true = box27704_8_gram35_right := by decide +kernel

private def box27704_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram35_left.bind (run row27704Orientation.signs 26 0x52a8a297a274428185415421a490849097407092a082428140818490974090837092708297424281408187419231918082308130))).map Grid.toRows)
private def box27704_8_gram36_run0 : Option (Grid 12) := box27704_8_gram36_run0Rows.map Grid.ofRows
private theorem box27704_8_gram36_run0_eq : (box27704_8_gram35_left.bind (run row27704Orientation.signs 26 0x52a8a297a274428185415421a490849097407092a082428140818490974090837092708297424281408187419231918082308130)) = box27704_8_gram36_run0 := by decide +kernel

private theorem box27704_8_gram36_run : box27704_8_gram35_left.bind (run row27704Orientation.signs 26 0x52a8a297a274428185415421a490849097407092a082428140818490974090837092708297424281408187419231918082308130) = box27704_8_gram36_run0 :=
  box27704_8_gram36_run0_eq

def box27704_8_gram36 : Tree 12 := .close 26 0x52a8a297a274428185415421a490849097407092a082428140818490974090837092708297424281408187419231918082308130
private theorem box27704_8_gram36_checked : box27704_8_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27704_8_gram36_run (by decide +kernel)

private def box27704_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_8_gram35_right.bind (run row27704Orientation.signs 28 0x32a9a39892a7a297a274a38297a0a490a290a9709740a2747092a082a4909740a2839283a0839083a0827082974242814081874182308130))).map Grid.toRows)
private def box27704_8_gram37_run0 : Option (Grid 12) := box27704_8_gram37_run0Rows.map Grid.ofRows
private theorem box27704_8_gram37_run0_eq : (box27704_8_gram35_right.bind (run row27704Orientation.signs 28 0x32a9a39892a7a297a274a38297a0a490a290a9709740a2747092a082a4909740a2839283a0839083a0827082974242814081874182308130)) = box27704_8_gram37_run0 := by decide +kernel

private theorem box27704_8_gram37_run : box27704_8_gram35_right.bind (run row27704Orientation.signs 28 0x32a9a39892a7a297a274a38297a0a490a290a9709740a2747092a082a4909740a2839283a0839083a0827082974242814081874182308130) = box27704_8_gram37_run0 :=
  box27704_8_gram37_run0_eq

def box27704_8_gram37 : Tree 12 := .close 28 0x32a9a39892a7a297a274a38297a0a490a290a9709740a2747092a082a4909740a2839283a0839083a0827082974242814081874182308130
private theorem box27704_8_gram37_checked : box27704_8_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27704_8_gram37_run (by decide +kernel)

def box27704_8_gram35 : Tree 12 := .split 10 0x5261613261b2b1329283a0839083b263b2818230 0 8 (94263702111541) box27704_8_gram36 box27704_8_gram37
private theorem box27704_8_gram35_checked : box27704_8_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram35_run box27704_8_gram35_left_eq box27704_8_gram35_right_eq box27704_8_gram36_checked box27704_8_gram37_checked

def box27704_8_gram29 : Tree 12 := .split 14 0x2130321021303210b021213032102130321021303210213032102130 0 8 (71693881273668) box27704_8_gram30 box27704_8_gram35
private theorem box27704_8_gram29_checked : box27704_8_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_8_gram29_run box27704_8_gram29_left_eq box27704_8_gram29_right_eq box27704_8_gram30_checked box27704_8_gram35_checked

def box27704_8_gram1 : Tree 12 := .split 0 0x0 2 3 (87516924182672) box27704_8_gram2 box27704_8_gram29
theorem box27704_8_gram1_checked : box27704_8_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_8_gram1_run box27704_8_gram1_left_eq box27704_8_gram1_right_eq box27704_8_gram2_checked box27704_8_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
