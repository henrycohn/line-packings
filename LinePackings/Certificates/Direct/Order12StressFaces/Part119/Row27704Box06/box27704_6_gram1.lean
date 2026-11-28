module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box06.Bounds

/-! # Gram checks for row 27704 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_6_gram1_run : box27704_6_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_6_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_6_gram0_left

private def box27704_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram0_left 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box27704_6_gram1_left : Option (Grid 12) := box27704_6_gram1_leftRows.map Grid.ofRows
private theorem box27704_6_gram1_left_eq : splitChild? row27704Orientation.signs box27704_6_gram0_left 0 0 2 3 (85889271598495) false = box27704_6_gram1_left := by decide +kernel

private def box27704_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram0_left 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box27704_6_gram1_right : Option (Grid 12) := box27704_6_gram1_rightRows.map Grid.ofRows
private theorem box27704_6_gram1_right_eq : splitChild? row27704Orientation.signs box27704_6_gram0_left 0 0 2 3 (85889271598495) true = box27704_6_gram1_right := by decide +kernel

private theorem box27704_6_gram2_run : box27704_6_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_6_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_6_gram1_left

private def box27704_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram1_left 0 0 0 8 (69984104083915) false).map Grid.toRows)
private def box27704_6_gram2_left : Option (Grid 12) := box27704_6_gram2_leftRows.map Grid.ofRows
private theorem box27704_6_gram2_left_eq : splitChild? row27704Orientation.signs box27704_6_gram1_left 0 0 0 8 (69984104083915) false = box27704_6_gram2_left := by decide +kernel

private def box27704_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram1_left 0 0 0 8 (69984104083915) true).map Grid.toRows)
private def box27704_6_gram2_right : Option (Grid 12) := box27704_6_gram2_rightRows.map Grid.ofRows
private theorem box27704_6_gram2_right_eq : splitChild? row27704Orientation.signs box27704_6_gram1_left 0 0 0 8 (69984104083915) true = box27704_6_gram2_right := by decide +kernel

private def box27704_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram2_left.bind (run row27704Orientation.signs 11 0x84904310408184904081849040818490b08340819180))).map Grid.toRows)
private def box27704_6_gram3_run0 : Option (Grid 12) := box27704_6_gram3_run0Rows.map Grid.ofRows
private theorem box27704_6_gram3_run0_eq : (box27704_6_gram2_left.bind (run row27704Orientation.signs 11 0x84904310408184904081849040818490b08340819180)) = box27704_6_gram3_run0 := by decide +kernel

private theorem box27704_6_gram3_run : box27704_6_gram2_left.bind (run row27704Orientation.signs 11 0x84904310408184904081849040818490b08340819180) = box27704_6_gram3_run0 :=
  box27704_6_gram3_run0_eq

private def box27704_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram3_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box27704_6_gram3_left : Option (Grid 12) := box27704_6_gram3_leftRows.map Grid.ofRows
private theorem box27704_6_gram3_left_eq : splitChild? row27704Orientation.signs box27704_6_gram3_run0 0 0 2 3 (52976689842236) false = box27704_6_gram3_left := by decide +kernel

private def box27704_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram3_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box27704_6_gram3_right : Option (Grid 12) := box27704_6_gram3_rightRows.map Grid.ofRows
private theorem box27704_6_gram3_right_eq : splitChild? row27704Orientation.signs box27704_6_gram3_run0 0 0 2 3 (52976689842236) true = box27704_6_gram3_right := by decide +kernel

private def box27704_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram3_left.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b842a7a1b5b084a352ba32a251a1b5a352ba3250325281b45185415480a3528532b481a481a2515021a1b552b3ba32b132b03252a7a28782b652b6b26382302130))).map Grid.toRows)
private def box27704_6_gram4_run0 : Option (Grid 12) := box27704_6_gram4_run0Rows.map Grid.ofRows
private theorem box27704_6_gram4_run0_eq : (box27704_6_gram3_left.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b842a7a1b5b084a352ba32a251a1b5a352ba3250325281b45185415480a3528532b481a481a2515021a1b552b3ba32b132b03252a7a28782b652b6b26382302130)) = box27704_6_gram4_run0 := by decide +kernel

private def box27704_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram4_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b8))).map Grid.toRows)
private def box27704_6_gram4_run32 : Option (Grid 12) := box27704_6_gram4_run32Rows.map Grid.ofRows
private theorem box27704_6_gram4_run32_eq : (box27704_6_gram4_run0.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b8)) = box27704_6_gram4_run32 := by decide +kernel

private def box27704_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram4_run32.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b3))).map Grid.toRows)
private def box27704_6_gram4_run64 : Option (Grid 12) := box27704_6_gram4_run64Rows.map Grid.ofRows
private theorem box27704_6_gram4_run64_eq : (box27704_6_gram4_run32.bind (run row27704Orientation.signs 32 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b3)) = box27704_6_gram4_run64 := by decide +kernel

private def box27704_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram4_run64.bind (run row27704Orientation.signs 2 0x42a7a1b5))).map Grid.toRows)
private def box27704_6_gram4_run96 : Option (Grid 12) := box27704_6_gram4_run96Rows.map Grid.ofRows
private theorem box27704_6_gram4_run96_eq : (box27704_6_gram4_run64.bind (run row27704Orientation.signs 2 0x42a7a1b5)) = box27704_6_gram4_run96 := by decide +kernel

private theorem box27704_6_gram4_run : box27704_6_gram3_left.bind (run row27704Orientation.signs 98 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b842a7a1b5b084a352ba32a251a1b5a352ba3250325281b45185415480a3528532b481a481a2515021a1b552b3ba32b132b03252a7a28782b652b6b26382302130) = box27704_6_gram4_run96 :=
  run_from_eq row27704Orientation.signs 32 66 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b842a7a1b5b084a352ba32a251a1b5a352ba3250325281b45185415480a3528532b481a481a2515021a1b552b3ba32b132b03252a7a28782b652b6b26382302130 box27704_6_gram4_run0_eq (run_from_eq row27704Orientation.signs 32 34 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b8 box27704_6_gram4_run32_eq (run_from_eq row27704Orientation.signs 32 2 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b3 box27704_6_gram4_run64_eq (box27704_6_gram4_run96_eq)))

private def box27704_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram4_run96 0 0 0 8 (47252465683394) false).map Grid.toRows)
private def box27704_6_gram4_left : Option (Grid 12) := box27704_6_gram4_leftRows.map Grid.ofRows
private theorem box27704_6_gram4_left_eq : splitChild? row27704Orientation.signs box27704_6_gram4_run96 0 0 0 8 (47252465683394) false = box27704_6_gram4_left := by decide +kernel

private def box27704_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram4_run96 0 0 0 8 (47252465683394) true).map Grid.toRows)
private def box27704_6_gram4_right : Option (Grid 12) := box27704_6_gram4_rightRows.map Grid.ofRows
private theorem box27704_6_gram4_right_eq : splitChild? row27704Orientation.signs box27704_6_gram4_run96 0 0 0 8 (47252465683394) true = box27704_6_gram4_right := by decide +kernel

private def box27704_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram4_left.bind (run row27704Orientation.signs 6 0xb284b4538253849043808230))).map Grid.toRows)
private def box27704_6_gram5_run0 : Option (Grid 12) := box27704_6_gram5_run0Rows.map Grid.ofRows
private theorem box27704_6_gram5_run0_eq : (box27704_6_gram4_left.bind (run row27704Orientation.signs 6 0xb284b4538253849043808230)) = box27704_6_gram5_run0 := by decide +kernel

private theorem box27704_6_gram5_run : box27704_6_gram4_left.bind (run row27704Orientation.signs 6 0xb284b4538253849043808230) = box27704_6_gram5_run0 :=
  box27704_6_gram5_run0_eq

def box27704_6_gram5 : Tree 12 := .close 6 0xb284b4538253849043808230
private theorem box27704_6_gram5_checked : box27704_6_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram5_run (by decide +kernel)

private def box27704_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram4_right.bind (run row27704Orientation.signs 12 0xb240b42042a7b084b482a4814081a25182b08490b4508130))).map Grid.toRows)
private def box27704_6_gram6_run0 : Option (Grid 12) := box27704_6_gram6_run0Rows.map Grid.ofRows
private theorem box27704_6_gram6_run0_eq : (box27704_6_gram4_right.bind (run row27704Orientation.signs 12 0xb240b42042a7b084b482a4814081a25182b08490b4508130)) = box27704_6_gram6_run0 := by decide +kernel

private theorem box27704_6_gram6_run : box27704_6_gram4_right.bind (run row27704Orientation.signs 12 0xb240b42042a7b084b482a4814081a25182b08490b4508130) = box27704_6_gram6_run0 :=
  box27704_6_gram6_run0_eq

def box27704_6_gram6 : Tree 12 := .close 12 0xb240b42042a7b084b482a4814081a25182b08490b4508130
private theorem box27704_6_gram6_checked : box27704_6_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram6_run (by decide +kernel)

def box27704_6_gram4 : Tree 12 := .split 98 0x42a7a1b5b08452b32153ba325032a2515341b45043b552b3b482a3525032a251534154b0b45042a7b08452b3825343b2b4825032a481a2515341b45042a7a1b5b08452b343b2ba325032a2515341b45052b343b2a3525032534154b0b45042a7a1b5b08443b2b482ba32a481a251b45042a7a1b5b084b482a352ba32a481a251b45042b842a7a1b5b084a352ba32a251a1b5a352ba3250325281b45185415480a3528532b481a481a2515021a1b552b3ba32b132b03252a7a28782b652b6b26382302130 0 8 (47252465683394) box27704_6_gram5 box27704_6_gram6
private theorem box27704_6_gram4_checked : box27704_6_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram4_run box27704_6_gram4_left_eq box27704_6_gram4_right_eq box27704_6_gram5_checked box27704_6_gram6_checked

private def box27704_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130))).map Grid.toRows)
private def box27704_6_gram7_run0 : Option (Grid 12) := box27704_6_gram7_run0Rows.map Grid.ofRows
private theorem box27704_6_gram7_run0_eq : (box27704_6_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130)) = box27704_6_gram7_run0 := by decide +kernel

private theorem box27704_6_gram7_run : box27704_6_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130) = box27704_6_gram7_run0 :=
  box27704_6_gram7_run0_eq

private def box27704_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram7_run0 0 0 0 8 (47252465683394) false).map Grid.toRows)
private def box27704_6_gram7_left : Option (Grid 12) := box27704_6_gram7_leftRows.map Grid.ofRows
private theorem box27704_6_gram7_left_eq : splitChild? row27704Orientation.signs box27704_6_gram7_run0 0 0 0 8 (47252465683394) false = box27704_6_gram7_left := by decide +kernel

private def box27704_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram7_run0 0 0 0 8 (47252465683394) true).map Grid.toRows)
private def box27704_6_gram7_right : Option (Grid 12) := box27704_6_gram7_rightRows.map Grid.ofRows
private theorem box27704_6_gram7_right_eq : splitChild? row27704Orientation.signs box27704_6_gram7_run0 0 0 0 8 (47252465683394) true = box27704_6_gram7_right := by decide +kernel

private def box27704_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram7_left.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390a48043809180954054308296a1b5a0958193b4814081b45150419231ba218621952184904380918095405410a28782969083a081408192318621849091808230))).map Grid.toRows)
private def box27704_6_gram8_run0 : Option (Grid 12) := box27704_6_gram8_run0Rows.map Grid.ofRows
private theorem box27704_6_gram8_run0_eq : (box27704_6_gram7_left.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390a48043809180954054308296a1b5a0958193b4814081b45150419231ba218621952184904380918095405410a28782969083a081408192318621849091808230)) = box27704_6_gram8_run0 := by decide +kernel

private def box27704_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram8_run0.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390))).map Grid.toRows)
private def box27704_6_gram8_run32 : Option (Grid 12) := box27704_6_gram8_run32Rows.map Grid.ofRows
private theorem box27704_6_gram8_run32_eq : (box27704_6_gram8_run0.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390)) = box27704_6_gram8_run32 := by decide +kernel

private def box27704_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram8_run32.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194))).map Grid.toRows)
private def box27704_6_gram8_run64 : Option (Grid 12) := box27704_6_gram8_run64Rows.map Grid.ofRows
private theorem box27704_6_gram8_run64_eq : (box27704_6_gram8_run32.bind (run row27704Orientation.signs 32 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194)) = box27704_6_gram8_run64 := by decide +kernel

private def box27704_6_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram8_run64.bind (run row27704Orientation.signs 7 0x40a8a4b5ba8585b454b3b482a472))).map Grid.toRows)
private def box27704_6_gram8_run96 : Option (Grid 12) := box27704_6_gram8_run96Rows.map Grid.ofRows
private theorem box27704_6_gram8_run96_eq : (box27704_6_gram8_run64.bind (run row27704Orientation.signs 7 0x40a8a4b5ba8585b454b3b482a472)) = box27704_6_gram8_run96 := by decide +kernel

private theorem box27704_6_gram8_run : box27704_6_gram7_left.bind (run row27704Orientation.signs 103 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390a48043809180954054308296a1b5a0958193b4814081b45150419231ba218621952184904380918095405410a28782969083a081408192318621849091808230) = box27704_6_gram8_run96 :=
  run_from_eq row27704Orientation.signs 32 71 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390a48043809180954054308296a1b5a0958193b4814081b45150419231ba218621952184904380918095405410a28782969083a081408192318621849091808230 box27704_6_gram8_run0_eq (run_from_eq row27704Orientation.signs 32 39 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390 box27704_6_gram8_run32_eq (run_from_eq row27704Orientation.signs 32 7 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194 box27704_6_gram8_run64_eq (box27704_6_gram8_run96_eq)))

def box27704_6_gram8 : Tree 12 := .close 103 0x40a8a4b5ba8585b454b3b482a4728532a0818541ba2142808240a2b842a7a1b582b4a2748193ba21a4809180a2b842a78296a1b5a2744281a0814081ba2186218490a480a2b88296a1b5a0956194a274819364534281a08140819231ba2186219521a480918095408296a1b5a0956194a27454b3819364535043b4824281a08140819231ba218621952184904390a48043809180954054308296a1b5a0958193b4814081b45150419231ba218621952184904380918095405410a28782969083a081408192318621849091808230
private theorem box27704_6_gram8_checked : box27704_6_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram8_run (by decide +kernel)

private def box27704_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram7_right.bind (run row27704Orientation.signs 32 0xa472a2814281a480824042a7a1b5a274a082a472a281ba21a1b5a2748193ba21a4809180a095a2744281408195218490a48095409083a0814081849082308130))).map Grid.toRows)
private def box27704_6_gram9_run0 : Option (Grid 12) := box27704_6_gram9_run0Rows.map Grid.ofRows
private theorem box27704_6_gram9_run0_eq : (box27704_6_gram7_right.bind (run row27704Orientation.signs 32 0xa472a2814281a480824042a7a1b5a274a082a472a281ba21a1b5a2748193ba21a4809180a095a2744281408195218490a48095409083a0814081849082308130)) = box27704_6_gram9_run0 := by decide +kernel

private theorem box27704_6_gram9_run : box27704_6_gram7_right.bind (run row27704Orientation.signs 32 0xa472a2814281a480824042a7a1b5a274a082a472a281ba21a1b5a2748193ba21a4809180a095a2744281408195218490a48095409083a0814081849082308130) = box27704_6_gram9_run0 :=
  box27704_6_gram9_run0_eq

def box27704_6_gram9 : Tree 12 := .close 32 0xa472a2814281a480824042a7a1b5a274a082a472a281ba21a1b5a2748193ba21a4809180a095a2744281408195218490a48095409083a0814081849082308130
private theorem box27704_6_gram9_checked : box27704_6_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram9_run (by decide +kernel)

def box27704_6_gram7 : Tree 12 := .split 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130 0 8 (47252465683394) box27704_6_gram8 box27704_6_gram9
private theorem box27704_6_gram7_checked : box27704_6_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram7_run box27704_6_gram7_left_eq box27704_6_gram7_right_eq box27704_6_gram8_checked box27704_6_gram9_checked

def box27704_6_gram3 : Tree 12 := .split 11 0x84904310408184904081849040818490b08340819180 2 3 (52976689842236) box27704_6_gram4 box27704_6_gram7
private theorem box27704_6_gram3_checked : box27704_6_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram3_run box27704_6_gram3_left_eq box27704_6_gram3_right_eq box27704_6_gram4_checked box27704_6_gram7_checked

private def box27704_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_6_gram10_run0 : Option (Grid 12) := box27704_6_gram10_run0Rows.map Grid.ofRows
private theorem box27704_6_gram10_run0_eq : (box27704_6_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_6_gram10_run0 := by decide +kernel

private theorem box27704_6_gram10_run : box27704_6_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_6_gram10_run0 :=
  box27704_6_gram10_run0_eq

private def box27704_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram10_run0 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box27704_6_gram10_left : Option (Grid 12) := box27704_6_gram10_leftRows.map Grid.ofRows
private theorem box27704_6_gram10_left_eq : splitChild? row27704Orientation.signs box27704_6_gram10_run0 0 0 2 3 (52976689842236) false = box27704_6_gram10_left := by decide +kernel

private def box27704_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram10_run0 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box27704_6_gram10_right : Option (Grid 12) := box27704_6_gram10_rightRows.map Grid.ofRows
private theorem box27704_6_gram10_right_eq : splitChild? row27704Orientation.signs box27704_6_gram10_run0 0 0 2 3 (52976689842236) true = box27704_6_gram10_right := by decide +kernel

private def box27704_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram10_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051502152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_6_gram11_run0 : Option (Grid 12) := box27704_6_gram11_run0Rows.map Grid.ofRows
private theorem box27704_6_gram11_run0_eq : (box27704_6_gram10_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051502152b3b13252b6b2632130)) = box27704_6_gram11_run0 := by decide +kernel

private theorem box27704_6_gram11_run : box27704_6_gram10_left.bind (run row27704Orientation.signs 9 0xa1b5ba81b051502152b3b13252b6b2632130) = box27704_6_gram11_run0 :=
  box27704_6_gram11_run0_eq

private def box27704_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram11_run0 0 0 0 8 (92715742484436) false).map Grid.toRows)
private def box27704_6_gram11_left : Option (Grid 12) := box27704_6_gram11_leftRows.map Grid.ofRows
private theorem box27704_6_gram11_left_eq : splitChild? row27704Orientation.signs box27704_6_gram11_run0 0 0 0 8 (92715742484436) false = box27704_6_gram11_left := by decide +kernel

private def box27704_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram11_run0 0 0 0 8 (92715742484436) true).map Grid.toRows)
private def box27704_6_gram11_right : Option (Grid 12) := box27704_6_gram11_rightRows.map Grid.ofRows
private theorem box27704_6_gram11_right_eq : splitChild? row27704Orientation.signs box27704_6_gram11_run0 0 0 0 8 (92715742484436) true = box27704_6_gram11_right := by decide +kernel

private def box27704_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram11_left.bind (run row27704Orientation.signs 15 0x85415410a481849040818490408184904081849040818490908340818130))).map Grid.toRows)
private def box27704_6_gram12_run0 : Option (Grid 12) := box27704_6_gram12_run0Rows.map Grid.ofRows
private theorem box27704_6_gram12_run0_eq : (box27704_6_gram11_left.bind (run row27704Orientation.signs 15 0x85415410a481849040818490408184904081849040818490908340818130)) = box27704_6_gram12_run0 := by decide +kernel

private theorem box27704_6_gram12_run : box27704_6_gram11_left.bind (run row27704Orientation.signs 15 0x85415410a481849040818490408184904081849040818490908340818130) = box27704_6_gram12_run0 :=
  box27704_6_gram12_run0_eq

private def box27704_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram12_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box27704_6_gram12_left : Option (Grid 12) := box27704_6_gram12_leftRows.map Grid.ofRows
private theorem box27704_6_gram12_left_eq : splitChild? row27704Orientation.signs box27704_6_gram12_run0 0 0 2 3 (36520398964107) false = box27704_6_gram12_left := by decide +kernel

private def box27704_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram12_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box27704_6_gram12_right : Option (Grid 12) := box27704_6_gram12_rightRows.map Grid.ofRows
private theorem box27704_6_gram12_right_eq : splitChild? row27704Orientation.signs box27704_6_gram12_run0 0 0 2 3 (36520398964107) true = box27704_6_gram12_right := by decide +kernel

private def box27704_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram12_left.bind (run row27704Orientation.signs 7 0x52a8a28782b552b3b26382305230))).map Grid.toRows)
private def box27704_6_gram13_run0 : Option (Grid 12) := box27704_6_gram13_run0Rows.map Grid.ofRows
private theorem box27704_6_gram13_run0_eq : (box27704_6_gram12_left.bind (run row27704Orientation.signs 7 0x52a8a28782b552b3b26382305230)) = box27704_6_gram13_run0 := by decide +kernel

private theorem box27704_6_gram13_run : box27704_6_gram12_left.bind (run row27704Orientation.signs 7 0x52a8a28782b552b3b26382305230) = box27704_6_gram13_run0 :=
  box27704_6_gram13_run0_eq

def box27704_6_gram13 : Tree 12 := .close 7 0x52a8a28782b552b3b26382305230
private theorem box27704_6_gram13_checked : box27704_6_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram13_run (by decide +kernel)

private def box27704_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram12_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130))).map Grid.toRows)
private def box27704_6_gram14_run0 : Option (Grid 12) := box27704_6_gram14_run0Rows.map Grid.ofRows
private theorem box27704_6_gram14_run0_eq : (box27704_6_gram12_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130)) = box27704_6_gram14_run0 := by decide +kernel

private theorem box27704_6_gram14_run : box27704_6_gram12_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130) = box27704_6_gram14_run0 :=
  box27704_6_gram14_run0_eq

def box27704_6_gram14 : Tree 12 := .close 6 0x8421824042a7a28182302130
private theorem box27704_6_gram14_checked : box27704_6_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram14_run (by decide +kernel)

def box27704_6_gram12 : Tree 12 := .split 15 0x85415410a481849040818490408184904081849040818490908340818130 2 3 (36520398964107) box27704_6_gram13 box27704_6_gram14
private theorem box27704_6_gram12_checked : box27704_6_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram12_run box27704_6_gram12_left_eq box27704_6_gram12_right_eq box27704_6_gram13_checked box27704_6_gram14_checked

private def box27704_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram11_right.bind (run row27704Orientation.signs 8 0x9083b481a48142819541918082308130))).map Grid.toRows)
private def box27704_6_gram15_run0 : Option (Grid 12) := box27704_6_gram15_run0Rows.map Grid.ofRows
private theorem box27704_6_gram15_run0_eq : (box27704_6_gram11_right.bind (run row27704Orientation.signs 8 0x9083b481a48142819541918082308130)) = box27704_6_gram15_run0 := by decide +kernel

private theorem box27704_6_gram15_run : box27704_6_gram11_right.bind (run row27704Orientation.signs 8 0x9083b481a48142819541918082308130) = box27704_6_gram15_run0 :=
  box27704_6_gram15_run0_eq

private def box27704_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram15_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box27704_6_gram15_left : Option (Grid 12) := box27704_6_gram15_leftRows.map Grid.ofRows
private theorem box27704_6_gram15_left_eq : splitChild? row27704Orientation.signs box27704_6_gram15_run0 0 0 2 3 (36520398964107) false = box27704_6_gram15_left := by decide +kernel

private def box27704_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram15_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box27704_6_gram15_right : Option (Grid 12) := box27704_6_gram15_rightRows.map Grid.ofRows
private theorem box27704_6_gram15_right_eq : splitChild? row27704Orientation.signs box27704_6_gram15_run0 0 0 2 3 (36520398964107) true = box27704_6_gram15_right := by decide +kernel

private def box27704_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram15_left.bind (run row27704Orientation.signs 32 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482b38286326132b0325032a481a2518541952154b0b4508250215042a7a2b5a1b552b39283b263b05361b2b482b132b03250324281b45185415421823052302130))).map Grid.toRows)
private def box27704_6_gram16_run0 : Option (Grid 12) := box27704_6_gram16_run0Rows.map Grid.ofRows
private theorem box27704_6_gram16_run0_eq : (box27704_6_gram15_left.bind (run row27704Orientation.signs 32 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482b38286326132b0325032a481a2518541952154b0b4508250215042a7a2b5a1b552b39283b263b05361b2b482b132b03250324281b45185415421823052302130)) = box27704_6_gram16_run0 := by decide +kernel

private def box27704_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram16_run0.bind (run row27704Orientation.signs 24 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482))).map Grid.toRows)
private def box27704_6_gram16_run32 : Option (Grid 12) := box27704_6_gram16_run32Rows.map Grid.ofRows
private theorem box27704_6_gram16_run32_eq : (box27704_6_gram16_run0.bind (run row27704Orientation.signs 24 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482)) = box27704_6_gram16_run32 := by decide +kernel

private theorem box27704_6_gram16_run : box27704_6_gram15_left.bind (run row27704Orientation.signs 56 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482b38286326132b0325032a481a2518541952154b0b4508250215042a7a2b5a1b552b39283b263b05361b2b482b132b03250324281b45185415421823052302130) = box27704_6_gram16_run32 :=
  run_from_eq row27704Orientation.signs 32 24 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482b38286326132b0325032a481a2518541952154b0b4508250215042a7a2b5a1b552b39283b263b05361b2b482b132b03250324281b45185415421823052302130 box27704_6_gram16_run0_eq (box27704_6_gram16_run32_eq)

def box27704_6_gram16 : Tree 12 := .close 56 0x9265527465b342b392837563b263b382738276427342648154b042b0b4509540532042a782b552b3b263b05343b2b482b38286326132b0325032a481a2518541952154b0b4508250215042a7a2b5a1b552b39283b263b05361b2b482b132b03250324281b45185415421823052302130
private theorem box27704_6_gram16_checked : box27704_6_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram16_run (by decide +kernel)

private def box27704_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram15_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130))).map Grid.toRows)
private def box27704_6_gram17_run0 : Option (Grid 12) := box27704_6_gram17_run0Rows.map Grid.ofRows
private theorem box27704_6_gram17_run0_eq : (box27704_6_gram15_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130)) = box27704_6_gram17_run0 := by decide +kernel

private theorem box27704_6_gram17_run : box27704_6_gram15_right.bind (run row27704Orientation.signs 6 0x8421824042a7a28182302130) = box27704_6_gram17_run0 :=
  box27704_6_gram17_run0_eq

def box27704_6_gram17 : Tree 12 := .close 6 0x8421824042a7a28182302130
private theorem box27704_6_gram17_checked : box27704_6_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram17_run (by decide +kernel)

def box27704_6_gram15 : Tree 12 := .split 8 0x9083b481a48142819541918082308130 2 3 (36520398964107) box27704_6_gram16 box27704_6_gram17
private theorem box27704_6_gram15_checked : box27704_6_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram15_run box27704_6_gram15_left_eq box27704_6_gram15_right_eq box27704_6_gram16_checked box27704_6_gram17_checked

def box27704_6_gram11 : Tree 12 := .split 9 0xa1b5ba81b051502152b3b13252b6b2632130 0 8 (92715742484436) box27704_6_gram12 box27704_6_gram15
private theorem box27704_6_gram11_checked : box27704_6_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram11_run box27704_6_gram11_left_eq box27704_6_gram11_right_eq box27704_6_gram12_checked box27704_6_gram15_checked

private def box27704_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram10_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_6_gram18_run0 : Option (Grid 12) := box27704_6_gram18_run0Rows.map Grid.ofRows
private theorem box27704_6_gram18_run0_eq : (box27704_6_gram10_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_6_gram18_run0 := by decide +kernel

private theorem box27704_6_gram18_run : box27704_6_gram10_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_6_gram18_run0 :=
  box27704_6_gram18_run0_eq

private def box27704_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram18_run0 0 0 0 8 (92715742484436) false).map Grid.toRows)
private def box27704_6_gram18_left : Option (Grid 12) := box27704_6_gram18_leftRows.map Grid.ofRows
private theorem box27704_6_gram18_left_eq : splitChild? row27704Orientation.signs box27704_6_gram18_run0 0 0 0 8 (92715742484436) false = box27704_6_gram18_left := by decide +kernel

private def box27704_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram18_run0 0 0 0 8 (92715742484436) true).map Grid.toRows)
private def box27704_6_gram18_right : Option (Grid 12) := box27704_6_gram18_rightRows.map Grid.ofRows
private theorem box27704_6_gram18_right_eq : splitChild? row27704Orientation.signs box27704_6_gram18_run0 0 0 0 8 (92715742484436) true = box27704_6_gram18_right := by decide +kernel

private def box27704_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram18_left.bind (run row27704Orientation.signs 30 0x842042a7a2818490a480a1b5a095ba81a081408195419521542150218490a1b55263b132ba8142814081849052b6b2639180b2969283908382308130))).map Grid.toRows)
private def box27704_6_gram19_run0 : Option (Grid 12) := box27704_6_gram19_run0Rows.map Grid.ofRows
private theorem box27704_6_gram19_run0_eq : (box27704_6_gram18_left.bind (run row27704Orientation.signs 30 0x842042a7a2818490a480a1b5a095ba81a081408195419521542150218490a1b55263b132ba8142814081849052b6b2639180b2969283908382308130)) = box27704_6_gram19_run0 := by decide +kernel

private theorem box27704_6_gram19_run : box27704_6_gram18_left.bind (run row27704Orientation.signs 30 0x842042a7a2818490a480a1b5a095ba81a081408195419521542150218490a1b55263b132ba8142814081849052b6b2639180b2969283908382308130) = box27704_6_gram19_run0 :=
  box27704_6_gram19_run0_eq

def box27704_6_gram19 : Tree 12 := .close 30 0x842042a7a2818490a480a1b5a095ba81a081408195419521542150218490a1b55263b132ba8142814081849052b6b2639180b2969283908382308130
private theorem box27704_6_gram19_checked : box27704_6_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram19_run (by decide +kernel)

private def box27704_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram18_right.bind (run row27704Orientation.signs 25 0x80a4a094a082a472a281824042a7a481a281a4908490a1b5ba814281a08140818490a1b5b132ba819083b263b28182308130))).map Grid.toRows)
private def box27704_6_gram20_run0 : Option (Grid 12) := box27704_6_gram20_run0Rows.map Grid.ofRows
private theorem box27704_6_gram20_run0_eq : (box27704_6_gram18_right.bind (run row27704Orientation.signs 25 0x80a4a094a082a472a281824042a7a481a281a4908490a1b5ba814281a08140818490a1b5b132ba819083b263b28182308130)) = box27704_6_gram20_run0 := by decide +kernel

private theorem box27704_6_gram20_run : box27704_6_gram18_right.bind (run row27704Orientation.signs 25 0x80a4a094a082a472a281824042a7a481a281a4908490a1b5ba814281a08140818490a1b5b132ba819083b263b28182308130) = box27704_6_gram20_run0 :=
  box27704_6_gram20_run0_eq

def box27704_6_gram20 : Tree 12 := .close 25 0x80a4a094a082a472a281824042a7a481a281a4908490a1b5ba814281a08140818490a1b5b132ba819083b263b28182308130
private theorem box27704_6_gram20_checked : box27704_6_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram20_run (by decide +kernel)

def box27704_6_gram18 : Tree 12 := .split 1 0x2130 0 8 (92715742484436) box27704_6_gram19 box27704_6_gram20
private theorem box27704_6_gram18_checked : box27704_6_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram18_run box27704_6_gram18_left_eq box27704_6_gram18_right_eq box27704_6_gram19_checked box27704_6_gram20_checked

def box27704_6_gram10 : Tree 12 := .split 1 0xa083 2 3 (52976689842236) box27704_6_gram11 box27704_6_gram18
private theorem box27704_6_gram10_checked : box27704_6_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram10_run box27704_6_gram10_left_eq box27704_6_gram10_right_eq box27704_6_gram11_checked box27704_6_gram18_checked

def box27704_6_gram2 : Tree 12 := .split 0 0x0 0 8 (69984104083915) box27704_6_gram3 box27704_6_gram10
private theorem box27704_6_gram2_checked : box27704_6_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram2_run box27704_6_gram2_left_eq box27704_6_gram2_right_eq box27704_6_gram3_checked box27704_6_gram10_checked

private def box27704_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram1_right.bind (run row27704Orientation.signs 19 0x5261613261b2b1323210b263b2532130321052635231b0212130321021303210213032102130))).map Grid.toRows)
private def box27704_6_gram21_run0 : Option (Grid 12) := box27704_6_gram21_run0Rows.map Grid.ofRows
private theorem box27704_6_gram21_run0_eq : (box27704_6_gram1_right.bind (run row27704Orientation.signs 19 0x5261613261b2b1323210b263b2532130321052635231b0212130321021303210213032102130)) = box27704_6_gram21_run0 := by decide +kernel

private theorem box27704_6_gram21_run : box27704_6_gram1_right.bind (run row27704Orientation.signs 19 0x5261613261b2b1323210b263b2532130321052635231b0212130321021303210213032102130) = box27704_6_gram21_run0 :=
  box27704_6_gram21_run0_eq

private def box27704_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram21_run0 0 0 0 8 (69984104083915) false).map Grid.toRows)
private def box27704_6_gram21_left : Option (Grid 12) := box27704_6_gram21_leftRows.map Grid.ofRows
private theorem box27704_6_gram21_left_eq : splitChild? row27704Orientation.signs box27704_6_gram21_run0 0 0 0 8 (69984104083915) false = box27704_6_gram21_left := by decide +kernel

private def box27704_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram21_run0 0 0 0 8 (69984104083915) true).map Grid.toRows)
private def box27704_6_gram21_right : Option (Grid 12) := box27704_6_gram21_rightRows.map Grid.ofRows
private theorem box27704_6_gram21_right_eq : splitChild? row27704Orientation.signs box27704_6_gram21_run0 0 0 0 8 (69984104083915) true = box27704_6_gram21_right := by decide +kernel

private def box27704_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram21_left.bind (run row27704Orientation.signs 5 0x4081a051a1b5ba815021))).map Grid.toRows)
private def box27704_6_gram22_run0 : Option (Grid 12) := box27704_6_gram22_run0Rows.map Grid.ofRows
private theorem box27704_6_gram22_run0_eq : (box27704_6_gram21_left.bind (run row27704Orientation.signs 5 0x4081a051a1b5ba815021)) = box27704_6_gram22_run0 := by decide +kernel

private theorem box27704_6_gram22_run : box27704_6_gram21_left.bind (run row27704Orientation.signs 5 0x4081a051a1b5ba815021) = box27704_6_gram22_run0 :=
  box27704_6_gram22_run0_eq

private def box27704_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram22_run0 0 0 0 8 (47252465683394) false).map Grid.toRows)
private def box27704_6_gram22_left : Option (Grid 12) := box27704_6_gram22_leftRows.map Grid.ofRows
private theorem box27704_6_gram22_left_eq : splitChild? row27704Orientation.signs box27704_6_gram22_run0 0 0 0 8 (47252465683394) false = box27704_6_gram22_left := by decide +kernel

private def box27704_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram22_run0 0 0 0 8 (47252465683394) true).map Grid.toRows)
private def box27704_6_gram22_right : Option (Grid 12) := box27704_6_gram22_rightRows.map Grid.ofRows
private theorem box27704_6_gram22_right_eq : splitChild? row27704Orientation.signs box27704_6_gram22_run0 0 0 0 8 (47252465683394) true = box27704_6_gram22_right := by decide +kernel

private def box27704_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram22_left.bind (run row27704Orientation.signs 30 0xa284a274a47282a1a281a480a165a274a621a021a4804280a6b8a165a274ba81a681a0518490a480a1659083b182a6814281a0814081862184908230))).map Grid.toRows)
private def box27704_6_gram23_run0 : Option (Grid 12) := box27704_6_gram23_run0Rows.map Grid.ofRows
private theorem box27704_6_gram23_run0_eq : (box27704_6_gram22_left.bind (run row27704Orientation.signs 30 0xa284a274a47282a1a281a480a165a274a621a021a4804280a6b8a165a274ba81a681a0518490a480a1659083b182a6814281a0814081862184908230)) = box27704_6_gram23_run0 := by decide +kernel

private theorem box27704_6_gram23_run : box27704_6_gram22_left.bind (run row27704Orientation.signs 30 0xa284a274a47282a1a281a480a165a274a621a021a4804280a6b8a165a274ba81a681a0518490a480a1659083b182a6814281a0814081862184908230) = box27704_6_gram23_run0 :=
  box27704_6_gram23_run0_eq

def box27704_6_gram23 : Tree 12 := .close 30 0xa284a274a47282a1a281a480a165a274a621a021a4804280a6b8a165a274ba81a681a0518490a480a1659083b182a6814281a0814081862184908230
private theorem box27704_6_gram23_checked : box27704_6_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram23_run (by decide +kernel)

private def box27704_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram22_right.bind (run row27704Orientation.signs 31 0xa274a472a480a280a095a0829541504154219180a0b5b084a274b48142814081b45195215421a4908490b09892839083a081408184904280918082308130))).map Grid.toRows)
private def box27704_6_gram24_run0 : Option (Grid 12) := box27704_6_gram24_run0Rows.map Grid.ofRows
private theorem box27704_6_gram24_run0_eq : (box27704_6_gram22_right.bind (run row27704Orientation.signs 31 0xa274a472a480a280a095a0829541504154219180a0b5b084a274b48142814081b45195215421a4908490b09892839083a081408184904280918082308130)) = box27704_6_gram24_run0 := by decide +kernel

private theorem box27704_6_gram24_run : box27704_6_gram22_right.bind (run row27704Orientation.signs 31 0xa274a472a480a280a095a0829541504154219180a0b5b084a274b48142814081b45195215421a4908490b09892839083a081408184904280918082308130) = box27704_6_gram24_run0 :=
  box27704_6_gram24_run0_eq

def box27704_6_gram24 : Tree 12 := .close 31 0xa274a472a480a280a095a0829541504154219180a0b5b084a274b48142814081b45195215421a4908490b09892839083a081408184904280918082308130
private theorem box27704_6_gram24_checked : box27704_6_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram24_run (by decide +kernel)

def box27704_6_gram22 : Tree 12 := .split 5 0x4081a051a1b5ba815021 0 8 (47252465683394) box27704_6_gram23 box27704_6_gram24
private theorem box27704_6_gram22_checked : box27704_6_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram22_run box27704_6_gram22_left_eq box27704_6_gram22_right_eq box27704_6_gram23_checked box27704_6_gram24_checked

private def box27704_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram21_right.bind (run row27704Orientation.signs 7 0x54219283a0839083428150218230))).map Grid.toRows)
private def box27704_6_gram25_run0 : Option (Grid 12) := box27704_6_gram25_run0Rows.map Grid.ofRows
private theorem box27704_6_gram25_run0_eq : (box27704_6_gram21_right.bind (run row27704Orientation.signs 7 0x54219283a0839083428150218230)) = box27704_6_gram25_run0 := by decide +kernel

private theorem box27704_6_gram25_run : box27704_6_gram21_right.bind (run row27704Orientation.signs 7 0x54219283a0839083428150218230) = box27704_6_gram25_run0 :=
  box27704_6_gram25_run0_eq

private def box27704_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram25_run0 0 0 0 8 (92715742484436) false).map Grid.toRows)
private def box27704_6_gram25_left : Option (Grid 12) := box27704_6_gram25_leftRows.map Grid.ofRows
private theorem box27704_6_gram25_left_eq : splitChild? row27704Orientation.signs box27704_6_gram25_run0 0 0 0 8 (92715742484436) false = box27704_6_gram25_left := by decide +kernel

private def box27704_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_6_gram25_run0 0 0 0 8 (92715742484436) true).map Grid.toRows)
private def box27704_6_gram25_right : Option (Grid 12) := box27704_6_gram25_rightRows.map Grid.ofRows
private theorem box27704_6_gram25_right_eq : splitChild? row27704Orientation.signs box27704_6_gram25_run0 0 0 0 8 (92715742484436) true = box27704_6_gram25_right := by decide +kernel

private def box27704_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram25_left.bind (run row27704Orientation.signs 26 0xa970972070a970a8a0957092a08295218790974095405410a2839283908370927082974242814081954192318490918082308130))).map Grid.toRows)
private def box27704_6_gram26_run0 : Option (Grid 12) := box27704_6_gram26_run0Rows.map Grid.ofRows
private theorem box27704_6_gram26_run0_eq : (box27704_6_gram25_left.bind (run row27704Orientation.signs 26 0xa970972070a970a8a0957092a08295218790974095405410a2839283908370927082974242814081954192318490918082308130)) = box27704_6_gram26_run0 := by decide +kernel

private theorem box27704_6_gram26_run : box27704_6_gram25_left.bind (run row27704Orientation.signs 26 0xa970972070a970a8a0957092a08295218790974095405410a2839283908370927082974242814081954192318490918082308130) = box27704_6_gram26_run0 :=
  box27704_6_gram26_run0_eq

def box27704_6_gram26 : Tree 12 := .close 26 0xa970972070a970a8a0957092a08295218790974095405410a2839283908370927082974242814081954192318490918082308130
private theorem box27704_6_gram26_checked : box27704_6_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27704_6_gram26_run (by decide +kernel)

private def box27704_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_6_gram25_right.bind (run row27704Orientation.signs 19 0xa472a281824142a7a1b5a274a472ba814281a4908490a2909283a0839083a182a08282308130))).map Grid.toRows)
private def box27704_6_gram27_run0 : Option (Grid 12) := box27704_6_gram27_run0Rows.map Grid.ofRows
private theorem box27704_6_gram27_run0_eq : (box27704_6_gram25_right.bind (run row27704Orientation.signs 19 0xa472a281824142a7a1b5a274a472ba814281a4908490a2909283a0839083a182a08282308130)) = box27704_6_gram27_run0 := by decide +kernel

private theorem box27704_6_gram27_run : box27704_6_gram25_right.bind (run row27704Orientation.signs 19 0xa472a281824142a7a1b5a274a472ba814281a4908490a2909283a0839083a182a08282308130) = box27704_6_gram27_run0 :=
  box27704_6_gram27_run0_eq

def box27704_6_gram27 : Tree 12 := .close 19 0xa472a281824142a7a1b5a274a472ba814281a4908490a2909283a0839083a182a08282308130
private theorem box27704_6_gram27_checked : box27704_6_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27704_6_gram27_run (by decide +kernel)

def box27704_6_gram25 : Tree 12 := .split 7 0x54219283a0839083428150218230 0 8 (92715742484436) box27704_6_gram26 box27704_6_gram27
private theorem box27704_6_gram25_checked : box27704_6_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram25_run box27704_6_gram25_left_eq box27704_6_gram25_right_eq box27704_6_gram26_checked box27704_6_gram27_checked

def box27704_6_gram21 : Tree 12 := .split 19 0x5261613261b2b1323210b263b2532130321052635231b0212130321021303210213032102130 0 8 (69984104083915) box27704_6_gram22 box27704_6_gram25
private theorem box27704_6_gram21_checked : box27704_6_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_6_gram21_run box27704_6_gram21_left_eq box27704_6_gram21_right_eq box27704_6_gram22_checked box27704_6_gram25_checked

def box27704_6_gram1 : Tree 12 := .split 0 0x0 2 3 (85889271598495) box27704_6_gram2 box27704_6_gram21
theorem box27704_6_gram1_checked : box27704_6_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_6_gram1_run box27704_6_gram1_left_eq box27704_6_gram1_right_eq box27704_6_gram2_checked box27704_6_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
