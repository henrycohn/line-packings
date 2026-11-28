module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram30_left.bind (run row6980Orientation.signs 8 0xb06265212170b286928672518270217072512170725121708673706381537651))).map Grid.toRows)
private def box6980_13_gram31_run0 : Option (Grid 12) := box6980_13_gram31_run0Rows.map Grid.ofRows
private theorem box6980_13_gram31_run0_eq : (box6980_13_gram30_left.bind (run row6980Orientation.signs 8 0xb06265212170b286928672518270217072512170725121708673706381537651)) = box6980_13_gram31_run0 := by decide +kernel

private def box6980_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram31_run0.bind (run row6980Orientation.signs 8 0xb06265212170b2869286725182702170))).map Grid.toRows)
private def box6980_13_gram31_run8 : Option (Grid 12) := box6980_13_gram31_run8Rows.map Grid.ofRows
private theorem box6980_13_gram31_run8_eq : (box6980_13_gram31_run0.bind (run row6980Orientation.signs 8 0xb06265212170b2869286725182702170)) = box6980_13_gram31_run8 := by decide +kernel

private theorem box6980_13_gram31_run : box6980_13_gram30_left.bind (run row6980Orientation.signs 16 0xb06265212170b286928672518270217072512170725121708673706381537651) = box6980_13_gram31_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0xb06265212170b286928672518270217072512170725121708673706381537651 box6980_13_gram31_run0_eq (box6980_13_gram31_run8_eq)

private def box6980_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram31_run8 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram31_left : Option (Grid 12) := box6980_13_gram31_leftRows.map Grid.ofRows
private theorem box6980_13_gram31_left_eq : splitChild? row6980Orientation.signs box6980_13_gram31_run8 0 0 3 4 (49247074319746) false = box6980_13_gram31_left := by decide +kernel

private def box6980_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram31_run8 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram31_right : Option (Grid 12) := box6980_13_gram31_rightRows.map Grid.ofRows
private theorem box6980_13_gram31_right_eq : splitChild? row6980Orientation.signs box6980_13_gram31_run8 0 0 3 4 (49247074319746) true = box6980_13_gram31_right := by decide +kernel

private def box6980_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram31_left.bind (run row6980Orientation.signs 4 0x9143904390414031))).map Grid.toRows)
private def box6980_13_gram32_run0 : Option (Grid 12) := box6980_13_gram32_run0Rows.map Grid.ofRows
private theorem box6980_13_gram32_run0_eq : (box6980_13_gram31_left.bind (run row6980Orientation.signs 4 0x9143904390414031)) = box6980_13_gram32_run0 := by decide +kernel

private theorem box6980_13_gram32_run : box6980_13_gram31_left.bind (run row6980Orientation.signs 4 0x9143904390414031) = box6980_13_gram32_run0 :=
  box6980_13_gram32_run0_eq

private def box6980_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram32_run0 0 0 3 5 (-89860161434781) false).map Grid.toRows)
private def box6980_13_gram32_left : Option (Grid 12) := box6980_13_gram32_leftRows.map Grid.ofRows
private theorem box6980_13_gram32_left_eq : splitChild? row6980Orientation.signs box6980_13_gram32_run0 0 0 3 5 (-89860161434781) false = box6980_13_gram32_left := by decide +kernel

private def box6980_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram32_run0 0 0 3 5 (-89860161434781) true).map Grid.toRows)
private def box6980_13_gram32_right : Option (Grid 12) := box6980_13_gram32_rightRows.map Grid.ofRows
private theorem box6980_13_gram32_right_eq : splitChild? row6980Orientation.signs box6980_13_gram32_run0 0 0 3 5 (-89860161434781) true = box6980_13_gram32_right := by decide +kernel

private def box6980_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram32_left.bind (run row6980Orientation.signs 8 0x9785978042702170b58695867483b873706396817251743180316031b37676837183867371638753765381536153))).map Grid.toRows)
private def box6980_13_gram33_run0 : Option (Grid 12) := box6980_13_gram33_run0Rows.map Grid.ofRows
private theorem box6980_13_gram33_run0_eq : (box6980_13_gram32_left.bind (run row6980Orientation.signs 8 0x9785978042702170b58695867483b873706396817251743180316031b37676837183867371638753765381536153)) = box6980_13_gram33_run0 := by decide +kernel

private def box6980_13_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram33_run0.bind (run row6980Orientation.signs 8 0x9785978042702170b58695867483b873706396817251743180316031b376))).map Grid.toRows)
private def box6980_13_gram33_run8 : Option (Grid 12) := box6980_13_gram33_run8Rows.map Grid.ofRows
private theorem box6980_13_gram33_run8_eq : (box6980_13_gram33_run0.bind (run row6980Orientation.signs 8 0x9785978042702170b58695867483b873706396817251743180316031b376)) = box6980_13_gram33_run8 := by decide +kernel

private def box6980_13_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram33_run8.bind (run row6980Orientation.signs 7 0x9785978042702170b58695867483))).map Grid.toRows)
private def box6980_13_gram33_run16 : Option (Grid 12) := box6980_13_gram33_run16Rows.map Grid.ofRows
private theorem box6980_13_gram33_run16_eq : (box6980_13_gram33_run8.bind (run row6980Orientation.signs 7 0x9785978042702170b58695867483)) = box6980_13_gram33_run16 := by decide +kernel

private theorem box6980_13_gram33_run : box6980_13_gram32_left.bind (run row6980Orientation.signs 23 0x9785978042702170b58695867483b873706396817251743180316031b37676837183867371638753765381536153) = box6980_13_gram33_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0x9785978042702170b58695867483b873706396817251743180316031b37676837183867371638753765381536153 box6980_13_gram33_run0_eq (run_from_eq row6980Orientation.signs 8 7 0x9785978042702170b58695867483b873706396817251743180316031b376 box6980_13_gram33_run8_eq (box6980_13_gram33_run16_eq))

private def box6980_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram33_run16 0 0 1 5 (-21864035378584) false).map Grid.toRows)
private def box6980_13_gram33_left : Option (Grid 12) := box6980_13_gram33_leftRows.map Grid.ofRows
private theorem box6980_13_gram33_left_eq : splitChild? row6980Orientation.signs box6980_13_gram33_run16 0 0 1 5 (-21864035378584) false = box6980_13_gram33_left := by decide +kernel

private def box6980_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram33_run16 0 0 1 5 (-21864035378584) true).map Grid.toRows)
private def box6980_13_gram33_right : Option (Grid 12) := box6980_13_gram33_rightRows.map Grid.ofRows
private theorem box6980_13_gram33_right_eq : splitChild? row6980Orientation.signs box6980_13_gram33_run16 0 0 1 5 (-21864035378584) true = box6980_13_gram33_right := by decide +kernel

private def box6980_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram33_left.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a1747483914397829381927172518431803165218270217082657183815372516521))).map Grid.toRows)
private def box6980_13_gram34_run0 : Option (Grid 12) := box6980_13_gram34_run0Rows.map Grid.ofRows
private theorem box6980_13_gram34_run0_eq : (box6980_13_gram33_left.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a1747483914397829381927172518431803165218270217082657183815372516521)) = box6980_13_gram34_run0 := by decide +kernel

private def box6980_13_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram34_run0.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a17474839143978293819271725184318031))).map Grid.toRows)
private def box6980_13_gram34_run8 : Option (Grid 12) := box6980_13_gram34_run8Rows.map Grid.ofRows
private theorem box6980_13_gram34_run8_eq : (box6980_13_gram34_run0.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a17474839143978293819271725184318031)) = box6980_13_gram34_run8 := by decide +kernel

private def box6980_13_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram34_run8.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a174))).map Grid.toRows)
private def box6980_13_gram34_run16 : Option (Grid 12) := box6980_13_gram34_run16Rows.map Grid.ofRows
private theorem box6980_13_gram34_run16_eq : (box6980_13_gram34_run8.bind (run row6980Orientation.signs 8 0xb286b562b162b152a57190713261978082702170b286b086a174)) = box6980_13_gram34_run16 := by decide +kernel

private def box6980_13_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram34_run16.bind (run row6980Orientation.signs 5 0xb286b562b162b152a571))).map Grid.toRows)
private def box6980_13_gram34_run24 : Option (Grid 12) := box6980_13_gram34_run24Rows.map Grid.ofRows
private theorem box6980_13_gram34_run24_eq : (box6980_13_gram34_run16.bind (run row6980Orientation.signs 5 0xb286b562b162b152a571)) = box6980_13_gram34_run24 := by decide +kernel

private theorem box6980_13_gram34_run : box6980_13_gram33_left.bind (run row6980Orientation.signs 29 0xb286b562b162b152a57190713261978082702170b286b086a1747483914397829381927172518431803165218270217082657183815372516521) = box6980_13_gram34_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0xb286b562b162b152a57190713261978082702170b286b086a1747483914397829381927172518431803165218270217082657183815372516521 box6980_13_gram34_run0_eq (run_from_eq row6980Orientation.signs 8 13 0xb286b562b162b152a57190713261978082702170b286b086a17474839143978293819271725184318031 box6980_13_gram34_run8_eq (run_from_eq row6980Orientation.signs 8 5 0xb286b562b162b152a57190713261978082702170b286b086a174 box6980_13_gram34_run16_eq (box6980_13_gram34_run24_eq)))

private def box6980_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram34_run24 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram34_left : Option (Grid 12) := box6980_13_gram34_leftRows.map Grid.ofRows
private theorem box6980_13_gram34_left_eq : splitChild? row6980Orientation.signs box6980_13_gram34_run24 0 0 3 4 (38464683211037) false = box6980_13_gram34_left := by decide +kernel

private def box6980_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram34_run24 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram34_right : Option (Grid 12) := box6980_13_gram34_rightRows.map Grid.ofRows
private theorem box6980_13_gram34_right_eq : splitChild? row6980Orientation.signs box6980_13_gram34_run24 0 0 3 4 (38464683211037) true = box6980_13_gram34_right := by decide +kernel

private def box6980_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram34_left.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861a6516430a17474836451743154314031))).map Grid.toRows)
private def box6980_13_gram35_run0 : Option (Grid 12) := box6980_13_gram35_run0Rows.map Grid.ofRows
private theorem box6980_13_gram35_run0_eq : (box6980_13_gram34_left.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861a6516430a17474836451743154314031)) = box6980_13_gram35_run0 := by decide +kernel

private def box6980_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram35_run0.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861))).map Grid.toRows)
private def box6980_13_gram35_run8 : Option (Grid 12) := box6980_13_gram35_run8Rows.map Grid.ofRows
private theorem box6980_13_gram35_run8_eq : (box6980_13_gram35_run0.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861)) = box6980_13_gram35_run8 := by decide +kernel

private def box6980_13_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram35_run8.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a174))).map Grid.toRows)
private def box6980_13_gram35_run16 : Option (Grid 12) := box6980_13_gram35_run16Rows.map Grid.ofRows
private theorem box6980_13_gram35_run16_eq : (box6980_13_gram35_run8.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a174)) = box6980_13_gram35_run16 := by decide +kernel

private def box6980_13_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram35_run16.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473))).map Grid.toRows)
private def box6980_13_gram35_run24 : Option (Grid 12) := box6980_13_gram35_run24Rows.map Grid.ofRows
private theorem box6980_13_gram35_run24_eq : (box6980_13_gram35_run16.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473)) = box6980_13_gram35_run24 := by decide +kernel

private def box6980_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram35_run24.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651))).map Grid.toRows)
private def box6980_13_gram35_run32 : Option (Grid 12) := box6980_13_gram35_run32Rows.map Grid.ofRows
private theorem box6980_13_gram35_run32_eq : (box6980_13_gram35_run24.bind (run row6980Orientation.signs 8 0x70a474834063846164baa086b476b4655473b5a1a571a651)) = box6980_13_gram35_run32 := by decide +kernel

private def box6980_13_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram35_run32.bind (run row6980Orientation.signs 4 0x70a4748340638461))).map Grid.toRows)
private def box6980_13_gram35_run40 : Option (Grid 12) := box6980_13_gram35_run40Rows.map Grid.ofRows
private theorem box6980_13_gram35_run40_eq : (box6980_13_gram35_run32.bind (run row6980Orientation.signs 4 0x70a4748340638461)) = box6980_13_gram35_run40 := by decide +kernel

private theorem box6980_13_gram35_run : box6980_13_gram34_left.bind (run row6980Orientation.signs 44 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861a6516430a17474836451743154314031) = box6980_13_gram35_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861a6516430a17474836451743154314031 box6980_13_gram35_run0_eq (run_from_eq row6980Orientation.signs 8 28 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861 box6980_13_gram35_run8_eq (run_from_eq row6980Orientation.signs 8 20 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a174 box6980_13_gram35_run16_eq (run_from_eq row6980Orientation.signs 8 12 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473 box6980_13_gram35_run24_eq (run_from_eq row6980Orientation.signs 8 4 0x70a474834063846164baa086b476b4655473b5a1a571a651 box6980_13_gram35_run32_eq (box6980_13_gram35_run40_eq)))))

def box6980_13_gram35 : Tree 12 := .close 44 0x70a474834063846164baa086b476b4655473b5a1a571a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086b1a4a17474a0a870a086a651a870a571a071a861a6516430a17474836451743154314031
private theorem box6980_13_gram35_checked : box6980_13_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram35_run (by decide +kernel)

private def box6980_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram34_right.bind (run row6980Orientation.signs 8 0xb086b894b094b0849072b462b4516451543154219780b47092709740423042989084748390729271843140319780))).map Grid.toRows)
private def box6980_13_gram36_run0 : Option (Grid 12) := box6980_13_gram36_run0Rows.map Grid.ofRows
private theorem box6980_13_gram36_run0_eq : (box6980_13_gram34_right.bind (run row6980Orientation.signs 8 0xb086b894b094b0849072b462b4516451543154219780b47092709740423042989084748390729271843140319780)) = box6980_13_gram36_run0 := by decide +kernel

private def box6980_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram36_run0.bind (run row6980Orientation.signs 8 0xb086b894b094b0849072b462b4516451543154219780b470927097404230))).map Grid.toRows)
private def box6980_13_gram36_run8 : Option (Grid 12) := box6980_13_gram36_run8Rows.map Grid.ofRows
private theorem box6980_13_gram36_run8_eq : (box6980_13_gram36_run0.bind (run row6980Orientation.signs 8 0xb086b894b094b0849072b462b4516451543154219780b470927097404230)) = box6980_13_gram36_run8 := by decide +kernel

private def box6980_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram36_run8.bind (run row6980Orientation.signs 7 0xb086b894b094b0849072b462b451))).map Grid.toRows)
private def box6980_13_gram36_run16 : Option (Grid 12) := box6980_13_gram36_run16Rows.map Grid.ofRows
private theorem box6980_13_gram36_run16_eq : (box6980_13_gram36_run8.bind (run row6980Orientation.signs 7 0xb086b894b094b0849072b462b451)) = box6980_13_gram36_run16 := by decide +kernel

private theorem box6980_13_gram36_run : box6980_13_gram34_right.bind (run row6980Orientation.signs 23 0xb086b894b094b0849072b462b4516451543154219780b47092709740423042989084748390729271843140319780) = box6980_13_gram36_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0xb086b894b094b0849072b462b4516451543154219780b47092709740423042989084748390729271843140319780 box6980_13_gram36_run0_eq (run_from_eq row6980Orientation.signs 8 7 0xb086b894b094b0849072b462b4516451543154219780b470927097404230 box6980_13_gram36_run8_eq (box6980_13_gram36_run16_eq))

def box6980_13_gram36 : Tree 12 := .close 23 0xb086b894b094b0849072b462b4516451543154219780b47092709740423042989084748390729271843140319780
private theorem box6980_13_gram36_checked : box6980_13_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram36_run (by decide +kernel)

def box6980_13_gram34 : Tree 12 := .split 29 0xb286b562b162b152a57190713261978082702170b286b086a1747483914397829381927172518431803165218270217082657183815372516521 3 4 (38464683211037) box6980_13_gram35 box6980_13_gram36
private theorem box6980_13_gram34_checked : box6980_13_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram34_run box6980_13_gram34_left_eq box6980_13_gram34_right_eq box6980_13_gram35_checked box6980_13_gram36_checked

private def box6980_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram33_right.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521742182702170423071636153b1527251))).map Grid.toRows)
private def box6980_13_gram37_run0 : Option (Grid 12) := box6980_13_gram37_run0Rows.map Grid.ofRows
private theorem box6980_13_gram37_run0_eq : (box6980_13_gram33_right.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521742182702170423071636153b1527251)) = box6980_13_gram37_run0 := by decide +kernel

private def box6980_13_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram37_run0.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521))).map Grid.toRows)
private def box6980_13_gram37_run8 : Option (Grid 12) := box6980_13_gram37_run8Rows.map Grid.ofRows
private theorem box6980_13_gram37_run8_eq : (box6980_13_gram37_run0.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521)) = box6980_13_gram37_run8 := by decide +kernel

private def box6980_13_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram37_run8.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4))).map Grid.toRows)
private def box6980_13_gram37_run16 : Option (Grid 12) := box6980_13_gram37_run16Rows.map Grid.ofRows
private theorem box6980_13_gram37_run16_eq : (box6980_13_gram37_run8.bind (run row6980Orientation.signs 8 0xb562a571725132516521742121704230b286b165b1a4)) = box6980_13_gram37_run16 := by decide +kernel

private def box6980_13_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram37_run16.bind (run row6980Orientation.signs 3 0xb562a5717251))).map Grid.toRows)
private def box6980_13_gram37_run24 : Option (Grid 12) := box6980_13_gram37_run24Rows.map Grid.ofRows
private theorem box6980_13_gram37_run24_eq : (box6980_13_gram37_run16.bind (run row6980Orientation.signs 3 0xb562a5717251)) = box6980_13_gram37_run24 := by decide +kernel

private theorem box6980_13_gram37_run : box6980_13_gram33_right.bind (run row6980Orientation.signs 27 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521742182702170423071636153b1527251) = box6980_13_gram37_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521742182702170423071636153b1527251 box6980_13_gram37_run0_eq (run_from_eq row6980Orientation.signs 8 11 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521 box6980_13_gram37_run8_eq (run_from_eq row6980Orientation.signs 8 3 0xb562a571725132516521742121704230b286b165b1a4 box6980_13_gram37_run16_eq (box6980_13_gram37_run24_eq)))

private def box6980_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram37_run24 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram37_left : Option (Grid 12) := box6980_13_gram37_leftRows.map Grid.ofRows
private theorem box6980_13_gram37_left_eq : splitChild? row6980Orientation.signs box6980_13_gram37_run24 0 0 3 4 (38464683211037) false = box6980_13_gram37_left := by decide +kernel

private def box6980_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram37_run24 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram37_right : Option (Grid 12) := box6980_13_gram37_rightRows.map Grid.ofRows
private theorem box6980_13_gram37_right_eq : splitChild? row6980Orientation.signs box6980_13_gram37_run24 0 0 3 4 (38464683211037) true = box6980_13_gram37_right := by decide +kernel

private def box6980_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram37_left.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230a174b432645142518431743154314031))).map Grid.toRows)
private def box6980_13_gram38_run0 : Option (Grid 12) := box6980_13_gram38_run0Rows.map Grid.ofRows
private theorem box6980_13_gram38_run0_eq : (box6980_13_gram37_left.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230a174b432645142518431743154314031)) = box6980_13_gram38_run0 := by decide +kernel

private def box6980_13_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram38_run0.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230))).map Grid.toRows)
private def box6980_13_gram38_run8 : Option (Grid 12) := box6980_13_gram38_run8Rows.map Grid.ofRows
private theorem box6980_13_gram38_run8_eq : (box6980_13_gram38_run0.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230)) = box6980_13_gram38_run8 := by decide +kernel

private def box6980_13_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram38_run8.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174))).map Grid.toRows)
private def box6980_13_gram38_run16 : Option (Grid 12) := box6980_13_gram38_run16Rows.map Grid.ofRows
private theorem box6980_13_gram38_run16_eq : (box6980_13_gram38_run8.bind (run row6980Orientation.signs 8 0x71a47483a172846164baa2b6b4655461a65164bab465a174)) = box6980_13_gram38_run16 := by decide +kernel

private def box6980_13_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram38_run16.bind (run row6980Orientation.signs 4 0x71a47483a1728461))).map Grid.toRows)
private def box6980_13_gram38_run24 : Option (Grid 12) := box6980_13_gram38_run24Rows.map Grid.ofRows
private theorem box6980_13_gram38_run24_eq : (box6980_13_gram38_run16.bind (run row6980Orientation.signs 4 0x71a47483a1728461)) = box6980_13_gram38_run24 := by decide +kernel

private theorem box6980_13_gram38_run : box6980_13_gram37_left.bind (run row6980Orientation.signs 28 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230a174b432645142518431743154314031) = box6980_13_gram38_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230a174b432645142518431743154314031 box6980_13_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 12 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230 box6980_13_gram38_run8_eq (run_from_eq row6980Orientation.signs 8 4 0x71a47483a172846164baa2b6b4655461a65164bab465a174 box6980_13_gram38_run16_eq (box6980_13_gram38_run24_eq)))

def box6980_13_gram38 : Tree 12 := .close 28 0x71a47483a172846164baa2b6b4655461a65164bab465a174b5a1a671a571a6517421542164304230a174b432645142518431743154314031
private theorem box6980_13_gram38_checked : box6980_13_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram38_run (by decide +kernel)

private def box6980_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram37_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b45164518431543154214230))).map Grid.toRows)
private def box6980_13_gram39_run0 : Option (Grid 12) := box6980_13_gram39_run0Rows.map Grid.ofRows
private theorem box6980_13_gram39_run0_eq : (box6980_13_gram37_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b45164518431543154214230)) = box6980_13_gram39_run0 := by decide +kernel

private def box6980_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram39_run0.bind (run row6980Orientation.signs 1 0x54b6))).map Grid.toRows)
private def box6980_13_gram39_run8 : Option (Grid 12) := box6980_13_gram39_run8Rows.map Grid.ofRows
private theorem box6980_13_gram39_run8_eq : (box6980_13_gram39_run0.bind (run row6980Orientation.signs 1 0x54b6)) = box6980_13_gram39_run8 := by decide +kernel

private theorem box6980_13_gram39_run : box6980_13_gram37_right.bind (run row6980Orientation.signs 9 0x54b6b586b894b45164518431543154214230) = box6980_13_gram39_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x54b6b586b894b45164518431543154214230 box6980_13_gram39_run0_eq (box6980_13_gram39_run8_eq)

def box6980_13_gram39 : Tree 12 := .close 9 0x54b6b586b894b45164518431543154214230
private theorem box6980_13_gram39_checked : box6980_13_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram39_run (by decide +kernel)

def box6980_13_gram37 : Tree 12 := .split 27 0xb562a571725132516521742121704230b286b165b1a4a17471637063b5623261765172516521742182702170423071636153b1527251 3 4 (38464683211037) box6980_13_gram38 box6980_13_gram39
private theorem box6980_13_gram37_checked : box6980_13_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram37_run box6980_13_gram37_left_eq box6980_13_gram37_right_eq box6980_13_gram38_checked box6980_13_gram39_checked

def box6980_13_gram33 : Tree 12 := .split 23 0x9785978042702170b58695867483b873706396817251743180316031b37676837183867371638753765381536153 1 5 (-21864035378584) box6980_13_gram34 box6980_13_gram37
private theorem box6980_13_gram33_checked : box6980_13_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram33_run box6980_13_gram33_left_eq box6980_13_gram33_right_eq box6980_13_gram34_checked box6980_13_gram37_checked

private def box6980_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram32_right.bind (run row6980Orientation.signs 8 0x2170b286725182702170a0717251b586a17474838673706387537653815371536153))).map Grid.toRows)
private def box6980_13_gram40_run0 : Option (Grid 12) := box6980_13_gram40_run0Rows.map Grid.ofRows
private theorem box6980_13_gram40_run0_eq : (box6980_13_gram32_right.bind (run row6980Orientation.signs 8 0x2170b286725182702170a0717251b586a17474838673706387537653815371536153)) = box6980_13_gram40_run0 := by decide +kernel

private def box6980_13_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram40_run0.bind (run row6980Orientation.signs 8 0x2170b286725182702170a0717251b586a174))).map Grid.toRows)
private def box6980_13_gram40_run8 : Option (Grid 12) := box6980_13_gram40_run8Rows.map Grid.ofRows
private theorem box6980_13_gram40_run8_eq : (box6980_13_gram40_run0.bind (run row6980Orientation.signs 8 0x2170b286725182702170a0717251b586a174)) = box6980_13_gram40_run8 := by decide +kernel

private def box6980_13_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram40_run8.bind (run row6980Orientation.signs 1 0x2170))).map Grid.toRows)
private def box6980_13_gram40_run16 : Option (Grid 12) := box6980_13_gram40_run16Rows.map Grid.ofRows
private theorem box6980_13_gram40_run16_eq : (box6980_13_gram40_run8.bind (run row6980Orientation.signs 1 0x2170)) = box6980_13_gram40_run16 := by decide +kernel

private theorem box6980_13_gram40_run : box6980_13_gram32_right.bind (run row6980Orientation.signs 17 0x2170b286725182702170a0717251b586a17474838673706387537653815371536153) = box6980_13_gram40_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x2170b286725182702170a0717251b586a17474838673706387537653815371536153 box6980_13_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x2170b286725182702170a0717251b586a174 box6980_13_gram40_run8_eq (box6980_13_gram40_run16_eq))

private def box6980_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram40_run16 0 0 1 5 (-21864035378584) false).map Grid.toRows)
private def box6980_13_gram40_left : Option (Grid 12) := box6980_13_gram40_leftRows.map Grid.ofRows
private theorem box6980_13_gram40_left_eq : splitChild? row6980Orientation.signs box6980_13_gram40_run16 0 0 1 5 (-21864035378584) false = box6980_13_gram40_left := by decide +kernel

private def box6980_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram40_run16 0 0 1 5 (-21864035378584) true).map Grid.toRows)
private def box6980_13_gram40_right : Option (Grid 12) := box6980_13_gram40_rightRows.map Grid.ofRows
private theorem box6980_13_gram40_right_eq : splitChild? row6980Orientation.signs box6980_13_gram40_run16 0 0 1 5 (-21864035378584) true = box6980_13_gram40_right := by decide +kernel

private def box6980_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram40_left.bind (run row6980Orientation.signs 8 0xb062938172513251652182702170725121707251))).map Grid.toRows)
private def box6980_13_gram41_run0 : Option (Grid 12) := box6980_13_gram41_run0Rows.map Grid.ofRows
private theorem box6980_13_gram41_run0_eq : (box6980_13_gram40_left.bind (run row6980Orientation.signs 8 0xb062938172513251652182702170725121707251)) = box6980_13_gram41_run0 := by decide +kernel

private def box6980_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram41_run0.bind (run row6980Orientation.signs 2 0xb0629381))).map Grid.toRows)
private def box6980_13_gram41_run8 : Option (Grid 12) := box6980_13_gram41_run8Rows.map Grid.ofRows
private theorem box6980_13_gram41_run8_eq : (box6980_13_gram41_run0.bind (run row6980Orientation.signs 2 0xb0629381)) = box6980_13_gram41_run8 := by decide +kernel

private theorem box6980_13_gram41_run : box6980_13_gram40_left.bind (run row6980Orientation.signs 10 0xb062938172513251652182702170725121707251) = box6980_13_gram41_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0xb062938172513251652182702170725121707251 box6980_13_gram41_run0_eq (box6980_13_gram41_run8_eq)

private def box6980_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram41_run8 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram41_left : Option (Grid 12) := box6980_13_gram41_leftRows.map Grid.ofRows
private theorem box6980_13_gram41_left_eq : splitChild? row6980Orientation.signs box6980_13_gram41_run8 0 0 3 4 (38464683211037) false = box6980_13_gram41_left := by decide +kernel

private def box6980_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram41_run8 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram41_right : Option (Grid 12) := box6980_13_gram41_rightRows.map Grid.ofRows
private theorem box6980_13_gram41_right_eq : splitChild? row6980Orientation.signs box6980_13_gram41_run8 0 0 3 4 (38464683211037) true = box6980_13_gram41_right := by decide +kernel

private def box6980_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram41_left.bind (run row6980Orientation.signs 8 0x91439381914390439381904154216430423091438431743154314031))).map Grid.toRows)
private def box6980_13_gram42_run0 : Option (Grid 12) := box6980_13_gram42_run0Rows.map Grid.ofRows
private theorem box6980_13_gram42_run0_eq : (box6980_13_gram41_left.bind (run row6980Orientation.signs 8 0x91439381914390439381904154216430423091438431743154314031)) = box6980_13_gram42_run0 := by decide +kernel

private def box6980_13_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram42_run0.bind (run row6980Orientation.signs 6 0x914393819143904393819041))).map Grid.toRows)
private def box6980_13_gram42_run8 : Option (Grid 12) := box6980_13_gram42_run8Rows.map Grid.ofRows
private theorem box6980_13_gram42_run8_eq : (box6980_13_gram42_run0.bind (run row6980Orientation.signs 6 0x914393819143904393819041)) = box6980_13_gram42_run8 := by decide +kernel

private theorem box6980_13_gram42_run : box6980_13_gram41_left.bind (run row6980Orientation.signs 14 0x91439381914390439381904154216430423091438431743154314031) = box6980_13_gram42_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x91439381914390439381904154216430423091438431743154314031 box6980_13_gram42_run0_eq (box6980_13_gram42_run8_eq)

private def box6980_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram42_run8 0 0 3 5 (-83935843838713) false).map Grid.toRows)
private def box6980_13_gram42_left : Option (Grid 12) := box6980_13_gram42_leftRows.map Grid.ofRows
private theorem box6980_13_gram42_left_eq : splitChild? row6980Orientation.signs box6980_13_gram42_run8 0 0 3 5 (-83935843838713) false = box6980_13_gram42_left := by decide +kernel

private def box6980_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram42_run8 0 0 3 5 (-83935843838713) true).map Grid.toRows)
private def box6980_13_gram42_right : Option (Grid 12) := box6980_13_gram42_rightRows.map Grid.ofRows
private theorem box6980_13_gram42_right_eq : splitChild? row6980Orientation.signs box6980_13_gram42_run8 0 0 3 5 (-83935843838713) true = box6980_13_gram42_right := by decide +kernel

private def box6980_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram42_left.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a17474837183867370638753765374538153715361535431))).map Grid.toRows)
private def box6980_13_gram43_run0 : Option (Grid 12) := box6980_13_gram43_run0Rows.map Grid.ofRows
private theorem box6980_13_gram43_run0_eq : (box6980_13_gram42_left.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a17474837183867370638753765374538153715361535431)) = box6980_13_gram43_run0 := by decide +kernel

private def box6980_13_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run0.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a174748371838673))).map Grid.toRows)
private def box6980_13_gram43_run8 : Option (Grid 12) := box6980_13_gram43_run8Rows.map Grid.ofRows
private theorem box6980_13_gram43_run8_eq : (box6980_13_gram43_run0.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a174748371838673)) = box6980_13_gram43_run8 := by decide +kernel

private def box6980_13_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run8.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a57172514251325184317431))).map Grid.toRows)
private def box6980_13_gram43_run16 : Option (Grid 12) := box6980_13_gram43_run16Rows.map Grid.ofRows
private theorem box6980_13_gram43_run16_eq : (box6980_13_gram43_run8.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a57172514251325184317431)) = box6980_13_gram43_run16 := by decide +kernel

private def box6980_13_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run16.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b432))).map Grid.toRows)
private def box6980_13_gram43_run24 : Option (Grid 12) := box6980_13_gram43_run24Rows.map Grid.ofRows
private theorem box6980_13_gram43_run24_eq : (box6980_13_gram43_run16.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b432)) = box6980_13_gram43_run24 := by decide +kernel

private def box6980_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run24.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a65172516521542121704230))).map Grid.toRows)
private def box6980_13_gram43_run32 : Option (Grid 12) := box6980_13_gram43_run32Rows.map Grid.ofRows
private theorem box6980_13_gram43_run32_eq : (box6980_13_gram43_run24.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a65172516521542121704230)) = box6980_13_gram43_run32 := by decide +kernel

private def box6980_13_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run32.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562))).map Grid.toRows)
private def box6980_13_gram43_run40 : Option (Grid 12) := box6980_13_gram43_run40Rows.map Grid.ofRows
private theorem box6980_13_gram43_run40_eq : (box6980_13_gram43_run32.bind (run row6980Orientation.signs 8 0x71a4746376536521217064bab476a176b4657653b562)) = box6980_13_gram43_run40 := by decide +kernel

private def box6980_13_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram43_run40.bind (run row6980Orientation.signs 3 0x71a474637653))).map Grid.toRows)
private def box6980_13_gram43_run48 : Option (Grid 12) := box6980_13_gram43_run48Rows.map Grid.ofRows
private theorem box6980_13_gram43_run48_eq : (box6980_13_gram43_run40.bind (run row6980Orientation.signs 3 0x71a474637653)) = box6980_13_gram43_run48 := by decide +kernel

private theorem box6980_13_gram43_run : box6980_13_gram42_left.bind (run row6980Orientation.signs 51 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a17474837183867370638753765374538153715361535431) = box6980_13_gram43_run48 :=
  run_from_eq row6980Orientation.signs 8 43 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a17474837183867370638753765374538153715361535431 box6980_13_gram43_run0_eq (run_from_eq row6980Orientation.signs 8 35 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a174748371838673 box6980_13_gram43_run8_eq (run_from_eq row6980Orientation.signs 8 27 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a57172514251325184317431 box6980_13_gram43_run16_eq (run_from_eq row6980Orientation.signs 8 19 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b432 box6980_13_gram43_run24_eq (run_from_eq row6980Orientation.signs 8 11 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a65172516521542121704230 box6980_13_gram43_run32_eq (run_from_eq row6980Orientation.signs 8 3 0x71a4746376536521217064bab476a176b4657653b562 box6980_13_gram43_run40_eq (box6980_13_gram43_run48_eq))))))

def box6980_13_gram43 : Tree 12 := .close 51 0x71a4746376536521217064bab476a176b4657653b562b432b5a1a6517251652154212170423064b9b1a4a17474839673b162b152b43296819381a5717251425132518431743197802170b286b376a17474837183867370638753765374538153715361535431
private theorem box6980_13_gram43_checked : box6980_13_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram43_run (by decide +kernel)

private def box6980_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram42_right.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a174748371838673706387537653815371536153))).map Grid.toRows)
private def box6980_13_gram44_run0 : Option (Grid 12) := box6980_13_gram44_run0Rows.map Grid.ofRows
private theorem box6980_13_gram44_run0_eq : (box6980_13_gram42_right.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a174748371838673706387537653815371536153)) = box6980_13_gram44_run0 := by decide +kernel

private def box6980_13_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram44_run0.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a1747483))).map Grid.toRows)
private def box6980_13_gram44_run8 : Option (Grid 12) := box6980_13_gram44_run8Rows.map Grid.ofRows
private theorem box6980_13_gram44_run8_eq : (box6980_13_gram44_run0.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a1747483)) = box6980_13_gram44_run8 := by decide +kernel

private def box6980_13_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram44_run8.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a5713251))).map Grid.toRows)
private def box6980_13_gram44_run16 : Option (Grid 12) := box6980_13_gram44_run16Rows.map Grid.ofRows
private theorem box6980_13_gram44_run16_eq : (box6980_13_gram44_run8.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a5713251)) = box6980_13_gram44_run16 := by decide +kernel

private def box6980_13_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram44_run16.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210))).map Grid.toRows)
private def box6980_13_gram44_run24 : Option (Grid 12) := box6980_13_gram44_run24Rows.map Grid.ofRows
private theorem box6980_13_gram44_run24_eq : (box6980_13_gram44_run16.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210)) = box6980_13_gram44_run24 := by decide +kernel

private def box6980_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram44_run24.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432))).map Grid.toRows)
private def box6980_13_gram44_run32 : Option (Grid 12) := box6980_13_gram44_run32Rows.map Grid.ofRows
private theorem box6980_13_gram44_run32_eq : (box6980_13_gram44_run24.bind (run row6980Orientation.signs 8 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432)) = box6980_13_gram44_run32 := by decide +kernel

private def box6980_13_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram44_run32.bind (run row6980Orientation.signs 7 0x76a4a674a6547463765364535461))).map Grid.toRows)
private def box6980_13_gram44_run40 : Option (Grid 12) := box6980_13_gram44_run40Rows.map Grid.ofRows
private theorem box6980_13_gram44_run40_eq : (box6980_13_gram44_run32.bind (run row6980Orientation.signs 7 0x76a4a674a6547463765364535461)) = box6980_13_gram44_run40 := by decide +kernel

private theorem box6980_13_gram44_run : box6980_13_gram42_right.bind (run row6980Orientation.signs 47 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a174748371838673706387537653815371536153) = box6980_13_gram44_run40 :=
  run_from_eq row6980Orientation.signs 8 39 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a174748371838673706387537653815371536153 box6980_13_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 31 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a1747483 box6980_13_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 23 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a5713251 box6980_13_gram44_run16_eq (run_from_eq row6980Orientation.signs 8 15 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210 box6980_13_gram44_run24_eq (run_from_eq row6980Orientation.signs 8 7 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432 box6980_13_gram44_run32_eq (box6980_13_gram44_run40_eq)))))

def box6980_13_gram44 : Tree 12 := .close 47 0x76a4a674a65474637653645354616521217064bab476b4657653b562b432a6516451725142516521542142303210b286b365a17474836153b562a57132518431652182702170b586b376a174748371838673706387537653815371536153
private theorem box6980_13_gram44_checked : box6980_13_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram44_run (by decide +kernel)

def box6980_13_gram42 : Tree 12 := .split 14 0x91439381914390439381904154216430423091438431743154314031 3 5 (-83935843838713) box6980_13_gram43 box6980_13_gram44
private theorem box6980_13_gram42_checked : box6980_13_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram42_run box6980_13_gram42_left_eq box6980_13_gram42_right_eq box6980_13_gram43_checked box6980_13_gram44_checked

private def box6980_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram41_right.bind (run row6980Orientation.signs 8 0x64b99685967395436451b4705498978593857453954184315431403154214230))).map Grid.toRows)
private def box6980_13_gram45_run0 : Option (Grid 12) := box6980_13_gram45_run0Rows.map Grid.ofRows
private theorem box6980_13_gram45_run0_eq : (box6980_13_gram41_right.bind (run row6980Orientation.signs 8 0x64b99685967395436451b4705498978593857453954184315431403154214230)) = box6980_13_gram45_run0 := by decide +kernel

private def box6980_13_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram45_run0.bind (run row6980Orientation.signs 8 0x64b99685967395436451b47054989785))).map Grid.toRows)
private def box6980_13_gram45_run8 : Option (Grid 12) := box6980_13_gram45_run8Rows.map Grid.ofRows
private theorem box6980_13_gram45_run8_eq : (box6980_13_gram45_run0.bind (run row6980Orientation.signs 8 0x64b99685967395436451b47054989785)) = box6980_13_gram45_run8 := by decide +kernel

private theorem box6980_13_gram45_run : box6980_13_gram41_right.bind (run row6980Orientation.signs 16 0x64b99685967395436451b4705498978593857453954184315431403154214230) = box6980_13_gram45_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x64b99685967395436451b4705498978593857453954184315431403154214230 box6980_13_gram45_run0_eq (box6980_13_gram45_run8_eq)

def box6980_13_gram45 : Tree 12 := .close 16 0x64b99685967395436451b4705498978593857453954184315431403154214230
private theorem box6980_13_gram45_checked : box6980_13_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram45_run (by decide +kernel)

def box6980_13_gram41 : Tree 12 := .split 10 0xb062938172513251652182702170725121707251 3 4 (38464683211037) box6980_13_gram42 box6980_13_gram45
private theorem box6980_13_gram41_checked : box6980_13_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram41_run box6980_13_gram41_left_eq box6980_13_gram41_right_eq box6980_13_gram42_checked box6980_13_gram45_checked

private def box6980_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram40_right.bind (run row6980Orientation.signs 8 0x32512170b376b16576535072b56272516521a270217071536153b162b062b1525031))).map Grid.toRows)
private def box6980_13_gram46_run0 : Option (Grid 12) := box6980_13_gram46_run0Rows.map Grid.ofRows
private theorem box6980_13_gram46_run0_eq : (box6980_13_gram40_right.bind (run row6980Orientation.signs 8 0x32512170b376b16576535072b56272516521a270217071536153b162b062b1525031)) = box6980_13_gram46_run0 := by decide +kernel

private def box6980_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram46_run0.bind (run row6980Orientation.signs 8 0x32512170b376b16576535072b56272516521))).map Grid.toRows)
private def box6980_13_gram46_run8 : Option (Grid 12) := box6980_13_gram46_run8Rows.map Grid.ofRows
private theorem box6980_13_gram46_run8_eq : (box6980_13_gram46_run0.bind (run row6980Orientation.signs 8 0x32512170b376b16576535072b56272516521)) = box6980_13_gram46_run8 := by decide +kernel

private def box6980_13_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram46_run8.bind (run row6980Orientation.signs 1 0x3251))).map Grid.toRows)
private def box6980_13_gram46_run16 : Option (Grid 12) := box6980_13_gram46_run16Rows.map Grid.ofRows
private theorem box6980_13_gram46_run16_eq : (box6980_13_gram46_run8.bind (run row6980Orientation.signs 1 0x3251)) = box6980_13_gram46_run16 := by decide +kernel

private theorem box6980_13_gram46_run : box6980_13_gram40_right.bind (run row6980Orientation.signs 17 0x32512170b376b16576535072b56272516521a270217071536153b162b062b1525031) = box6980_13_gram46_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x32512170b376b16576535072b56272516521a270217071536153b162b062b1525031 box6980_13_gram46_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x32512170b376b16576535072b56272516521 box6980_13_gram46_run8_eq (box6980_13_gram46_run16_eq))

private def box6980_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram46_run16 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram46_left : Option (Grid 12) := box6980_13_gram46_leftRows.map Grid.ofRows
private theorem box6980_13_gram46_left_eq : splitChild? row6980Orientation.signs box6980_13_gram46_run16 0 0 3 4 (38464683211037) false = box6980_13_gram46_left := by decide +kernel

private def box6980_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram46_run16 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram46_right : Option (Grid 12) := box6980_13_gram46_rightRows.map Grid.ofRows
private theorem box6980_13_gram46_right_eq : splitChild? row6980Orientation.signs box6980_13_gram46_run16 0 0 3 4 (38464683211037) true = box6980_13_gram46_right := by decide +kernel

private def box6980_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram46_left.bind (run row6980Orientation.signs 8 0xa571643042305410a17442518431743154314031))).map Grid.toRows)
private def box6980_13_gram47_run0 : Option (Grid 12) := box6980_13_gram47_run0Rows.map Grid.ofRows
private theorem box6980_13_gram47_run0_eq : (box6980_13_gram46_left.bind (run row6980Orientation.signs 8 0xa571643042305410a17442518431743154314031)) = box6980_13_gram47_run0 := by decide +kernel

private def box6980_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram47_run0.bind (run row6980Orientation.signs 2 0xa5716430))).map Grid.toRows)
private def box6980_13_gram47_run8 : Option (Grid 12) := box6980_13_gram47_run8Rows.map Grid.ofRows
private theorem box6980_13_gram47_run8_eq : (box6980_13_gram47_run0.bind (run row6980Orientation.signs 2 0xa5716430)) = box6980_13_gram47_run8 := by decide +kernel

private theorem box6980_13_gram47_run : box6980_13_gram46_left.bind (run row6980Orientation.signs 10 0xa571643042305410a17442518431743154314031) = box6980_13_gram47_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0xa571643042305410a17442518431743154314031 box6980_13_gram47_run0_eq (box6980_13_gram47_run8_eq)

private def box6980_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram47_run8 0 0 3 5 (-83935843838713) false).map Grid.toRows)
private def box6980_13_gram47_left : Option (Grid 12) := box6980_13_gram47_leftRows.map Grid.ofRows
private theorem box6980_13_gram47_left_eq : splitChild? row6980Orientation.signs box6980_13_gram47_run8 0 0 3 5 (-83935843838713) false = box6980_13_gram47_left := by decide +kernel

private def box6980_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram47_run8 0 0 3 5 (-83935843838713) true).map Grid.toRows)
private def box6980_13_gram47_right : Option (Grid 12) := box6980_13_gram47_rightRows.map Grid.ofRows
private theorem box6980_13_gram47_right_eq : splitChild? row6980Orientation.signs box6980_13_gram47_run8 0 0 3 5 (-83935843838713) true = box6980_13_gram47_right := by decide +kernel

private def box6980_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram47_left.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a174748370638753765374538153715361535431))).map Grid.toRows)
private def box6980_13_gram48_run0 : Option (Grid 12) := box6980_13_gram48_run0Rows.map Grid.ofRows
private theorem box6980_13_gram48_run0_eq : (box6980_13_gram47_left.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a174748370638753765374538153715361535431)) = box6980_13_gram48_run0 := by decide +kernel

private def box6980_13_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram48_run0.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a1747483))).map Grid.toRows)
private def box6980_13_gram48_run8 : Option (Grid 12) := box6980_13_gram48_run8Rows.map Grid.ofRows
private theorem box6980_13_gram48_run8_eq : (box6980_13_gram48_run0.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a1747483)) = box6980_13_gram48_run8 := by decide +kernel

private def box6980_13_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram48_run8.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a25172513251))).map Grid.toRows)
private def box6980_13_gram48_run16 : Option (Grid 12) := box6980_13_gram48_run16Rows.map Grid.ofRows
private theorem box6980_13_gram48_run16_eq : (box6980_13_gram48_run8.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a25172513251)) = box6980_13_gram48_run16 := by decide +kernel

private def box6980_13_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram48_run16.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562))).map Grid.toRows)
private def box6980_13_gram48_run24 : Option (Grid 12) := box6980_13_gram48_run24Rows.map Grid.ofRows
private theorem box6980_13_gram48_run24_eq : (box6980_13_gram48_run16.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562)) = box6980_13_gram48_run24 := by decide +kernel

private def box6980_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram48_run24.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176))).map Grid.toRows)
private def box6980_13_gram48_run32 : Option (Grid 12) := box6980_13_gram48_run32Rows.map Grid.ofRows
private theorem box6980_13_gram48_run32_eq : (box6980_13_gram48_run24.bind (run row6980Orientation.signs 8 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176)) = box6980_13_gram48_run32 := by decide +kernel

private def box6980_13_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram48_run32.bind (run row6980Orientation.signs 7 0xa24142a7a2b6a1b6b165b1a4a174))).map Grid.toRows)
private def box6980_13_gram48_run40 : Option (Grid 12) := box6980_13_gram48_run40Rows.map Grid.ofRows
private theorem box6980_13_gram48_run40_eq : (box6980_13_gram48_run32.bind (run row6980Orientation.signs 7 0xa24142a7a2b6a1b6b165b1a4a174)) = box6980_13_gram48_run40 := by decide +kernel

private theorem box6980_13_gram48_run : box6980_13_gram47_left.bind (run row6980Orientation.signs 47 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a174748370638753765374538153715361535431) = box6980_13_gram48_run40 :=
  run_from_eq row6980Orientation.signs 8 39 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a174748370638753765374538153715361535431 box6980_13_gram48_run0_eq (run_from_eq row6980Orientation.signs 8 31 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a1747483 box6980_13_gram48_run8_eq (run_from_eq row6980Orientation.signs 8 23 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a25172513251 box6980_13_gram48_run16_eq (run_from_eq row6980Orientation.signs 8 15 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562 box6980_13_gram48_run24_eq (run_from_eq row6980Orientation.signs 8 7 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176 box6980_13_gram48_run32_eq (box6980_13_gram48_run40_eq)))))

def box6980_13_gram48 : Tree 12 := .close 47 0xa24142a7a2b6a1b6b165b1a4a1747463b243b432a271a65164bab476a176b465b365a1747483a6737653a372b562b432b5a1a571a2716451a251725132518431743165212170b376b1a4a174748370638753765374538153715361535431
private theorem box6980_13_gram48_checked : box6980_13_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram48_run (by decide +kernel)

private def box6980_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram47_right.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031))).map Grid.toRows)
private def box6980_13_gram49_run0 : Option (Grid 12) := box6980_13_gram49_run0Rows.map Grid.ofRows
private theorem box6980_13_gram49_run0_eq : (box6980_13_gram47_right.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031)) = box6980_13_gram49_run0 := by decide +kernel

private def box6980_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run0.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a17474838673706387537653))).map Grid.toRows)
private def box6980_13_gram49_run8 : Option (Grid 12) := box6980_13_gram49_run8Rows.map Grid.ofRows
private theorem box6980_13_gram49_run8_eq : (box6980_13_gram49_run0.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a17474838673706387537653)) = box6980_13_gram49_run8 := by decide +kernel

private def box6980_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run8.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230))).map Grid.toRows)
private def box6980_13_gram49_run16 : Option (Grid 12) := box6980_13_gram49_run16Rows.map Grid.ofRows
private theorem box6980_13_gram49_run16_eq : (box6980_13_gram49_run8.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230)) = box6980_13_gram49_run16 := by decide +kernel

private def box6980_13_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run16.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a2517251))).map Grid.toRows)
private def box6980_13_gram49_run24 : Option (Grid 12) := box6980_13_gram49_run24Rows.map Grid.ofRows
private theorem box6980_13_gram49_run24_eq : (box6980_13_gram49_run16.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a2517251)) = box6980_13_gram49_run24 := by decide +kernel

private def box6980_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run24.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372))).map Grid.toRows)
private def box6980_13_gram49_run32 : Option (Grid 12) := box6980_13_gram49_run32Rows.map Grid.ofRows
private theorem box6980_13_gram49_run32_eq : (box6980_13_gram49_run24.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372)) = box6980_13_gram49_run32 := by decide +kernel

private def box6980_13_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run32.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064ba))).map Grid.toRows)
private def box6980_13_gram49_run40 : Option (Grid 12) := box6980_13_gram49_run40Rows.map Grid.ofRows
private theorem box6980_13_gram49_run40_eq : (box6980_13_gram49_run32.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064ba)) = box6980_13_gram49_run40 := by decide +kernel

private def box6980_13_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run40.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a1747463))).map Grid.toRows)
private def box6980_13_gram49_run48 : Option (Grid 12) := box6980_13_gram49_run48Rows.map Grid.ofRows
private theorem box6980_13_gram49_run48_eq : (box6980_13_gram49_run40.bind (run row6980Orientation.signs 8 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a1747463)) = box6980_13_gram49_run48 := by decide +kernel

private def box6980_13_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram49_run48.bind (run row6980Orientation.signs 6 0x764374a2a2714261a2412170))).map Grid.toRows)
private def box6980_13_gram49_run56 : Option (Grid 12) := box6980_13_gram49_run56Rows.map Grid.ofRows
private theorem box6980_13_gram49_run56_eq : (box6980_13_gram49_run48.bind (run row6980Orientation.signs 6 0x764374a2a2714261a2412170)) = box6980_13_gram49_run56 := by decide +kernel

private theorem box6980_13_gram49_run : box6980_13_gram47_right.bind (run row6980Orientation.signs 62 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031) = box6980_13_gram49_run56 :=
  run_from_eq row6980Orientation.signs 8 54 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031 box6980_13_gram49_run0_eq (run_from_eq row6980Orientation.signs 8 46 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a17474838673706387537653 box6980_13_gram49_run8_eq (run_from_eq row6980Orientation.signs 8 38 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230 box6980_13_gram49_run16_eq (run_from_eq row6980Orientation.signs 8 30 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a2517251 box6980_13_gram49_run24_eq (run_from_eq row6980Orientation.signs 8 22 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372 box6980_13_gram49_run32_eq (run_from_eq row6980Orientation.signs 8 14 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064ba box6980_13_gram49_run40_eq (run_from_eq row6980Orientation.signs 8 6 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a1747463 box6980_13_gram49_run48_eq (box6980_13_gram49_run56_eq)))))))

def box6980_13_gram49 : Tree 12 := .close 62 0x764374a2a2714261a2412170423064ba42a7a2b6b476a176a17474637653b243a651725132516521217064bab476b465b365a1747483a6737653a372b562b5a1a571a271b4516451a251725132518431743165215421217064304230b586b1a4a1747483867370638753765374538153715361536052b43232515031
private theorem box6980_13_gram49_checked : box6980_13_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram49_run (by decide +kernel)

def box6980_13_gram47 : Tree 12 := .split 10 0xa571643042305410a17442518431743154314031 3 5 (-83935843838713) box6980_13_gram48 box6980_13_gram49
private theorem box6980_13_gram47_checked : box6980_13_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram47_run box6980_13_gram47_left_eq box6980_13_gram47_right_eq box6980_13_gram48_checked box6980_13_gram49_checked

private def box6980_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram46_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031))).map Grid.toRows)
private def box6980_13_gram50_run0 : Option (Grid 12) := box6980_13_gram50_run0Rows.map Grid.ofRows
private theorem box6980_13_gram50_run0_eq : (box6980_13_gram46_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031)) = box6980_13_gram50_run0 := by decide +kernel

private def box6980_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram50_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543))).map Grid.toRows)
private def box6980_13_gram50_run8 : Option (Grid 12) := box6980_13_gram50_run8Rows.map Grid.ofRows
private theorem box6980_13_gram50_run8_eq : (box6980_13_gram50_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543)) = box6980_13_gram50_run8 := by decide +kernel

private theorem box6980_13_gram50_run : box6980_13_gram46_right.bind (run row6980Orientation.signs 12 0x64b99685b465954364515431b47093847483548384314031) = box6980_13_gram50_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x64b99685b465954364515431b47093847483548384314031 box6980_13_gram50_run0_eq (box6980_13_gram50_run8_eq)

def box6980_13_gram50 : Tree 12 := .close 12 0x64b99685b465954364515431b47093847483548384314031
private theorem box6980_13_gram50_checked : box6980_13_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram50_run (by decide +kernel)

def box6980_13_gram46 : Tree 12 := .split 17 0x32512170b376b16576535072b56272516521a270217071536153b162b062b1525031 3 4 (38464683211037) box6980_13_gram47 box6980_13_gram50
private theorem box6980_13_gram46_checked : box6980_13_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram46_run box6980_13_gram46_left_eq box6980_13_gram46_right_eq box6980_13_gram47_checked box6980_13_gram50_checked

def box6980_13_gram40 : Tree 12 := .split 17 0x2170b286725182702170a0717251b586a17474838673706387537653815371536153 1 5 (-21864035378584) box6980_13_gram41 box6980_13_gram46
private theorem box6980_13_gram40_checked : box6980_13_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram40_run box6980_13_gram40_left_eq box6980_13_gram40_right_eq box6980_13_gram41_checked box6980_13_gram46_checked

def box6980_13_gram32 : Tree 12 := .split 4 0x9143904390414031 3 5 (-89860161434781) box6980_13_gram33 box6980_13_gram40
private theorem box6980_13_gram32_checked : box6980_13_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram32_run box6980_13_gram32_left_eq box6980_13_gram32_right_eq box6980_13_gram33_checked box6980_13_gram40_checked

private def box6980_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram31_right.bind (run row6980Orientation.signs 8 0xb470a1747453914354315486843140316430))).map Grid.toRows)
private def box6980_13_gram51_run0 : Option (Grid 12) := box6980_13_gram51_run0Rows.map Grid.ofRows
private theorem box6980_13_gram51_run0_eq : (box6980_13_gram31_right.bind (run row6980Orientation.signs 8 0xb470a1747453914354315486843140316430)) = box6980_13_gram51_run0 := by decide +kernel

private def box6980_13_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram51_run0.bind (run row6980Orientation.signs 1 0xb470))).map Grid.toRows)
private def box6980_13_gram51_run8 : Option (Grid 12) := box6980_13_gram51_run8Rows.map Grid.ofRows
private theorem box6980_13_gram51_run8_eq : (box6980_13_gram51_run0.bind (run row6980Orientation.signs 1 0xb470)) = box6980_13_gram51_run8 := by decide +kernel

private theorem box6980_13_gram51_run : box6980_13_gram31_right.bind (run row6980Orientation.signs 9 0xb470a1747453914354315486843140316430) = box6980_13_gram51_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0xb470a1747453914354315486843140316430 box6980_13_gram51_run0_eq (box6980_13_gram51_run8_eq)

private def box6980_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram51_run8 0 0 3 5 (-89860161434781) false).map Grid.toRows)
private def box6980_13_gram51_left : Option (Grid 12) := box6980_13_gram51_leftRows.map Grid.ofRows
private theorem box6980_13_gram51_left_eq : splitChild? row6980Orientation.signs box6980_13_gram51_run8 0 0 3 5 (-89860161434781) false = box6980_13_gram51_left := by decide +kernel

private def box6980_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram51_run8 0 0 3 5 (-89860161434781) true).map Grid.toRows)
private def box6980_13_gram51_right : Option (Grid 12) := box6980_13_gram51_rightRows.map Grid.ofRows
private theorem box6980_13_gram51_right_eq : splitChild? row6980Orientation.signs box6980_13_gram51_run8 0 0 3 5 (-89860161434781) true = box6980_13_gram51_right := by decide +kernel

private def box6980_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram51_left.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a17486737163706387537653745381537153615395415431))).map Grid.toRows)
private def box6980_13_gram52_run0 : Option (Grid 12) := box6980_13_gram52_run0Rows.map Grid.ofRows
private theorem box6980_13_gram52_run0_eq : (box6980_13_gram51_left.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a17486737163706387537653745381537153615395415431)) = box6980_13_gram52_run0 := by decide +kernel

private def box6980_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram52_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a174867371637063))).map Grid.toRows)
private def box6980_13_gram52_run8 : Option (Grid 12) := box6980_13_gram52_run8Rows.map Grid.ofRows
private theorem box6980_13_gram52_run8_eq : (box6980_13_gram52_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a174867371637063)) = box6980_13_gram52_run8 := by decide +kernel

private def box6980_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram52_run8.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b47082704270))).map Grid.toRows)
private def box6980_13_gram52_run16 : Option (Grid 12) := box6980_13_gram52_run16Rows.map Grid.ofRows
private theorem box6980_13_gram52_run16_eq : (box6980_13_gram52_run8.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b47082704270)) = box6980_13_gram52_run16 := by decide +kernel

private def box6980_13_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram52_run16.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261))).map Grid.toRows)
private def box6980_13_gram52_run24 : Option (Grid 12) := box6980_13_gram52_run24Rows.map Grid.ofRows
private theorem box6980_13_gram52_run24_eq : (box6980_13_gram52_run16.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261)) = box6980_13_gram52_run24 := by decide +kernel

private def box6980_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram52_run24.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba))).map Grid.toRows)
private def box6980_13_gram52_run32 : Option (Grid 12) := box6980_13_gram52_run32Rows.map Grid.ofRows
private theorem box6980_13_gram52_run32_eq : (box6980_13_gram52_run24.bind (run row6980Orientation.signs 8 0x64b996b89685b8949543b462645165215421b4702170423064ba)) = box6980_13_gram52_run32 := by decide +kernel

private def box6980_13_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram52_run32.bind (run row6980Orientation.signs 5 0x64b996b89685b8949543))).map Grid.toRows)
private def box6980_13_gram52_run40 : Option (Grid 12) := box6980_13_gram52_run40Rows.map Grid.ofRows
private theorem box6980_13_gram52_run40_eq : (box6980_13_gram52_run32.bind (run row6980Orientation.signs 5 0x64b996b89685b8949543)) = box6980_13_gram52_run40 := by decide +kernel

private theorem box6980_13_gram52_run : box6980_13_gram51_left.bind (run row6980Orientation.signs 45 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a17486737163706387537653745381537153615395415431) = box6980_13_gram52_run40 :=
  run_from_eq row6980Orientation.signs 8 37 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a17486737163706387537653745381537153615395415431 box6980_13_gram52_run0_eq (run_from_eq row6980Orientation.signs 8 29 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a174867371637063 box6980_13_gram52_run8_eq (run_from_eq row6980Orientation.signs 8 21 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b47082704270 box6980_13_gram52_run16_eq (run_from_eq row6980Orientation.signs 8 13 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261 box6980_13_gram52_run24_eq (run_from_eq row6980Orientation.signs 8 5 0x64b996b89685b8949543b462645165215421b4702170423064ba box6980_13_gram52_run32_eq (box6980_13_gram52_run40_eq)))))

def box6980_13_gram52 : Tree 12 := .close 45 0x64b996b89685b8949543b462645165215421b4702170423064ba4298b2869385928582659543b0623261a6517251325184316521b4708270427021709386b286a574a17486737163706387537653745381537153615395415431
private theorem box6980_13_gram52_checked : box6980_13_gram52.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram52_run (by decide +kernel)

private def box6980_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram51_right.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a651645184316521b470217064ba9385a574706376537453815371536153a651a54195415431))).map Grid.toRows)
private def box6980_13_gram53_run0 : Option (Grid 12) := box6980_13_gram53_run0Rows.map Grid.ofRows
private theorem box6980_13_gram53_run0_eq : (box6980_13_gram51_right.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a651645184316521b470217064ba9385a574706376537453815371536153a651a54195415431)) = box6980_13_gram53_run0 := by decide +kernel

private def box6980_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram53_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a651645184316521b470217064ba9385a57470637653))).map Grid.toRows)
private def box6980_13_gram53_run8 : Option (Grid 12) := box6980_13_gram53_run8Rows.map Grid.ofRows
private theorem box6980_13_gram53_run8_eq : (box6980_13_gram53_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a651645184316521b470217064ba9385a57470637653)) = box6980_13_gram53_run8 := by decide +kernel

private def box6980_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram53_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a65164518431))).map Grid.toRows)
private def box6980_13_gram53_run16 : Option (Grid 12) := box6980_13_gram53_run16Rows.map Grid.ofRows
private theorem box6980_13_gram53_run16_eq : (box6980_13_gram53_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b47676539543a65164518431)) = box6980_13_gram53_run16 := by decide +kernel

private def box6980_13_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram53_run16.bind (run row6980Orientation.signs 1 0x6541))).map Grid.toRows)
private def box6980_13_gram53_run24 : Option (Grid 12) := box6980_13_gram53_run24Rows.map Grid.ofRows
private theorem box6980_13_gram53_run24_eq : (box6980_13_gram53_run16.bind (run row6980Orientation.signs 1 0x6541)) = box6980_13_gram53_run24 := by decide +kernel

private theorem box6980_13_gram53_run : box6980_13_gram51_right.bind (run row6980Orientation.signs 25 0x654164ba5498b47676539543a651645184316521b470217064ba9385a574706376537453815371536153a651a54195415431) = box6980_13_gram53_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x654164ba5498b47676539543a651645184316521b470217064ba9385a574706376537453815371536153a651a54195415431 box6980_13_gram53_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x654164ba5498b47676539543a651645184316521b470217064ba9385a57470637653 box6980_13_gram53_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x654164ba5498b47676539543a65164518431 box6980_13_gram53_run16_eq (box6980_13_gram53_run24_eq)))

def box6980_13_gram53 : Tree 12 := .close 25 0x654164ba5498b47676539543a651645184316521b470217064ba9385a574706376537453815371536153a651a54195415431
private theorem box6980_13_gram53_checked : box6980_13_gram53.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram53_run (by decide +kernel)

def box6980_13_gram51 : Tree 12 := .split 9 0xb470a1747453914354315486843140316430 3 5 (-89860161434781) box6980_13_gram52 box6980_13_gram53
private theorem box6980_13_gram51_checked : box6980_13_gram51.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram51_run box6980_13_gram51_left_eq box6980_13_gram51_right_eq box6980_13_gram52_checked box6980_13_gram53_checked

def box6980_13_gram31 : Tree 12 := .split 16 0xb06265212170b286928672518270217072512170725121708673706381537651 3 4 (49247074319746) box6980_13_gram32 box6980_13_gram51
theorem box6980_13_gram31_checked : box6980_13_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram31_run box6980_13_gram31_left_eq box6980_13_gram31_right_eq box6980_13_gram32_checked box6980_13_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
