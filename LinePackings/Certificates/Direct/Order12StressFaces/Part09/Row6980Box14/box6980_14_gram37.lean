module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram36_left.bind (run row6980Orientation.signs 8 0xb06265212170b2869286725182702170725121708673706381537651))).map Grid.toRows)
private def box6980_14_gram37_run0 : Option (Grid 12) := box6980_14_gram37_run0Rows.map Grid.ofRows
private theorem box6980_14_gram37_run0_eq : (box6980_14_gram36_left.bind (run row6980Orientation.signs 8 0xb06265212170b2869286725182702170725121708673706381537651)) = box6980_14_gram37_run0 := by decide +kernel

private def box6980_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram37_run0.bind (run row6980Orientation.signs 6 0xb06265212170b28692867251))).map Grid.toRows)
private def box6980_14_gram37_run8 : Option (Grid 12) := box6980_14_gram37_run8Rows.map Grid.ofRows
private theorem box6980_14_gram37_run8_eq : (box6980_14_gram37_run0.bind (run row6980Orientation.signs 6 0xb06265212170b28692867251)) = box6980_14_gram37_run8 := by decide +kernel

private theorem box6980_14_gram37_run : box6980_14_gram36_left.bind (run row6980Orientation.signs 14 0xb06265212170b2869286725182702170725121708673706381537651) = box6980_14_gram37_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0xb06265212170b2869286725182702170725121708673706381537651 box6980_14_gram37_run0_eq (box6980_14_gram37_run8_eq)

private def box6980_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram37_run8 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram37_left : Option (Grid 12) := box6980_14_gram37_leftRows.map Grid.ofRows
private theorem box6980_14_gram37_left_eq : splitChild? row6980Orientation.signs box6980_14_gram37_run8 0 0 3 4 (50087657905741) false = box6980_14_gram37_left := by decide +kernel

private def box6980_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram37_run8 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram37_right : Option (Grid 12) := box6980_14_gram37_rightRows.map Grid.ofRows
private theorem box6980_14_gram37_right_eq : splitChild? row6980Orientation.signs box6980_14_gram37_run8 0 0 3 4 (50087657905741) true = box6980_14_gram37_right := by decide +kernel

private def box6980_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram37_left.bind (run row6980Orientation.signs 4 0x9143904390414031))).map Grid.toRows)
private def box6980_14_gram38_run0 : Option (Grid 12) := box6980_14_gram38_run0Rows.map Grid.ofRows
private theorem box6980_14_gram38_run0_eq : (box6980_14_gram37_left.bind (run row6980Orientation.signs 4 0x9143904390414031)) = box6980_14_gram38_run0 := by decide +kernel

private theorem box6980_14_gram38_run : box6980_14_gram37_left.bind (run row6980Orientation.signs 4 0x9143904390414031) = box6980_14_gram38_run0 :=
  box6980_14_gram38_run0_eq

private def box6980_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram38_run0 0 0 3 5 (-89440507222958) false).map Grid.toRows)
private def box6980_14_gram38_left : Option (Grid 12) := box6980_14_gram38_leftRows.map Grid.ofRows
private theorem box6980_14_gram38_left_eq : splitChild? row6980Orientation.signs box6980_14_gram38_run0 0 0 3 5 (-89440507222958) false = box6980_14_gram38_left := by decide +kernel

private def box6980_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram38_run0 0 0 3 5 (-89440507222958) true).map Grid.toRows)
private def box6980_14_gram38_right : Option (Grid 12) := box6980_14_gram38_rightRows.map Grid.ofRows
private theorem box6980_14_gram38_right_eq : splitChild? row6980Orientation.signs box6980_14_gram38_run0 0 0 3 5 (-89440507222958) true = box6980_14_gram38_right := by decide +kernel

private def box6980_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram38_left.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b376768371838673716370638753765381536153))).map Grid.toRows)
private def box6980_14_gram39_run0 : Option (Grid 12) := box6980_14_gram39_run0Rows.map Grid.ofRows
private theorem box6980_14_gram39_run0_eq : (box6980_14_gram38_left.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b376768371838673716370638753765381536153)) = box6980_14_gram39_run0 := by decide +kernel

private def box6980_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram39_run0.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b3767683))).map Grid.toRows)
private def box6980_14_gram39_run8 : Option (Grid 12) := box6980_14_gram39_run8Rows.map Grid.ofRows
private theorem box6980_14_gram39_run8_eq : (box6980_14_gram39_run0.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b3767683)) = box6980_14_gram39_run8 := by decide +kernel

private def box6980_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram39_run8.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b873867370639143))).map Grid.toRows)
private def box6980_14_gram39_run16 : Option (Grid 12) := box6980_14_gram39_run16Rows.map Grid.ofRows
private theorem box6980_14_gram39_run16_eq : (box6980_14_gram39_run8.bind (run row6980Orientation.signs 8 0x9785b162b15221709586b2869681725182702170b873867370639143)) = box6980_14_gram39_run16 := by decide +kernel

private def box6980_14_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram39_run16.bind (run row6980Orientation.signs 6 0x9785b162b15221709586b286))).map Grid.toRows)
private def box6980_14_gram39_run24 : Option (Grid 12) := box6980_14_gram39_run24Rows.map Grid.ofRows
private theorem box6980_14_gram39_run24_eq : (box6980_14_gram39_run16.bind (run row6980Orientation.signs 6 0x9785b162b15221709586b286)) = box6980_14_gram39_run24 := by decide +kernel

private theorem box6980_14_gram39_run : box6980_14_gram38_left.bind (run row6980Orientation.signs 30 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b376768371838673716370638753765381536153) = box6980_14_gram39_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b376768371838673716370638753765381536153 box6980_14_gram39_run0_eq (run_from_eq row6980Orientation.signs 8 14 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b3767683 box6980_14_gram39_run8_eq (run_from_eq row6980Orientation.signs 8 6 0x9785b162b15221709586b2869681725182702170b873867370639143 box6980_14_gram39_run16_eq (box6980_14_gram39_run24_eq)))

private def box6980_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram39_run24 0 0 1 5 (-21808518371057) false).map Grid.toRows)
private def box6980_14_gram39_left : Option (Grid 12) := box6980_14_gram39_leftRows.map Grid.ofRows
private theorem box6980_14_gram39_left_eq : splitChild? row6980Orientation.signs box6980_14_gram39_run24 0 0 1 5 (-21808518371057) false = box6980_14_gram39_left := by decide +kernel

private def box6980_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram39_run24 0 0 1 5 (-21808518371057) true).map Grid.toRows)
private def box6980_14_gram39_right : Option (Grid 12) := box6980_14_gram39_rightRows.map Grid.ofRows
private theorem box6980_14_gram39_right_eq : splitChild? row6980Orientation.signs box6980_14_gram39_run24 0 0 1 5 (-21808518371057) true = box6980_14_gram39_right := by decide +kernel

private def box6980_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram39_left.bind (run row6980Orientation.signs 8 0x9072b5629271978021709071326172519780b286b086978292718031827021708265815372516521))).map Grid.toRows)
private def box6980_14_gram40_run0 : Option (Grid 12) := box6980_14_gram40_run0Rows.map Grid.ofRows
private theorem box6980_14_gram40_run0_eq : (box6980_14_gram39_left.bind (run row6980Orientation.signs 8 0x9072b5629271978021709071326172519780b286b086978292718031827021708265815372516521)) = box6980_14_gram40_run0 := by decide +kernel

private def box6980_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram40_run0.bind (run row6980Orientation.signs 8 0x9072b5629271978021709071326172519780b286b0869782))).map Grid.toRows)
private def box6980_14_gram40_run8 : Option (Grid 12) := box6980_14_gram40_run8Rows.map Grid.ofRows
private theorem box6980_14_gram40_run8_eq : (box6980_14_gram40_run0.bind (run row6980Orientation.signs 8 0x9072b5629271978021709071326172519780b286b0869782)) = box6980_14_gram40_run8 := by decide +kernel

private def box6980_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram40_run8.bind (run row6980Orientation.signs 4 0x9072b56292719780))).map Grid.toRows)
private def box6980_14_gram40_run16 : Option (Grid 12) := box6980_14_gram40_run16Rows.map Grid.ofRows
private theorem box6980_14_gram40_run16_eq : (box6980_14_gram40_run8.bind (run row6980Orientation.signs 4 0x9072b56292719780)) = box6980_14_gram40_run16 := by decide +kernel

private theorem box6980_14_gram40_run : box6980_14_gram39_left.bind (run row6980Orientation.signs 20 0x9072b5629271978021709071326172519780b286b086978292718031827021708265815372516521) = box6980_14_gram40_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x9072b5629271978021709071326172519780b286b086978292718031827021708265815372516521 box6980_14_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x9072b5629271978021709071326172519780b286b0869782 box6980_14_gram40_run8_eq (box6980_14_gram40_run16_eq))

private def box6980_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram40_run16 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram40_left : Option (Grid 12) := box6980_14_gram40_leftRows.map Grid.ofRows
private theorem box6980_14_gram40_left_eq : splitChild? row6980Orientation.signs box6980_14_gram40_run16 0 0 3 4 (39433010082225) false = box6980_14_gram40_left := by decide +kernel

private def box6980_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram40_run16 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram40_right : Option (Grid 12) := box6980_14_gram40_rightRows.map Grid.ofRows
private theorem box6980_14_gram40_right_eq : splitChild? row6980Orientation.signs box6980_14_gram40_run16 0 0 3 4 (39433010082225) true = box6980_14_gram40_right := by decide +kernel

private def box6980_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram40_left.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a0716430a174748364518431743154314031))).map Grid.toRows)
private def box6980_14_gram41_run0 : Option (Grid 12) := box6980_14_gram41_run0Rows.map Grid.ofRows
private theorem box6980_14_gram41_run0_eq : (box6980_14_gram40_left.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a0716430a174748364518431743154314031)) = box6980_14_gram41_run0 := by decide +kernel

private def box6980_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run0.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a071))).map Grid.toRows)
private def box6980_14_gram41_run8 : Option (Grid 12) := box6980_14_gram41_run8Rows.map Grid.ofRows
private theorem box6980_14_gram41_run8_eq : (box6980_14_gram41_run0.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a071)) = box6980_14_gram41_run8 := by decide +kernel

private def box6980_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run8.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a174))).map Grid.toRows)
private def box6980_14_gram41_run16 : Option (Grid 12) := box6980_14_gram41_run16Rows.map Grid.ofRows
private theorem box6980_14_gram41_run16_eq : (box6980_14_gram41_run8.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a174)) = box6980_14_gram41_run16 := by decide +kernel

private def box6980_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run16.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870))).map Grid.toRows)
private def box6980_14_gram41_run24 : Option (Grid 12) := box6980_14_gram41_run24Rows.map Grid.ofRows
private theorem box6980_14_gram41_run24_eq : (box6980_14_gram41_run16.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870)) = box6980_14_gram41_run24 := by decide +kernel

private def box6980_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run24.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a071))).map Grid.toRows)
private def box6980_14_gram41_run32 : Option (Grid 12) := box6980_14_gram41_run32Rows.map Grid.ofRows
private theorem box6980_14_gram41_run32_eq : (box6980_14_gram41_run24.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a071)) = box6980_14_gram41_run32 := by decide +kernel

private def box6980_14_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run32.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473))).map Grid.toRows)
private def box6980_14_gram41_run40 : Option (Grid 12) := box6980_14_gram41_run40Rows.map Grid.ofRows
private theorem box6980_14_gram41_run40_eq : (box6980_14_gram41_run32.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473)) = box6980_14_gram41_run40 := by decide +kernel

private def box6980_14_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run40.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651))).map Grid.toRows)
private def box6980_14_gram41_run48 : Option (Grid 12) := box6980_14_gram41_run48Rows.map Grid.ofRows
private theorem box6980_14_gram41_run48_eq : (box6980_14_gram41_run40.bind (run row6980Orientation.signs 8 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651)) = box6980_14_gram41_run48 := by decide +kernel

private def box6980_14_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram41_run48.bind (run row6980Orientation.signs 7 0x716576a4a6747483846174a064ba))).map Grid.toRows)
private def box6980_14_gram41_run56 : Option (Grid 12) := box6980_14_gram41_run56Rows.map Grid.ofRows
private theorem box6980_14_gram41_run56_eq : (box6980_14_gram41_run48.bind (run row6980Orientation.signs 7 0x716576a4a6747483846174a064ba)) = box6980_14_gram41_run56 := by decide +kernel

private theorem box6980_14_gram41_run : box6980_14_gram40_left.bind (run row6980Orientation.signs 63 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a0716430a174748364518431743154314031) = box6980_14_gram41_run56 :=
  run_from_eq row6980Orientation.signs 8 55 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a0716430a174748364518431743154314031 box6980_14_gram41_run0_eq (run_from_eq row6980Orientation.signs 8 47 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a071 box6980_14_gram41_run8_eq (run_from_eq row6980Orientation.signs 8 39 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a174 box6980_14_gram41_run16_eq (run_from_eq row6980Orientation.signs 8 31 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870 box6980_14_gram41_run24_eq (run_from_eq row6980Orientation.signs 8 23 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a071 box6980_14_gram41_run32_eq (run_from_eq row6980Orientation.signs 8 15 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473 box6980_14_gram41_run40_eq (run_from_eq row6980Orientation.signs 8 7 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651 box6980_14_gram41_run48_eq (box6980_14_gram41_run56_eq)))))))

def box6980_14_gram41 : Tree 12 := .close 63 0x716576a4a6747483846174a064baa086b476b4655473b5a1a571a071a651b45174a0a870a086b165b1a4a1745473b5a1a571a07174a0a870a086a174a07174a0a870a086a174a071a65174a0a870a086a174a07174a0a870a086b1a4a17474a0a870a086a651a870a875a571a0716430a174748364518431743154314031
private theorem box6980_14_gram41_checked : box6980_14_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram41_run (by decide +kernel)

private def box6980_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram40_right.bind (run row6980Orientation.signs 8 0x80b6b894b094b0849072b462b451645154319780b47092709740423042985486908474839072843140319780))).map Grid.toRows)
private def box6980_14_gram42_run0 : Option (Grid 12) := box6980_14_gram42_run0Rows.map Grid.ofRows
private theorem box6980_14_gram42_run0_eq : (box6980_14_gram40_right.bind (run row6980Orientation.signs 8 0x80b6b894b094b0849072b462b451645154319780b47092709740423042985486908474839072843140319780)) = box6980_14_gram42_run0 := by decide +kernel

private def box6980_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram42_run0.bind (run row6980Orientation.signs 8 0x80b6b894b094b0849072b462b451645154319780b470927097404230))).map Grid.toRows)
private def box6980_14_gram42_run8 : Option (Grid 12) := box6980_14_gram42_run8Rows.map Grid.ofRows
private theorem box6980_14_gram42_run8_eq : (box6980_14_gram42_run0.bind (run row6980Orientation.signs 8 0x80b6b894b094b0849072b462b451645154319780b470927097404230)) = box6980_14_gram42_run8 := by decide +kernel

private def box6980_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram42_run8.bind (run row6980Orientation.signs 6 0x80b6b894b094b0849072b462))).map Grid.toRows)
private def box6980_14_gram42_run16 : Option (Grid 12) := box6980_14_gram42_run16Rows.map Grid.ofRows
private theorem box6980_14_gram42_run16_eq : (box6980_14_gram42_run8.bind (run row6980Orientation.signs 6 0x80b6b894b094b0849072b462)) = box6980_14_gram42_run16 := by decide +kernel

private theorem box6980_14_gram42_run : box6980_14_gram40_right.bind (run row6980Orientation.signs 22 0x80b6b894b094b0849072b462b451645154319780b47092709740423042985486908474839072843140319780) = box6980_14_gram42_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x80b6b894b094b0849072b462b451645154319780b47092709740423042985486908474839072843140319780 box6980_14_gram42_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x80b6b894b094b0849072b462b451645154319780b470927097404230 box6980_14_gram42_run8_eq (box6980_14_gram42_run16_eq))

def box6980_14_gram42 : Tree 12 := .close 22 0x80b6b894b094b0849072b462b451645154319780b47092709740423042985486908474839072843140319780
private theorem box6980_14_gram42_checked : box6980_14_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram42_run (by decide +kernel)

def box6980_14_gram40 : Tree 12 := .split 20 0x9072b5629271978021709071326172519780b286b086978292718031827021708265815372516521 3 4 (39433010082225) box6980_14_gram41 box6980_14_gram42
private theorem box6980_14_gram40_checked : box6980_14_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram40_run box6980_14_gram40_left_eq box6980_14_gram40_right_eq box6980_14_gram41_checked box6980_14_gram42_checked

private def box6980_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram39_right.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a174716370633261765172517431603182702170716371536153725150316521))).map Grid.toRows)
private def box6980_14_gram43_run0 : Option (Grid 12) := box6980_14_gram43_run0Rows.map Grid.ofRows
private theorem box6980_14_gram43_run0_eq : (box6980_14_gram39_right.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a174716370633261765172517431603182702170716371536153725150316521)) = box6980_14_gram43_run0 := by decide +kernel

private def box6980_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_run0.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a1747163706332617651725174316031))).map Grid.toRows)
private def box6980_14_gram43_run8 : Option (Grid 12) := box6980_14_gram43_run8Rows.map Grid.ofRows
private theorem box6980_14_gram43_run8_eq : (box6980_14_gram43_run0.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a1747163706332617651725174316031)) = box6980_14_gram43_run8 := by decide +kernel

private def box6980_14_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_run8.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4))).map Grid.toRows)
private def box6980_14_gram43_run16 : Option (Grid 12) := box6980_14_gram43_run16Rows.map Grid.ofRows
private theorem box6980_14_gram43_run16_eq : (box6980_14_gram43_run8.bind (run row6980Orientation.signs 8 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4)) = box6980_14_gram43_run16 := by decide +kernel

private def box6980_14_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_run16.bind (run row6980Orientation.signs 8 0x652174212170b562a571a17486737163706332617651))).map Grid.toRows)
private def box6980_14_gram43_run24 : Option (Grid 12) := box6980_14_gram43_run24Rows.map Grid.ofRows
private theorem box6980_14_gram43_run24_eq : (box6980_14_gram43_run16.bind (run row6980Orientation.signs 8 0x652174212170b562a571a17486737163706332617651)) = box6980_14_gram43_run24 := by decide +kernel

private def box6980_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_run24.bind (run row6980Orientation.signs 3 0x652174212170))).map Grid.toRows)
private def box6980_14_gram43_run32 : Option (Grid 12) := box6980_14_gram43_run32Rows.map Grid.ofRows
private theorem box6980_14_gram43_run32_eq : (box6980_14_gram43_run24.bind (run row6980Orientation.signs 3 0x652174212170)) = box6980_14_gram43_run32 := by decide +kernel

private theorem box6980_14_gram43_run : box6980_14_gram39_right.bind (run row6980Orientation.signs 35 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a174716370633261765172517431603182702170716371536153725150316521) = box6980_14_gram43_run32 :=
  run_from_eq row6980Orientation.signs 8 27 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a174716370633261765172517431603182702170716371536153725150316521 box6980_14_gram43_run0_eq (run_from_eq row6980Orientation.signs 8 19 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a1747163706332617651725174316031 box6980_14_gram43_run8_eq (run_from_eq row6980Orientation.signs 8 11 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4 box6980_14_gram43_run16_eq (run_from_eq row6980Orientation.signs 8 3 0x652174212170b562a571a17486737163706332617651 box6980_14_gram43_run24_eq (box6980_14_gram43_run32_eq))))

private def box6980_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram43_run32 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram43_left : Option (Grid 12) := box6980_14_gram43_leftRows.map Grid.ofRows
private theorem box6980_14_gram43_left_eq : splitChild? row6980Orientation.signs box6980_14_gram43_run32 0 0 3 4 (39433010082225) false = box6980_14_gram43_left := by decide +kernel

private def box6980_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram43_run32 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram43_right : Option (Grid 12) := box6980_14_gram43_rightRows.map Grid.ofRows
private theorem box6980_14_gram43_right_eq : splitChild? row6980Orientation.signs box6980_14_gram43_run32 0 0 3 4 (39433010082225) true = box6980_14_gram43_right := by decide +kernel

private def box6980_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_left.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a1749143b432645142518431743154314031))).map Grid.toRows)
private def box6980_14_gram44_run0 : Option (Grid 12) := box6980_14_gram44_run0Rows.map Grid.ofRows
private theorem box6980_14_gram44_run0_eq : (box6980_14_gram43_left.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a1749143b432645142518431743154314031)) = box6980_14_gram44_run0 := by decide +kernel

private def box6980_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run0.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a174))).map Grid.toRows)
private def box6980_14_gram44_run8 : Option (Grid 12) := box6980_14_gram44_run8Rows.map Grid.ofRows
private theorem box6980_14_gram44_run8_eq : (box6980_14_gram44_run0.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a174)) = box6980_14_gram44_run8 := by decide +kernel

private def box6980_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run8.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071))).map Grid.toRows)
private def box6980_14_gram44_run16 : Option (Grid 12) := box6980_14_gram44_run16Rows.map Grid.ofRows
private theorem box6980_14_gram44_run16_eq : (box6980_14_gram44_run8.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071)) = box6980_14_gram44_run16 := by decide +kernel

private def box6980_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run16.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071))).map Grid.toRows)
private def box6980_14_gram44_run24 : Option (Grid 12) := box6980_14_gram44_run24Rows.map Grid.ofRows
private theorem box6980_14_gram44_run24_eq : (box6980_14_gram44_run16.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071)) = box6980_14_gram44_run24 := by decide +kernel

private def box6980_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run24.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461))).map Grid.toRows)
private def box6980_14_gram44_run32 : Option (Grid 12) := box6980_14_gram44_run32Rows.map Grid.ofRows
private theorem box6980_14_gram44_run32_eq : (box6980_14_gram44_run24.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461)) = box6980_14_gram44_run32 := by decide +kernel

private def box6980_14_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run32.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086))).map Grid.toRows)
private def box6980_14_gram44_run40 : Option (Grid 12) := box6980_14_gram44_run40Rows.map Grid.ofRows
private theorem box6980_14_gram44_run40_eq : (box6980_14_gram44_run32.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086)) = box6980_14_gram44_run40 := by decide +kernel

private def box6980_14_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run40.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a2718461))).map Grid.toRows)
private def box6980_14_gram44_run48 : Option (Grid 12) := box6980_14_gram44_run48Rows.map Grid.ofRows
private theorem box6980_14_gram44_run48_eq : (box6980_14_gram44_run40.bind (run row6980Orientation.signs 8 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a2718461)) = box6980_14_gram44_run48 := by decide +kernel

private def box6980_14_gram44_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram44_run48.bind (run row6980Orientation.signs 5 0x421042a7a2b621b6b2a4))).map Grid.toRows)
private def box6980_14_gram44_run56 : Option (Grid 12) := box6980_14_gram44_run56Rows.map Grid.ofRows
private theorem box6980_14_gram44_run56_eq : (box6980_14_gram44_run48.bind (run row6980Orientation.signs 5 0x421042a7a2b621b6b2a4)) = box6980_14_gram44_run56 := by decide +kernel

private theorem box6980_14_gram44_run : box6980_14_gram43_left.bind (run row6980Orientation.signs 61 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a1749143b432645142518431743154314031) = box6980_14_gram44_run56 :=
  run_from_eq row6980Orientation.signs 8 53 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a1749143b432645142518431743154314031 box6980_14_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 45 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a174 box6980_14_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 37 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071 box6980_14_gram44_run16_eq (run_from_eq row6980Orientation.signs 8 29 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071 box6980_14_gram44_run24_eq (run_from_eq row6980Orientation.signs 8 21 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461 box6980_14_gram44_run32_eq (run_from_eq row6980Orientation.signs 8 13 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086 box6980_14_gram44_run40_eq (run_from_eq row6980Orientation.signs 8 5 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a2718461 box6980_14_gram44_run48_eq (box6980_14_gram44_run56_eq)))))))

def box6980_14_gram44 : Tree 12 := .close 61 0x421042a7a2b621b6b2a4b194a674a2747483b462b2a1a27184614261a25174a0643064ba42a7a2b6a086b476b194a174a0547483406384615461a65174a0a87064baa086b465a571a071a651a87064bab465a174b5a1a571a071a861a6517421542164304230b1a4a1749143b432645142518431743154314031
private theorem box6980_14_gram44_checked : box6980_14_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram44_run (by decide +kernel)

private def box6980_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram43_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b451645142518431543154214230))).map Grid.toRows)
private def box6980_14_gram45_run0 : Option (Grid 12) := box6980_14_gram45_run0Rows.map Grid.ofRows
private theorem box6980_14_gram45_run0_eq : (box6980_14_gram43_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b451645142518431543154214230)) = box6980_14_gram45_run0 := by decide +kernel

private def box6980_14_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram45_run0.bind (run row6980Orientation.signs 3 0x54b6b586b894))).map Grid.toRows)
private def box6980_14_gram45_run8 : Option (Grid 12) := box6980_14_gram45_run8Rows.map Grid.ofRows
private theorem box6980_14_gram45_run8_eq : (box6980_14_gram45_run0.bind (run row6980Orientation.signs 3 0x54b6b586b894)) = box6980_14_gram45_run8 := by decide +kernel

private theorem box6980_14_gram45_run : box6980_14_gram43_right.bind (run row6980Orientation.signs 11 0x54b6b586b894b462b451645142518431543154214230) = box6980_14_gram45_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x54b6b586b894b462b451645142518431543154214230 box6980_14_gram45_run0_eq (box6980_14_gram45_run8_eq)

def box6980_14_gram45 : Tree 12 := .close 11 0x54b6b586b894b462b451645142518431543154214230
private theorem box6980_14_gram45_checked : box6980_14_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram45_run (by decide +kernel)

def box6980_14_gram43 : Tree 12 := .split 35 0x652174212170b562a571a1748673716370633261765172516521742121704230b286b376b1a4a174716370633261765172517431603182702170716371536153725150316521 3 4 (39433010082225) box6980_14_gram44 box6980_14_gram45
private theorem box6980_14_gram43_checked : box6980_14_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram43_run box6980_14_gram43_left_eq box6980_14_gram43_right_eq box6980_14_gram44_checked box6980_14_gram45_checked

def box6980_14_gram39 : Tree 12 := .split 30 0x9785b162b15221709586b2869681725182702170b87386737063914393817251803160312170b586b376768371838673716370638753765381536153 1 5 (-21808518371057) box6980_14_gram40 box6980_14_gram43
private theorem box6980_14_gram39_checked : box6980_14_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram39_run box6980_14_gram39_left_eq box6980_14_gram39_right_eq box6980_14_gram40_checked box6980_14_gram43_checked

private def box6980_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram38_right.bind (run row6980Orientation.signs 8 0x2170b586b2867251827021708673706387537653815371536153))).map Grid.toRows)
private def box6980_14_gram46_run0 : Option (Grid 12) := box6980_14_gram46_run0Rows.map Grid.ofRows
private theorem box6980_14_gram46_run0_eq : (box6980_14_gram38_right.bind (run row6980Orientation.signs 8 0x2170b586b2867251827021708673706387537653815371536153)) = box6980_14_gram46_run0 := by decide +kernel

private def box6980_14_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram46_run0.bind (run row6980Orientation.signs 5 0x2170b586b28672518270))).map Grid.toRows)
private def box6980_14_gram46_run8 : Option (Grid 12) := box6980_14_gram46_run8Rows.map Grid.ofRows
private theorem box6980_14_gram46_run8_eq : (box6980_14_gram46_run0.bind (run row6980Orientation.signs 5 0x2170b586b28672518270)) = box6980_14_gram46_run8 := by decide +kernel

private theorem box6980_14_gram46_run : box6980_14_gram38_right.bind (run row6980Orientation.signs 13 0x2170b586b2867251827021708673706387537653815371536153) = box6980_14_gram46_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x2170b586b2867251827021708673706387537653815371536153 box6980_14_gram46_run0_eq (box6980_14_gram46_run8_eq)

private def box6980_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram46_run8 0 0 1 5 (-21808518371057) false).map Grid.toRows)
private def box6980_14_gram46_left : Option (Grid 12) := box6980_14_gram46_leftRows.map Grid.ofRows
private theorem box6980_14_gram46_left_eq : splitChild? row6980Orientation.signs box6980_14_gram46_run8 0 0 1 5 (-21808518371057) false = box6980_14_gram46_left := by decide +kernel

private def box6980_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram46_run8 0 0 1 5 (-21808518371057) true).map Grid.toRows)
private def box6980_14_gram46_right : Option (Grid 12) := box6980_14_gram46_rightRows.map Grid.ofRows
private theorem box6980_14_gram46_right_eq : splitChild? row6980Orientation.signs box6980_14_gram46_run8 0 0 1 5 (-21808518371057) true = box6980_14_gram46_right := by decide +kernel

private def box6980_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram46_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170815371537251))).map Grid.toRows)
private def box6980_14_gram47_run0 : Option (Grid 12) := box6980_14_gram47_run0Rows.map Grid.ofRows
private theorem box6980_14_gram47_run0_eq : (box6980_14_gram46_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170815371537251)) = box6980_14_gram47_run0 := by decide +kernel

private theorem box6980_14_gram47_run : box6980_14_gram46_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170815371537251) = box6980_14_gram47_run0 :=
  box6980_14_gram47_run0_eq

private def box6980_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram47_run0 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram47_left : Option (Grid 12) := box6980_14_gram47_leftRows.map Grid.ofRows
private theorem box6980_14_gram47_left_eq : splitChild? row6980Orientation.signs box6980_14_gram47_run0 0 0 3 4 (39433010082225) false = box6980_14_gram47_left := by decide +kernel

private def box6980_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram47_run0 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram47_right : Option (Grid 12) := box6980_14_gram47_rightRows.map Grid.ofRows
private theorem box6980_14_gram47_right_eq : splitChild? row6980Orientation.signs box6980_14_gram47_run0 0 0 3 4 (39433010082225) true = box6980_14_gram47_right := by decide +kernel

private def box6980_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram47_left.bind (run row6980Orientation.signs 8 0x914390439381542164304230914390418431743154314031))).map Grid.toRows)
private def box6980_14_gram48_run0 : Option (Grid 12) := box6980_14_gram48_run0Rows.map Grid.ofRows
private theorem box6980_14_gram48_run0_eq : (box6980_14_gram47_left.bind (run row6980Orientation.signs 8 0x914390439381542164304230914390418431743154314031)) = box6980_14_gram48_run0 := by decide +kernel

private def box6980_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram48_run0.bind (run row6980Orientation.signs 4 0x9143904393815421))).map Grid.toRows)
private def box6980_14_gram48_run8 : Option (Grid 12) := box6980_14_gram48_run8Rows.map Grid.ofRows
private theorem box6980_14_gram48_run8_eq : (box6980_14_gram48_run0.bind (run row6980Orientation.signs 4 0x9143904393815421)) = box6980_14_gram48_run8 := by decide +kernel

private theorem box6980_14_gram48_run : box6980_14_gram47_left.bind (run row6980Orientation.signs 12 0x914390439381542164304230914390418431743154314031) = box6980_14_gram48_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x914390439381542164304230914390418431743154314031 box6980_14_gram48_run0_eq (box6980_14_gram48_run8_eq)

private def box6980_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram48_run8 0 0 3 5 (-83744161270900) false).map Grid.toRows)
private def box6980_14_gram48_left : Option (Grid 12) := box6980_14_gram48_leftRows.map Grid.ofRows
private theorem box6980_14_gram48_left_eq : splitChild? row6980Orientation.signs box6980_14_gram48_run8 0 0 3 5 (-83744161270900) false = box6980_14_gram48_left := by decide +kernel

private def box6980_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram48_run8 0 0 3 5 (-83744161270900) true).map Grid.toRows)
private def box6980_14_gram48_right : Option (Grid 12) := box6980_14_gram48_rightRows.map Grid.ofRows
private theorem box6980_14_gram48_right_eq : splitChild? row6980Orientation.signs box6980_14_gram48_run8 0 0 3 5 (-83744161270900) true = box6980_14_gram48_right := by decide +kernel

private def box6980_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram48_left.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a174748371838673706387537653745381537153615354315031))).map Grid.toRows)
private def box6980_14_gram49_run0 : Option (Grid 12) := box6980_14_gram49_run0Rows.map Grid.ofRows
private theorem box6980_14_gram49_run0_eq : (box6980_14_gram48_left.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a174748371838673706387537653745381537153615354315031)) = box6980_14_gram49_run0 := by decide +kernel

private def box6980_14_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run0.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a1747483718386737063))).map Grid.toRows)
private def box6980_14_gram49_run8 : Option (Grid 12) := box6980_14_gram49_run8Rows.map Grid.ofRows
private theorem box6980_14_gram49_run8_eq : (box6980_14_gram49_run0.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a1747483718386737063)) = box6980_14_gram49_run8 := by decide +kernel

private def box6980_14_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run8.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a071725142513251843174318031603197808270))).map Grid.toRows)
private def box6980_14_gram49_run16 : Option (Grid 12) := box6980_14_gram49_run16Rows.map Grid.ofRows
private theorem box6980_14_gram49_run16_eq : (box6980_14_gram49_run8.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a071725142513251843174318031603197808270)) = box6980_14_gram49_run16 := by decide +kernel

private def box6980_14_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run16.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251))).map Grid.toRows)
private def box6980_14_gram49_run24 : Option (Grid 12) := box6980_14_gram49_run24Rows.map Grid.ofRows
private theorem box6980_14_gram49_run24_eq : (box6980_14_gram49_run16.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251)) = box6980_14_gram49_run24 := by decide +kernel

private def box6980_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run24.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673))).map Grid.toRows)
private def box6980_14_gram49_run32 : Option (Grid 12) := box6980_14_gram49_run32Rows.map Grid.ofRows
private theorem box6980_14_gram49_run32_eq : (box6980_14_gram49_run24.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673)) = box6980_14_gram49_run32 := by decide +kernel

private def box6980_14_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run32.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170))).map Grid.toRows)
private def box6980_14_gram49_run40 : Option (Grid 12) := box6980_14_gram49_run40Rows.map Grid.ofRows
private theorem box6980_14_gram49_run40_eq : (box6980_14_gram49_run32.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170)) = box6980_14_gram49_run40 := by decide +kernel

private def box6980_14_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run40.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1))).map Grid.toRows)
private def box6980_14_gram49_run48 : Option (Grid 12) := box6980_14_gram49_run48Rows.map Grid.ofRows
private theorem box6980_14_gram49_run48_eq : (box6980_14_gram49_run40.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1)) = box6980_14_gram49_run48 := by decide +kernel

private def box6980_14_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run48.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064ba))).map Grid.toRows)
private def box6980_14_gram49_run56 : Option (Grid 12) := box6980_14_gram49_run56Rows.map Grid.ofRows
private theorem box6980_14_gram49_run56_eq : (box6980_14_gram49_run48.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064ba)) = box6980_14_gram49_run56 := by decide +kernel

private def box6980_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run56.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a2718461))).map Grid.toRows)
private def box6980_14_gram49_run64 : Option (Grid 12) := box6980_14_gram49_run64Rows.map Grid.ofRows
private theorem box6980_14_gram49_run64_eq : (box6980_14_gram49_run56.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a2718461)) = box6980_14_gram49_run64 := by decide +kernel

private def box6980_14_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run64.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864))).map Grid.toRows)
private def box6980_14_gram49_run72 : Option (Grid 12) := box6980_14_gram49_run72Rows.map Grid.ofRows
private theorem box6980_14_gram49_run72_eq : (box6980_14_gram49_run64.bind (run row6980Orientation.signs 8 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864)) = box6980_14_gram49_run72 := by decide +kernel

private def box6980_14_gram49_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram49_run72.bind (run row6980Orientation.signs 3 0x74a0742042a7))).map Grid.toRows)
private def box6980_14_gram49_run80 : Option (Grid 12) := box6980_14_gram49_run80Rows.map Grid.ofRows
private theorem box6980_14_gram49_run80_eq : (box6980_14_gram49_run72.bind (run row6980Orientation.signs 3 0x74a0742042a7)) = box6980_14_gram49_run80 := by decide +kernel

private theorem box6980_14_gram49_run : box6980_14_gram48_left.bind (run row6980Orientation.signs 83 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a174748371838673706387537653745381537153615354315031) = box6980_14_gram49_run80 :=
  run_from_eq row6980Orientation.signs 8 75 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a174748371838673706387537653745381537153615354315031 box6980_14_gram49_run0_eq (run_from_eq row6980Orientation.signs 8 67 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a1747483718386737063 box6980_14_gram49_run8_eq (run_from_eq row6980Orientation.signs 8 59 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a071725142513251843174318031603197808270 box6980_14_gram49_run16_eq (run_from_eq row6980Orientation.signs 8 51 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251 box6980_14_gram49_run24_eq (run_from_eq row6980Orientation.signs 8 43 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673 box6980_14_gram49_run32_eq (run_from_eq row6980Orientation.signs 8 35 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170 box6980_14_gram49_run40_eq (run_from_eq row6980Orientation.signs 8 27 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1 box6980_14_gram49_run48_eq (run_from_eq row6980Orientation.signs 8 19 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064ba box6980_14_gram49_run56_eq (run_from_eq row6980Orientation.signs 8 11 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a2718461 box6980_14_gram49_run64_eq (run_from_eq row6980Orientation.signs 8 3 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864 box6980_14_gram49_run72_eq (box6980_14_gram49_run80_eq))))))))))

def box6980_14_gram49 : Tree 12 := .close 83 0x74a0742042a740a7a2b6a086b2a4a674a274a074a864a05474634263406376536043a27184615461a6517251652174a0a870217064baa2b6a086b476b4657653b562b432b5a1a571a071a65172516521a870a2702170423064b9b286a875b1a4a17474839673b162b152b43296819381a571a0717251425132518431743180316031978082702170b286b376a174748371838673706387537653745381537153615354315031
private theorem box6980_14_gram49_checked : box6980_14_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram49_run (by decide +kernel)

private def box6980_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram48_right.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a1747483867370638753765381537153615360525031))).map Grid.toRows)
private def box6980_14_gram50_run0 : Option (Grid 12) := box6980_14_gram50_run0Rows.map Grid.ofRows
private theorem box6980_14_gram50_run0_eq : (box6980_14_gram48_right.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a1747483867370638753765381537153615360525031)) = box6980_14_gram50_run0 := by decide +kernel

private def box6980_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run0.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a17474838673))).map Grid.toRows)
private def box6980_14_gram50_run8 : Option (Grid 12) := box6980_14_gram50_run8Rows.map Grid.ofRows
private theorem box6980_14_gram50_run8_eq : (box6980_14_gram50_run0.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a17474838673)) = box6980_14_gram50_run8 := by decide +kernel

private def box6980_14_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run8.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a57164517251))).map Grid.toRows)
private def box6980_14_gram50_run16 : Option (Grid 12) := box6980_14_gram50_run16Rows.map Grid.ofRows
private theorem box6980_14_gram50_run16_eq : (box6980_14_gram50_run8.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a57164517251)) = box6980_14_gram50_run16 := by decide +kernel

private def box6980_14_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run16.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786))).map Grid.toRows)
private def box6980_14_gram50_run24 : Option (Grid 12) := box6980_14_gram50_run24Rows.map Grid.ofRows
private theorem box6980_14_gram50_run24_eq : (box6980_14_gram50_run16.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786)) = box6980_14_gram50_run24 := by decide +kernel

private def box6980_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run24.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432))).map Grid.toRows)
private def box6980_14_gram50_run32 : Option (Grid 12) := box6980_14_gram50_run32Rows.map Grid.ofRows
private theorem box6980_14_gram50_run32_eq : (box6980_14_gram50_run24.bind (run row6980Orientation.signs 8 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432)) = box6980_14_gram50_run32 := by decide +kernel

private def box6980_14_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run32.bind (run row6980Orientation.signs 8 0x706576a4a674a6547463765364535461652154214230))).map Grid.toRows)
private def box6980_14_gram50_run40 : Option (Grid 12) := box6980_14_gram50_run40Rows.map Grid.ofRows
private theorem box6980_14_gram50_run40_eq : (box6980_14_gram50_run32.bind (run row6980Orientation.signs 8 0x706576a4a674a6547463765364535461652154214230)) = box6980_14_gram50_run40 := by decide +kernel

private def box6980_14_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram50_run40.bind (run row6980Orientation.signs 3 0x706576a4a674))).map Grid.toRows)
private def box6980_14_gram50_run48 : Option (Grid 12) := box6980_14_gram50_run48Rows.map Grid.ofRows
private theorem box6980_14_gram50_run48_eq : (box6980_14_gram50_run40.bind (run row6980Orientation.signs 3 0x706576a4a674)) = box6980_14_gram50_run48 := by decide +kernel

private theorem box6980_14_gram50_run : box6980_14_gram48_right.bind (run row6980Orientation.signs 51 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a1747483867370638753765381537153615360525031) = box6980_14_gram50_run48 :=
  run_from_eq row6980Orientation.signs 8 43 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a1747483867370638753765381537153615360525031 box6980_14_gram50_run0_eq (run_from_eq row6980Orientation.signs 8 35 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a17474838673 box6980_14_gram50_run8_eq (run_from_eq row6980Orientation.signs 8 27 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a57164517251 box6980_14_gram50_run16_eq (run_from_eq row6980Orientation.signs 8 19 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786 box6980_14_gram50_run24_eq (run_from_eq row6980Orientation.signs 8 11 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432 box6980_14_gram50_run32_eq (run_from_eq row6980Orientation.signs 8 3 0x706576a4a674a6547463765364535461652154214230 box6980_14_gram50_run40_eq (box6980_14_gram50_run48_eq))))))

def box6980_14_gram50 : Tree 12 := .close 51 0x706576a4a674a654746376536453546165215421423064bab476b465765364536153b543b432a571a65132516521542121704230b786b365a17474836153b562a571645172513251843165212170b376a1747483867370638753765381537153615360525031
private theorem box6980_14_gram50_checked : box6980_14_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram50_run (by decide +kernel)

def box6980_14_gram48 : Tree 12 := .split 12 0x914390439381542164304230914390418431743154314031 3 5 (-83744161270900) box6980_14_gram49 box6980_14_gram50
private theorem box6980_14_gram48_checked : box6980_14_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram48_run box6980_14_gram48_left_eq box6980_14_gram48_right_eq box6980_14_gram49_checked box6980_14_gram50_checked

private def box6980_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram47_right.bind (run row6980Orientation.signs 8 0x64b996859673974395436451b47097859385745395415431403154214230))).map Grid.toRows)
private def box6980_14_gram51_run0 : Option (Grid 12) := box6980_14_gram51_run0Rows.map Grid.ofRows
private theorem box6980_14_gram51_run0_eq : (box6980_14_gram47_right.bind (run row6980Orientation.signs 8 0x64b996859673974395436451b47097859385745395415431403154214230)) = box6980_14_gram51_run0 := by decide +kernel

private def box6980_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram51_run0.bind (run row6980Orientation.signs 7 0x64b996859673974395436451b470))).map Grid.toRows)
private def box6980_14_gram51_run8 : Option (Grid 12) := box6980_14_gram51_run8Rows.map Grid.ofRows
private theorem box6980_14_gram51_run8_eq : (box6980_14_gram51_run0.bind (run row6980Orientation.signs 7 0x64b996859673974395436451b470)) = box6980_14_gram51_run8 := by decide +kernel

private theorem box6980_14_gram51_run : box6980_14_gram47_right.bind (run row6980Orientation.signs 15 0x64b996859673974395436451b47097859385745395415431403154214230) = box6980_14_gram51_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x64b996859673974395436451b47097859385745395415431403154214230 box6980_14_gram51_run0_eq (box6980_14_gram51_run8_eq)

def box6980_14_gram51 : Tree 12 := .close 15 0x64b996859673974395436451b47097859385745395415431403154214230
private theorem box6980_14_gram51_checked : box6980_14_gram51.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram51_run (by decide +kernel)

def box6980_14_gram47 : Tree 12 := .split 8 0xb0627251325165212170815371537251 3 4 (39433010082225) box6980_14_gram48 box6980_14_gram51
private theorem box6980_14_gram47_checked : box6980_14_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram47_run box6980_14_gram47_left_eq box6980_14_gram47_right_eq box6980_14_gram48_checked box6980_14_gram51_checked

private def box6980_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram46_right.bind (run row6980Orientation.signs 8 0x725132512170b376b16576535072b562b06272516521217071536153b162b1525031))).map Grid.toRows)
private def box6980_14_gram52_run0 : Option (Grid 12) := box6980_14_gram52_run0Rows.map Grid.ofRows
private theorem box6980_14_gram52_run0_eq : (box6980_14_gram46_right.bind (run row6980Orientation.signs 8 0x725132512170b376b16576535072b562b06272516521217071536153b162b1525031)) = box6980_14_gram52_run0 := by decide +kernel

private def box6980_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram52_run0.bind (run row6980Orientation.signs 8 0x725132512170b376b16576535072b562b062))).map Grid.toRows)
private def box6980_14_gram52_run8 : Option (Grid 12) := box6980_14_gram52_run8Rows.map Grid.ofRows
private theorem box6980_14_gram52_run8_eq : (box6980_14_gram52_run0.bind (run row6980Orientation.signs 8 0x725132512170b376b16576535072b562b062)) = box6980_14_gram52_run8 := by decide +kernel

private def box6980_14_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram52_run8.bind (run row6980Orientation.signs 1 0x7251))).map Grid.toRows)
private def box6980_14_gram52_run16 : Option (Grid 12) := box6980_14_gram52_run16Rows.map Grid.ofRows
private theorem box6980_14_gram52_run16_eq : (box6980_14_gram52_run8.bind (run row6980Orientation.signs 1 0x7251)) = box6980_14_gram52_run16 := by decide +kernel

private theorem box6980_14_gram52_run : box6980_14_gram46_right.bind (run row6980Orientation.signs 17 0x725132512170b376b16576535072b562b06272516521217071536153b162b1525031) = box6980_14_gram52_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x725132512170b376b16576535072b562b06272516521217071536153b162b1525031 box6980_14_gram52_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x725132512170b376b16576535072b562b062 box6980_14_gram52_run8_eq (box6980_14_gram52_run16_eq))

private def box6980_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram52_run16 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram52_left : Option (Grid 12) := box6980_14_gram52_leftRows.map Grid.ofRows
private theorem box6980_14_gram52_left_eq : splitChild? row6980Orientation.signs box6980_14_gram52_run16 0 0 3 4 (39433010082225) false = box6980_14_gram52_left := by decide +kernel

private def box6980_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram52_run16 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram52_right : Option (Grid 12) := box6980_14_gram52_rightRows.map Grid.ofRows
private theorem box6980_14_gram52_right_eq : splitChild? row6980Orientation.signs box6980_14_gram52_run16 0 0 3 4 (39433010082225) true = box6980_14_gram52_right := by decide +kernel

private def box6980_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram52_left.bind (run row6980Orientation.signs 6 0x423054104251843154314031))).map Grid.toRows)
private def box6980_14_gram53_run0 : Option (Grid 12) := box6980_14_gram53_run0Rows.map Grid.ofRows
private theorem box6980_14_gram53_run0_eq : (box6980_14_gram52_left.bind (run row6980Orientation.signs 6 0x423054104251843154314031)) = box6980_14_gram53_run0 := by decide +kernel

private theorem box6980_14_gram53_run : box6980_14_gram52_left.bind (run row6980Orientation.signs 6 0x423054104251843154314031) = box6980_14_gram53_run0 :=
  box6980_14_gram53_run0_eq

private def box6980_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram53_run0 0 0 3 5 (-83744161270900) false).map Grid.toRows)
private def box6980_14_gram53_left : Option (Grid 12) := box6980_14_gram53_leftRows.map Grid.ofRows
private theorem box6980_14_gram53_left_eq : splitChild? row6980Orientation.signs box6980_14_gram53_run0 0 0 3 5 (-83744161270900) false = box6980_14_gram53_left := by decide +kernel

private def box6980_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram53_run0 0 0 3 5 (-83744161270900) true).map Grid.toRows)
private def box6980_14_gram53_right : Option (Grid 12) := box6980_14_gram53_rightRows.map Grid.ofRows
private theorem box6980_14_gram53_right_eq : splitChild? row6980Orientation.signs box6980_14_gram53_run0 0 0 3 5 (-83744161270900) true = box6980_14_gram53_right := by decide +kernel

private def box6980_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram53_left.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a17474838673706387537653745381537153615364515431))).map Grid.toRows)
private def box6980_14_gram54_run0 : Option (Grid 12) := box6980_14_gram54_run0Rows.map Grid.ofRows
private theorem box6980_14_gram54_run0_eq : (box6980_14_gram53_left.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a17474838673706387537653745381537153615364515431)) = box6980_14_gram54_run0 := by decide +kernel

private def box6980_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run0.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a174748386737063))).map Grid.toRows)
private def box6980_14_gram54_run8 : Option (Grid 12) := box6980_14_gram54_run8Rows.map Grid.ofRows
private theorem box6980_14_gram54_run8_eq : (box6980_14_gram54_run0.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a174748386737063)) = box6980_14_gram54_run8 := by decide +kernel

private def box6980_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run8.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a8617251325184317431803160316521))).map Grid.toRows)
private def box6980_14_gram54_run16 : Option (Grid 12) := box6980_14_gram54_run16Rows.map Grid.ofRows
private theorem box6980_14_gram54_run16_eq : (box6980_14_gram54_run8.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a8617251325184317431803160316521)) = box6980_14_gram54_run16 := by decide +kernel

private def box6980_14_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run16.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071))).map Grid.toRows)
private def box6980_14_gram54_run24 : Option (Grid 12) := box6980_14_gram54_run24Rows.map Grid.ofRows
private theorem box6980_14_gram54_run24_eq : (box6980_14_gram54_run16.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071)) = box6980_14_gram54_run24 := by decide +kernel

private def box6980_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run24.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230))).map Grid.toRows)
private def box6980_14_gram54_run32 : Option (Grid 12) := box6980_14_gram54_run32Rows.map Grid.ofRows
private theorem box6980_14_gram54_run32_eq : (box6980_14_gram54_run24.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230)) = box6980_14_gram54_run32 := by decide +kernel

private def box6980_14_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run32.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071))).map Grid.toRows)
private def box6980_14_gram54_run40 : Option (Grid 12) := box6980_14_gram54_run40Rows.map Grid.ofRows
private theorem box6980_14_gram54_run40_eq : (box6980_14_gram54_run32.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071)) = box6980_14_gram54_run40 := by decide +kernel

private def box6980_14_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run40.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0))).map Grid.toRows)
private def box6980_14_gram54_run48 : Option (Grid 12) := box6980_14_gram54_run48Rows.map Grid.ofRows
private theorem box6980_14_gram54_run48_eq : (box6980_14_gram54_run40.bind (run row6980Orientation.signs 8 0xa574a5646473547376537453764374a25471a2715461426174a0)) = box6980_14_gram54_run48 := by decide +kernel

private def box6980_14_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram54_run48.bind (run row6980Orientation.signs 5 0xa574a564647354737653))).map Grid.toRows)
private def box6980_14_gram54_run56 : Option (Grid 12) := box6980_14_gram54_run56Rows.map Grid.ofRows
private theorem box6980_14_gram54_run56_eq : (box6980_14_gram54_run48.bind (run row6980Orientation.signs 5 0xa574a564647354737653)) = box6980_14_gram54_run56 := by decide +kernel

private theorem box6980_14_gram54_run : box6980_14_gram53_left.bind (run row6980Orientation.signs 61 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a17474838673706387537653745381537153615364515431) = box6980_14_gram54_run56 :=
  run_from_eq row6980Orientation.signs 8 53 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a17474838673706387537653745381537153615364515431 box6980_14_gram54_run0_eq (run_from_eq row6980Orientation.signs 8 45 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a174748386737063 box6980_14_gram54_run8_eq (run_from_eq row6980Orientation.signs 8 37 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a8617251325184317431803160316521 box6980_14_gram54_run16_eq (run_from_eq row6980Orientation.signs 8 29 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071 box6980_14_gram54_run24_eq (run_from_eq row6980Orientation.signs 8 21 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230 box6980_14_gram54_run32_eq (run_from_eq row6980Orientation.signs 8 13 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071 box6980_14_gram54_run40_eq (run_from_eq row6980Orientation.signs 8 5 0xa574a5646473547376537453764374a25471a2715461426174a0 box6980_14_gram54_run48_eq (box6980_14_gram54_run56_eq)))))))

def box6980_14_gram54 : Tree 12 := .close 61 0xa574a5646473547376537453764374a25471a2715461426174a0423064ba42a7a2b6a086b243b432a071a6517251425132516521a87021704230b286b365a1747483b562b5a1a571a071a861725132518431743180316031652182702170b376b1a4a17474838673706387537653745381537153615364515431
private theorem box6980_14_gram54_checked : box6980_14_gram54.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram54_run (by decide +kernel)

private def box6980_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram53_right.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a174748370638753865376537453715361536052b43232515031))).map Grid.toRows)
private def box6980_14_gram55_run0 : Option (Grid 12) := box6980_14_gram55_run0Rows.map Grid.ofRows
private theorem box6980_14_gram55_run0_eq : (box6980_14_gram53_right.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a174748370638753865376537453715361536052b43232515031)) = box6980_14_gram55_run0 := by decide +kernel

private def box6980_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram55_run0.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a1747483706387538653))).map Grid.toRows)
private def box6980_14_gram55_run8 : Option (Grid 12) := box6980_14_gram55_run8Rows.map Grid.ofRows
private theorem box6980_14_gram55_run8_eq : (box6980_14_gram55_run0.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a1747483706387538653)) = box6980_14_gram55_run8 := by decide +kernel

private def box6980_14_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram55_run8.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b45164516521542182702170))).map Grid.toRows)
private def box6980_14_gram55_run16 : Option (Grid 12) := box6980_14_gram55_run16Rows.map Grid.ofRows
private theorem box6980_14_gram55_run16_eq : (box6980_14_gram55_run8.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b45164516521542182702170)) = box6980_14_gram55_run16 := by decide +kernel

private def box6980_14_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram55_run16.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365))).map Grid.toRows)
private def box6980_14_gram55_run24 : Option (Grid 12) := box6980_14_gram55_run24Rows.map Grid.ofRows
private theorem box6980_14_gram55_run24_eq : (box6980_14_gram55_run16.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365)) = box6980_14_gram55_run24 := by decide +kernel

private def box6980_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram55_run24.bind (run row6980Orientation.signs 6 0x71a47463a17264baa2b6b476))).map Grid.toRows)
private def box6980_14_gram55_run32 : Option (Grid 12) := box6980_14_gram55_run32Rows.map Grid.ofRows
private theorem box6980_14_gram55_run32_eq : (box6980_14_gram55_run24.bind (run row6980Orientation.signs 6 0x71a47463a17264baa2b6b476)) = box6980_14_gram55_run32 := by decide +kernel

private theorem box6980_14_gram55_run : box6980_14_gram53_right.bind (run row6980Orientation.signs 38 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a174748370638753865376537453715361536052b43232515031) = box6980_14_gram55_run32 :=
  run_from_eq row6980Orientation.signs 8 30 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a174748370638753865376537453715361536052b43232515031 box6980_14_gram55_run0_eq (run_from_eq row6980Orientation.signs 8 22 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a1747483706387538653 box6980_14_gram55_run8_eq (run_from_eq row6980Orientation.signs 8 14 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b45164516521542182702170 box6980_14_gram55_run16_eq (run_from_eq row6980Orientation.signs 8 6 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365 box6980_14_gram55_run24_eq (box6980_14_gram55_run32_eq))))

def box6980_14_gram55 : Tree 12 := .close 38 0x71a47463a17264baa2b6b4767653b243a65172513251b286b465b365b562a571b451645165215421827021704230b586b1a4a174748370638753865376537453715361536052b43232515031
private theorem box6980_14_gram55_checked : box6980_14_gram55.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram55_run (by decide +kernel)

def box6980_14_gram53 : Tree 12 := .split 6 0x423054104251843154314031 3 5 (-83744161270900) box6980_14_gram54 box6980_14_gram55
private theorem box6980_14_gram53_checked : box6980_14_gram53.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram53_run box6980_14_gram53_left_eq box6980_14_gram53_right_eq box6980_14_gram54_checked box6980_14_gram55_checked

private def box6980_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram52_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031))).map Grid.toRows)
private def box6980_14_gram56_run0 : Option (Grid 12) := box6980_14_gram56_run0Rows.map Grid.ofRows
private theorem box6980_14_gram56_run0_eq : (box6980_14_gram52_right.bind (run row6980Orientation.signs 8 0x64b99685b465954364515431b47093847483548384314031)) = box6980_14_gram56_run0 := by decide +kernel

private def box6980_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram56_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543))).map Grid.toRows)
private def box6980_14_gram56_run8 : Option (Grid 12) := box6980_14_gram56_run8Rows.map Grid.ofRows
private theorem box6980_14_gram56_run8_eq : (box6980_14_gram56_run0.bind (run row6980Orientation.signs 4 0x64b99685b4659543)) = box6980_14_gram56_run8 := by decide +kernel

private theorem box6980_14_gram56_run : box6980_14_gram52_right.bind (run row6980Orientation.signs 12 0x64b99685b465954364515431b47093847483548384314031) = box6980_14_gram56_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x64b99685b465954364515431b47093847483548384314031 box6980_14_gram56_run0_eq (box6980_14_gram56_run8_eq)

def box6980_14_gram56 : Tree 12 := .close 12 0x64b99685b465954364515431b47093847483548384314031
private theorem box6980_14_gram56_checked : box6980_14_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram56_run (by decide +kernel)

def box6980_14_gram52 : Tree 12 := .split 17 0x725132512170b376b16576535072b562b06272516521217071536153b162b1525031 3 4 (39433010082225) box6980_14_gram53 box6980_14_gram56
private theorem box6980_14_gram52_checked : box6980_14_gram52.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram52_run box6980_14_gram52_left_eq box6980_14_gram52_right_eq box6980_14_gram53_checked box6980_14_gram56_checked

def box6980_14_gram46 : Tree 12 := .split 13 0x2170b586b2867251827021708673706387537653815371536153 1 5 (-21808518371057) box6980_14_gram47 box6980_14_gram52
private theorem box6980_14_gram46_checked : box6980_14_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram46_run box6980_14_gram46_left_eq box6980_14_gram46_right_eq box6980_14_gram47_checked box6980_14_gram52_checked

def box6980_14_gram38 : Tree 12 := .split 4 0x9143904390414031 3 5 (-89440507222958) box6980_14_gram39 box6980_14_gram46
private theorem box6980_14_gram38_checked : box6980_14_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram38_run box6980_14_gram38_left_eq box6980_14_gram38_right_eq box6980_14_gram39_checked box6980_14_gram46_checked

private def box6980_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram37_right.bind (run row6980Orientation.signs 8 0x64baa6519541b470a574a1747453914364515431548693845473904384314031))).map Grid.toRows)
private def box6980_14_gram57_run0 : Option (Grid 12) := box6980_14_gram57_run0Rows.map Grid.ofRows
private theorem box6980_14_gram57_run0_eq : (box6980_14_gram37_right.bind (run row6980Orientation.signs 8 0x64baa6519541b470a574a1747453914364515431548693845473904384314031)) = box6980_14_gram57_run0 := by decide +kernel

private def box6980_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram57_run0.bind (run row6980Orientation.signs 8 0x64baa6519541b470a574a17474539143))).map Grid.toRows)
private def box6980_14_gram57_run8 : Option (Grid 12) := box6980_14_gram57_run8Rows.map Grid.ofRows
private theorem box6980_14_gram57_run8_eq : (box6980_14_gram57_run0.bind (run row6980Orientation.signs 8 0x64baa6519541b470a574a17474539143)) = box6980_14_gram57_run8 := by decide +kernel

private theorem box6980_14_gram57_run : box6980_14_gram37_right.bind (run row6980Orientation.signs 16 0x64baa6519541b470a574a1747453914364515431548693845473904384314031) = box6980_14_gram57_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x64baa6519541b470a574a1747453914364515431548693845473904384314031 box6980_14_gram57_run0_eq (box6980_14_gram57_run8_eq)

private def box6980_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram57_run8 0 0 3 5 (-89440507222958) false).map Grid.toRows)
private def box6980_14_gram57_left : Option (Grid 12) := box6980_14_gram57_leftRows.map Grid.ofRows
private theorem box6980_14_gram57_left_eq : splitChild? row6980Orientation.signs box6980_14_gram57_run8 0 0 3 5 (-89440507222958) false = box6980_14_gram57_left := by decide +kernel

private def box6980_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram57_run8 0 0 3 5 (-89440507222958) true).map Grid.toRows)
private def box6980_14_gram57_right : Option (Grid 12) := box6980_14_gram57_rightRows.map Grid.ofRows
private theorem box6980_14_gram57_right_eq : splitChild? row6980Orientation.signs box6980_14_gram57_run8 0 0 3 5 (-89440507222958) true = box6980_14_gram57_right := by decide +kernel

private def box6980_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram57_left.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a174768371837163706387537653745381536153))).map Grid.toRows)
private def box6980_14_gram58_run0 : Option (Grid 12) := box6980_14_gram58_run0Rows.map Grid.ofRows
private theorem box6980_14_gram58_run0_eq : (box6980_14_gram57_left.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a174768371837163706387537653745381536153)) = box6980_14_gram58_run0 := by decide +kernel

private def box6980_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run0.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a1747683))).map Grid.toRows)
private def box6980_14_gram58_run8 : Option (Grid 12) := box6980_14_gram58_run8Rows.map Grid.ofRows
private theorem box6980_14_gram58_run8_eq : (box6980_14_gram58_run0.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a1747683)) = box6980_14_gram58_run8 := by decide +kernel

private def box6980_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run8.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270))).map Grid.toRows)
private def box6980_14_gram58_run16 : Option (Grid 12) := box6980_14_gram58_run16Rows.map Grid.ofRows
private theorem box6980_14_gram58_run16_eq : (box6980_14_gram58_run8.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270)) = box6980_14_gram58_run16 := by decide +kernel

private def box6980_14_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run16.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261))).map Grid.toRows)
private def box6980_14_gram58_run24 : Option (Grid 12) := box6980_14_gram58_run24Rows.map Grid.ofRows
private theorem box6980_14_gram58_run24_eq : (box6980_14_gram58_run16.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261)) = box6980_14_gram58_run24 := by decide +kernel

private def box6980_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run24.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b47697859285))).map Grid.toRows)
private def box6980_14_gram58_run32 : Option (Grid 12) := box6980_14_gram58_run32Rows.map Grid.ofRows
private theorem box6980_14_gram58_run32_eq : (box6980_14_gram58_run24.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b47697859285)) = box6980_14_gram58_run32 := by decide +kernel

private def box6980_14_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run32.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170))).map Grid.toRows)
private def box6980_14_gram58_run40 : Option (Grid 12) := box6980_14_gram58_run40Rows.map Grid.ofRows
private theorem box6980_14_gram58_run40_eq : (box6980_14_gram58_run32.bind (run row6980Orientation.signs 8 0xb086b894b094b08490849072b462b062927164517251904154212170)) = box6980_14_gram58_run40 := by decide +kernel

private def box6980_14_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram58_run40.bind (run row6980Orientation.signs 6 0xb086b894b094b08490849072))).map Grid.toRows)
private def box6980_14_gram58_run48 : Option (Grid 12) := box6980_14_gram58_run48Rows.map Grid.ofRows
private theorem box6980_14_gram58_run48_eq : (box6980_14_gram58_run40.bind (run row6980Orientation.signs 6 0xb086b894b094b08490849072)) = box6980_14_gram58_run48 := by decide +kernel

private theorem box6980_14_gram58_run : box6980_14_gram57_left.bind (run row6980Orientation.signs 54 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a174768371837163706387537653745381536153) = box6980_14_gram58_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a174768371837163706387537653745381536153 box6980_14_gram58_run0_eq (run_from_eq row6980Orientation.signs 8 38 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a1747683 box6980_14_gram58_run8_eq (run_from_eq row6980Orientation.signs 8 30 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270 box6980_14_gram58_run16_eq (run_from_eq row6980Orientation.signs 8 22 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261 box6980_14_gram58_run24_eq (run_from_eq row6980Orientation.signs 8 14 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b47697859285 box6980_14_gram58_run32_eq (run_from_eq row6980Orientation.signs 8 6 0xb086b894b094b08490849072b462b062927164517251904154212170 box6980_14_gram58_run40_eq (box6980_14_gram58_run48_eq))))))

def box6980_14_gram58 : Tree 12 := .close 54 0xb086b894b094b08490849072b462b062927164517251904154212170423064ba84b94298b286b476978592858265b894918486737063954354713261a6517251843164318031603165218270217064ba84b9b4769385a574a174768371837163706387537653745381536153
private theorem box6980_14_gram58_checked : box6980_14_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram58_run (by decide +kernel)

private def box6980_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram57_right.bind (run row6980Orientation.signs 8 0x654164bab4767653a6516521b4702170a574a174547370637653745371536153))).map Grid.toRows)
private def box6980_14_gram59_run0 : Option (Grid 12) := box6980_14_gram59_run0Rows.map Grid.ofRows
private theorem box6980_14_gram59_run0_eq : (box6980_14_gram57_right.bind (run row6980Orientation.signs 8 0x654164bab4767653a6516521b4702170a574a174547370637653745371536153)) = box6980_14_gram59_run0 := by decide +kernel

private def box6980_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram59_run0.bind (run row6980Orientation.signs 8 0x654164bab4767653a6516521b4702170))).map Grid.toRows)
private def box6980_14_gram59_run8 : Option (Grid 12) := box6980_14_gram59_run8Rows.map Grid.ofRows
private theorem box6980_14_gram59_run8_eq : (box6980_14_gram59_run0.bind (run row6980Orientation.signs 8 0x654164bab4767653a6516521b4702170)) = box6980_14_gram59_run8 := by decide +kernel

private theorem box6980_14_gram59_run : box6980_14_gram57_right.bind (run row6980Orientation.signs 16 0x654164bab4767653a6516521b4702170a574a174547370637653745371536153) = box6980_14_gram59_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x654164bab4767653a6516521b4702170a574a174547370637653745371536153 box6980_14_gram59_run0_eq (box6980_14_gram59_run8_eq)

def box6980_14_gram59 : Tree 12 := .close 16 0x654164bab4767653a6516521b4702170a574a174547370637653745371536153
private theorem box6980_14_gram59_checked : box6980_14_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram59_run (by decide +kernel)

def box6980_14_gram57 : Tree 12 := .split 16 0x64baa6519541b470a574a1747453914364515431548693845473904384314031 3 5 (-89440507222958) box6980_14_gram58 box6980_14_gram59
private theorem box6980_14_gram57_checked : box6980_14_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram57_run box6980_14_gram57_left_eq box6980_14_gram57_right_eq box6980_14_gram58_checked box6980_14_gram59_checked

def box6980_14_gram37 : Tree 12 := .split 14 0xb06265212170b2869286725182702170725121708673706381537651 3 4 (50087657905741) box6980_14_gram38 box6980_14_gram57
theorem box6980_14_gram37_checked : box6980_14_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram37_run box6980_14_gram37_left_eq box6980_14_gram37_right_eq box6980_14_gram38_checked box6980_14_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
