module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

/-! # Gram checks for row 5188 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_13_gram2_run : box5188_13_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram1_left

private def box5188_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_left 0 0 2 9 (71446237879838) false).map Grid.toRows)
private def box5188_13_gram2_left : Option (Grid 12) := box5188_13_gram2_leftRows.map Grid.ofRows
private theorem box5188_13_gram2_left_eq : splitChild? row5188Orientation.signs box5188_13_gram1_left 0 0 2 9 (71446237879838) false = box5188_13_gram2_left := by decide +kernel

private def box5188_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram1_left 0 0 2 9 (71446237879838) true).map Grid.toRows)
private def box5188_13_gram2_right : Option (Grid 12) := box5188_13_gram2_rightRows.map Grid.ofRows
private theorem box5188_13_gram2_right_eq : splitChild? row5188Orientation.signs box5188_13_gram1_left 0 0 2 9 (71446237879838) true = box5188_13_gram2_right := by decide +kernel

private def box5188_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_13_gram3_run0 : Option (Grid 12) := box5188_13_gram3_run0Rows.map Grid.ofRows
private theorem box5188_13_gram3_run0_eq : (box5188_13_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_13_gram3_run0 := by decide +kernel

private theorem box5188_13_gram3_run : box5188_13_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_13_gram3_run0 :=
  box5188_13_gram3_run0_eq

private def box5188_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram3_run0 0 0 3 9 (-148045939611068) false).map Grid.toRows)
private def box5188_13_gram3_left : Option (Grid 12) := box5188_13_gram3_leftRows.map Grid.ofRows
private theorem box5188_13_gram3_left_eq : splitChild? row5188Orientation.signs box5188_13_gram3_run0 0 0 3 9 (-148045939611068) false = box5188_13_gram3_left := by decide +kernel

private def box5188_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram3_run0 0 0 3 9 (-148045939611068) true).map Grid.toRows)
private def box5188_13_gram3_right : Option (Grid 12) := box5188_13_gram3_rightRows.map Grid.ofRows
private theorem box5188_13_gram3_right_eq : splitChild? row5188Orientation.signs box5188_13_gram3_run0 0 0 3 9 (-148045939611068) true = box5188_13_gram3_right := by decide +kernel

private def box5188_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram3_left.bind (run row5188Orientation.signs 8 0x917361737163769342937143643140319621932143979132))).map Grid.toRows)
private def box5188_13_gram4_run0 : Option (Grid 12) := box5188_13_gram4_run0Rows.map Grid.ofRows
private theorem box5188_13_gram4_run0_eq : (box5188_13_gram3_left.bind (run row5188Orientation.signs 8 0x917361737163769342937143643140319621932143979132)) = box5188_13_gram4_run0 := by decide +kernel

private def box5188_13_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram4_run0.bind (run row5188Orientation.signs 4 0x9173617371637693))).map Grid.toRows)
private def box5188_13_gram4_run8 : Option (Grid 12) := box5188_13_gram4_run8Rows.map Grid.ofRows
private theorem box5188_13_gram4_run8_eq : (box5188_13_gram4_run0.bind (run row5188Orientation.signs 4 0x9173617371637693)) = box5188_13_gram4_run8 := by decide +kernel

private theorem box5188_13_gram4_run : box5188_13_gram3_left.bind (run row5188Orientation.signs 12 0x917361737163769342937143643140319621932143979132) = box5188_13_gram4_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0x917361737163769342937143643140319621932143979132 box5188_13_gram4_run0_eq (box5188_13_gram4_run8_eq)

private def box5188_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram4_run8 0 0 2 3 (86811679537986) false).map Grid.toRows)
private def box5188_13_gram4_left : Option (Grid 12) := box5188_13_gram4_leftRows.map Grid.ofRows
private theorem box5188_13_gram4_left_eq : splitChild? row5188Orientation.signs box5188_13_gram4_run8 0 0 2 3 (86811679537986) false = box5188_13_gram4_left := by decide +kernel

private def box5188_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram4_run8 0 0 2 3 (86811679537986) true).map Grid.toRows)
private def box5188_13_gram4_right : Option (Grid 12) := box5188_13_gram4_rightRows.map Grid.ofRows
private theorem box5188_13_gram4_right_eq : splitChild? row5188Orientation.signs box5188_13_gram4_run8 0 0 2 3 (86811679537986) true = box5188_13_gram4_right := by decide +kernel

private def box5188_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram4_left.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b396769372932163913260323261963176317231962193212130))).map Grid.toRows)
private def box5188_13_gram5_run0 : Option (Grid 12) := box5188_13_gram5_run0Rows.map Grid.ofRows
private theorem box5188_13_gram5_run0_eq : (box5188_13_gram4_left.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b396769372932163913260323261963176317231962193212130)) = box5188_13_gram5_run0 := by decide +kernel

private def box5188_13_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram5_run0.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b3967693729321639132))).map Grid.toRows)
private def box5188_13_gram5_run8 : Option (Grid 12) := box5188_13_gram5_run8Rows.map Grid.ofRows
private theorem box5188_13_gram5_run8_eq : (box5188_13_gram5_run0.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b3967693729321639132)) = box5188_13_gram5_run8 := by decide +kernel

private def box5188_13_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram5_run8.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b7937693729342939631763140319621932143216470613021304210))).map Grid.toRows)
private def box5188_13_gram5_run16 : Option (Grid 12) := box5188_13_gram5_run16Rows.map Grid.ofRows
private theorem box5188_13_gram5_run16_eq : (box5188_13_gram5_run8.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b7937693729342939631763140319621932143216470613021304210)) = box5188_13_gram5_run16 := by decide +kernel

private def box5188_13_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram5_run16.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631))).map Grid.toRows)
private def box5188_13_gram5_run24 : Option (Grid 12) := box5188_13_gram5_run24Rows.map Grid.ofRows
private theorem box5188_13_gram5_run24_eq : (box5188_13_gram5_run16.bind (run row5188Orientation.signs 8 0x60424261403143214230213064b93297b476b79376937293429396317631)) = box5188_13_gram5_run24 := by decide +kernel

private def box5188_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram5_run24.bind (run row5188Orientation.signs 7 0x60424261403143214230213064b9))).map Grid.toRows)
private def box5188_13_gram5_run32 : Option (Grid 12) := box5188_13_gram5_run32Rows.map Grid.ofRows
private theorem box5188_13_gram5_run32_eq : (box5188_13_gram5_run24.bind (run row5188Orientation.signs 7 0x60424261403143214230213064b9)) = box5188_13_gram5_run32 := by decide +kernel

private theorem box5188_13_gram5_run : box5188_13_gram4_left.bind (run row5188Orientation.signs 39 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b396769372932163913260323261963176317231962193212130) = box5188_13_gram5_run32 :=
  run_from_eq row5188Orientation.signs 8 31 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b396769372932163913260323261963176317231962193212130 box5188_13_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 23 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b3967693729321639132 box5188_13_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 15 0x60424261403143214230213064b93297b476b7937693729342939631763140319621932143216470613021304210 box5188_13_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 7 0x60424261403143214230213064b93297b476b79376937293429396317631 box5188_13_gram5_run24_eq (box5188_13_gram5_run32_eq))))

def box5188_13_gram5 : Tree 12 := .close 39 0x60424261403143214230213064b93297b476b793769372934293963176314031962193214321647061302130421064b9b3973297b396769372932163913260323261963176317231962193212130
private theorem box5188_13_gram5_checked : box5188_13_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram5_run (by decide +kernel)

private def box5188_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram4_right.bind (run row5188Orientation.signs 6 0x432042104293403121304320))).map Grid.toRows)
private def box5188_13_gram6_run0 : Option (Grid 12) := box5188_13_gram6_run0Rows.map Grid.ofRows
private theorem box5188_13_gram6_run0_eq : (box5188_13_gram4_right.bind (run row5188Orientation.signs 6 0x432042104293403121304320)) = box5188_13_gram6_run0 := by decide +kernel

private theorem box5188_13_gram6_run : box5188_13_gram4_right.bind (run row5188Orientation.signs 6 0x432042104293403121304320) = box5188_13_gram6_run0 :=
  box5188_13_gram6_run0_eq

def box5188_13_gram6 : Tree 12 := .close 6 0x432042104293403121304320
private theorem box5188_13_gram6_checked : box5188_13_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram6_run (by decide +kernel)

def box5188_13_gram4 : Tree 12 := .split 12 0x917361737163769342937143643140319621932143979132 2 3 (86811679537986) box5188_13_gram5 box5188_13_gram6
private theorem box5188_13_gram4_checked : box5188_13_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram4_run box5188_13_gram4_left_eq box5188_13_gram4_right_eq box5188_13_gram5_checked box5188_13_gram6_checked

private theorem box5188_13_gram7_run : box5188_13_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram3_right

private def box5188_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram3_right 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5188_13_gram7_left : Option (Grid 12) := box5188_13_gram7_leftRows.map Grid.ofRows
private theorem box5188_13_gram7_left_eq : splitChild? row5188Orientation.signs box5188_13_gram3_right 0 0 2 3 (86627610992118) false = box5188_13_gram7_left := by decide +kernel

private def box5188_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram3_right 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5188_13_gram7_right : Option (Grid 12) := box5188_13_gram7_rightRows.map Grid.ofRows
private theorem box5188_13_gram7_right_eq : splitChild? row5188Orientation.signs box5188_13_gram3_right 0 0 2 3 (86627610992118) true = box5188_13_gram7_right := by decide +kernel

private def box5188_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram7_left.bind (run row5188Orientation.signs 8 0x512021307293536250623261652161302130512051925062603232616130216360327230))).map Grid.toRows)
private def box5188_13_gram8_run0 : Option (Grid 12) := box5188_13_gram8_run0Rows.map Grid.ofRows
private theorem box5188_13_gram8_run0_eq : (box5188_13_gram7_left.bind (run row5188Orientation.signs 8 0x512021307293536250623261652161302130512051925062603232616130216360327230)) = box5188_13_gram8_run0 := by decide +kernel

private def box5188_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram8_run0.bind (run row5188Orientation.signs 8 0x5120213072935362506232616521613021305120))).map Grid.toRows)
private def box5188_13_gram8_run8 : Option (Grid 12) := box5188_13_gram8_run8Rows.map Grid.ofRows
private theorem box5188_13_gram8_run8_eq : (box5188_13_gram8_run0.bind (run row5188Orientation.signs 8 0x5120213072935362506232616521613021305120)) = box5188_13_gram8_run8 := by decide +kernel

private def box5188_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram8_run8.bind (run row5188Orientation.signs 2 0x51202130))).map Grid.toRows)
private def box5188_13_gram8_run16 : Option (Grid 12) := box5188_13_gram8_run16Rows.map Grid.ofRows
private theorem box5188_13_gram8_run16_eq : (box5188_13_gram8_run8.bind (run row5188Orientation.signs 2 0x51202130)) = box5188_13_gram8_run16 := by decide +kernel

private theorem box5188_13_gram8_run : box5188_13_gram7_left.bind (run row5188Orientation.signs 18 0x512021307293536250623261652161302130512051925062603232616130216360327230) = box5188_13_gram8_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x512021307293536250623261652161302130512051925062603232616130216360327230 box5188_13_gram8_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x5120213072935362506232616521613021305120 box5188_13_gram8_run8_eq (box5188_13_gram8_run16_eq))

private def box5188_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram8_run16 0 0 2 9 (49564264991083) false).map Grid.toRows)
private def box5188_13_gram8_left : Option (Grid 12) := box5188_13_gram8_leftRows.map Grid.ofRows
private theorem box5188_13_gram8_left_eq : splitChild? row5188Orientation.signs box5188_13_gram8_run16 0 0 2 9 (49564264991083) false = box5188_13_gram8_left := by decide +kernel

private def box5188_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram8_run16 0 0 2 9 (49564264991083) true).map Grid.toRows)
private def box5188_13_gram8_right : Option (Grid 12) := box5188_13_gram8_rightRows.map Grid.ofRows
private theorem box5188_13_gram8_right_eq : splitChild? row5188Orientation.signs box5188_13_gram8_run16 0 0 2 9 (49564264991083) true = box5188_13_gram8_right := by decide +kernel

private def box5188_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram8_left.bind (run row5188Orientation.signs 8 0x512021635062615251326521539775925192))).map Grid.toRows)
private def box5188_13_gram9_run0 : Option (Grid 12) := box5188_13_gram9_run0Rows.map Grid.ofRows
private theorem box5188_13_gram9_run0_eq : (box5188_13_gram8_left.bind (run row5188Orientation.signs 8 0x512021635062615251326521539775925192)) = box5188_13_gram9_run0 := by decide +kernel

private def box5188_13_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram9_run0.bind (run row5188Orientation.signs 1 0x5120))).map Grid.toRows)
private def box5188_13_gram9_run8 : Option (Grid 12) := box5188_13_gram9_run8Rows.map Grid.ofRows
private theorem box5188_13_gram9_run8_eq : (box5188_13_gram9_run0.bind (run row5188Orientation.signs 1 0x5120)) = box5188_13_gram9_run8 := by decide +kernel

private theorem box5188_13_gram9_run : box5188_13_gram8_left.bind (run row5188Orientation.signs 9 0x512021635062615251326521539775925192) = box5188_13_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x512021635062615251326521539775925192 box5188_13_gram9_run0_eq (box5188_13_gram9_run8_eq)

def box5188_13_gram9 : Tree 12 := .close 9 0x512021635062615251326521539775925192
private theorem box5188_13_gram9_checked : box5188_13_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram9_run (by decide +kernel)

private def box5188_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_13_gram10_run0 : Option (Grid 12) := box5188_13_gram10_run0Rows.map Grid.ofRows
private theorem box5188_13_gram10_run0_eq : (box5188_13_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_13_gram10_run0 := by decide +kernel

private theorem box5188_13_gram10_run : box5188_13_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_13_gram10_run0 :=
  box5188_13_gram10_run0_eq

def box5188_13_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_13_gram10_checked : box5188_13_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram10_run (by decide +kernel)

def box5188_13_gram8 : Tree 12 := .split 18 0x512021307293536250623261652161302130512051925062603232616130216360327230 2 9 (49564264991083) box5188_13_gram9 box5188_13_gram10
private theorem box5188_13_gram8_checked : box5188_13_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram8_run box5188_13_gram8_left_eq box5188_13_gram8_right_eq box5188_13_gram9_checked box5188_13_gram10_checked

private def box5188_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram7_right.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430423021305120321072937143719251925062913260327261643140314321402172302130421032107693429396212130))).map Grid.toRows)
private def box5188_13_gram11_run0 : Option (Grid 12) := box5188_13_gram11_run0Rows.map Grid.ofRows
private theorem box5188_13_gram11_run0_eq : (box5188_13_gram7_right.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430423021305120321072937143719251925062913260327261643140314321402172302130421032107693429396212130)) = box5188_13_gram11_run0 := by decide +kernel

private def box5188_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run0.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b26553624031962175216521432164304230213051203210729371437192519250629132603272616431403143214021))).map Grid.toRows)
private def box5188_13_gram11_run8 : Option (Grid 12) := box5188_13_gram11_run8Rows.map Grid.ofRows
private theorem box5188_13_gram11_run8_eq : (box5188_13_gram11_run0.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b26553624031962175216521432164304230213051203210729371437192519250629132603272616431403143214021)) = box5188_13_gram11_run8 := by decide +kernel

private def box5188_13_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run8.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b265536240319621752165214321643042302130512032107293714371925192))).map Grid.toRows)
private def box5188_13_gram11_run16 : Option (Grid 12) := box5188_13_gram11_run16Rows.map Grid.ofRows
private theorem box5188_13_gram11_run16_eq : (box5188_13_gram11_run8.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b265536240319621752165214321643042302130512032107293714371925192)) = box5188_13_gram11_run16 := by decide +kernel

private def box5188_13_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run16.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430))).map Grid.toRows)
private def box5188_13_gram11_run24 : Option (Grid 12) := box5188_13_gram11_run24Rows.map Grid.ofRows
private theorem box5188_13_gram11_run24_eq : (box5188_13_gram11_run16.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430)) = box5188_13_gram11_run24 := by decide +kernel

private def box5188_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run24.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396))).map Grid.toRows)
private def box5188_13_gram11_run32 : Option (Grid 12) := box5188_13_gram11_run32Rows.map Grid.ofRows
private theorem box5188_13_gram11_run32_eq : (box5188_13_gram11_run24.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396)) = box5188_13_gram11_run32 := by decide +kernel

private def box5188_13_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run32.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b152615291426132))).map Grid.toRows)
private def box5188_13_gram11_run40 : Option (Grid 12) := box5188_13_gram11_run40Rows.map Grid.ofRows
private theorem box5188_13_gram11_run40_eq : (box5188_13_gram11_run32.bind (run row5188Orientation.signs 8 0xb192b162b142b2614261b251642164b9b194b4535492b152615291426132)) = box5188_13_gram11_run40 := by decide +kernel

private def box5188_13_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram11_run40.bind (run row5188Orientation.signs 7 0xb192b162b142b2614261b2516421))).map Grid.toRows)
private def box5188_13_gram11_run48 : Option (Grid 12) := box5188_13_gram11_run48Rows.map Grid.ofRows
private theorem box5188_13_gram11_run48_eq : (box5188_13_gram11_run40.bind (run row5188Orientation.signs 7 0xb192b162b142b2614261b2516421)) = box5188_13_gram11_run48 := by decide +kernel

private theorem box5188_13_gram11_run : box5188_13_gram7_right.bind (run row5188Orientation.signs 55 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430423021305120321072937143719251925062913260327261643140314321402172302130421032107693429396212130) = box5188_13_gram11_run48 :=
  run_from_eq row5188Orientation.signs 8 47 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430423021305120321072937143719251925062913260327261643140314321402172302130421032107693429396212130 box5188_13_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 39 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b26553624031962175216521432164304230213051203210729371437192519250629132603272616431403143214021 box5188_13_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 31 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b265536240319621752165214321643042302130512032107293714371925192 box5188_13_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 23 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430 box5188_13_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 15 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396 box5188_13_gram11_run32_eq (run_from_eq row5188Orientation.signs 8 7 0xb192b162b142b2614261b251642164b9b194b4535492b152615291426132 box5188_13_gram11_run40_eq (box5188_13_gram11_run48_eq))))))

def box5188_13_gram11 : Tree 12 := .close 55 0xb192b162b142b2614261b251642164b9b194b4535492b1526152914261325132432142302130512032105397b396b2655362403196217521652143216430423021305120321072937143719251925062913260327261643140314321402172302130421032107693429396212130
private theorem box5188_13_gram11_checked : box5188_13_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram11_run (by decide +kernel)

def box5188_13_gram7 : Tree 12 := .split 0 0x0 2 3 (86627610992118) box5188_13_gram8 box5188_13_gram11
private theorem box5188_13_gram7_checked : box5188_13_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram7_run box5188_13_gram7_left_eq box5188_13_gram7_right_eq box5188_13_gram8_checked box5188_13_gram11_checked

def box5188_13_gram3 : Tree 12 := .split 1 0x7295 3 9 (-148045939611068) box5188_13_gram4 box5188_13_gram7
private theorem box5188_13_gram3_checked : box5188_13_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram3_run box5188_13_gram3_left_eq box5188_13_gram3_right_eq box5188_13_gram4_checked box5188_13_gram7_checked

private def box5188_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321))).map Grid.toRows)
private def box5188_13_gram12_run0 : Option (Grid 12) := box5188_13_gram12_run0Rows.map Grid.ofRows
private theorem box5188_13_gram12_run0_eq : (box5188_13_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321)) = box5188_13_gram12_run0 := by decide +kernel

private theorem box5188_13_gram12_run : box5188_13_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321) = box5188_13_gram12_run0 :=
  box5188_13_gram12_run0_eq

private def box5188_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram12_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5188_13_gram12_left : Option (Grid 12) := box5188_13_gram12_leftRows.map Grid.ofRows
private theorem box5188_13_gram12_left_eq : splitChild? row5188Orientation.signs box5188_13_gram12_run0 0 0 2 3 (86627610992118) false = box5188_13_gram12_left := by decide +kernel

private def box5188_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram12_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5188_13_gram12_right : Option (Grid 12) := box5188_13_gram12_rightRows.map Grid.ofRows
private theorem box5188_13_gram12_right_eq : splitChild? row5188Orientation.signs box5188_13_gram12_run0 0 0 2 3 (86627610992118) true = box5188_13_gram12_right := by decide +kernel

private def box5188_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram12_left.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230213042103297429372437261326140317621932143216130421076934293216391326032326140319621932143212130))).map Grid.toRows)
private def box5188_13_gram13_run0 : Option (Grid 12) := box5188_13_gram13_run0Rows.map Grid.ofRows
private theorem box5188_13_gram13_run0_eq : (box5188_13_gram12_left.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230213042103297429372437261326140317621932143216130421076934293216391326032326140319621932143212130)) = box5188_13_gram13_run0 := by decide +kernel

private def box5188_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram13_run0.bind (run row5188Orientation.signs 8 0x329772957293927372439342432142302130421032974293724372613261403176219321432161304210769342932163))).map Grid.toRows)
private def box5188_13_gram13_run8 : Option (Grid 12) := box5188_13_gram13_run8Rows.map Grid.ofRows
private theorem box5188_13_gram13_run8_eq : (box5188_13_gram13_run0.bind (run row5188Orientation.signs 8 0x329772957293927372439342432142302130421032974293724372613261403176219321432161304210769342932163)) = box5188_13_gram13_run8 := by decide +kernel

private def box5188_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram13_run8.bind (run row5188Orientation.signs 8 0x3297729572939273724393424321423021304210329742937243726132614031))).map Grid.toRows)
private def box5188_13_gram13_run16 : Option (Grid 12) := box5188_13_gram13_run16Rows.map Grid.ofRows
private theorem box5188_13_gram13_run16_eq : (box5188_13_gram13_run8.bind (run row5188Orientation.signs 8 0x3297729572939273724393424321423021304210329742937243726132614031)) = box5188_13_gram13_run16 := by decide +kernel

private def box5188_13_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram13_run16.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230))).map Grid.toRows)
private def box5188_13_gram13_run24 : Option (Grid 12) := box5188_13_gram13_run24Rows.map Grid.ofRows
private theorem box5188_13_gram13_run24_eq : (box5188_13_gram13_run16.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230)) = box5188_13_gram13_run24 := by decide +kernel

private theorem box5188_13_gram13_run : box5188_13_gram12_left.bind (run row5188Orientation.signs 32 0x32977295729392737243934243214230213042103297429372437261326140317621932143216130421076934293216391326032326140319621932143212130) = box5188_13_gram13_run24 :=
  run_from_eq row5188Orientation.signs 8 24 0x32977295729392737243934243214230213042103297429372437261326140317621932143216130421076934293216391326032326140319621932143212130 box5188_13_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 16 0x329772957293927372439342432142302130421032974293724372613261403176219321432161304210769342932163 box5188_13_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 8 0x3297729572939273724393424321423021304210329742937243726132614031 box5188_13_gram13_run16_eq (box5188_13_gram13_run24_eq)))

def box5188_13_gram13 : Tree 12 := .close 32 0x32977295729392737243934243214230213042103297429372437261326140317621932143216130421076934293216391326032326140319621932143212130
private theorem box5188_13_gram13_checked : box5188_13_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram13_run (by decide +kernel)

private def box5188_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram12_right.bind (run row5188Orientation.signs 8 0x927372433241432142302130432042103210429340319321432140212130))).map Grid.toRows)
private def box5188_13_gram14_run0 : Option (Grid 12) := box5188_13_gram14_run0Rows.map Grid.ofRows
private theorem box5188_13_gram14_run0_eq : (box5188_13_gram12_right.bind (run row5188Orientation.signs 8 0x927372433241432142302130432042103210429340319321432140212130)) = box5188_13_gram14_run0 := by decide +kernel

private def box5188_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram14_run0.bind (run row5188Orientation.signs 7 0x9273724332414321423021304320))).map Grid.toRows)
private def box5188_13_gram14_run8 : Option (Grid 12) := box5188_13_gram14_run8Rows.map Grid.ofRows
private theorem box5188_13_gram14_run8_eq : (box5188_13_gram14_run0.bind (run row5188Orientation.signs 7 0x9273724332414321423021304320)) = box5188_13_gram14_run8 := by decide +kernel

private theorem box5188_13_gram14_run : box5188_13_gram12_right.bind (run row5188Orientation.signs 15 0x927372433241432142302130432042103210429340319321432140212130) = box5188_13_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x927372433241432142302130432042103210429340319321432140212130 box5188_13_gram14_run0_eq (box5188_13_gram14_run8_eq)

def box5188_13_gram14 : Tree 12 := .close 15 0x927372433241432142302130432042103210429340319321432140212130
private theorem box5188_13_gram14_checked : box5188_13_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram14_run (by decide +kernel)

def box5188_13_gram12 : Tree 12 := .split 4 0x7295429391329321 2 3 (86627610992118) box5188_13_gram13 box5188_13_gram14
private theorem box5188_13_gram12_checked : box5188_13_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram12_run box5188_13_gram12_left_eq box5188_13_gram12_right_eq box5188_13_gram13_checked box5188_13_gram14_checked

def box5188_13_gram2 : Tree 12 := .split 0 0x0 2 9 (71446237879838) box5188_13_gram3 box5188_13_gram12
theorem box5188_13_gram2_checked : box5188_13_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram2_run box5188_13_gram2_left_eq box5188_13_gram2_right_eq box5188_13_gram3_checked box5188_13_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
