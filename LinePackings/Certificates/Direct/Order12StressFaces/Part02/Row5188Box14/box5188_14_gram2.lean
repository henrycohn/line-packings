module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box14.Bounds

/-! # Gram checks for row 5188 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_14_gram2_run : box5188_14_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram1_left

private def box5188_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram1_left 0 0 2 9 (72029283308753) false).map Grid.toRows)
private def box5188_14_gram2_left : Option (Grid 12) := box5188_14_gram2_leftRows.map Grid.ofRows
private theorem box5188_14_gram2_left_eq : splitChild? row5188Orientation.signs box5188_14_gram1_left 0 0 2 9 (72029283308753) false = box5188_14_gram2_left := by decide +kernel

private def box5188_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram1_left 0 0 2 9 (72029283308753) true).map Grid.toRows)
private def box5188_14_gram2_right : Option (Grid 12) := box5188_14_gram2_rightRows.map Grid.ofRows
private theorem box5188_14_gram2_right_eq : splitChild? row5188Orientation.signs box5188_14_gram1_left 0 0 2 9 (72029283308753) true = box5188_14_gram2_right := by decide +kernel

private def box5188_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram2_left.bind (run row5188Orientation.signs 2 0x72959132))).map Grid.toRows)
private def box5188_14_gram3_run0 : Option (Grid 12) := box5188_14_gram3_run0Rows.map Grid.ofRows
private theorem box5188_14_gram3_run0_eq : (box5188_14_gram2_left.bind (run row5188Orientation.signs 2 0x72959132)) = box5188_14_gram3_run0 := by decide +kernel

private theorem box5188_14_gram3_run : box5188_14_gram2_left.bind (run row5188Orientation.signs 2 0x72959132) = box5188_14_gram3_run0 :=
  box5188_14_gram3_run0_eq

private def box5188_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram3_run0 0 0 3 9 (-147504973805548) false).map Grid.toRows)
private def box5188_14_gram3_left : Option (Grid 12) := box5188_14_gram3_leftRows.map Grid.ofRows
private theorem box5188_14_gram3_left_eq : splitChild? row5188Orientation.signs box5188_14_gram3_run0 0 0 3 9 (-147504973805548) false = box5188_14_gram3_left := by decide +kernel

private def box5188_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram3_run0 0 0 3 9 (-147504973805548) true).map Grid.toRows)
private def box5188_14_gram3_right : Option (Grid 12) := box5188_14_gram3_rightRows.map Grid.ofRows
private theorem box5188_14_gram3_right_eq : splitChild? row5188Orientation.signs box5188_14_gram3_run0 0 0 3 9 (-147504973805548) true = box5188_14_gram3_right := by decide +kernel

private def box5188_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram3_left.bind (run row5188Orientation.signs 8 0x32619173617371637693714364319621932143979132))).map Grid.toRows)
private def box5188_14_gram4_run0 : Option (Grid 12) := box5188_14_gram4_run0Rows.map Grid.ofRows
private theorem box5188_14_gram4_run0_eq : (box5188_14_gram3_left.bind (run row5188Orientation.signs 8 0x32619173617371637693714364319621932143979132)) = box5188_14_gram4_run0 := by decide +kernel

private def box5188_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram4_run0.bind (run row5188Orientation.signs 3 0x326191736173))).map Grid.toRows)
private def box5188_14_gram4_run8 : Option (Grid 12) := box5188_14_gram4_run8Rows.map Grid.ofRows
private theorem box5188_14_gram4_run8_eq : (box5188_14_gram4_run0.bind (run row5188Orientation.signs 3 0x326191736173)) = box5188_14_gram4_run8 := by decide +kernel

private theorem box5188_14_gram4_run : box5188_14_gram3_left.bind (run row5188Orientation.signs 11 0x32619173617371637693714364319621932143979132) = box5188_14_gram4_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x32619173617371637693714364319621932143979132 box5188_14_gram4_run0_eq (box5188_14_gram4_run8_eq)

private def box5188_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram4_run8 0 0 2 3 (87622460819259) false).map Grid.toRows)
private def box5188_14_gram4_left : Option (Grid 12) := box5188_14_gram4_leftRows.map Grid.ofRows
private theorem box5188_14_gram4_left_eq : splitChild? row5188Orientation.signs box5188_14_gram4_run8 0 0 2 3 (87622460819259) false = box5188_14_gram4_left := by decide +kernel

private def box5188_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram4_run8 0 0 2 3 (87622460819259) true).map Grid.toRows)
private def box5188_14_gram4_right : Option (Grid 12) := box5188_14_gram4_rightRows.map Grid.ofRows
private theorem box5188_14_gram4_right_eq : splitChild? row5188Orientation.signs box5188_14_gram4_run8 0 0 2 3 (87622460819259) true = box5188_14_gram4_right := by decide +kernel

private def box5188_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram4_left.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b48576937293429321639132603232619631763172314031962193212130))).map Grid.toRows)
private def box5188_14_gram5_run0 : Option (Grid 12) := box5188_14_gram5_run0Rows.map Grid.ofRows
private theorem box5188_14_gram5_run0_eq : (box5188_14_gram4_left.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b48576937293429321639132603232619631763172314031962193212130)) = box5188_14_gram5_run0 := by decide +kernel

private def box5188_14_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram5_run0.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b485769372934293216391326032))).map Grid.toRows)
private def box5188_14_gram5_run8 : Option (Grid 12) := box5188_14_gram5_run8Rows.map Grid.ofRows
private theorem box5188_14_gram5_run8_eq : (box5188_14_gram5_run0.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b485769372934293216391326032)) = box5188_14_gram5_run8 := by decide +kernel

private def box5188_14_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram5_run8.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297))).map Grid.toRows)
private def box5188_14_gram5_run16 : Option (Grid 12) := box5188_14_gram5_run16Rows.map Grid.ofRows
private theorem box5188_14_gram5_run16_eq : (box5188_14_gram5_run8.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297)) = box5188_14_gram5_run16 := by decide +kernel

private def box5188_14_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram5_run16.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b793769396317631403196219321))).map Grid.toRows)
private def box5188_14_gram5_run24 : Option (Grid 12) := box5188_14_gram5_run24Rows.map Grid.ofRows
private theorem box5188_14_gram5_run24_eq : (box5188_14_gram5_run16.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b793769396317631403196219321)) = box5188_14_gram5_run24 := by decide +kernel

private def box5188_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram5_run24.bind (run row5188Orientation.signs 7 0x6042426140314321423064b93297))).map Grid.toRows)
private def box5188_14_gram5_run32 : Option (Grid 12) := box5188_14_gram5_run32Rows.map Grid.ofRows
private theorem box5188_14_gram5_run32_eq : (box5188_14_gram5_run24.bind (run row5188Orientation.signs 7 0x6042426140314321423064b93297)) = box5188_14_gram5_run32 := by decide +kernel

private theorem box5188_14_gram5_run : box5188_14_gram4_left.bind (run row5188Orientation.signs 39 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b48576937293429321639132603232619631763172314031962193212130) = box5188_14_gram5_run32 :=
  run_from_eq row5188Orientation.signs 8 31 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b48576937293429321639132603232619631763172314031962193212130 box5188_14_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 23 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b485769372934293216391326032 box5188_14_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 15 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297 box5188_14_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 7 0x6042426140314321423064b93297b476b793769396317631403196219321 box5188_14_gram5_run24_eq (box5188_14_gram5_run32_eq))))

def box5188_14_gram5 : Tree 12 := .close 39 0x6042426140314321423064b93297b476b7937693963176314031962193214321647061302130421064b9b3973297b396b48576937293429321639132603232619631763172314031962193212130
private theorem box5188_14_gram5_checked : box5188_14_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram5_run (by decide +kernel)

private def box5188_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram4_right.bind (run row5188Orientation.signs 5 0x43204210429340312130))).map Grid.toRows)
private def box5188_14_gram6_run0 : Option (Grid 12) := box5188_14_gram6_run0Rows.map Grid.ofRows
private theorem box5188_14_gram6_run0_eq : (box5188_14_gram4_right.bind (run row5188Orientation.signs 5 0x43204210429340312130)) = box5188_14_gram6_run0 := by decide +kernel

private theorem box5188_14_gram6_run : box5188_14_gram4_right.bind (run row5188Orientation.signs 5 0x43204210429340312130) = box5188_14_gram6_run0 :=
  box5188_14_gram6_run0_eq

def box5188_14_gram6 : Tree 12 := .close 5 0x43204210429340312130
private theorem box5188_14_gram6_checked : box5188_14_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram6_run (by decide +kernel)

def box5188_14_gram4 : Tree 12 := .split 11 0x32619173617371637693714364319621932143979132 2 3 (87622460819259) box5188_14_gram5 box5188_14_gram6
private theorem box5188_14_gram4_checked : box5188_14_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram4_run box5188_14_gram4_left_eq box5188_14_gram4_right_eq box5188_14_gram5_checked box5188_14_gram6_checked

private theorem box5188_14_gram7_run : box5188_14_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_14_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_14_gram3_right

private def box5188_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram3_right 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram7_left : Option (Grid 12) := box5188_14_gram7_leftRows.map Grid.ofRows
private theorem box5188_14_gram7_left_eq : splitChild? row5188Orientation.signs box5188_14_gram3_right 0 0 2 3 (87413832829098) false = box5188_14_gram7_left := by decide +kernel

private def box5188_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram3_right 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram7_right : Option (Grid 12) := box5188_14_gram7_rightRows.map Grid.ofRows
private theorem box5188_14_gram7_right_eq : splitChild? row5188Orientation.signs box5188_14_gram3_right 0 0 2 3 (87413832829098) true = box5188_14_gram7_right := by decide +kernel

private def box5188_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram7_left.bind (run row5188Orientation.signs 8 0x2130729390635062326196216130603272302130))).map Grid.toRows)
private def box5188_14_gram8_run0 : Option (Grid 12) := box5188_14_gram8_run0Rows.map Grid.ofRows
private theorem box5188_14_gram8_run0_eq : (box5188_14_gram7_left.bind (run row5188Orientation.signs 8 0x2130729390635062326196216130603272302130)) = box5188_14_gram8_run0 := by decide +kernel

private def box5188_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram8_run0.bind (run row5188Orientation.signs 2 0x21307293))).map Grid.toRows)
private def box5188_14_gram8_run8 : Option (Grid 12) := box5188_14_gram8_run8Rows.map Grid.ofRows
private theorem box5188_14_gram8_run8_eq : (box5188_14_gram8_run0.bind (run row5188Orientation.signs 2 0x21307293)) = box5188_14_gram8_run8 := by decide +kernel

private theorem box5188_14_gram8_run : box5188_14_gram7_left.bind (run row5188Orientation.signs 10 0x2130729390635062326196216130603272302130) = box5188_14_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x2130729390635062326196216130603272302130 box5188_14_gram8_run0_eq (box5188_14_gram8_run8_eq)

private def box5188_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram8_run8 0 0 2 9 (50403822783731) false).map Grid.toRows)
private def box5188_14_gram8_left : Option (Grid 12) := box5188_14_gram8_leftRows.map Grid.ofRows
private theorem box5188_14_gram8_left_eq : splitChild? row5188Orientation.signs box5188_14_gram8_run8 0 0 2 9 (50403822783731) false = box5188_14_gram8_left := by decide +kernel

private def box5188_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram8_run8 0 0 2 9 (50403822783731) true).map Grid.toRows)
private def box5188_14_gram8_right : Option (Grid 12) := box5188_14_gram8_rightRows.map Grid.ofRows
private theorem box5188_14_gram8_right_eq : splitChild? row5188Orientation.signs box5188_14_gram8_run8 0 0 2 9 (50403822783731) true = box5188_14_gram8_right := by decide +kernel

private def box5188_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram8_left.bind (run row5188Orientation.signs 8 0x605260325032326150215120216361525132532053977592519250929032))).map Grid.toRows)
private def box5188_14_gram9_run0 : Option (Grid 12) := box5188_14_gram9_run0Rows.map Grid.ofRows
private theorem box5188_14_gram9_run0_eq : (box5188_14_gram8_left.bind (run row5188Orientation.signs 8 0x605260325032326150215120216361525132532053977592519250929032)) = box5188_14_gram9_run0 := by decide +kernel

private def box5188_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram9_run0.bind (run row5188Orientation.signs 7 0x6052603250323261502151202163))).map Grid.toRows)
private def box5188_14_gram9_run8 : Option (Grid 12) := box5188_14_gram9_run8Rows.map Grid.ofRows
private theorem box5188_14_gram9_run8_eq : (box5188_14_gram9_run0.bind (run row5188Orientation.signs 7 0x6052603250323261502151202163)) = box5188_14_gram9_run8 := by decide +kernel

private theorem box5188_14_gram9_run : box5188_14_gram8_left.bind (run row5188Orientation.signs 15 0x605260325032326150215120216361525132532053977592519250929032) = box5188_14_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x605260325032326150215120216361525132532053977592519250929032 box5188_14_gram9_run0_eq (box5188_14_gram9_run8_eq)

def box5188_14_gram9 : Tree 12 := .close 15 0x605260325032326150215120216361525132532053977592519250929032
private theorem box5188_14_gram9_checked : box5188_14_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram9_run (by decide +kernel)

private def box5188_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_14_gram10_run0 : Option (Grid 12) := box5188_14_gram10_run0Rows.map Grid.ofRows
private theorem box5188_14_gram10_run0_eq : (box5188_14_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_14_gram10_run0 := by decide +kernel

private theorem box5188_14_gram10_run : box5188_14_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_14_gram10_run0 :=
  box5188_14_gram10_run0_eq

def box5188_14_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_14_gram10_checked : box5188_14_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram10_run (by decide +kernel)

def box5188_14_gram8 : Tree 12 := .split 10 0x2130729390635062326196216130603272302130 2 9 (50403822783731) box5188_14_gram9 box5188_14_gram10
private theorem box5188_14_gram8_checked : box5188_14_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram8_run box5188_14_gram8_left_eq box5188_14_gram8_right_eq box5188_14_gram9_checked box5188_14_gram10_checked

private def box5188_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram7_right.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230213051203210729371437192519250629132613260327261643140314321402172302130421032107693429396212130))).map Grid.toRows)
private def box5188_14_gram11_run0 : Option (Grid 12) := box5188_14_gram11_run0Rows.map Grid.ofRows
private theorem box5188_14_gram11_run0_eq : (box5188_14_gram7_right.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230213051203210729371437192519250629132613260327261643140314321402172302130421032107693429396212130)) = box5188_14_gram11_run0 := by decide +kernel

private def box5188_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run0.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132603240319621752165214321643042302130512032107293714371925192506291326132603272616431403143214021))).map Grid.toRows)
private def box5188_14_gram11_run8 : Option (Grid 12) := box5188_14_gram11_run8Rows.map Grid.ofRows
private theorem box5188_14_gram11_run8_eq : (box5188_14_gram11_run0.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132603240319621752165214321643042302130512032107293714371925192506291326132603272616431403143214021)) = box5188_14_gram11_run8 := by decide +kernel

private def box5188_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run8.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b2655192536250629142913261326032403196217521652143216430423021305120321072937143719251925062))).map Grid.toRows)
private def box5188_14_gram11_run16 : Option (Grid 12) := box5188_14_gram11_run16Rows.map Grid.ofRows
private theorem box5188_14_gram11_run16_eq : (box5188_14_gram11_run8.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b2655192536250629142913261326032403196217521652143216430423021305120321072937143719251925062)) = box5188_14_gram11_run16 := by decide +kernel

private def box5188_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run16.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230))).map Grid.toRows)
private def box5188_14_gram11_run24 : Option (Grid 12) := box5188_14_gram11_run24Rows.map Grid.ofRows
private theorem box5188_14_gram11_run24_eq : (box5188_14_gram11_run16.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230)) = box5188_14_gram11_run24 := by decide +kernel

private def box5188_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run24.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132))).map Grid.toRows)
private def box5188_14_gram11_run32 : Option (Grid 12) := box5188_14_gram11_run32Rows.map Grid.ofRows
private theorem box5188_14_gram11_run32_eq : (box5188_14_gram11_run24.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132)) = box5188_14_gram11_run32 := by decide +kernel

private def box5188_14_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run32.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397))).map Grid.toRows)
private def box5188_14_gram11_run40 : Option (Grid 12) := box5188_14_gram11_run40Rows.map Grid.ofRows
private theorem box5188_14_gram11_run40_eq : (box5188_14_gram11_run32.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397)) = box5188_14_gram11_run40 := by decide +kernel

private def box5188_14_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run40.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b152914291326132513260324031))).map Grid.toRows)
private def box5188_14_gram11_run48 : Option (Grid 12) := box5188_14_gram11_run48Rows.map Grid.ofRows
private theorem box5188_14_gram11_run48_eq : (box5188_14_gram11_run40.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b152914291326132513260324031)) = box5188_14_gram11_run48 := by decide +kernel

private def box5188_14_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run48.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b4537543504354925362))).map Grid.toRows)
private def box5188_14_gram11_run56 : Option (Grid 12) := box5188_14_gram11_run56Rows.map Grid.ofRows
private theorem box5188_14_gram11_run56_eq : (box5188_14_gram11_run48.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b4537543504354925362)) = box5188_14_gram11_run56 := by decide +kernel

private def box5188_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run56.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b9))).map Grid.toRows)
private def box5188_14_gram11_run64 : Option (Grid 12) := box5188_14_gram11_run64Rows.map Grid.ofRows
private theorem box5188_14_gram11_run64_eq : (box5188_14_gram11_run56.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b9)) = box5188_14_gram11_run64 := by decide +kernel

private def box5188_14_gram11_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run64.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421))).map Grid.toRows)
private def box5188_14_gram11_run72 : Option (Grid 12) := box5188_14_gram11_run72Rows.map Grid.ofRows
private theorem box5188_14_gram11_run72_eq : (box5188_14_gram11_run64.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421)) = box5188_14_gram11_run72 := by decide +kernel

private def box5188_14_gram11_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run72.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b432))).map Grid.toRows)
private def box5188_14_gram11_run80 : Option (Grid 12) := box5188_14_gram11_run80Rows.map Grid.ofRows
private theorem box5188_14_gram11_run80_eq : (box5188_14_gram11_run72.bind (run row5188Orientation.signs 8 0x30b6b365b065b094906390436043b462b062506240626052b3429342b432)) = box5188_14_gram11_run80 := by decide +kernel

private def box5188_14_gram11_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram11_run80.bind (run row5188Orientation.signs 7 0x30b6b365b065b094906390436043))).map Grid.toRows)
private def box5188_14_gram11_run88 : Option (Grid 12) := box5188_14_gram11_run88Rows.map Grid.ofRows
private theorem box5188_14_gram11_run88_eq : (box5188_14_gram11_run80.bind (run row5188Orientation.signs 7 0x30b6b365b065b094906390436043)) = box5188_14_gram11_run88 := by decide +kernel

private theorem box5188_14_gram11_run : box5188_14_gram7_right.bind (run row5188Orientation.signs 95 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230213051203210729371437192519250629132613260327261643140314321402172302130421032107693429396212130) = box5188_14_gram11_run88 :=
  run_from_eq row5188Orientation.signs 8 87 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230213051203210729371437192519250629132613260327261643140314321402172302130421032107693429396212130 box5188_14_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 79 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132603240319621752165214321643042302130512032107293714371925192506291326132603272616431403143214021 box5188_14_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 71 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b2655192536250629142913261326032403196217521652143216430423021305120321072937143719251925062 box5188_14_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 63 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230 box5188_14_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 55 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b265519253625062914291326132 box5188_14_gram11_run32_eq (run_from_eq row5188Orientation.signs 8 47 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397 box5188_14_gram11_run40_eq (run_from_eq row5188Orientation.signs 8 39 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b152914291326132513260324031 box5188_14_gram11_run48_eq (run_from_eq row5188Orientation.signs 8 31 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b4537543504354925362 box5188_14_gram11_run56_eq (run_from_eq row5188Orientation.signs 8 23 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b9 box5188_14_gram11_run64_eq (run_from_eq row5188Orientation.signs 8 15 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421 box5188_14_gram11_run72_eq (run_from_eq row5188Orientation.signs 8 7 0x30b6b365b065b094906390436043b462b062506240626052b3429342b432 box5188_14_gram11_run80_eq (box5188_14_gram11_run88_eq)))))))))))

def box5188_14_gram11 : Tree 12 := .close 95 0x30b6b365b065b094906390436043b462b062506240626052b3429342b4325032b2614261b2514031962165216421b32143214230213053205120321064b95397b396b194b45375435043549253625062b15291429132613251326032403196216521432142302130512032105397b396b26551925362506291429132613260324031962175216521432164304230213051203210729371437192519250629132613260327261643140314321402172302130421032107693429396212130
private theorem box5188_14_gram11_checked : box5188_14_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram11_run (by decide +kernel)

def box5188_14_gram7 : Tree 12 := .split 0 0x0 2 3 (87413832829098) box5188_14_gram8 box5188_14_gram11
private theorem box5188_14_gram7_checked : box5188_14_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram7_run box5188_14_gram7_left_eq box5188_14_gram7_right_eq box5188_14_gram8_checked box5188_14_gram11_checked

def box5188_14_gram3 : Tree 12 := .split 2 0x72959132 3 9 (-147504973805548) box5188_14_gram4 box5188_14_gram7
private theorem box5188_14_gram3_checked : box5188_14_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram3_run box5188_14_gram3_left_eq box5188_14_gram3_right_eq box5188_14_gram4_checked box5188_14_gram7_checked

private def box5188_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram2_right.bind (run row5188Orientation.signs 2 0x72954293))).map Grid.toRows)
private def box5188_14_gram12_run0 : Option (Grid 12) := box5188_14_gram12_run0Rows.map Grid.ofRows
private theorem box5188_14_gram12_run0_eq : (box5188_14_gram2_right.bind (run row5188Orientation.signs 2 0x72954293)) = box5188_14_gram12_run0 := by decide +kernel

private theorem box5188_14_gram12_run : box5188_14_gram2_right.bind (run row5188Orientation.signs 2 0x72954293) = box5188_14_gram12_run0 :=
  box5188_14_gram12_run0_eq

private def box5188_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram12_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5188_14_gram12_left : Option (Grid 12) := box5188_14_gram12_leftRows.map Grid.ofRows
private theorem box5188_14_gram12_left_eq : splitChild? row5188Orientation.signs box5188_14_gram12_run0 0 0 2 3 (87413832829098) false = box5188_14_gram12_left := by decide +kernel

private def box5188_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_14_gram12_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5188_14_gram12_right : Option (Grid 12) := box5188_14_gram12_rightRows.map Grid.ofRows
private theorem box5188_14_gram12_right_eq : splitChild? row5188Orientation.signs box5188_14_gram12_run0 0 0 2 3 (87413832829098) true = box5188_14_gram12_right := by decide +kernel

private def box5188_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram12_left.bind (run row5188Orientation.signs 8 0x329772957293927372439342432142302130421032977243403193214321421042932163326140319321432172302130))).map Grid.toRows)
private def box5188_14_gram13_run0 : Option (Grid 12) := box5188_14_gram13_run0Rows.map Grid.ofRows
private theorem box5188_14_gram13_run0_eq : (box5188_14_gram12_left.bind (run row5188Orientation.signs 8 0x329772957293927372439342432142302130421032977243403193214321421042932163326140319321432172302130)) = box5188_14_gram13_run0 := by decide +kernel

private def box5188_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram13_run0.bind (run row5188Orientation.signs 8 0x3297729572939273724393424321423021304210329772434031932143214210))).map Grid.toRows)
private def box5188_14_gram13_run8 : Option (Grid 12) := box5188_14_gram13_run8Rows.map Grid.ofRows
private theorem box5188_14_gram13_run8_eq : (box5188_14_gram13_run0.bind (run row5188Orientation.signs 8 0x3297729572939273724393424321423021304210329772434031932143214210)) = box5188_14_gram13_run8 := by decide +kernel

private def box5188_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram13_run8.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230))).map Grid.toRows)
private def box5188_14_gram13_run16 : Option (Grid 12) := box5188_14_gram13_run16Rows.map Grid.ofRows
private theorem box5188_14_gram13_run16_eq : (box5188_14_gram13_run8.bind (run row5188Orientation.signs 8 0x32977295729392737243934243214230)) = box5188_14_gram13_run16 := by decide +kernel

private theorem box5188_14_gram13_run : box5188_14_gram12_left.bind (run row5188Orientation.signs 24 0x329772957293927372439342432142302130421032977243403193214321421042932163326140319321432172302130) = box5188_14_gram13_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x329772957293927372439342432142302130421032977243403193214321421042932163326140319321432172302130 box5188_14_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x3297729572939273724393424321423021304210329772434031932143214210 box5188_14_gram13_run8_eq (box5188_14_gram13_run16_eq))

def box5188_14_gram13 : Tree 12 := .close 24 0x329772957293927372439342432142302130421032977243403193214321421042932163326140319321432172302130
private theorem box5188_14_gram13_checked : box5188_14_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_14_gram13_run (by decide +kernel)

private def box5188_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_14_gram12_right.bind (run row5188Orientation.signs 6 0x324121303210429393212130))).map Grid.toRows)
private def box5188_14_gram14_run0 : Option (Grid 12) := box5188_14_gram14_run0Rows.map Grid.ofRows
private theorem box5188_14_gram14_run0_eq : (box5188_14_gram12_right.bind (run row5188Orientation.signs 6 0x324121303210429393212130)) = box5188_14_gram14_run0 := by decide +kernel

private theorem box5188_14_gram14_run : box5188_14_gram12_right.bind (run row5188Orientation.signs 6 0x324121303210429393212130) = box5188_14_gram14_run0 :=
  box5188_14_gram14_run0_eq

def box5188_14_gram14 : Tree 12 := .close 6 0x324121303210429393212130
private theorem box5188_14_gram14_checked : box5188_14_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_14_gram14_run (by decide +kernel)

def box5188_14_gram12 : Tree 12 := .split 2 0x72954293 2 3 (87413832829098) box5188_14_gram13 box5188_14_gram14
private theorem box5188_14_gram12_checked : box5188_14_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_14_gram12_run box5188_14_gram12_left_eq box5188_14_gram12_right_eq box5188_14_gram13_checked box5188_14_gram14_checked

def box5188_14_gram2 : Tree 12 := .split 0 0x0 2 9 (72029283308753) box5188_14_gram3 box5188_14_gram12
theorem box5188_14_gram2_checked : box5188_14_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_14_gram2_run box5188_14_gram2_left_eq box5188_14_gram2_right_eq box5188_14_gram3_checked box5188_14_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
