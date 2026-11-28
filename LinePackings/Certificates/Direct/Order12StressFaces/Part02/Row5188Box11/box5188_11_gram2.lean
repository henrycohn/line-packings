module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

/-! # Gram checks for row 5188 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_11_gram2_run : box5188_11_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_11_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_11_gram1_left

private def box5188_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram1_left 0 0 2 9 (70274246969371) false).map Grid.toRows)
private def box5188_11_gram2_left : Option (Grid 12) := box5188_11_gram2_leftRows.map Grid.ofRows
private theorem box5188_11_gram2_left_eq : splitChild? row5188Orientation.signs box5188_11_gram1_left 0 0 2 9 (70274246969371) false = box5188_11_gram2_left := by decide +kernel

private def box5188_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram1_left 0 0 2 9 (70274246969371) true).map Grid.toRows)
private def box5188_11_gram2_right : Option (Grid 12) := box5188_11_gram2_rightRows.map Grid.ofRows
private theorem box5188_11_gram2_right_eq : splitChild? row5188Orientation.signs box5188_11_gram1_left 0 0 2 9 (70274246969371) true = box5188_11_gram2_right := by decide +kernel

private def box5188_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_11_gram3_run0 : Option (Grid 12) := box5188_11_gram3_run0Rows.map Grid.ofRows
private theorem box5188_11_gram3_run0_eq : (box5188_11_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_11_gram3_run0 := by decide +kernel

private theorem box5188_11_gram3_run : box5188_11_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_11_gram3_run0 :=
  box5188_11_gram3_run0_eq

private def box5188_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram3_run0 0 0 3 9 (-149122847856012) false).map Grid.toRows)
private def box5188_11_gram3_left : Option (Grid 12) := box5188_11_gram3_leftRows.map Grid.ofRows
private theorem box5188_11_gram3_left_eq : splitChild? row5188Orientation.signs box5188_11_gram3_run0 0 0 3 9 (-149122847856012) false = box5188_11_gram3_left := by decide +kernel

private def box5188_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram3_run0 0 0 3 9 (-149122847856012) true).map Grid.toRows)
private def box5188_11_gram3_right : Option (Grid 12) := box5188_11_gram3_rightRows.map Grid.ofRows
private theorem box5188_11_gram3_right_eq : splitChild? row5188Orientation.signs box5188_11_gram3_run0 0 0 3 9 (-149122847856012) true = box5188_11_gram3_right := by decide +kernel

private def box5188_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram3_left.bind (run row5188Orientation.signs 8 0x326121303210917361737163326121303261769342937143643140319621932143979132))).map Grid.toRows)
private def box5188_11_gram4_run0 : Option (Grid 12) := box5188_11_gram4_run0Rows.map Grid.ofRows
private theorem box5188_11_gram4_run0_eq : (box5188_11_gram3_left.bind (run row5188Orientation.signs 8 0x326121303210917361737163326121303261769342937143643140319621932143979132)) = box5188_11_gram4_run0 := by decide +kernel

private def box5188_11_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram4_run0.bind (run row5188Orientation.signs 8 0x3261213032109173617371633261213032617693))).map Grid.toRows)
private def box5188_11_gram4_run8 : Option (Grid 12) := box5188_11_gram4_run8Rows.map Grid.ofRows
private theorem box5188_11_gram4_run8_eq : (box5188_11_gram4_run0.bind (run row5188Orientation.signs 8 0x3261213032109173617371633261213032617693)) = box5188_11_gram4_run8 := by decide +kernel

private def box5188_11_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram4_run8.bind (run row5188Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5188_11_gram4_run16 : Option (Grid 12) := box5188_11_gram4_run16Rows.map Grid.ofRows
private theorem box5188_11_gram4_run16_eq : (box5188_11_gram4_run8.bind (run row5188Orientation.signs 2 0x32612130)) = box5188_11_gram4_run16 := by decide +kernel

private theorem box5188_11_gram4_run : box5188_11_gram3_left.bind (run row5188Orientation.signs 18 0x326121303210917361737163326121303261769342937143643140319621932143979132) = box5188_11_gram4_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x326121303210917361737163326121303261769342937143643140319621932143979132 box5188_11_gram4_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x3261213032109173617371633261213032617693 box5188_11_gram4_run8_eq (box5188_11_gram4_run16_eq))

private def box5188_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram4_run16 0 0 2 3 (85205011024016) false).map Grid.toRows)
private def box5188_11_gram4_left : Option (Grid 12) := box5188_11_gram4_leftRows.map Grid.ofRows
private theorem box5188_11_gram4_left_eq : splitChild? row5188Orientation.signs box5188_11_gram4_run16 0 0 2 3 (85205011024016) false = box5188_11_gram4_left := by decide +kernel

private def box5188_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram4_run16 0 0 2 3 (85205011024016) true).map Grid.toRows)
private def box5188_11_gram4_right : Option (Grid 12) := box5188_11_gram4_rightRows.map Grid.ofRows
private theorem box5188_11_gram4_right_eq : splitChild? row5188Orientation.signs box5188_11_gram4_run16 0 0 2 3 (85205011024016) true = box5188_11_gram4_right := by decide +kernel

private def box5188_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram4_left.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b396769372934293216371437192913260323261963176317231403196219321432121304210))).map Grid.toRows)
private def box5188_11_gram5_run0 : Option (Grid 12) := box5188_11_gram5_run0Rows.map Grid.ofRows
private theorem box5188_11_gram5_run0_eq : (box5188_11_gram4_left.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b396769372934293216371437192913260323261963176317231403196219321432121304210)) = box5188_11_gram5_run0 := by decide +kernel

private def box5188_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram5_run0.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b3967693729342932163714371929132603232619631))).map Grid.toRows)
private def box5188_11_gram5_run8 : Option (Grid 12) := box5188_11_gram5_run8Rows.map Grid.ofRows
private theorem box5188_11_gram5_run8_eq : (box5188_11_gram5_run0.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b3967693729342932163714371929132603232619631)) = box5188_11_gram5_run8 := by decide +kernel

private def box5188_11_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram5_run8.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b39676937293))).map Grid.toRows)
private def box5188_11_gram5_run16 : Option (Grid 12) := box5188_11_gram5_run16Rows.map Grid.ofRows
private theorem box5188_11_gram5_run16_eq : (box5188_11_gram5_run8.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b39676937293)) = box5188_11_gram5_run16 := by decide +kernel

private def box5188_11_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram5_run16.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130))).map Grid.toRows)
private def box5188_11_gram5_run24 : Option (Grid 12) := box5188_11_gram5_run24Rows.map Grid.ofRows
private theorem box5188_11_gram5_run24_eq : (box5188_11_gram5_run16.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130)) = box5188_11_gram5_run24 := by decide +kernel

private def box5188_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram5_run24.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b793769354939631))).map Grid.toRows)
private def box5188_11_gram5_run32 : Option (Grid 12) := box5188_11_gram5_run32Rows.map Grid.ofRows
private theorem box5188_11_gram5_run32_eq : (box5188_11_gram5_run24.bind (run row5188Orientation.signs 8 0x6042426140314321423064b93297b476b485b793769354939631)) = box5188_11_gram5_run32 := by decide +kernel

private def box5188_11_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram5_run32.bind (run row5188Orientation.signs 5 0x60424261403143214230))).map Grid.toRows)
private def box5188_11_gram5_run40 : Option (Grid 12) := box5188_11_gram5_run40Rows.map Grid.ofRows
private theorem box5188_11_gram5_run40_eq : (box5188_11_gram5_run32.bind (run row5188Orientation.signs 5 0x60424261403143214230)) = box5188_11_gram5_run40 := by decide +kernel

private theorem box5188_11_gram5_run : box5188_11_gram4_left.bind (run row5188Orientation.signs 45 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b396769372934293216371437192913260323261963176317231403196219321432121304210) = box5188_11_gram5_run40 :=
  run_from_eq row5188Orientation.signs 8 37 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b396769372934293216371437192913260323261963176317231403196219321432121304210 box5188_11_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 29 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b3967693729342932163714371929132603232619631 box5188_11_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 21 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b39676937293 box5188_11_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 13 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130 box5188_11_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 5 0x6042426140314321423064b93297b476b485b793769354939631 box5188_11_gram5_run32_eq (box5188_11_gram5_run40_eq)))))

def box5188_11_gram5 : Tree 12 := .close 45 0x6042426140314321423064b93297b476b485b79376935493963176314031962193214321647061302130421064b9b39753973297b396769372934293216371437192913260323261963176317231403196219321432121304210
private theorem box5188_11_gram5_checked : box5188_11_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram5_run (by decide +kernel)

private def box5188_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293))).map Grid.toRows)
private def box5188_11_gram6_run0 : Option (Grid 12) := box5188_11_gram6_run0Rows.map Grid.ofRows
private theorem box5188_11_gram6_run0_eq : (box5188_11_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293)) = box5188_11_gram6_run0 := by decide +kernel

private theorem box5188_11_gram6_run : box5188_11_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293) = box5188_11_gram6_run0 :=
  box5188_11_gram6_run0_eq

def box5188_11_gram6 : Tree 12 := .close 3 0x324121304293
private theorem box5188_11_gram6_checked : box5188_11_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram6_run (by decide +kernel)

def box5188_11_gram4 : Tree 12 := .split 18 0x326121303210917361737163326121303261769342937143643140319621932143979132 2 3 (85205011024016) box5188_11_gram5 box5188_11_gram6
private theorem box5188_11_gram4_checked : box5188_11_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram4_run box5188_11_gram4_left_eq box5188_11_gram4_right_eq box5188_11_gram5_checked box5188_11_gram6_checked

private theorem box5188_11_gram7_run : box5188_11_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_11_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_11_gram3_right

private def box5188_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram3_right 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram7_left : Option (Grid 12) := box5188_11_gram7_leftRows.map Grid.ofRows
private theorem box5188_11_gram7_left_eq : splitChild? row5188Orientation.signs box5188_11_gram3_right 0 0 2 3 (85062988375065) false = box5188_11_gram7_left := by decide +kernel

private def box5188_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram3_right 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram7_right : Option (Grid 12) := box5188_11_gram7_rightRows.map Grid.ofRows
private theorem box5188_11_gram7_right_eq : splitChild? row5188Orientation.signs box5188_11_gram3_right 0 0 2 3 (85062988375065) true = box5188_11_gram7_right := by decide +kernel

private def box5188_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram7_left.bind (run row5188Orientation.signs 8 0x5362652151207293519250626032326172302130))).map Grid.toRows)
private def box5188_11_gram8_run0 : Option (Grid 12) := box5188_11_gram8_run0Rows.map Grid.ofRows
private theorem box5188_11_gram8_run0_eq : (box5188_11_gram7_left.bind (run row5188Orientation.signs 8 0x5362652151207293519250626032326172302130)) = box5188_11_gram8_run0 := by decide +kernel

private def box5188_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram8_run0.bind (run row5188Orientation.signs 2 0x53626521))).map Grid.toRows)
private def box5188_11_gram8_run8 : Option (Grid 12) := box5188_11_gram8_run8Rows.map Grid.ofRows
private theorem box5188_11_gram8_run8_eq : (box5188_11_gram8_run0.bind (run row5188Orientation.signs 2 0x53626521)) = box5188_11_gram8_run8 := by decide +kernel

private theorem box5188_11_gram8_run : box5188_11_gram7_left.bind (run row5188Orientation.signs 10 0x5362652151207293519250626032326172302130) = box5188_11_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 2 0x5362652151207293519250626032326172302130 box5188_11_gram8_run0_eq (box5188_11_gram8_run8_eq)

private def box5188_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram8_run8 0 0 2 9 (47885108687234) false).map Grid.toRows)
private def box5188_11_gram8_left : Option (Grid 12) := box5188_11_gram8_leftRows.map Grid.ofRows
private theorem box5188_11_gram8_left_eq : splitChild? row5188Orientation.signs box5188_11_gram8_run8 0 0 2 9 (47885108687234) false = box5188_11_gram8_left := by decide +kernel

private def box5188_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram8_run8 0 0 2 9 (47885108687234) true).map Grid.toRows)
private def box5188_11_gram8_right : Option (Grid 12) := box5188_11_gram8_rightRows.map Grid.ofRows
private theorem box5188_11_gram8_right_eq : splitChild? row5188Orientation.signs box5188_11_gram8_run8 0 0 2 9 (47885108687234) true = box5188_11_gram8_right := by decide +kernel

private def box5188_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram8_left.bind (run row5188Orientation.signs 8 0x216361525132213053973297729575925192))).map Grid.toRows)
private def box5188_11_gram9_run0 : Option (Grid 12) := box5188_11_gram9_run0Rows.map Grid.ofRows
private theorem box5188_11_gram9_run0_eq : (box5188_11_gram8_left.bind (run row5188Orientation.signs 8 0x216361525132213053973297729575925192)) = box5188_11_gram9_run0 := by decide +kernel

private def box5188_11_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram9_run0.bind (run row5188Orientation.signs 1 0x2163))).map Grid.toRows)
private def box5188_11_gram9_run8 : Option (Grid 12) := box5188_11_gram9_run8Rows.map Grid.ofRows
private theorem box5188_11_gram9_run8_eq : (box5188_11_gram9_run0.bind (run row5188Orientation.signs 1 0x2163)) = box5188_11_gram9_run8 := by decide +kernel

private theorem box5188_11_gram9_run : box5188_11_gram8_left.bind (run row5188Orientation.signs 9 0x216361525132213053973297729575925192) = box5188_11_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x216361525132213053973297729575925192 box5188_11_gram9_run0_eq (box5188_11_gram9_run8_eq)

def box5188_11_gram9 : Tree 12 := .close 9 0x216361525132213053973297729575925192
private theorem box5188_11_gram9_checked : box5188_11_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram9_run (by decide +kernel)

private def box5188_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_11_gram10_run0 : Option (Grid 12) := box5188_11_gram10_run0Rows.map Grid.ofRows
private theorem box5188_11_gram10_run0_eq : (box5188_11_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_11_gram10_run0 := by decide +kernel

private theorem box5188_11_gram10_run : box5188_11_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_11_gram10_run0 :=
  box5188_11_gram10_run0_eq

def box5188_11_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_11_gram10_checked : box5188_11_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram10_run (by decide +kernel)

def box5188_11_gram8 : Tree 12 := .split 10 0x5362652151207293519250626032326172302130 2 9 (47885108687234) box5188_11_gram9 box5188_11_gram10
private theorem box5188_11_gram8_checked : box5188_11_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram8_run box5188_11_gram8_left_eq box5188_11_gram8_right_eq box5188_11_gram9_checked box5188_11_gram10_checked

private def box5188_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram7_right.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521652143214230213051203210729371437192519250629132603272614031432140217230213042103210769342932130))).map Grid.toRows)
private def box5188_11_gram11_run0 : Option (Grid 12) := box5188_11_gram11_run0Rows.map Grid.ofRows
private theorem box5188_11_gram11_run0_eq : (box5188_11_gram7_right.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521652143214230213051203210729371437192519250629132603272614031432140217230213042103210769342932130)) = box5188_11_gram11_run0 := by decide +kernel

private def box5188_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run0.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396536250629142913260324031962175216521432142302130512032107293714371925192506291326032726140314321))).map Grid.toRows)
private def box5188_11_gram11_run8 : Option (Grid 12) := box5188_11_gram11_run8Rows.map Grid.ofRows
private theorem box5188_11_gram11_run8_eq : (box5188_11_gram11_run0.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396536250629142913260324031962175216521432142302130512032107293714371925192506291326032726140314321)) = box5188_11_gram11_run8 := by decide +kernel

private def box5188_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run8.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b3965362506291429132603240319621752165214321423021305120321072937143))).map Grid.toRows)
private def box5188_11_gram11_run16 : Option (Grid 12) := box5188_11_gram11_run16Rows.map Grid.ofRows
private theorem box5188_11_gram11_run16_eq : (box5188_11_gram11_run8.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b3965362506291429132603240319621752165214321423021305120321072937143)) = box5188_11_gram11_run16 := by decide +kernel

private def box5188_11_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run16.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521))).map Grid.toRows)
private def box5188_11_gram11_run24 : Option (Grid 12) := box5188_11_gram11_run24Rows.map Grid.ofRows
private theorem box5188_11_gram11_run24_eq : (box5188_11_gram11_run16.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521)) = box5188_11_gram11_run24 := by decide +kernel

private def box5188_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run24.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396))).map Grid.toRows)
private def box5188_11_gram11_run32 : Option (Grid 12) := box5188_11_gram11_run32Rows.map Grid.ofRows
private theorem box5188_11_gram11_run32_eq : (box5188_11_gram11_run24.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396)) = box5188_11_gram11_run32 := by decide +kernel

private def box5188_11_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run32.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b152615291426532913261325132))).map Grid.toRows)
private def box5188_11_gram11_run40 : Option (Grid 12) := box5188_11_gram11_run40Rows.map Grid.ofRows
private theorem box5188_11_gram11_run40_eq : (box5188_11_gram11_run32.bind (run row5188Orientation.signs 8 0x91b6b165b194b45354925362b152615291426532913261325132)) = box5188_11_gram11_run40 := by decide +kernel

private def box5188_11_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram11_run40.bind (run row5188Orientation.signs 5 0x91b6b165b194b4535492))).map Grid.toRows)
private def box5188_11_gram11_run48 : Option (Grid 12) := box5188_11_gram11_run48Rows.map Grid.ofRows
private theorem box5188_11_gram11_run48_eq : (box5188_11_gram11_run40.bind (run row5188Orientation.signs 5 0x91b6b165b194b4535492)) = box5188_11_gram11_run48 := by decide +kernel

private theorem box5188_11_gram11_run : box5188_11_gram7_right.bind (run row5188Orientation.signs 53 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521652143214230213051203210729371437192519250629132603272614031432140217230213042103210769342932130) = box5188_11_gram11_run48 :=
  run_from_eq row5188Orientation.signs 8 45 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521652143214230213051203210729371437192519250629132603272614031432140217230213042103210769342932130 box5188_11_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 37 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396536250629142913260324031962175216521432142302130512032107293714371925192506291326032726140314321 box5188_11_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 29 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b3965362506291429132603240319621752165214321423021305120321072937143 box5188_11_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 21 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521 box5188_11_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 13 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b396 box5188_11_gram11_run32_eq (run_from_eq row5188Orientation.signs 8 5 0x91b6b165b194b45354925362b152615291426532913261325132 box5188_11_gram11_run40_eq (box5188_11_gram11_run48_eq))))))

def box5188_11_gram11 : Tree 12 := .close 53 0x91b6b165b194b45354925362b1526152914265329132613251329621432142302130512032105397b39653625062914291326032403196217521652143214230213051203210729371437192519250629132603272614031432140217230213042103210769342932130
private theorem box5188_11_gram11_checked : box5188_11_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram11_run (by decide +kernel)

def box5188_11_gram7 : Tree 12 := .split 0 0x0 2 3 (85062988375065) box5188_11_gram8 box5188_11_gram11
private theorem box5188_11_gram7_checked : box5188_11_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram7_run box5188_11_gram7_left_eq box5188_11_gram7_right_eq box5188_11_gram8_checked box5188_11_gram11_checked

def box5188_11_gram3 : Tree 12 := .split 1 0x7295 3 9 (-149122847856012) box5188_11_gram4 box5188_11_gram7
private theorem box5188_11_gram3_checked : box5188_11_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram3_run box5188_11_gram3_left_eq box5188_11_gram3_right_eq box5188_11_gram4_checked box5188_11_gram7_checked

private def box5188_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321))).map Grid.toRows)
private def box5188_11_gram12_run0 : Option (Grid 12) := box5188_11_gram12_run0Rows.map Grid.ofRows
private theorem box5188_11_gram12_run0_eq : (box5188_11_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321)) = box5188_11_gram12_run0 := by decide +kernel

private theorem box5188_11_gram12_run : box5188_11_gram2_right.bind (run row5188Orientation.signs 4 0x7295429391329321) = box5188_11_gram12_run0 :=
  box5188_11_gram12_run0_eq

private def box5188_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram12_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram12_left : Option (Grid 12) := box5188_11_gram12_leftRows.map Grid.ofRows
private theorem box5188_11_gram12_left_eq : splitChild? row5188Orientation.signs box5188_11_gram12_run0 0 0 2 3 (85062988375065) false = box5188_11_gram12_left := by decide +kernel

private def box5188_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram12_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram12_right : Option (Grid 12) := box5188_11_gram12_rightRows.map Grid.ofRows
private theorem box5188_11_gram12_right_eq : splitChild? row5188Orientation.signs box5188_11_gram12_run0 0 0 2 3 (85062988375065) true = box5188_11_gram12_right := by decide +kernel

private def box5188_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram12_left.bind (run row5188Orientation.signs 8 0x9273924372439342432142302130329772957293429392737243403193214321427021303297429372439132726132614031762193214321613042107693429321636032326140319621932143212130))).map Grid.toRows)
private def box5188_11_gram13_run0 : Option (Grid 12) := box5188_11_gram13_run0Rows.map Grid.ofRows
private theorem box5188_11_gram13_run0_eq : (box5188_11_gram12_left.bind (run row5188Orientation.signs 8 0x9273924372439342432142302130329772957293429392737243403193214321427021303297429372439132726132614031762193214321613042107693429321636032326140319621932143212130)) = box5188_11_gram13_run0 := by decide +kernel

private def box5188_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram13_run0.bind (run row5188Orientation.signs 8 0x92739243724393424321423021303297729572934293927372434031932143214270213032974293724391327261326140317621932143216130421076934293))).map Grid.toRows)
private def box5188_11_gram13_run8 : Option (Grid 12) := box5188_11_gram13_run8Rows.map Grid.ofRows
private theorem box5188_11_gram13_run8_eq : (box5188_11_gram13_run0.bind (run row5188Orientation.signs 8 0x92739243724393424321423021303297729572934293927372434031932143214270213032974293724391327261326140317621932143216130421076934293)) = box5188_11_gram13_run8 := by decide +kernel

private def box5188_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram13_run8.bind (run row5188Orientation.signs 8 0x927392437243934243214230213032977295729342939273724340319321432142702130329742937243913272613261))).map Grid.toRows)
private def box5188_11_gram13_run16 : Option (Grid 12) := box5188_11_gram13_run16Rows.map Grid.ofRows
private theorem box5188_11_gram13_run16_eq : (box5188_11_gram13_run8.bind (run row5188Orientation.signs 8 0x927392437243934243214230213032977295729342939273724340319321432142702130329742937243913272613261)) = box5188_11_gram13_run16 := by decide +kernel

private def box5188_11_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram13_run16.bind (run row5188Orientation.signs 8 0x9273924372439342432142302130329772957293429392737243403193214321))).map Grid.toRows)
private def box5188_11_gram13_run24 : Option (Grid 12) := box5188_11_gram13_run24Rows.map Grid.ofRows
private theorem box5188_11_gram13_run24_eq : (box5188_11_gram13_run16.bind (run row5188Orientation.signs 8 0x9273924372439342432142302130329772957293429392737243403193214321)) = box5188_11_gram13_run24 := by decide +kernel

private def box5188_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram13_run24.bind (run row5188Orientation.signs 8 0x92739243724393424321423021303297))).map Grid.toRows)
private def box5188_11_gram13_run32 : Option (Grid 12) := box5188_11_gram13_run32Rows.map Grid.ofRows
private theorem box5188_11_gram13_run32_eq : (box5188_11_gram13_run24.bind (run row5188Orientation.signs 8 0x92739243724393424321423021303297)) = box5188_11_gram13_run32 := by decide +kernel

private theorem box5188_11_gram13_run : box5188_11_gram12_left.bind (run row5188Orientation.signs 40 0x9273924372439342432142302130329772957293429392737243403193214321427021303297429372439132726132614031762193214321613042107693429321636032326140319621932143212130) = box5188_11_gram13_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x9273924372439342432142302130329772957293429392737243403193214321427021303297429372439132726132614031762193214321613042107693429321636032326140319621932143212130 box5188_11_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x92739243724393424321423021303297729572934293927372434031932143214270213032974293724391327261326140317621932143216130421076934293 box5188_11_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x927392437243934243214230213032977295729342939273724340319321432142702130329742937243913272613261 box5188_11_gram13_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x9273924372439342432142302130329772957293429392737243403193214321 box5188_11_gram13_run24_eq (box5188_11_gram13_run32_eq))))

def box5188_11_gram13 : Tree 12 := .close 40 0x9273924372439342432142302130329772957293429392737243403193214321427021303297429372439132726132614031762193214321613042107693429321636032326140319621932143212130
private theorem box5188_11_gram13_checked : box5188_11_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram13_run (by decide +kernel)

private def box5188_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram12_right.bind (run row5188Orientation.signs 8 0x329772957293927372633241762193212130321076934293962193212130))).map Grid.toRows)
private def box5188_11_gram14_run0 : Option (Grid 12) := box5188_11_gram14_run0Rows.map Grid.ofRows
private theorem box5188_11_gram14_run0_eq : (box5188_11_gram12_right.bind (run row5188Orientation.signs 8 0x329772957293927372633241762193212130321076934293962193212130)) = box5188_11_gram14_run0 := by decide +kernel

private def box5188_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram14_run0.bind (run row5188Orientation.signs 7 0x3297729572939273726332417621))).map Grid.toRows)
private def box5188_11_gram14_run8 : Option (Grid 12) := box5188_11_gram14_run8Rows.map Grid.ofRows
private theorem box5188_11_gram14_run8_eq : (box5188_11_gram14_run0.bind (run row5188Orientation.signs 7 0x3297729572939273726332417621)) = box5188_11_gram14_run8 := by decide +kernel

private theorem box5188_11_gram14_run : box5188_11_gram12_right.bind (run row5188Orientation.signs 15 0x329772957293927372633241762193212130321076934293962193212130) = box5188_11_gram14_run8 :=
  run_from_eq row5188Orientation.signs 8 7 0x329772957293927372633241762193212130321076934293962193212130 box5188_11_gram14_run0_eq (box5188_11_gram14_run8_eq)

def box5188_11_gram14 : Tree 12 := .close 15 0x329772957293927372633241762193212130321076934293962193212130
private theorem box5188_11_gram14_checked : box5188_11_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram14_run (by decide +kernel)

def box5188_11_gram12 : Tree 12 := .split 4 0x7295429391329321 2 3 (85062988375065) box5188_11_gram13 box5188_11_gram14
private theorem box5188_11_gram12_checked : box5188_11_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram12_run box5188_11_gram12_left_eq box5188_11_gram12_right_eq box5188_11_gram13_checked box5188_11_gram14_checked

def box5188_11_gram2 : Tree 12 := .split 0 0x0 2 9 (70274246969371) box5188_11_gram3 box5188_11_gram12
theorem box5188_11_gram2_checked : box5188_11_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram2_run box5188_11_gram2_left_eq box5188_11_gram2_right_eq box5188_11_gram3_checked box5188_11_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
