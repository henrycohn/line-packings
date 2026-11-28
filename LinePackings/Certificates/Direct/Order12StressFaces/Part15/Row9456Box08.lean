module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box9456_8_start : Option (Grid 12) := box9456_8_startRows.map Grid.ofRows
private theorem box9456_8_start_eq : (some (angleStart row9456Pattern row9456Cuts (207112806300908, 207482242207841))) = box9456_8_start := by decide +kernel

private def box9456_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_start.bind (run row9456Orientation.signs 17 0x32102140403143804310403143804310403143804310403143809674908390424021))).map Grid.toRows)
private def box9456_8_gram0_run0 : Option (Grid 12) := box9456_8_gram0_run0Rows.map Grid.ofRows
private theorem box9456_8_gram0_run0_eq : (box9456_8_start.bind (run row9456Orientation.signs 17 0x32102140403143804310403143804310403143804310403143809674908390424021)) = box9456_8_gram0_run0 := by decide +kernel

private theorem box9456_8_gram0_run : box9456_8_start.bind (run row9456Orientation.signs 17 0x32102140403143804310403143804310403143804310403143809674908390424021) = box9456_8_gram0_run0 :=
  box9456_8_gram0_run0_eq

private def box9456_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram0_run0 0 0 5 6 (112895411420730) false).map Grid.toRows)
private def box9456_8_gram0_left : Option (Grid 12) := box9456_8_gram0_leftRows.map Grid.ofRows
private theorem box9456_8_gram0_left_eq : splitChild? row9456Orientation.signs box9456_8_gram0_run0 0 0 5 6 (112895411420730) false = box9456_8_gram0_left := by decide +kernel

private def box9456_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram0_run0 0 0 5 6 (112895411420730) true).map Grid.toRows)
private def box9456_8_gram0_right : Option (Grid 12) := box9456_8_gram0_rightRows.map Grid.ofRows
private theorem box9456_8_gram0_right_eq : splitChild? row9456Orientation.signs box9456_8_gram0_run0 0 0 5 6 (112895411420730) true = box9456_8_gram0_right := by decide +kernel

private def box9456_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram0_left.bind (run row9456Orientation.signs 32 0x40314380431076b94031438043104031438043104031438043104031438043104031438043104031438043104031438043104031431040314380403143804310403143804310))).map Grid.toRows)
private def box9456_8_gram1_run0 : Option (Grid 12) := box9456_8_gram1_run0Rows.map Grid.ofRows
private theorem box9456_8_gram1_run0_eq : (box9456_8_gram0_left.bind (run row9456Orientation.signs 32 0x40314380431076b94031438043104031438043104031438043104031438043104031438043104031438043104031438043104031431040314380403143804310403143804310)) = box9456_8_gram1_run0 := by decide +kernel

private def box9456_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram1_run0.bind (run row9456Orientation.signs 3 0x403143804310))).map Grid.toRows)
private def box9456_8_gram1_run32 : Option (Grid 12) := box9456_8_gram1_run32Rows.map Grid.ofRows
private theorem box9456_8_gram1_run32_eq : (box9456_8_gram1_run0.bind (run row9456Orientation.signs 3 0x403143804310)) = box9456_8_gram1_run32 := by decide +kernel

private theorem box9456_8_gram1_run : box9456_8_gram0_left.bind (run row9456Orientation.signs 35 0x40314380431076b94031438043104031438043104031438043104031438043104031438043104031438043104031438043104031431040314380403143804310403143804310) = box9456_8_gram1_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x40314380431076b94031438043104031438043104031438043104031438043104031438043104031438043104031438043104031431040314380403143804310403143804310 box9456_8_gram1_run0_eq (box9456_8_gram1_run32_eq)

private def box9456_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram1_run32 0 0 6 9 (-115464017166224) false).map Grid.toRows)
private def box9456_8_gram1_left : Option (Grid 12) := box9456_8_gram1_leftRows.map Grid.ofRows
private theorem box9456_8_gram1_left_eq : splitChild? row9456Orientation.signs box9456_8_gram1_run32 0 0 6 9 (-115464017166224) false = box9456_8_gram1_left := by decide +kernel

private def box9456_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram1_run32 0 0 6 9 (-115464017166224) true).map Grid.toRows)
private def box9456_8_gram1_right : Option (Grid 12) := box9456_8_gram1_rightRows.map Grid.ofRows
private theorem box9456_8_gram1_right_eq : splitChild? row9456Orientation.signs box9456_8_gram1_run32 0 0 6 9 (-115464017166224) true = box9456_8_gram1_right := by decide +kernel

private def box9456_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_8_gram2_run0 : Option (Grid 12) := box9456_8_gram2_run0Rows.map Grid.ofRows
private theorem box9456_8_gram2_run0_eq : (box9456_8_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_8_gram2_run0 := by decide +kernel

private theorem box9456_8_gram2_run : box9456_8_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_8_gram2_run0 :=
  box9456_8_gram2_run0_eq

def box9456_8_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_8_gram2_checked : box9456_8_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_8_gram2_run (by decide +kernel)

private def box9456_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram1_right.bind (run row9456Orientation.signs 10 0x879393878764879376b932408694814340314310))).map Grid.toRows)
private def box9456_8_gram3_run0 : Option (Grid 12) := box9456_8_gram3_run0Rows.map Grid.ofRows
private theorem box9456_8_gram3_run0_eq : (box9456_8_gram1_right.bind (run row9456Orientation.signs 10 0x879393878764879376b932408694814340314310)) = box9456_8_gram3_run0 := by decide +kernel

private theorem box9456_8_gram3_run : box9456_8_gram1_right.bind (run row9456Orientation.signs 10 0x879393878764879376b932408694814340314310) = box9456_8_gram3_run0 :=
  box9456_8_gram3_run0_eq

private def box9456_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram3_run0 0 0 5 6 (68106409141322) false).map Grid.toRows)
private def box9456_8_gram3_left : Option (Grid 12) := box9456_8_gram3_leftRows.map Grid.ofRows
private theorem box9456_8_gram3_left_eq : splitChild? row9456Orientation.signs box9456_8_gram3_run0 0 0 5 6 (68106409141322) false = box9456_8_gram3_left := by decide +kernel

private def box9456_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram3_run0 0 0 5 6 (68106409141322) true).map Grid.toRows)
private def box9456_8_gram3_right : Option (Grid 12) := box9456_8_gram3_rightRows.map Grid.ofRows
private theorem box9456_8_gram3_right_eq : splitChild? row9456Orientation.signs box9456_8_gram3_run0 0 0 5 6 (68106409141322) true = box9456_8_gram3_right := by decide +kernel

private def box9456_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box9456_8_gram4_run0 : Option (Grid 12) := box9456_8_gram4_run0Rows.map Grid.ofRows
private theorem box9456_8_gram4_run0_eq : (box9456_8_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265)) = box9456_8_gram4_run0 := by decide +kernel

private theorem box9456_8_gram4_run : box9456_8_gram3_left.bind (run row9456Orientation.signs 4 0xa652a26565a2a265) = box9456_8_gram4_run0 :=
  box9456_8_gram4_run0_eq

def box9456_8_gram4 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box9456_8_gram4_checked : box9456_8_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_8_gram4_run (by decide +kernel)

private def box9456_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram3_right.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_8_gram5_run0 : Option (Grid 12) := box9456_8_gram5_run0Rows.map Grid.ofRows
private theorem box9456_8_gram5_run0_eq : (box9456_8_gram3_right.bind (run row9456Orientation.signs 1 0xa265)) = box9456_8_gram5_run0 := by decide +kernel

private theorem box9456_8_gram5_run : box9456_8_gram3_right.bind (run row9456Orientation.signs 1 0xa265) = box9456_8_gram5_run0 :=
  box9456_8_gram5_run0_eq

private def box9456_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram5_run0 0 0 6 9 (-84127926523692) false).map Grid.toRows)
private def box9456_8_gram5_left : Option (Grid 12) := box9456_8_gram5_leftRows.map Grid.ofRows
private theorem box9456_8_gram5_left_eq : splitChild? row9456Orientation.signs box9456_8_gram5_run0 0 0 6 9 (-84127926523692) false = box9456_8_gram5_left := by decide +kernel

private def box9456_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram5_run0 0 0 6 9 (-84127926523692) true).map Grid.toRows)
private def box9456_8_gram5_right : Option (Grid 12) := box9456_8_gram5_rightRows.map Grid.ofRows
private theorem box9456_8_gram5_right_eq : splitChild? row9456Orientation.signs box9456_8_gram5_run0 0 0 6 9 (-84127926523692) true = box9456_8_gram5_right := by decide +kernel

private def box9456_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram5_left.bind (run row9456Orientation.signs 32 0x90858793a062603285ba63b9b897b39793878176879393878793987363b7b39793876084b864876498735062867181766084876487938671938781768793987386719041938785a67296917681768764867176b974b9b496))).map Grid.toRows)
private def box9456_8_gram6_run0 : Option (Grid 12) := box9456_8_gram6_run0Rows.map Grid.ofRows
private theorem box9456_8_gram6_run0_eq : (box9456_8_gram5_left.bind (run row9456Orientation.signs 32 0x90858793a062603285ba63b9b897b39793878176879393878793987363b7b39793876084b864876498735062867181766084876487938671938781768793987386719041938785a67296917681768764867176b974b9b496)) = box9456_8_gram6_run0 := by decide +kernel

private def box9456_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram6_run0.bind (run row9456Orientation.signs 12 0x90858793a062603285ba63b9b897b3979387817687939387))).map Grid.toRows)
private def box9456_8_gram6_run32 : Option (Grid 12) := box9456_8_gram6_run32Rows.map Grid.ofRows
private theorem box9456_8_gram6_run32_eq : (box9456_8_gram6_run0.bind (run row9456Orientation.signs 12 0x90858793a062603285ba63b9b897b3979387817687939387)) = box9456_8_gram6_run32 := by decide +kernel

private theorem box9456_8_gram6_run : box9456_8_gram5_left.bind (run row9456Orientation.signs 44 0x90858793a062603285ba63b9b897b39793878176879393878793987363b7b39793876084b864876498735062867181766084876487938671938781768793987386719041938785a67296917681768764867176b974b9b496) = box9456_8_gram6_run32 :=
  run_from_eq row9456Orientation.signs 32 12 0x90858793a062603285ba63b9b897b39793878176879393878793987363b7b39793876084b864876498735062867181766084876487938671938781768793987386719041938785a67296917681768764867176b974b9b496 box9456_8_gram6_run0_eq (box9456_8_gram6_run32_eq)

private def box9456_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram6_run32 0 0 5 6 (90500910281026) false).map Grid.toRows)
private def box9456_8_gram6_left : Option (Grid 12) := box9456_8_gram6_leftRows.map Grid.ofRows
private theorem box9456_8_gram6_left_eq : splitChild? row9456Orientation.signs box9456_8_gram6_run32 0 0 5 6 (90500910281026) false = box9456_8_gram6_left := by decide +kernel

private def box9456_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram6_run32 0 0 5 6 (90500910281026) true).map Grid.toRows)
private def box9456_8_gram6_right : Option (Grid 12) := box9456_8_gram6_rightRows.map Grid.ofRows
private theorem box9456_8_gram6_right_eq : splitChild? row9456Orientation.signs box9456_8_gram6_run32 0 0 5 6 (90500910281026) true = box9456_8_gram6_right := by decide +kernel

private def box9456_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram6_left.bind (run row9456Orientation.signs 32 0x846286424280824082a686a44031a480a49842b6b27672834382a06260328231a9802130321063b982a62184a06286718290b397938782a68176b2a592a5a9859085a26550628671a980))).map Grid.toRows)
private def box9456_8_gram7_run0 : Option (Grid 12) := box9456_8_gram7_run0Rows.map Grid.ofRows
private theorem box9456_8_gram7_run0_eq : (box9456_8_gram6_left.bind (run row9456Orientation.signs 32 0x846286424280824082a686a44031a480a49842b6b27672834382a06260328231a9802130321063b982a62184a06286718290b397938782a68176b2a592a5a9859085a26550628671a980)) = box9456_8_gram7_run0 := by decide +kernel

private def box9456_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram7_run0.bind (run row9456Orientation.signs 5 0x846286424280824082a6))).map Grid.toRows)
private def box9456_8_gram7_run32 : Option (Grid 12) := box9456_8_gram7_run32Rows.map Grid.ofRows
private theorem box9456_8_gram7_run32_eq : (box9456_8_gram7_run0.bind (run row9456Orientation.signs 5 0x846286424280824082a6)) = box9456_8_gram7_run32 := by decide +kernel

private theorem box9456_8_gram7_run : box9456_8_gram6_left.bind (run row9456Orientation.signs 37 0x846286424280824082a686a44031a480a49842b6b27672834382a06260328231a9802130321063b982a62184a06286718290b397938782a68176b2a592a5a9859085a26550628671a980) = box9456_8_gram7_run32 :=
  run_from_eq row9456Orientation.signs 32 5 0x846286424280824082a686a44031a480a49842b6b27672834382a06260328231a9802130321063b982a62184a06286718290b397938782a68176b2a592a5a9859085a26550628671a980 box9456_8_gram7_run0_eq (box9456_8_gram7_run32_eq)

def box9456_8_gram7 : Tree 12 := .close 37 0x846286424280824082a686a44031a480a49842b6b27672834382a06260328231a9802130321063b982a62184a06286718290b397938782a68176b2a592a5a9859085a26550628671a980
private theorem box9456_8_gram7_checked : box9456_8_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box9456_8_gram7_run (by decide +kernel)

private def box9456_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram6_right.bind (run row9456Orientation.signs 20 0x40828042823121308120321082a686a421848290a480a49882a692a5a062a9809085a965a2655062))).map Grid.toRows)
private def box9456_8_gram8_run0 : Option (Grid 12) := box9456_8_gram8_run0Rows.map Grid.ofRows
private theorem box9456_8_gram8_run0_eq : (box9456_8_gram6_right.bind (run row9456Orientation.signs 20 0x40828042823121308120321082a686a421848290a480a49882a692a5a062a9809085a965a2655062)) = box9456_8_gram8_run0 := by decide +kernel

private theorem box9456_8_gram8_run : box9456_8_gram6_right.bind (run row9456Orientation.signs 20 0x40828042823121308120321082a686a421848290a480a49882a692a5a062a9809085a965a2655062) = box9456_8_gram8_run0 :=
  box9456_8_gram8_run0_eq

def box9456_8_gram8 : Tree 12 := .close 20 0x40828042823121308120321082a686a421848290a480a49882a692a5a062a9809085a965a2655062
private theorem box9456_8_gram8_checked : box9456_8_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box9456_8_gram8_run (by decide +kernel)

def box9456_8_gram6 : Tree 12 := .split 44 0x90858793a062603285ba63b9b897b39793878176879393878793987363b7b39793876084b864876498735062867181766084876487938671938781768793987386719041938785a67296917681768764867176b974b9b496 5 6 (90500910281026) box9456_8_gram7 box9456_8_gram8
private theorem box9456_8_gram6_checked : box9456_8_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_8_gram6_run box9456_8_gram6_left_eq box9456_8_gram6_right_eq box9456_8_gram7_checked box9456_8_gram8_checked

private def box9456_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram5_right.bind (run row9456Orientation.signs 32 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a68196908586942184b8648793718398735062823185ba76b99387b49681962184608496749174b86487649041632074b9609885a682a6b4968196917686947694))).map Grid.toRows)
private def box9456_8_gram9_run0 : Option (Grid 12) := box9456_8_gram9_run0Rows.map Grid.ofRows
private theorem box9456_8_gram9_run0_eq : (box9456_8_gram5_right.bind (run row9456Orientation.signs 32 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a68196908586942184b8648793718398735062823185ba76b99387b49681962184608496749174b86487649041632074b9609885a682a6b4968196917686947694)) = box9456_8_gram9_run0 := by decide +kernel

private def box9456_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram9_run0.bind (run row9456Orientation.signs 32 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a6))).map Grid.toRows)
private def box9456_8_gram9_run32 : Option (Grid 12) := box9456_8_gram9_run32Rows.map Grid.ofRows
private theorem box9456_8_gram9_run32_eq : (box9456_8_gram9_run0.bind (run row9456Orientation.signs 32 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a6)) = box9456_8_gram9_run32 := by decide +kernel

private def box9456_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram9_run32.bind (run row9456Orientation.signs 15 0x209772967096927690767295928590856094728398739263704375824382))).map Grid.toRows)
private def box9456_8_gram9_run64 : Option (Grid 12) := box9456_8_gram9_run64Rows.map Grid.ofRows
private theorem box9456_8_gram9_run64_eq : (box9456_8_gram9_run32.bind (run row9456Orientation.signs 15 0x209772967096927690767295928590856094728398739263704375824382)) = box9456_8_gram9_run64 := by decide +kernel

private theorem box9456_8_gram9_run : box9456_8_gram5_right.bind (run row9456Orientation.signs 79 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a68196908586942184b8648793718398735062823185ba76b99387b49681962184608496749174b86487649041632074b9609885a682a6b4968196917686947694) = box9456_8_gram9_run64 :=
  run_from_eq row9456Orientation.signs 32 47 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a68196908586942184b8648793718398735062823185ba76b99387b49681962184608496749174b86487649041632074b9609885a682a6b4968196917686947694 box9456_8_gram9_run0_eq (run_from_eq row9456Orientation.signs 32 15 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a6 box9456_8_gram9_run32_eq (box9456_8_gram9_run64_eq))

def box9456_8_gram9 : Tree 12 := .close 79 0x209772967096927690767295928590856094728398739263704375824382506270327261823140312130321085ba6398609893b7908521848764b893726343825062904182312130321085ba63b9b3986398609863b7b897b397938782a68196908586942184b8648793718398735062823185ba76b99387b49681962184608496749174b86487649041632074b9609885a682a6b4968196917686947694
private theorem box9456_8_gram9_checked : box9456_8_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_8_gram9_run (by decide +kernel)

def box9456_8_gram5 : Tree 12 := .split 1 0xa265 6 9 (-84127926523692) box9456_8_gram6 box9456_8_gram9
private theorem box9456_8_gram5_checked : box9456_8_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_8_gram5_run box9456_8_gram5_left_eq box9456_8_gram5_right_eq box9456_8_gram6_checked box9456_8_gram9_checked

def box9456_8_gram3 : Tree 12 := .split 10 0x879393878764879376b932408694814340314310 5 6 (68106409141322) box9456_8_gram4 box9456_8_gram5
private theorem box9456_8_gram3_checked : box9456_8_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_8_gram3_run box9456_8_gram3_left_eq box9456_8_gram3_right_eq box9456_8_gram4_checked box9456_8_gram5_checked

def box9456_8_gram1 : Tree 12 := .split 35 0x40314380431076b94031438043104031438043104031438043104031438043104031438043104031438043104031438043104031431040314380403143804310403143804310 6 9 (-115464017166224) box9456_8_gram2 box9456_8_gram3
private theorem box9456_8_gram1_checked : box9456_8_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_8_gram1_run box9456_8_gram1_left_eq box9456_8_gram1_right_eq box9456_8_gram2_checked box9456_8_gram3_checked

private def box9456_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram0_right.bind (run row9456Orientation.signs 17 0x403143804310403143804310403143804310403143804310b094403143804310b465))).map Grid.toRows)
private def box9456_8_gram10_run0 : Option (Grid 12) := box9456_8_gram10_run0Rows.map Grid.ofRows
private theorem box9456_8_gram10_run0_eq : (box9456_8_gram0_right.bind (run row9456Orientation.signs 17 0x403143804310403143804310403143804310403143804310b094403143804310b465)) = box9456_8_gram10_run0 := by decide +kernel

private theorem box9456_8_gram10_run : box9456_8_gram0_right.bind (run row9456Orientation.signs 17 0x403143804310403143804310403143804310403143804310b094403143804310b465) = box9456_8_gram10_run0 :=
  box9456_8_gram10_run0_eq

private def box9456_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram10_run0 0 0 6 9 (-106770581271829) false).map Grid.toRows)
private def box9456_8_gram10_left : Option (Grid 12) := box9456_8_gram10_leftRows.map Grid.ofRows
private theorem box9456_8_gram10_left_eq : splitChild? row9456Orientation.signs box9456_8_gram10_run0 0 0 6 9 (-106770581271829) false = box9456_8_gram10_left := by decide +kernel

private def box9456_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram10_run0 0 0 6 9 (-106770581271829) true).map Grid.toRows)
private def box9456_8_gram10_right : Option (Grid 12) := box9456_8_gram10_rightRows.map Grid.ofRows
private theorem box9456_8_gram10_right_eq : splitChild? row9456Orientation.signs box9456_8_gram10_run0 0 0 6 9 (-106770581271829) true = box9456_8_gram10_right := by decide +kernel

private def box9456_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram10_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_8_gram11_run0 : Option (Grid 12) := box9456_8_gram11_run0Rows.map Grid.ofRows
private theorem box9456_8_gram11_run0_eq : (box9456_8_gram10_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_8_gram11_run0 := by decide +kernel

private theorem box9456_8_gram11_run : box9456_8_gram10_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_8_gram11_run0 :=
  box9456_8_gram11_run0_eq

def box9456_8_gram11 : Tree 12 := .close 1 0x9065
private theorem box9456_8_gram11_checked : box9456_8_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_8_gram11_run (by decide +kernel)

private def box9456_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram10_right.bind (run row9456Orientation.signs 32 0x85ba605250425480b85085bab85085bab85085bab85085bab85085bab85085bab850b085506285bab897659785a6608496746574b86487648793904176b974b975989387b49686949164403121404310))).map Grid.toRows)
private def box9456_8_gram12_run0 : Option (Grid 12) := box9456_8_gram12_run0Rows.map Grid.ofRows
private theorem box9456_8_gram12_run0_eq : (box9456_8_gram10_right.bind (run row9456Orientation.signs 32 0x85ba605250425480b85085bab85085bab85085bab85085bab85085bab85085bab850b085506285bab897659785a6608496746574b86487648793904176b974b975989387b49686949164403121404310)) = box9456_8_gram12_run0 := by decide +kernel

private def box9456_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram12_run0.bind (run row9456Orientation.signs 8 0x85ba605250425480b85085bab85085ba))).map Grid.toRows)
private def box9456_8_gram12_run32 : Option (Grid 12) := box9456_8_gram12_run32Rows.map Grid.ofRows
private theorem box9456_8_gram12_run32_eq : (box9456_8_gram12_run0.bind (run row9456Orientation.signs 8 0x85ba605250425480b85085bab85085ba)) = box9456_8_gram12_run32 := by decide +kernel

private theorem box9456_8_gram12_run : box9456_8_gram10_right.bind (run row9456Orientation.signs 40 0x85ba605250425480b85085bab85085bab85085bab85085bab85085bab85085bab850b085506285bab897659785a6608496746574b86487648793904176b974b975989387b49686949164403121404310) = box9456_8_gram12_run32 :=
  run_from_eq row9456Orientation.signs 32 8 0x85ba605250425480b85085bab85085bab85085bab85085bab85085bab85085bab850b085506285bab897659785a6608496746574b86487648793904176b974b975989387b49686949164403121404310 box9456_8_gram12_run0_eq (box9456_8_gram12_run32_eq)

private def box9456_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram12_run32 0 0 5 6 (149648449406189) false).map Grid.toRows)
private def box9456_8_gram12_left : Option (Grid 12) := box9456_8_gram12_leftRows.map Grid.ofRows
private theorem box9456_8_gram12_left_eq : splitChild? row9456Orientation.signs box9456_8_gram12_run32 0 0 5 6 (149648449406189) false = box9456_8_gram12_left := by decide +kernel

private def box9456_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_8_gram12_run32 0 0 5 6 (149648449406189) true).map Grid.toRows)
private def box9456_8_gram12_right : Option (Grid 12) := box9456_8_gram12_rightRows.map Grid.ofRows
private theorem box9456_8_gram12_right_eq : splitChild? row9456Orientation.signs box9456_8_gram12_run32 0 0 5 6 (149648449406189) true = box9456_8_gram12_right := by decide +kernel

private def box9456_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram12_left.bind (run row9456Orientation.signs 32 0x42102184814343824082823181502150823021305120321085ba82a651645062504286905480b850215085ba609890855164605250425480b850865085ba605250425480b85085ba5062b85085baa2656084b864b8508650))).map Grid.toRows)
private def box9456_8_gram13_run0 : Option (Grid 12) := box9456_8_gram13_run0Rows.map Grid.ofRows
private theorem box9456_8_gram13_run0_eq : (box9456_8_gram12_left.bind (run row9456Orientation.signs 32 0x42102184814343824082823181502150823021305120321085ba82a651645062504286905480b850215085ba609890855164605250425480b850865085ba605250425480b85085ba5062b85085baa2656084b864b8508650)) = box9456_8_gram13_run0 := by decide +kernel

private def box9456_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram13_run0.bind (run row9456Orientation.signs 12 0x421021848143438240828231815021508230213051203210))).map Grid.toRows)
private def box9456_8_gram13_run32 : Option (Grid 12) := box9456_8_gram13_run32Rows.map Grid.ofRows
private theorem box9456_8_gram13_run32_eq : (box9456_8_gram13_run0.bind (run row9456Orientation.signs 12 0x421021848143438240828231815021508230213051203210)) = box9456_8_gram13_run32 := by decide +kernel

private theorem box9456_8_gram13_run : box9456_8_gram12_left.bind (run row9456Orientation.signs 44 0x42102184814343824082823181502150823021305120321085ba82a651645062504286905480b850215085ba609890855164605250425480b850865085ba605250425480b85085ba5062b85085baa2656084b864b8508650) = box9456_8_gram13_run32 :=
  run_from_eq row9456Orientation.signs 32 12 0x42102184814343824082823181502150823021305120321085ba82a651645062504286905480b850215085ba609890855164605250425480b850865085ba605250425480b85085ba5062b85085baa2656084b864b8508650 box9456_8_gram13_run0_eq (box9456_8_gram13_run32_eq)

def box9456_8_gram13 : Tree 12 := .close 44 0x42102184814343824082823181502150823021305120321085ba82a651645062504286905480b850215085ba609890855164605250425480b850865085ba605250425480b85085ba5062b85085baa2656084b864b8508650
private theorem box9456_8_gram13_checked : box9456_8_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box9456_8_gram13_run (by decide +kernel)

private def box9456_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_8_gram12_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_8_gram14_run0 : Option (Grid 12) := box9456_8_gram14_run0Rows.map Grid.ofRows
private theorem box9456_8_gram14_run0_eq : (box9456_8_gram12_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_8_gram14_run0 := by decide +kernel

private theorem box9456_8_gram14_run : box9456_8_gram12_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_8_gram14_run0 :=
  box9456_8_gram14_run0_eq

def box9456_8_gram14 : Tree 12 := .close 1 0x9065
private theorem box9456_8_gram14_checked : box9456_8_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box9456_8_gram14_run (by decide +kernel)

def box9456_8_gram12 : Tree 12 := .split 40 0x85ba605250425480b85085bab85085bab85085bab85085bab85085bab85085bab850b085506285bab897659785a6608496746574b86487648793904176b974b975989387b49686949164403121404310 5 6 (149648449406189) box9456_8_gram13 box9456_8_gram14
private theorem box9456_8_gram12_checked : box9456_8_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box9456_8_gram12_run box9456_8_gram12_left_eq box9456_8_gram12_right_eq box9456_8_gram13_checked box9456_8_gram14_checked

def box9456_8_gram10 : Tree 12 := .split 17 0x403143804310403143804310403143804310403143804310b094403143804310b465 6 9 (-106770581271829) box9456_8_gram11 box9456_8_gram12
private theorem box9456_8_gram10_checked : box9456_8_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_8_gram10_run box9456_8_gram10_left_eq box9456_8_gram10_right_eq box9456_8_gram11_checked box9456_8_gram12_checked

def box9456_8_gram0 : Tree 12 := .split 17 0x32102140403143804310403143804310403143804310403143809674908390424021 5 6 (112895411420730) box9456_8_gram1 box9456_8_gram10
private theorem box9456_8_gram0_checked : box9456_8_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_8_start = true :=
  Tree.checkToFrom_split_eq box9456_8_gram0_run box9456_8_gram0_left_eq box9456_8_gram0_right_eq box9456_8_gram1_checked box9456_8_gram10_checked

def box9456_8 : CoherenceTree 12 := .box box9456_8_gram0

theorem box9456_8_checked : box9456_8.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box9456_8_gram0)
    box9456_8_start_eq box9456_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
