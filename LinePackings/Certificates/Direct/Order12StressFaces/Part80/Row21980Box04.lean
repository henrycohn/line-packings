module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21980_4_start : Option (Grid 12) := box21980_4_startRows.map Grid.ofRows
private theorem box21980_4_start_eq : (some (angleStart row21980Pattern row21980Cuts (206373934487043, 206743370393976))) = box21980_4_start := by decide +kernel

private def box21980_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_start.bind (run row21980Orientation.signs 11 0x21303210749021303210738561857094215394603210))).map Grid.toRows)
private def box21980_4_gram0_run0 : Option (Grid 12) := box21980_4_gram0_run0Rows.map Grid.ofRows
private theorem box21980_4_gram0_run0_eq : (box21980_4_start.bind (run row21980Orientation.signs 11 0x21303210749021303210738561857094215394603210)) = box21980_4_gram0_run0 := by decide +kernel

private theorem box21980_4_gram0_run : box21980_4_start.bind (run row21980Orientation.signs 11 0x21303210749021303210738561857094215394603210) = box21980_4_gram0_run0 :=
  box21980_4_gram0_run0_eq

private def box21980_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram0_run0 0 0 1 6 (-98181830039021) false).map Grid.toRows)
private def box21980_4_gram0_left : Option (Grid 12) := box21980_4_gram0_leftRows.map Grid.ofRows
private theorem box21980_4_gram0_left_eq : splitChild? row21980Orientation.signs box21980_4_gram0_run0 0 0 1 6 (-98181830039021) false = box21980_4_gram0_left := by decide +kernel

private def box21980_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram0_run0 0 0 1 6 (-98181830039021) true).map Grid.toRows)
private def box21980_4_gram0_right : Option (Grid 12) := box21980_4_gram0_rightRows.map Grid.ofRows
private theorem box21980_4_gram0_right_eq : splitChild? row21980Orientation.signs box21980_4_gram0_run0 0 0 1 6 (-98181830039021) true = box21980_4_gram0_right := by decide +kernel

private def box21980_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram0_left.bind (run row21980Orientation.signs 9 0x215332102153213032102153213032102153))).map Grid.toRows)
private def box21980_4_gram1_run0 : Option (Grid 12) := box21980_4_gram1_run0Rows.map Grid.ofRows
private theorem box21980_4_gram1_run0_eq : (box21980_4_gram0_left.bind (run row21980Orientation.signs 9 0x215332102153213032102153213032102153)) = box21980_4_gram1_run0 := by decide +kernel

private theorem box21980_4_gram1_run : box21980_4_gram0_left.bind (run row21980Orientation.signs 9 0x215332102153213032102153213032102153) = box21980_4_gram1_run0 :=
  box21980_4_gram1_run0_eq

private def box21980_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram1_run0 0 0 1 6 (-136699444322142) false).map Grid.toRows)
private def box21980_4_gram1_left : Option (Grid 12) := box21980_4_gram1_leftRows.map Grid.ofRows
private theorem box21980_4_gram1_left_eq : splitChild? row21980Orientation.signs box21980_4_gram1_run0 0 0 1 6 (-136699444322142) false = box21980_4_gram1_left := by decide +kernel

private def box21980_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram1_run0 0 0 1 6 (-136699444322142) true).map Grid.toRows)
private def box21980_4_gram1_right : Option (Grid 12) := box21980_4_gram1_rightRows.map Grid.ofRows
private theorem box21980_4_gram1_right_eq : splitChild? row21980Orientation.signs box21980_4_gram1_run0 0 0 1 6 (-136699444322142) true = box21980_4_gram1_right := by decide +kernel

private def box21980_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram1_left.bind (run row21980Orientation.signs 17 0xa165a164a652653163b9b352b64153103210b1a5b265a1652165a16465815061b641))).map Grid.toRows)
private def box21980_4_gram2_run0 : Option (Grid 12) := box21980_4_gram2_run0Rows.map Grid.ofRows
private theorem box21980_4_gram2_run0_eq : (box21980_4_gram1_left.bind (run row21980Orientation.signs 17 0xa165a164a652653163b9b352b64153103210b1a5b265a1652165a16465815061b641)) = box21980_4_gram2_run0 := by decide +kernel

private theorem box21980_4_gram2_run : box21980_4_gram1_left.bind (run row21980Orientation.signs 17 0xa165a164a652653163b9b352b64153103210b1a5b265a1652165a16465815061b641) = box21980_4_gram2_run0 :=
  box21980_4_gram2_run0_eq

def box21980_4_gram2 : Tree 12 := .close 17 0xa165a164a652653163b9b352b64153103210b1a5b265a1652165a16465815061b641
private theorem box21980_4_gram2_checked : box21980_4_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_4_gram2_run (by decide +kernel)

private def box21980_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram1_right.bind (run row21980Orientation.signs 2 0x7164b641))).map Grid.toRows)
private def box21980_4_gram3_run0 : Option (Grid 12) := box21980_4_gram3_run0Rows.map Grid.ofRows
private theorem box21980_4_gram3_run0_eq : (box21980_4_gram1_right.bind (run row21980Orientation.signs 2 0x7164b641)) = box21980_4_gram3_run0 := by decide +kernel

private theorem box21980_4_gram3_run : box21980_4_gram1_right.bind (run row21980Orientation.signs 2 0x7164b641) = box21980_4_gram3_run0 :=
  box21980_4_gram3_run0_eq

private def box21980_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram3_run0 0 0 1 2 (81964124996548) false).map Grid.toRows)
private def box21980_4_gram3_left : Option (Grid 12) := box21980_4_gram3_leftRows.map Grid.ofRows
private theorem box21980_4_gram3_left_eq : splitChild? row21980Orientation.signs box21980_4_gram3_run0 0 0 1 2 (81964124996548) false = box21980_4_gram3_left := by decide +kernel

private def box21980_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram3_run0 0 0 1 2 (81964124996548) true).map Grid.toRows)
private def box21980_4_gram3_right : Option (Grid 12) := box21980_4_gram3_rightRows.map Grid.ofRows
private theorem box21980_4_gram3_right_eq : splitChild? row21980Orientation.signs box21980_4_gram3_run0 0 0 1 2 (81964124996548) true = box21980_4_gram3_right := by decide +kernel

private def box21980_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram3_left.bind (run row21980Orientation.signs 32 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b5867580658273806386537362653240b16031a64063b986756372b352b052653240b1b251a051b6416531321063b9b1a521a5b352a152b052a142b241532150213210))).map Grid.toRows)
private def box21980_4_gram4_run0 : Option (Grid 12) := box21980_4_gram4_run0Rows.map Grid.ofRows
private theorem box21980_4_gram4_run0_eq : (box21980_4_gram3_left.bind (run row21980Orientation.signs 32 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b5867580658273806386537362653240b16031a64063b986756372b352b052653240b1b251a051b6416531321063b9b1a521a5b352a152b052a142b241532150213210)) = box21980_4_gram4_run0 := by decide +kernel

private def box21980_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram4_run0.bind (run row21980Orientation.signs 11 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b58675))).map Grid.toRows)
private def box21980_4_gram4_run32 : Option (Grid 12) := box21980_4_gram4_run32Rows.map Grid.ofRows
private theorem box21980_4_gram4_run32_eq : (box21980_4_gram4_run0.bind (run row21980Orientation.signs 11 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b58675)) = box21980_4_gram4_run32 := by decide +kernel

private theorem box21980_4_gram4_run : box21980_4_gram3_left.bind (run row21980Orientation.signs 43 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b5867580658273806386537362653240b16031a64063b986756372b352b052653240b1b251a051b6416531321063b9b1a521a5b352a152b052a142b241532150213210) = box21980_4_gram4_run32 :=
  run_from_eq row21980Orientation.signs 32 11 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b5867580658273806386537362653240b16031a64063b986756372b352b052653240b1b251a051b6416531321063b9b1a521a5b352a152b052a142b241532150213210 box21980_4_gram4_run0_eq (box21980_4_gram4_run32_eq)

def box21980_4_gram4 : Tree 12 := .close 43 0x63b9b6a5b3a5a36563a2a382b690a640a086a2b5867580658273806386537362653240b16031a64063b986756372b352b052653240b1b251a051b6416531321063b9b1a521a5b352a152b052a142b241532150213210
private theorem box21980_4_gram4_checked : box21980_4_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21980_4_gram4_run (by decide +kernel)

private def box21980_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram3_right.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0b690946021307420321063b9a6b5b1a5b6936372b352a152b052a1424051b241542150212130321063b9b096b352b0527051b241543143215021213071203210))).map Grid.toRows)
private def box21980_4_gram5_run0 : Option (Grid 12) := box21980_4_gram5_run0Rows.map Grid.ofRows
private theorem box21980_4_gram5_run0_eq : (box21980_4_gram3_right.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0b690946021307420321063b9a6b5b1a5b6936372b352a152b052a1424051b241542150212130321063b9b096b352b0527051b241543143215021213071203210)) = box21980_4_gram5_run0 := by decide +kernel

private def box21980_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram5_run0.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0))).map Grid.toRows)
private def box21980_4_gram5_run32 : Option (Grid 12) := box21980_4_gram5_run32Rows.map Grid.ofRows
private theorem box21980_4_gram5_run32_eq : (box21980_4_gram5_run0.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0)) = box21980_4_gram5_run32 := by decide +kernel

private def box21980_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram5_run32.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361))).map Grid.toRows)
private def box21980_4_gram5_run64 : Option (Grid 12) := box21980_4_gram5_run64Rows.map Grid.ofRows
private theorem box21980_4_gram5_run64_eq : (box21980_4_gram5_run32.bind (run row21980Orientation.signs 32 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361)) = box21980_4_gram5_run64 := by decide +kernel

private def box21980_4_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram5_run64.bind (run row21980Orientation.signs 3 0x60b9b6a5b065))).map Grid.toRows)
private def box21980_4_gram5_run96 : Option (Grid 12) := box21980_4_gram5_run96Rows.map Grid.ofRows
private theorem box21980_4_gram5_run96_eq : (box21980_4_gram5_run64.bind (run row21980Orientation.signs 3 0x60b9b6a5b065)) = box21980_4_gram5_run96 := by decide +kernel

private theorem box21980_4_gram5_run : box21980_4_gram3_right.bind (run row21980Orientation.signs 99 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0b690946021307420321063b9a6b5b1a5b6936372b352a152b052a1424051b241542150212130321063b9b096b352b0527051b241543143215021213071203210) = box21980_4_gram5_run96 :=
  run_from_eq row21980Orientation.signs 32 67 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0b690946021307420321063b9a6b5b1a5b6936372b352a152b052a1424051b241542150212130321063b9b096b352b0527051b241543143215021213071203210 box21980_4_gram5_run0_eq (run_from_eq row21980Orientation.signs 32 35 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0 box21980_4_gram5_run32_eq (run_from_eq row21980Orientation.signs 32 3 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361 box21980_4_gram5_run64_eq (box21980_4_gram5_run96_eq)))

def box21980_4_gram5 : Tree 12 := .close 99 0x60b9b6a5b065b693a68386539043a3826372b352a34265324051543194604360a640b210321063b9b3965476b1a58675b0948273904363727362b352a152b052753265324361a05140515421502194b0b6909460b64021307420b210321063b95476b1a5b065b0947362b352a152a142653270324051b641b2416031542153214321502194b0b690946021307420321063b9a6b5b1a5b6936372b352a152b052a1424051b241542150212130321063b9b096b352b0527051b241543143215021213071203210
private theorem box21980_4_gram5_checked : box21980_4_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box21980_4_gram5_run (by decide +kernel)

def box21980_4_gram3 : Tree 12 := .split 2 0x7164b641 1 2 (81964124996548) box21980_4_gram4 box21980_4_gram5
private theorem box21980_4_gram3_checked : box21980_4_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_4_gram3_run box21980_4_gram3_left_eq box21980_4_gram3_right_eq box21980_4_gram4_checked box21980_4_gram5_checked

def box21980_4_gram1 : Tree 12 := .split 9 0x215332102153213032102153213032102153 1 6 (-136699444322142) box21980_4_gram2 box21980_4_gram3
private theorem box21980_4_gram1_checked : box21980_4_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_4_gram1_run box21980_4_gram1_left_eq box21980_4_gram1_right_eq box21980_4_gram2_checked box21980_4_gram3_checked

private def box21980_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21980_4_gram6_run0 : Option (Grid 12) := box21980_4_gram6_run0Rows.map Grid.ofRows
private theorem box21980_4_gram6_run0_eq : (box21980_4_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210)) = box21980_4_gram6_run0 := by decide +kernel

private theorem box21980_4_gram6_run : box21980_4_gram0_right.bind (run row21980Orientation.signs 14 0x21303210215321303210215321303210215321303210215321303210) = box21980_4_gram6_run0 :=
  box21980_4_gram6_run0_eq

private def box21980_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram6_run0 0 0 1 6 (-59664215755901) false).map Grid.toRows)
private def box21980_4_gram6_left : Option (Grid 12) := box21980_4_gram6_leftRows.map Grid.ofRows
private theorem box21980_4_gram6_left_eq : splitChild? row21980Orientation.signs box21980_4_gram6_run0 0 0 1 6 (-59664215755901) false = box21980_4_gram6_left := by decide +kernel

private def box21980_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram6_run0 0 0 1 6 (-59664215755901) true).map Grid.toRows)
private def box21980_4_gram6_right : Option (Grid 12) := box21980_4_gram6_rightRows.map Grid.ofRows
private theorem box21980_4_gram6_right_eq : splitChild? row21980Orientation.signs box21980_4_gram6_run0 0 0 1 6 (-59664215755901) true = box21980_4_gram6_right := by decide +kernel

private def box21980_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310))).map Grid.toRows)
private def box21980_4_gram7_run0 : Option (Grid 12) := box21980_4_gram7_run0Rows.map Grid.ofRows
private theorem box21980_4_gram7_run0_eq : (box21980_4_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310)) = box21980_4_gram7_run0 := by decide +kernel

private theorem box21980_4_gram7_run : box21980_4_gram6_left.bind (run row21980Orientation.signs 3 0x716443616310) = box21980_4_gram7_run0 :=
  box21980_4_gram7_run0_eq

private def box21980_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram7_run0 0 0 1 2 (81964124996548) false).map Grid.toRows)
private def box21980_4_gram7_left : Option (Grid 12) := box21980_4_gram7_leftRows.map Grid.ofRows
private theorem box21980_4_gram7_left_eq : splitChild? row21980Orientation.signs box21980_4_gram7_run0 0 0 1 2 (81964124996548) false = box21980_4_gram7_left := by decide +kernel

private def box21980_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_4_gram7_run0 0 0 1 2 (81964124996548) true).map Grid.toRows)
private def box21980_4_gram7_right : Option (Grid 12) := box21980_4_gram7_rightRows.map Grid.ofRows
private theorem box21980_4_gram7_right_eq : splitChild? row21980Orientation.signs box21980_4_gram7_run0 0 0 1 2 (81964124996548) true = box21980_4_gram7_right := by decide +kernel

private def box21980_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram7_left.bind (run row21980Orientation.signs 6 0x716271323261634143217120))).map Grid.toRows)
private def box21980_4_gram8_run0 : Option (Grid 12) := box21980_4_gram8_run0Rows.map Grid.ofRows
private theorem box21980_4_gram8_run0_eq : (box21980_4_gram7_left.bind (run row21980Orientation.signs 6 0x716271323261634143217120)) = box21980_4_gram8_run0 := by decide +kernel

private theorem box21980_4_gram8_run : box21980_4_gram7_left.bind (run row21980Orientation.signs 6 0x716271323261634143217120) = box21980_4_gram8_run0 :=
  box21980_4_gram8_run0_eq

def box21980_4_gram8 : Tree 12 := .close 6 0x716271323261634143217120
private theorem box21980_4_gram8_checked : box21980_4_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_4_gram8_run (by decide +kernel)

private def box21980_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram7_right.bind (run row21980Orientation.signs 32 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a1424051b241603154214321502194b09460b6402130321063b9b1a5b352a152b052a1424051b24154215021b64021303210b052b241543140314321502121303210))).map Grid.toRows)
private def box21980_4_gram9_run0 : Option (Grid 12) := box21980_4_gram9_run0Rows.map Grid.ofRows
private theorem box21980_4_gram9_run0_eq : (box21980_4_gram7_right.bind (run row21980Orientation.signs 32 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a1424051b241603154214321502194b09460b6402130321063b9b1a5b352a152b052a1424051b24154215021b64021303210b052b241543140314321502121303210)) = box21980_4_gram9_run0 := by decide +kernel

private def box21980_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram9_run0.bind (run row21980Orientation.signs 32 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a142))).map Grid.toRows)
private def box21980_4_gram9_run32 : Option (Grid 12) := box21980_4_gram9_run32Rows.map Grid.ofRows
private theorem box21980_4_gram9_run32_eq : (box21980_4_gram9_run0.bind (run row21980Orientation.signs 32 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a142)) = box21980_4_gram9_run32 := by decide +kernel

private def box21980_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram9_run32.bind (run row21980Orientation.signs 8 0x90b4b09490b140b1b06194b091b061b0))).map Grid.toRows)
private def box21980_4_gram9_run64 : Option (Grid 12) := box21980_4_gram9_run64Rows.map Grid.ofRows
private theorem box21980_4_gram9_run64_eq : (box21980_4_gram9_run32.bind (run row21980Orientation.signs 8 0x90b4b09490b140b1b06194b091b061b0)) = box21980_4_gram9_run64 := by decide +kernel

private theorem box21980_4_gram9_run : box21980_4_gram7_right.bind (run row21980Orientation.signs 72 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a1424051b241603154214321502194b09460b6402130321063b9b1a5b352a152b052a1424051b24154215021b64021303210b052b241543140314321502121303210) = box21980_4_gram9_run64 :=
  run_from_eq row21980Orientation.signs 32 40 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a1424051b241603154214321502194b09460b6402130321063b9b1a5b352a152b052a1424051b24154215021b64021303210b052b241543140314321502121303210 box21980_4_gram9_run0_eq (run_from_eq row21980Orientation.signs 32 8 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a142 box21980_4_gram9_run32_eq (box21980_4_gram9_run64_eq))

def box21980_4_gram9 : Tree 12 := .close 72 0x90b4b09490b140b1b06194b091b061b0b690b49094609160b610b1a5b09491639043a152a1424361b0614051603154214321502194b0b690946021306310321063b9b096b1a5b6939043a152b052a1424051b241603154214321502194b09460b6402130321063b9b1a5b352a152b052a1424051b24154215021b64021303210b052b241543140314321502121303210
private theorem box21980_4_gram9_checked : box21980_4_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box21980_4_gram9_run (by decide +kernel)

def box21980_4_gram7 : Tree 12 := .split 3 0x716443616310 1 2 (81964124996548) box21980_4_gram8 box21980_4_gram9
private theorem box21980_4_gram7_checked : box21980_4_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box21980_4_gram7_run box21980_4_gram7_left_eq box21980_4_gram7_right_eq box21980_4_gram8_checked box21980_4_gram9_checked

private def box21980_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_4_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310))).map Grid.toRows)
private def box21980_4_gram10_run0 : Option (Grid 12) := box21980_4_gram10_run0Rows.map Grid.ofRows
private theorem box21980_4_gram10_run0_eq : (box21980_4_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310)) = box21980_4_gram10_run0 := by decide +kernel

private theorem box21980_4_gram10_run : box21980_4_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310) = box21980_4_gram10_run0 :=
  box21980_4_gram10_run0_eq

def box21980_4_gram10 : Tree 12 := .close 4 0x6287826186316310
private theorem box21980_4_gram10_checked : box21980_4_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21980_4_gram10_run (by decide +kernel)

def box21980_4_gram6 : Tree 12 := .split 14 0x21303210215321303210215321303210215321303210215321303210 1 6 (-59664215755901) box21980_4_gram7 box21980_4_gram10
private theorem box21980_4_gram6_checked : box21980_4_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_4_gram6_run box21980_4_gram6_left_eq box21980_4_gram6_right_eq box21980_4_gram7_checked box21980_4_gram10_checked

def box21980_4_gram0 : Tree 12 := .split 11 0x21303210749021303210738561857094215394603210 1 6 (-98181830039021) box21980_4_gram1 box21980_4_gram6
private theorem box21980_4_gram0_checked : box21980_4_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_4_start = true :=
  Tree.checkToFrom_split_eq box21980_4_gram0_run box21980_4_gram0_left_eq box21980_4_gram0_right_eq box21980_4_gram1_checked box21980_4_gram6_checked

def box21980_4 : CoherenceTree 12 := .box box21980_4_gram0

theorem box21980_4_checked : box21980_4.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21980_4_gram0)
    box21980_4_start_eq box21980_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
