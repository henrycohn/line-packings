module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram0_left.bind (run row6980Orientation.signs 8 0x213032612130321086737063762121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box6980_15_gram1_run0 : Option (Grid 12) := box6980_15_gram1_run0Rows.map Grid.ofRows
private theorem box6980_15_gram1_run0_eq : (box6980_15_gram0_left.bind (run row6980Orientation.signs 8 0x213032612130321086737063762121303210326121303210326121303210326121303210326121303210326121303210)) = box6980_15_gram1_run0 := by decide +kernel

private def box6980_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram1_run0.bind (run row6980Orientation.signs 8 0x2130326121303210867370637621213032103261213032103261213032103261))).map Grid.toRows)
private def box6980_15_gram1_run8 : Option (Grid 12) := box6980_15_gram1_run8Rows.map Grid.ofRows
private theorem box6980_15_gram1_run8_eq : (box6980_15_gram1_run0.bind (run row6980Orientation.signs 8 0x2130326121303210867370637621213032103261213032103261213032103261)) = box6980_15_gram1_run8 := by decide +kernel

private def box6980_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram1_run8.bind (run row6980Orientation.signs 8 0x21303261213032108673706376212130))).map Grid.toRows)
private def box6980_15_gram1_run16 : Option (Grid 12) := box6980_15_gram1_run16Rows.map Grid.ofRows
private theorem box6980_15_gram1_run16_eq : (box6980_15_gram1_run8.bind (run row6980Orientation.signs 8 0x21303261213032108673706376212130)) = box6980_15_gram1_run16 := by decide +kernel

private theorem box6980_15_gram1_run : box6980_15_gram0_left.bind (run row6980Orientation.signs 24 0x213032612130321086737063762121303210326121303210326121303210326121303210326121303210326121303210) = box6980_15_gram1_run16 :=
  run_from_eq row6980Orientation.signs 8 16 0x213032612130321086737063762121303210326121303210326121303210326121303210326121303210326121303210 box6980_15_gram1_run0_eq (run_from_eq row6980Orientation.signs 8 8 0x2130326121303210867370637621213032103261213032103261213032103261 box6980_15_gram1_run8_eq (box6980_15_gram1_run16_eq))

private def box6980_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram1_run16 0 0 3 4 (114083754110161) false).map Grid.toRows)
private def box6980_15_gram1_left : Option (Grid 12) := box6980_15_gram1_leftRows.map Grid.ofRows
private theorem box6980_15_gram1_left_eq : splitChild? row6980Orientation.signs box6980_15_gram1_run16 0 0 3 4 (114083754110161) false = box6980_15_gram1_left := by decide +kernel

private def box6980_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram1_run16 0 0 3 4 (114083754110161) true).map Grid.toRows)
private def box6980_15_gram1_right : Option (Grid 12) := box6980_15_gram1_rightRows.map Grid.ofRows
private theorem box6980_15_gram1_right_eq : splitChild? row6980Orientation.signs box6980_15_gram1_run16 0 0 3 4 (114083754110161) true = box6980_15_gram1_right := by decide +kernel

private theorem box6980_15_gram2_run : box6980_15_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram1_left

private def box6980_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram1_left 0 0 3 5 (-124912486704484) false).map Grid.toRows)
private def box6980_15_gram2_left : Option (Grid 12) := box6980_15_gram2_leftRows.map Grid.ofRows
private theorem box6980_15_gram2_left_eq : splitChild? row6980Orientation.signs box6980_15_gram1_left 0 0 3 5 (-124912486704484) false = box6980_15_gram2_left := by decide +kernel

private def box6980_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram1_left 0 0 3 5 (-124912486704484) true).map Grid.toRows)
private def box6980_15_gram2_right : Option (Grid 12) := box6980_15_gram2_rightRows.map Grid.ofRows
private theorem box6980_15_gram2_right_eq : splitChild? row6980Orientation.signs box6980_15_gram1_left 0 0 3 5 (-124912486704484) true = box6980_15_gram2_right := by decide +kernel

private def box6980_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163))).map Grid.toRows)
private def box6980_15_gram3_run0 : Option (Grid 12) := box6980_15_gram3_run0Rows.map Grid.ofRows
private theorem box6980_15_gram3_run0_eq : (box6980_15_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163)) = box6980_15_gram3_run0 := by decide +kernel

private theorem box6980_15_gram3_run : box6980_15_gram2_left.bind (run row6980Orientation.signs 4 0x6185518365735163) = box6980_15_gram3_run0 :=
  box6980_15_gram3_run0_eq

def box6980_15_gram3 : Tree 12 := .close 4 0x6185518365735163
private theorem box6980_15_gram3_checked : box6980_15_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram3_run (by decide +kernel)

private def box6980_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram2_right.bind (run row6980Orientation.signs 8 0x51868175657151866571518681756571518665715183537181755173))).map Grid.toRows)
private def box6980_15_gram4_run0 : Option (Grid 12) := box6980_15_gram4_run0Rows.map Grid.ofRows
private theorem box6980_15_gram4_run0_eq : (box6980_15_gram2_right.bind (run row6980Orientation.signs 8 0x51868175657151866571518681756571518665715183537181755173)) = box6980_15_gram4_run0 := by decide +kernel

private def box6980_15_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram4_run0.bind (run row6980Orientation.signs 6 0x518681756571518665715186))).map Grid.toRows)
private def box6980_15_gram4_run8 : Option (Grid 12) := box6980_15_gram4_run8Rows.map Grid.ofRows
private theorem box6980_15_gram4_run8_eq : (box6980_15_gram4_run0.bind (run row6980Orientation.signs 6 0x518681756571518665715186)) = box6980_15_gram4_run8 := by decide +kernel

private theorem box6980_15_gram4_run : box6980_15_gram2_right.bind (run row6980Orientation.signs 14 0x51868175657151866571518681756571518665715183537181755173) = box6980_15_gram4_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x51868175657151866571518681756571518665715183537181755173 box6980_15_gram4_run0_eq (box6980_15_gram4_run8_eq)

private def box6980_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram4_run8 0 0 3 4 (71980063031881) false).map Grid.toRows)
private def box6980_15_gram4_left : Option (Grid 12) := box6980_15_gram4_leftRows.map Grid.ofRows
private theorem box6980_15_gram4_left_eq : splitChild? row6980Orientation.signs box6980_15_gram4_run8 0 0 3 4 (71980063031881) false = box6980_15_gram4_left := by decide +kernel

private def box6980_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram4_run8 0 0 3 4 (71980063031881) true).map Grid.toRows)
private def box6980_15_gram4_right : Option (Grid 12) := box6980_15_gram4_rightRows.map Grid.ofRows
private theorem box6980_15_gram4_right_eq : splitChild? row6980Orientation.signs box6980_15_gram4_run8 0 0 3 4 (71980063031881) true = box6980_15_gram4_right := by decide +kernel

private def box6980_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram4_left.bind (run row6980Orientation.signs 1 0x6431))).map Grid.toRows)
private def box6980_15_gram5_run0 : Option (Grid 12) := box6980_15_gram5_run0Rows.map Grid.ofRows
private theorem box6980_15_gram5_run0_eq : (box6980_15_gram4_left.bind (run row6980Orientation.signs 1 0x6431)) = box6980_15_gram5_run0 := by decide +kernel

private theorem box6980_15_gram5_run : box6980_15_gram4_left.bind (run row6980Orientation.signs 1 0x6431) = box6980_15_gram5_run0 :=
  box6980_15_gram5_run0_eq

private def box6980_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram5_run0 0 0 3 5 (-87553569051764) false).map Grid.toRows)
private def box6980_15_gram5_left : Option (Grid 12) := box6980_15_gram5_leftRows.map Grid.ofRows
private theorem box6980_15_gram5_left_eq : splitChild? row6980Orientation.signs box6980_15_gram5_run0 0 0 3 5 (-87553569051764) false = box6980_15_gram5_left := by decide +kernel

private def box6980_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram5_run0 0 0 3 5 (-87553569051764) true).map Grid.toRows)
private def box6980_15_gram5_right : Option (Grid 12) := box6980_15_gram5_rightRows.map Grid.ofRows
private theorem box6980_15_gram5_right_eq : splitChild? row6980Orientation.signs box6980_15_gram5_run0 0 0 3 5 (-87553569051764) true = box6980_15_gram5_right := by decide +kernel

private def box6980_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram5_left.bind (run row6980Orientation.signs 3 0x547151838753))).map Grid.toRows)
private def box6980_15_gram6_run0 : Option (Grid 12) := box6980_15_gram6_run0Rows.map Grid.ofRows
private theorem box6980_15_gram6_run0_eq : (box6980_15_gram5_left.bind (run row6980Orientation.signs 3 0x547151838753)) = box6980_15_gram6_run0 := by decide +kernel

private theorem box6980_15_gram6_run : box6980_15_gram5_left.bind (run row6980Orientation.signs 3 0x547151838753) = box6980_15_gram6_run0 :=
  box6980_15_gram6_run0_eq

private def box6980_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram6_run0 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram6_left : Option (Grid 12) := box6980_15_gram6_leftRows.map Grid.ofRows
private theorem box6980_15_gram6_left_eq : splitChild? row6980Orientation.signs box6980_15_gram6_run0 0 0 3 4 (50928217492741) false = box6980_15_gram6_left := by decide +kernel

private def box6980_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram6_run0 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram6_right : Option (Grid 12) := box6980_15_gram6_rightRows.map Grid.ofRows
private theorem box6980_15_gram6_right_eq : splitChild? row6980Orientation.signs box6980_15_gram6_run0 0 0 3 4 (50928217492741) true = box6980_15_gram6_right := by decide +kernel

private theorem box6980_15_gram7_run : box6980_15_gram6_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram6_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram6_left

private def box6980_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram6_left 0 0 3 5 (-106233027878124) false).map Grid.toRows)
private def box6980_15_gram7_left : Option (Grid 12) := box6980_15_gram7_leftRows.map Grid.ofRows
private theorem box6980_15_gram7_left_eq : splitChild? row6980Orientation.signs box6980_15_gram6_left 0 0 3 5 (-106233027878124) false = box6980_15_gram7_left := by decide +kernel

private def box6980_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram6_left 0 0 3 5 (-106233027878124) true).map Grid.toRows)
private def box6980_15_gram7_right : Option (Grid 12) := box6980_15_gram7_rightRows.map Grid.ofRows
private theorem box6980_15_gram7_right_eq : splitChild? row6980Orientation.signs box6980_15_gram6_left 0 0 3 5 (-106233027878124) true = box6980_15_gram7_right := by decide +kernel

private def box6980_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753))).map Grid.toRows)
private def box6980_15_gram8_run0 : Option (Grid 12) := box6980_15_gram8_run0Rows.map Grid.ofRows
private theorem box6980_15_gram8_run0_eq : (box6980_15_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753)) = box6980_15_gram8_run0 := by decide +kernel

private theorem box6980_15_gram8_run : box6980_15_gram7_left.bind (run row6980Orientation.signs 5 0x31858175518351638753) = box6980_15_gram8_run0 :=
  box6980_15_gram8_run0_eq

def box6980_15_gram8 : Tree 12 := .close 5 0x31858175518351638753
private theorem box6980_15_gram8_checked : box6980_15_gram8.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram8_run (by decide +kernel)

private def box6980_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram7_right.bind (run row6980Orientation.signs 8 0x3261725121708673706361537251718351836083875376538153))).map Grid.toRows)
private def box6980_15_gram9_run0 : Option (Grid 12) := box6980_15_gram9_run0Rows.map Grid.ofRows
private theorem box6980_15_gram9_run0_eq : (box6980_15_gram7_right.bind (run row6980Orientation.signs 8 0x3261725121708673706361537251718351836083875376538153)) = box6980_15_gram9_run0 := by decide +kernel

private def box6980_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram9_run0.bind (run row6980Orientation.signs 5 0x32617251217086737063))).map Grid.toRows)
private def box6980_15_gram9_run8 : Option (Grid 12) := box6980_15_gram9_run8Rows.map Grid.ofRows
private theorem box6980_15_gram9_run8_eq : (box6980_15_gram9_run0.bind (run row6980Orientation.signs 5 0x32617251217086737063)) = box6980_15_gram9_run8 := by decide +kernel

private theorem box6980_15_gram9_run : box6980_15_gram7_right.bind (run row6980Orientation.signs 13 0x3261725121708673706361537251718351836083875376538153) = box6980_15_gram9_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x3261725121708673706361537251718351836083875376538153 box6980_15_gram9_run0_eq (box6980_15_gram9_run8_eq)

private def box6980_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram9_run8 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram9_left : Option (Grid 12) := box6980_15_gram9_leftRows.map Grid.ofRows
private theorem box6980_15_gram9_left_eq : splitChild? row6980Orientation.signs box6980_15_gram9_run8 0 0 3 4 (40402294723171) false = box6980_15_gram9_left := by decide +kernel

private def box6980_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram9_run8 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram9_right : Option (Grid 12) := box6980_15_gram9_rightRows.map Grid.ofRows
private theorem box6980_15_gram9_right_eq : splitChild? row6980Orientation.signs box6980_15_gram9_run8 0 0 3 4 (40402294723171) true = box6980_15_gram9_right := by decide +kernel

private def box6980_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram9_left.bind (run row6980Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box6980_15_gram10_run0 : Option (Grid 12) := box6980_15_gram10_run0Rows.map Grid.ofRows
private theorem box6980_15_gram10_run0_eq : (box6980_15_gram9_left.bind (run row6980Orientation.signs 2 0x64304031)) = box6980_15_gram10_run0 := by decide +kernel

private theorem box6980_15_gram10_run : box6980_15_gram9_left.bind (run row6980Orientation.signs 2 0x64304031) = box6980_15_gram10_run0 :=
  box6980_15_gram10_run0_eq

private def box6980_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram10_run0 0 0 3 5 (-96893298464944) false).map Grid.toRows)
private def box6980_15_gram10_left : Option (Grid 12) := box6980_15_gram10_leftRows.map Grid.ofRows
private theorem box6980_15_gram10_left_eq : splitChild? row6980Orientation.signs box6980_15_gram10_run0 0 0 3 5 (-96893298464944) false = box6980_15_gram10_left := by decide +kernel

private def box6980_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram10_run0 0 0 3 5 (-96893298464944) true).map Grid.toRows)
private def box6980_15_gram10_right : Option (Grid 12) := box6980_15_gram10_rightRows.map Grid.ofRows
private theorem box6980_15_gram10_right_eq : splitChild? row6980Orientation.signs box6980_15_gram10_run0 0 0 3 5 (-96893298464944) true = box6980_15_gram10_right := by decide +kernel

private def box6980_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram10_left.bind (run row6980Orientation.signs 4 0x3185538151838153))).map Grid.toRows)
private def box6980_15_gram11_run0 : Option (Grid 12) := box6980_15_gram11_run0Rows.map Grid.ofRows
private theorem box6980_15_gram11_run0_eq : (box6980_15_gram10_left.bind (run row6980Orientation.signs 4 0x3185538151838153)) = box6980_15_gram11_run0 := by decide +kernel

private theorem box6980_15_gram11_run : box6980_15_gram10_left.bind (run row6980Orientation.signs 4 0x3185538151838153) = box6980_15_gram11_run0 :=
  box6980_15_gram11_run0_eq

def box6980_15_gram11 : Tree 12 := .close 4 0x3185538151838153
private theorem box6980_15_gram11_checked : box6980_15_gram11.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram11_run (by decide +kernel)

private def box6980_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram10_right.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a05184317431543180315031217071835183867370638753765381537153))).map Grid.toRows)
private def box6980_15_gram12_run0 : Option (Grid 12) := box6980_15_gram12_run0Rows.map Grid.ofRows
private theorem box6980_15_gram12_run0_eq : (box6980_15_gram10_right.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a05184317431543180315031217071835183867370638753765381537153)) = box6980_15_gram12_run0 := by decide +kernel

private def box6980_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run0.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a051843174315431803150312170))).map Grid.toRows)
private def box6980_15_gram12_run8 : Option (Grid 12) := box6980_15_gram12_run8Rows.map Grid.ofRows
private theorem box6980_15_gram12_run8_eq : (box6980_15_gram12_run0.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a051843174315431803150312170)) = box6980_15_gram12_run8 := by decide +kernel

private def box6980_15_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run8.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a861))).map Grid.toRows)
private def box6980_15_gram12_run16 : Option (Grid 12) := box6980_15_gram12_run16Rows.map Grid.ofRows
private theorem box6980_15_gram12_run16_eq : (box6980_15_gram12_run8.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a861)) = box6980_15_gram12_run16 := by decide +kernel

private def box6980_15_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run16.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410))).map Grid.toRows)
private def box6980_15_gram12_run24 : Option (Grid 12) := box6980_15_gram12_run24Rows.map Grid.ofRows
private theorem box6980_15_gram12_run24_eq : (box6980_15_gram12_run16.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410)) = box6980_15_gram12_run24 := by decide +kernel

private def box6980_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run24.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a071))).map Grid.toRows)
private def box6980_15_gram12_run32 : Option (Grid 12) := box6980_15_gram12_run32Rows.map Grid.ofRows
private theorem box6980_15_gram12_run32_eq : (box6980_15_gram12_run24.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a071)) = box6980_15_gram12_run32 := by decide +kernel

private def box6980_15_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run32.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230))).map Grid.toRows)
private def box6980_15_gram12_run40 : Option (Grid 12) := box6980_15_gram12_run40Rows.map Grid.ofRows
private theorem box6980_15_gram12_run40_eq : (box6980_15_gram12_run32.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230)) = box6980_15_gram12_run40 := by decide +kernel

private def box6980_15_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run40.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562))).map Grid.toRows)
private def box6980_15_gram12_run48 : Option (Grid 12) := box6980_15_gram12_run48Rows.map Grid.ofRows
private theorem box6980_15_gram12_run48_eq : (box6980_15_gram12_run40.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562)) = box6980_15_gram12_run48 := by decide +kernel

private def box6980_15_gram12_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run48.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086))).map Grid.toRows)
private def box6980_15_gram12_run56 : Option (Grid 12) := box6980_15_gram12_run56Rows.map Grid.ofRows
private theorem box6980_15_gram12_run56_eq : (box6980_15_gram12_run48.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086)) = box6980_15_gram12_run56 := by decide +kernel

private def box6980_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run56.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465))).map Grid.toRows)
private def box6980_15_gram12_run64 : Option (Grid 12) := box6980_15_gram12_run64Rows.map Grid.ofRows
private theorem box6980_15_gram12_run64_eq : (box6980_15_gram12_run56.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465)) = box6980_15_gram12_run64 := by decide +kernel

private def box6980_15_gram12_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run64.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461))).map Grid.toRows)
private def box6980_15_gram12_run72 : Option (Grid 12) := box6980_15_gram12_run72Rows.map Grid.ofRows
private theorem box6980_15_gram12_run72_eq : (box6980_15_gram12_run64.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461)) = box6980_15_gram12_run72 := by decide +kernel

private def box6980_15_gram12_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run72.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a27184614261425164304230))).map Grid.toRows)
private def box6980_15_gram12_run80 : Option (Grid 12) := box6980_15_gram12_run80Rows.map Grid.ofRows
private theorem box6980_15_gram12_run80_eq : (box6980_15_gram12_run72.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a27184614261425164304230)) = box6980_15_gram12_run80 := by decide +kernel

private def box6980_15_gram12_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram12_run80.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483))).map Grid.toRows)
private def box6980_15_gram12_run88 : Option (Grid 12) := box6980_15_gram12_run88Rows.map Grid.ofRows
private theorem box6980_15_gram12_run88_eq : (box6980_15_gram12_run80.bind (run row6980Orientation.signs 8 0x21b6b286b2a4b894b1949184a2747483)) = box6980_15_gram12_run88 := by decide +kernel

private theorem box6980_15_gram12_run : box6980_15_gram10_right.bind (run row6980Orientation.signs 96 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a05184317431543180315031217071835183867370638753765381537153) = box6980_15_gram12_run88 :=
  run_from_eq row6980Orientation.signs 8 88 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a05184317431543180315031217071835183867370638753765381537153 box6980_15_gram12_run0_eq (run_from_eq row6980Orientation.signs 8 80 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a051843174315431803150312170 box6980_15_gram12_run8_eq (run_from_eq row6980Orientation.signs 8 72 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a861 box6980_15_gram12_run16_eq (run_from_eq row6980Orientation.signs 8 64 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410 box6980_15_gram12_run24_eq (run_from_eq row6980Orientation.signs 8 56 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a071 box6980_15_gram12_run32_eq (run_from_eq row6980Orientation.signs 8 48 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230 box6980_15_gram12_run40_eq (run_from_eq row6980Orientation.signs 8 40 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562 box6980_15_gram12_run48_eq (run_from_eq row6980Orientation.signs 8 32 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086 box6980_15_gram12_run56_eq (run_from_eq row6980Orientation.signs 8 24 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465 box6980_15_gram12_run64_eq (run_from_eq row6980Orientation.signs 8 16 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461 box6980_15_gram12_run72_eq (run_from_eq row6980Orientation.signs 8 8 0x21b6b286b2a4b894b1949184a2747483b462b2a1a27184614261425164304230 box6980_15_gram12_run80_eq (box6980_15_gram12_run88_eq)))))))))))

def box6980_15_gram12 : Tree 12 := .close 96 0x21b6b286b2a4b894b1949184a2747483b462b2a1a2718461426142516430423064baa2b6b465b194a1544063b5625461a65132516521a570217064bab476b465a571a6517251652174a0217064baa086a17476539143b45174a0a870a086b562b162b432a65172516521a87021704230b286b3768265867370637653a571a07172514251325160316521827021705410b586b186b1a4a174748371536153a8617251a05184317431543180315031217071835183867370638753765381537153
private theorem box6980_15_gram12_checked : box6980_15_gram12.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram12_run (by decide +kernel)

def box6980_15_gram10 : Tree 12 := .split 2 0x64304031 3 5 (-96893298464944) box6980_15_gram11 box6980_15_gram12
private theorem box6980_15_gram10_checked : box6980_15_gram10.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram10_run box6980_15_gram10_left_eq box6980_15_gram10_right_eq box6980_15_gram11_checked box6980_15_gram12_checked

private def box6980_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram9_right.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b28682659384b562648184314031652182702170))).map Grid.toRows)
private def box6980_15_gram13_run0 : Option (Grid 12) := box6980_15_gram13_run0Rows.map Grid.ofRows
private theorem box6980_15_gram13_run0_eq : (box6980_15_gram9_right.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b28682659384b562648184314031652182702170)) = box6980_15_gram13_run0 := by decide +kernel

private def box6980_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram13_run0.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b2868265))).map Grid.toRows)
private def box6980_15_gram13_run8 : Option (Grid 12) := box6980_15_gram13_run8Rows.map Grid.ofRows
private theorem box6980_15_gram13_run8_eq : (box6980_15_gram13_run0.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b2868265)) = box6980_15_gram13_run8 := by decide +kernel

private def box6980_15_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram13_run8.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b470549842989785938592857453))).map Grid.toRows)
private def box6980_15_gram13_run16 : Option (Grid 12) := box6980_15_gram13_run16Rows.map Grid.ofRows
private theorem box6980_15_gram13_run16_eq : (box6980_15_gram13_run8.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b5989685967395436451b470549842989785938592857453)) = box6980_15_gram13_run16 := by decide +kernel

private def box6980_15_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram13_run16.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b598968596739543))).map Grid.toRows)
private def box6980_15_gram13_run24 : Option (Grid 12) := box6980_15_gram13_run24Rows.map Grid.ofRows
private theorem box6980_15_gram13_run24_eq : (box6980_15_gram13_run16.bind (run row6980Orientation.signs 8 0x42b6b476b265b56464b9b598968596739543)) = box6980_15_gram13_run24 := by decide +kernel

private def box6980_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram13_run24.bind (run row6980Orientation.signs 1 0x42b6))).map Grid.toRows)
private def box6980_15_gram13_run32 : Option (Grid 12) := box6980_15_gram13_run32Rows.map Grid.ofRows
private theorem box6980_15_gram13_run32_eq : (box6980_15_gram13_run24.bind (run row6980Orientation.signs 1 0x42b6)) = box6980_15_gram13_run32 := by decide +kernel

private theorem box6980_15_gram13_run : box6980_15_gram9_right.bind (run row6980Orientation.signs 33 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b28682659384b562648184314031652182702170) = box6980_15_gram13_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b28682659384b562648184314031652182702170 box6980_15_gram13_run0_eq (run_from_eq row6980Orientation.signs 8 17 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b2868265 box6980_15_gram13_run8_eq (run_from_eq row6980Orientation.signs 8 9 0x42b6b476b265b56464b9b5989685967395436451b470549842989785938592857453 box6980_15_gram13_run16_eq (run_from_eq row6980Orientation.signs 8 1 0x42b6b476b265b56464b9b598968596739543 box6980_15_gram13_run24_eq (box6980_15_gram13_run32_eq))))

def box6980_15_gram13 : Tree 12 := .close 33 0x42b6b476b265b56464b9b5989685967395436451b4705498429897859385928574539543b0625431423042105486b28682659384b562648184314031652182702170
private theorem box6980_15_gram13_checked : box6980_15_gram13.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram13_run (by decide +kernel)

def box6980_15_gram9 : Tree 12 := .split 13 0x3261725121708673706361537251718351836083875376538153 3 4 (40402294723171) box6980_15_gram10 box6980_15_gram13
private theorem box6980_15_gram9_checked : box6980_15_gram9.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram9_run box6980_15_gram9_left_eq box6980_15_gram9_right_eq box6980_15_gram10_checked box6980_15_gram13_checked

def box6980_15_gram7 : Tree 12 := .split 0 0x0 3 5 (-106233027878124) box6980_15_gram8 box6980_15_gram9
private theorem box6980_15_gram7_checked : box6980_15_gram7.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram7_run box6980_15_gram7_left_eq box6980_15_gram7_right_eq box6980_15_gram8_checked box6980_15_gram9_checked

private def box6980_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram6_right.bind (run row6980Orientation.signs 7 0x8270914372515421423042104031))).map Grid.toRows)
private def box6980_15_gram14_run0 : Option (Grid 12) := box6980_15_gram14_run0Rows.map Grid.ofRows
private theorem box6980_15_gram14_run0_eq : (box6980_15_gram6_right.bind (run row6980Orientation.signs 7 0x8270914372515421423042104031)) = box6980_15_gram14_run0 := by decide +kernel

private theorem box6980_15_gram14_run : box6980_15_gram6_right.bind (run row6980Orientation.signs 7 0x8270914372515421423042104031) = box6980_15_gram14_run0 :=
  box6980_15_gram14_run0_eq

private def box6980_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram14_run0 0 0 3 5 (-106233027878124) false).map Grid.toRows)
private def box6980_15_gram14_left : Option (Grid 12) := box6980_15_gram14_leftRows.map Grid.ofRows
private theorem box6980_15_gram14_left_eq : splitChild? row6980Orientation.signs box6980_15_gram14_run0 0 0 3 5 (-106233027878124) false = box6980_15_gram14_left := by decide +kernel

private def box6980_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram14_run0 0 0 3 5 (-106233027878124) true).map Grid.toRows)
private def box6980_15_gram14_right : Option (Grid 12) := box6980_15_gram14_rightRows.map Grid.ofRows
private theorem box6980_15_gram14_right_eq : splitChild? row6980Orientation.signs box6980_15_gram14_run0 0 0 3 5 (-106233027878124) true = box6980_15_gram14_right := by decide +kernel

private def box6980_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram14_left.bind (run row6980Orientation.signs 5 0x31858175518351638753))).map Grid.toRows)
private def box6980_15_gram15_run0 : Option (Grid 12) := box6980_15_gram15_run0Rows.map Grid.ofRows
private theorem box6980_15_gram15_run0_eq : (box6980_15_gram14_left.bind (run row6980Orientation.signs 5 0x31858175518351638753)) = box6980_15_gram15_run0 := by decide +kernel

private theorem box6980_15_gram15_run : box6980_15_gram14_left.bind (run row6980Orientation.signs 5 0x31858175518351638753) = box6980_15_gram15_run0 :=
  box6980_15_gram15_run0_eq

def box6980_15_gram15 : Tree 12 := .close 5 0x31858175518351638753
private theorem box6980_15_gram15_checked : box6980_15_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram15_run (by decide +kernel)

private def box6980_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram14_right.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b28697859385718351836083867354737063875376537453815395415431))).map Grid.toRows)
private def box6980_15_gram16_run0 : Option (Grid 12) := box6980_15_gram16_run0Rows.map Grid.ofRows
private theorem box6980_15_gram16_run0_eq : (box6980_15_gram14_right.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b28697859385718351836083867354737063875376537453815395415431)) = box6980_15_gram16_run0 := by decide +kernel

private def box6980_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run0.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b286978593857183518360838673))).map Grid.toRows)
private def box6980_15_gram16_run8 : Option (Grid 12) := box6980_15_gram16_run8Rows.map Grid.ofRows
private theorem box6980_15_gram16_run8_eq : (box6980_15_gram16_run0.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b286978593857183518360838673)) = box6980_15_gram16_run8 := by decide +kernel

private def box6980_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run8.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b062725184318270))).map Grid.toRows)
private def box6980_15_gram16_run16 : Option (Grid 12) := box6980_15_gram16_run16Rows.map Grid.ofRows
private theorem box6980_15_gram16_run16_eq : (box6980_15_gram16_run8.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b062725184318270)) = box6980_15_gram16_run16 := by decide +kernel

private def box6980_15_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run16.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b286))).map Grid.toRows)
private def box6980_15_gram16_run24 : Option (Grid 12) := box6980_15_gram16_run24Rows.map Grid.ofRows
private theorem box6980_15_gram16_run24_eq : (box6980_15_gram16_run16.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b286)) = box6980_15_gram16_run24 := by decide +kernel

private def box6980_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run24.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543))).map Grid.toRows)
private def box6980_15_gram16_run32 : Option (Grid 12) := box6980_15_gram16_run32Rows.map Grid.ofRows
private theorem box6980_15_gram16_run32_eq : (box6980_15_gram16_run24.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543)) = box6980_15_gram16_run32 := by decide +kernel

private def box6980_15_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run32.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b5989785))).map Grid.toRows)
private def box6980_15_gram16_run40 : Option (Grid 12) := box6980_15_gram16_run40Rows.map Grid.ofRows
private theorem box6980_15_gram16_run40_eq : (box6980_15_gram16_run32.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b5989785)) = box6980_15_gram16_run40 := by decide +kernel

private def box6980_15_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run40.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b5645493954391439172))).map Grid.toRows)
private def box6980_15_gram16_run48 : Option (Grid 12) := box6980_15_gram16_run48Rows.map Grid.ofRows
private theorem box6980_15_gram16_run48_eq : (box6980_15_gram16_run40.bind (run row6980Orientation.signs 8 0x21b6b2959285b194b5645493954391439172)) = box6980_15_gram16_run48 := by decide +kernel

private def box6980_15_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram16_run48.bind (run row6980Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box6980_15_gram16_run56 : Option (Grid 12) := box6980_15_gram16_run56Rows.map Grid.ofRows
private theorem box6980_15_gram16_run56_eq : (box6980_15_gram16_run48.bind (run row6980Orientation.signs 1 0x21b6)) = box6980_15_gram16_run56 := by decide +kernel

private theorem box6980_15_gram16_run : box6980_15_gram14_right.bind (run row6980Orientation.signs 57 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b28697859385718351836083867354737063875376537453815395415431) = box6980_15_gram16_run56 :=
  run_from_eq row6980Orientation.signs 8 49 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b28697859385718351836083867354737063875376537453815395415431 box6980_15_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 41 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b286978593857183518360838673 box6980_15_gram16_run8_eq (run_from_eq row6980Orientation.signs 8 33 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b062725184318270 box6980_15_gram16_run16_eq (run_from_eq row6980Orientation.signs 8 25 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b286 box6980_15_gram16_run24_eq (run_from_eq row6980Orientation.signs 8 17 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543 box6980_15_gram16_run32_eq (run_from_eq row6980Orientation.signs 8 9 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b5989785 box6980_15_gram16_run40_eq (run_from_eq row6980Orientation.signs 8 1 0x21b6b2959285b194b5645493954391439172 box6980_15_gram16_run48_eq (box6980_15_gram16_run56_eq)))))))

def box6980_15_gram16 : Tree 12 := .close 57 0x21b6b2959285b194b564549395439143917264516521b4708270217064b9b598978596859385928596738673706397539543b062765172516521b47021705498b2869385715361539543b0627251843182702170b28697859385718351836083867354737063875376537453815395415431
private theorem box6980_15_gram16_checked : box6980_15_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram16_run (by decide +kernel)

def box6980_15_gram14 : Tree 12 := .split 7 0x8270914372515421423042104031 3 5 (-106233027878124) box6980_15_gram15 box6980_15_gram16
private theorem box6980_15_gram14_checked : box6980_15_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram14_run box6980_15_gram14_left_eq box6980_15_gram14_right_eq box6980_15_gram15_checked box6980_15_gram16_checked

def box6980_15_gram6 : Tree 12 := .split 3 0x547151838753 3 4 (50928217492741) box6980_15_gram7 box6980_15_gram14
private theorem box6980_15_gram6_checked : box6980_15_gram6.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram6_run box6980_15_gram6_left_eq box6980_15_gram6_right_eq box6980_15_gram7_checked box6980_15_gram14_checked

private def box6980_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram5_right.bind (run row6980Orientation.signs 4 0x8175875353715173))).map Grid.toRows)
private def box6980_15_gram17_run0 : Option (Grid 12) := box6980_15_gram17_run0Rows.map Grid.ofRows
private theorem box6980_15_gram17_run0_eq : (box6980_15_gram5_right.bind (run row6980Orientation.signs 4 0x8175875353715173)) = box6980_15_gram17_run0 := by decide +kernel

private theorem box6980_15_gram17_run : box6980_15_gram5_right.bind (run row6980Orientation.signs 4 0x8175875353715173) = box6980_15_gram17_run0 :=
  box6980_15_gram17_run0_eq

private def box6980_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram17_run0 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram17_left : Option (Grid 12) := box6980_15_gram17_leftRows.map Grid.ofRows
private theorem box6980_15_gram17_left_eq : splitChild? row6980Orientation.signs box6980_15_gram17_run0 0 0 3 4 (50928217492741) false = box6980_15_gram17_left := by decide +kernel

private def box6980_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram17_run0 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram17_right : Option (Grid 12) := box6980_15_gram17_rightRows.map Grid.ofRows
private theorem box6980_15_gram17_right_eq : splitChild? row6980Orientation.signs box6980_15_gram17_run0 0 0 3 4 (50928217492741) true = box6980_15_gram17_right := by decide +kernel

private theorem box6980_15_gram18_run : box6980_15_gram17_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram17_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram17_left

private def box6980_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram17_left 0 0 3 5 (-74401312016588) false).map Grid.toRows)
private def box6980_15_gram18_left : Option (Grid 12) := box6980_15_gram18_leftRows.map Grid.ofRows
private theorem box6980_15_gram18_left_eq : splitChild? row6980Orientation.signs box6980_15_gram17_left 0 0 3 5 (-74401312016588) false = box6980_15_gram18_left := by decide +kernel

private def box6980_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram17_left 0 0 3 5 (-74401312016588) true).map Grid.toRows)
private def box6980_15_gram18_right : Option (Grid 12) := box6980_15_gram18_rightRows.map Grid.ofRows
private theorem box6980_15_gram18_right_eq : splitChild? row6980Orientation.signs box6980_15_gram17_left 0 0 3 5 (-74401312016588) true = box6980_15_gram18_right := by decide +kernel

private def box6980_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram18_left.bind (run row6980Orientation.signs 8 0xb062325165212170b28672518270217072518031518360838673706387537653815371536153))).map Grid.toRows)
private def box6980_15_gram19_run0 : Option (Grid 12) := box6980_15_gram19_run0Rows.map Grid.ofRows
private theorem box6980_15_gram19_run0_eq : (box6980_15_gram18_left.bind (run row6980Orientation.signs 8 0xb062325165212170b28672518270217072518031518360838673706387537653815371536153)) = box6980_15_gram19_run0 := by decide +kernel

private def box6980_15_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram19_run0.bind (run row6980Orientation.signs 8 0xb062325165212170b286725182702170725180315183))).map Grid.toRows)
private def box6980_15_gram19_run8 : Option (Grid 12) := box6980_15_gram19_run8Rows.map Grid.ofRows
private theorem box6980_15_gram19_run8_eq : (box6980_15_gram19_run0.bind (run row6980Orientation.signs 8 0xb062325165212170b286725182702170725180315183)) = box6980_15_gram19_run8 := by decide +kernel

private def box6980_15_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram19_run8.bind (run row6980Orientation.signs 3 0xb06232516521))).map Grid.toRows)
private def box6980_15_gram19_run16 : Option (Grid 12) := box6980_15_gram19_run16Rows.map Grid.ofRows
private theorem box6980_15_gram19_run16_eq : (box6980_15_gram19_run8.bind (run row6980Orientation.signs 3 0xb06232516521)) = box6980_15_gram19_run16 := by decide +kernel

private theorem box6980_15_gram19_run : box6980_15_gram18_left.bind (run row6980Orientation.signs 19 0xb062325165212170b28672518270217072518031518360838673706387537653815371536153) = box6980_15_gram19_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0xb062325165212170b28672518270217072518031518360838673706387537653815371536153 box6980_15_gram19_run0_eq (run_from_eq row6980Orientation.signs 8 3 0xb062325165212170b286725182702170725180315183 box6980_15_gram19_run8_eq (box6980_15_gram19_run16_eq))

private def box6980_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram19_run16 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram19_left : Option (Grid 12) := box6980_15_gram19_leftRows.map Grid.ofRows
private theorem box6980_15_gram19_left_eq : splitChild? row6980Orientation.signs box6980_15_gram19_run16 0 0 3 4 (40402294723171) false = box6980_15_gram19_left := by decide +kernel

private def box6980_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram19_run16 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram19_right : Option (Grid 12) := box6980_15_gram19_rightRows.map Grid.ofRows
private theorem box6980_15_gram19_right_eq : splitChild? row6980Orientation.signs box6980_15_gram19_run16 0 0 3 4 (40402294723171) true = box6980_15_gram19_right := by decide +kernel

private def box6980_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram19_left.bind (run row6980Orientation.signs 8 0xa571a270a174a07174214230a174743142314031))).map Grid.toRows)
private def box6980_15_gram20_run0 : Option (Grid 12) := box6980_15_gram20_run0Rows.map Grid.ofRows
private theorem box6980_15_gram20_run0_eq : (box6980_15_gram19_left.bind (run row6980Orientation.signs 8 0xa571a270a174a07174214230a174743142314031)) = box6980_15_gram20_run0 := by decide +kernel

private def box6980_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram20_run0.bind (run row6980Orientation.signs 2 0xa571a270))).map Grid.toRows)
private def box6980_15_gram20_run8 : Option (Grid 12) := box6980_15_gram20_run8Rows.map Grid.ofRows
private theorem box6980_15_gram20_run8_eq : (box6980_15_gram20_run0.bind (run row6980Orientation.signs 2 0xa571a270)) = box6980_15_gram20_run8 := by decide +kernel

private theorem box6980_15_gram20_run : box6980_15_gram19_left.bind (run row6980Orientation.signs 10 0xa571a270a174a07174214230a174743142314031) = box6980_15_gram20_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0xa571a270a174a07174214230a174743142314031 box6980_15_gram20_run0_eq (box6980_15_gram20_run8_eq)

private def box6980_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram20_run8 0 0 1 5 (-39365759477960) false).map Grid.toRows)
private def box6980_15_gram20_left : Option (Grid 12) := box6980_15_gram20_leftRows.map Grid.ofRows
private theorem box6980_15_gram20_left_eq : splitChild? row6980Orientation.signs box6980_15_gram20_run8 0 0 1 5 (-39365759477960) false = box6980_15_gram20_left := by decide +kernel

private def box6980_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram20_run8 0 0 1 5 (-39365759477960) true).map Grid.toRows)
private def box6980_15_gram20_right : Option (Grid 12) := box6980_15_gram20_rightRows.map Grid.ofRows
private theorem box6980_15_gram20_right_eq : splitChild? row6980Orientation.signs box6980_15_gram20_run8 0 0 1 5 (-39365759477960) true = box6980_15_gram20_right := by decide +kernel

private def box6980_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram20_left.bind (run row6980Orientation.signs 1 0x3185))).map Grid.toRows)
private def box6980_15_gram21_run0 : Option (Grid 12) := box6980_15_gram21_run0Rows.map Grid.ofRows
private theorem box6980_15_gram21_run0_eq : (box6980_15_gram20_left.bind (run row6980Orientation.signs 1 0x3185)) = box6980_15_gram21_run0 := by decide +kernel

private theorem box6980_15_gram21_run : box6980_15_gram20_left.bind (run row6980Orientation.signs 1 0x3185) = box6980_15_gram21_run0 :=
  box6980_15_gram21_run0_eq

def box6980_15_gram21 : Tree 12 := .close 1 0x3185
private theorem box6980_15_gram21_checked : box6980_15_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram21_run (by decide +kernel)

private def box6980_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram20_right.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521217071536153a2517251a05154315031))).map Grid.toRows)
private def box6980_15_gram22_run0 : Option (Grid 12) := box6980_15_gram22_run0Rows.map Grid.ofRows
private theorem box6980_15_gram22_run0_eq : (box6980_15_gram20_right.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521217071536153a2517251a05154315031)) = box6980_15_gram22_run0 := by decide +kernel

private def box6980_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_run0.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521))).map Grid.toRows)
private def box6980_15_gram22_run8 : Option (Grid 12) := box6980_15_gram22_run8Rows.map Grid.ofRows
private theorem box6980_15_gram22_run8_eq : (box6980_15_gram22_run0.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521)) = box6980_15_gram22_run8 := by decide +kernel

private def box6980_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_run8.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a174725132517421))).map Grid.toRows)
private def box6980_15_gram22_run16 : Option (Grid 12) := box6980_15_gram22_run16Rows.map Grid.ofRows
private theorem box6980_15_gram22_run16_eq : (box6980_15_gram22_run8.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a174725132517421)) = box6980_15_gram22_run16 := by decide +kernel

private def box6980_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_run16.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a2717421))).map Grid.toRows)
private def box6980_15_gram22_run24 : Option (Grid 12) := box6980_15_gram22_run24Rows.map Grid.ofRows
private theorem box6980_15_gram22_run24_eq : (box6980_15_gram22_run16.bind (run row6980Orientation.signs 8 0xb162a571b1a8b286a870a071a821a174a2717421)) = box6980_15_gram22_run24 := by decide +kernel

private def box6980_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_run24.bind (run row6980Orientation.signs 2 0xb162a571))).map Grid.toRows)
private def box6980_15_gram22_run32 : Option (Grid 12) := box6980_15_gram22_run32Rows.map Grid.ofRows
private theorem box6980_15_gram22_run32_eq : (box6980_15_gram22_run24.bind (run row6980Orientation.signs 2 0xb162a571)) = box6980_15_gram22_run32 := by decide +kernel

private theorem box6980_15_gram22_run : box6980_15_gram20_right.bind (run row6980Orientation.signs 34 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521217071536153a2517251a05154315031) = box6980_15_gram22_run32 :=
  run_from_eq row6980Orientation.signs 8 26 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521217071536153a2517251a05154315031 box6980_15_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 18 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521 box6980_15_gram22_run8_eq (run_from_eq row6980Orientation.signs 8 10 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a174725132517421 box6980_15_gram22_run16_eq (run_from_eq row6980Orientation.signs 8 2 0xb162a571b1a8b286a870a071a821a174a2717421 box6980_15_gram22_run24_eq (box6980_15_gram22_run32_eq))))

private def box6980_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram22_run32 0 0 3 5 (-80977440534176) false).map Grid.toRows)
private def box6980_15_gram22_left : Option (Grid 12) := box6980_15_gram22_leftRows.map Grid.ofRows
private theorem box6980_15_gram22_left_eq : splitChild? row6980Orientation.signs box6980_15_gram22_run32 0 0 3 5 (-80977440534176) false = box6980_15_gram22_left := by decide +kernel

private def box6980_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram22_run32 0 0 3 5 (-80977440534176) true).map Grid.toRows)
private def box6980_15_gram22_right : Option (Grid 12) := box6980_15_gram22_rightRows.map Grid.ofRows
private theorem box6980_15_gram22_right_eq : splitChild? row6980Orientation.signs box6980_15_gram22_run32 0 0 3 5 (-80977440534176) true = box6980_15_gram22_right := by decide +kernel

private def box6980_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170b5867183706387537653815371536153))).map Grid.toRows)
private def box6980_15_gram23_run0 : Option (Grid 12) := box6980_15_gram23_run0Rows.map Grid.ofRows
private theorem box6980_15_gram23_run0_eq : (box6980_15_gram22_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170b5867183706387537653815371536153)) = box6980_15_gram23_run0 := by decide +kernel

private def box6980_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram23_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170))).map Grid.toRows)
private def box6980_15_gram23_run8 : Option (Grid 12) := box6980_15_gram23_run8Rows.map Grid.ofRows
private theorem box6980_15_gram23_run8_eq : (box6980_15_gram23_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170)) = box6980_15_gram23_run8 := by decide +kernel

private def box6980_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram23_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153))).map Grid.toRows)
private def box6980_15_gram23_run16 : Option (Grid 12) := box6980_15_gram23_run16Rows.map Grid.ofRows
private theorem box6980_15_gram23_run16_eq : (box6980_15_gram23_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153)) = box6980_15_gram23_run16 := by decide +kernel

private def box6980_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram23_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b45164516521))).map Grid.toRows)
private def box6980_15_gram23_run24 : Option (Grid 12) := box6980_15_gram23_run24Rows.map Grid.ofRows
private theorem box6980_15_gram23_run24_eq : (box6980_15_gram23_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b45164516521)) = box6980_15_gram23_run24 := by decide +kernel

private def box6980_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram23_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164ba))).map Grid.toRows)
private def box6980_15_gram23_run32 : Option (Grid 12) := box6980_15_gram23_run32Rows.map Grid.ofRows
private theorem box6980_15_gram23_run32_eq : (box6980_15_gram23_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b1949184a27474634263b4624281a271846164ba)) = box6980_15_gram23_run32 := by decide +kernel

private def box6980_15_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram23_run32.bind (run row6980Orientation.signs 4 0x21b6b2a4b1949184))).map Grid.toRows)
private def box6980_15_gram23_run40 : Option (Grid 12) := box6980_15_gram23_run40Rows.map Grid.ofRows
private theorem box6980_15_gram23_run40_eq : (box6980_15_gram23_run32.bind (run row6980Orientation.signs 4 0x21b6b2a4b1949184)) = box6980_15_gram23_run40 := by decide +kernel

private theorem box6980_15_gram23_run : box6980_15_gram22_left.bind (run row6980Orientation.signs 44 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170b5867183706387537653815371536153) = box6980_15_gram23_run40 :=
  run_from_eq row6980Orientation.signs 8 36 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170b5867183706387537653815371536153 box6980_15_gram23_run0_eq (run_from_eq row6980Orientation.signs 8 28 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170 box6980_15_gram23_run8_eq (run_from_eq row6980Orientation.signs 8 20 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153 box6980_15_gram23_run16_eq (run_from_eq row6980Orientation.signs 8 12 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b45164516521 box6980_15_gram23_run24_eq (run_from_eq row6980Orientation.signs 8 4 0x21b6b2a4b1949184a27474634263b4624281a271846164ba box6980_15_gram23_run32_eq (box6980_15_gram23_run40_eq)))))

def box6980_15_gram23 : Tree 12 := .close 44 0x21b6b2a4b1949184a27474634263b4624281a271846164baa2b6b286b4766153a651b451645165215421827021704230b1a4a17476536153b5627251325184317431652174212170b5867183706387537653815371536153
private theorem box6980_15_gram23_checked : box6980_15_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram23_run (by decide +kernel)

private def box6980_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram22_right.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586b1a4a174867370638753765371536153))).map Grid.toRows)
private def box6980_15_gram24_run0 : Option (Grid 12) := box6980_15_gram24_run0Rows.map Grid.ofRows
private theorem box6980_15_gram24_run0_eq : (box6980_15_gram22_right.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586b1a4a174867370638753765371536153)) = box6980_15_gram24_run0 := by decide +kernel

private def box6980_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram24_run0.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586))).map Grid.toRows)
private def box6980_15_gram24_run8 : Option (Grid 12) := box6980_15_gram24_run8Rows.map Grid.ofRows
private theorem box6980_15_gram24_run8_eq : (box6980_15_gram24_run0.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586)) = box6980_15_gram24_run8 := by decide +kernel

private def box6980_15_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram24_run8.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451))).map Grid.toRows)
private def box6980_15_gram24_run16 : Option (Grid 12) := box6980_15_gram24_run16Rows.map Grid.ofRows
private theorem box6980_15_gram24_run16_eq : (box6980_15_gram24_run8.bind (run row6980Orientation.signs 8 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451)) = box6980_15_gram24_run16 := by decide +kernel

private def box6980_15_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram24_run16.bind (run row6980Orientation.signs 8 0x72a4a274a264a654748342638461546164517251325165215421423021303210))).map Grid.toRows)
private def box6980_15_gram24_run24 : Option (Grid 12) := box6980_15_gram24_run24Rows.map Grid.ofRows
private theorem box6980_15_gram24_run24_eq : (box6980_15_gram24_run16.bind (run row6980Orientation.signs 8 0x72a4a274a264a654748342638461546164517251325165215421423021303210)) = box6980_15_gram24_run24 := by decide +kernel

private def box6980_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram24_run24.bind (run row6980Orientation.signs 8 0x72a4a274a264a6547483426384615461))).map Grid.toRows)
private def box6980_15_gram24_run32 : Option (Grid 12) := box6980_15_gram24_run32Rows.map Grid.ofRows
private theorem box6980_15_gram24_run32_eq : (box6980_15_gram24_run24.bind (run row6980Orientation.signs 8 0x72a4a274a264a6547483426384615461)) = box6980_15_gram24_run32 := by decide +kernel

private theorem box6980_15_gram24_run : box6980_15_gram22_right.bind (run row6980Orientation.signs 40 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586b1a4a174867370638753765371536153) = box6980_15_gram24_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586b1a4a174867370638753765371536153 box6980_15_gram24_run0_eq (run_from_eq row6980Orientation.signs 8 24 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586 box6980_15_gram24_run8_eq (run_from_eq row6980Orientation.signs 8 16 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451 box6980_15_gram24_run16_eq (run_from_eq row6980Orientation.signs 8 8 0x72a4a274a264a654748342638461546164517251325165215421423021303210 box6980_15_gram24_run24_eq (box6980_15_gram24_run32_eq))))

def box6980_15_gram24 : Tree 12 := .close 40 0x72a4a274a264a65474834263846154616451725132516521542142302130321064baa2b6b4766153a671a651b4516451325184316521742154212170b786b586b1a4a174867370638753765371536153
private theorem box6980_15_gram24_checked : box6980_15_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram24_run (by decide +kernel)

def box6980_15_gram22 : Tree 12 := .split 34 0xb162a571b1a8b286a870a071a821a174a27174218270217042308265a1747251325174212170423070637653b562725132516521217071536153a2517251a05154315031 3 5 (-80977440534176) box6980_15_gram23 box6980_15_gram24
private theorem box6980_15_gram22_checked : box6980_15_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram22_run box6980_15_gram22_left_eq box6980_15_gram22_right_eq box6980_15_gram23_checked box6980_15_gram24_checked

def box6980_15_gram20 : Tree 12 := .split 10 0xa571a270a174a07174214230a174743142314031 1 5 (-39365759477960) box6980_15_gram21 box6980_15_gram22
private theorem box6980_15_gram20_checked : box6980_15_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram20_run box6980_15_gram20_left_eq box6980_15_gram20_right_eq box6980_15_gram21_checked box6980_15_gram22_checked

private def box6980_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram19_right.bind (run row6980Orientation.signs 8 0x654164b9549896859673954354319780b4709785938490847483548354739043904184314031))).map Grid.toRows)
private def box6980_15_gram25_run0 : Option (Grid 12) := box6980_15_gram25_run0Rows.map Grid.ofRows
private theorem box6980_15_gram25_run0_eq : (box6980_15_gram19_right.bind (run row6980Orientation.signs 8 0x654164b9549896859673954354319780b4709785938490847483548354739043904184314031)) = box6980_15_gram25_run0 := by decide +kernel

private def box6980_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram25_run0.bind (run row6980Orientation.signs 8 0x654164b9549896859673954354319780b47097859384))).map Grid.toRows)
private def box6980_15_gram25_run8 : Option (Grid 12) := box6980_15_gram25_run8Rows.map Grid.ofRows
private theorem box6980_15_gram25_run8_eq : (box6980_15_gram25_run0.bind (run row6980Orientation.signs 8 0x654164b9549896859673954354319780b47097859384)) = box6980_15_gram25_run8 := by decide +kernel

private def box6980_15_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram25_run8.bind (run row6980Orientation.signs 3 0x654164b95498))).map Grid.toRows)
private def box6980_15_gram25_run16 : Option (Grid 12) := box6980_15_gram25_run16Rows.map Grid.ofRows
private theorem box6980_15_gram25_run16_eq : (box6980_15_gram25_run8.bind (run row6980Orientation.signs 3 0x654164b95498)) = box6980_15_gram25_run16 := by decide +kernel

private theorem box6980_15_gram25_run : box6980_15_gram19_right.bind (run row6980Orientation.signs 19 0x654164b9549896859673954354319780b4709785938490847483548354739043904184314031) = box6980_15_gram25_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x654164b9549896859673954354319780b4709785938490847483548354739043904184314031 box6980_15_gram25_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x654164b9549896859673954354319780b47097859384 box6980_15_gram25_run8_eq (box6980_15_gram25_run16_eq))

def box6980_15_gram25 : Tree 12 := .close 19 0x654164b9549896859673954354319780b4709785938490847483548354739043904184314031
private theorem box6980_15_gram25_checked : box6980_15_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram25_run (by decide +kernel)

def box6980_15_gram19 : Tree 12 := .split 19 0xb062325165212170b28672518270217072518031518360838673706387537653815371536153 3 4 (40402294723171) box6980_15_gram20 box6980_15_gram25
private theorem box6980_15_gram19_checked : box6980_15_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram19_run box6980_15_gram19_left_eq box6980_15_gram19_right_eq box6980_15_gram20_checked box6980_15_gram25_checked

private def box6980_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram18_right.bind (run row6980Orientation.signs 5 0x53878753537151737153))).map Grid.toRows)
private def box6980_15_gram26_run0 : Option (Grid 12) := box6980_15_gram26_run0Rows.map Grid.ofRows
private theorem box6980_15_gram26_run0_eq : (box6980_15_gram18_right.bind (run row6980Orientation.signs 5 0x53878753537151737153)) = box6980_15_gram26_run0 := by decide +kernel

private theorem box6980_15_gram26_run : box6980_15_gram18_right.bind (run row6980Orientation.signs 5 0x53878753537151737153) = box6980_15_gram26_run0 :=
  box6980_15_gram26_run0_eq

def box6980_15_gram26 : Tree 12 := .close 5 0x53878753537151737153
private theorem box6980_15_gram26_checked : box6980_15_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram26_run (by decide +kernel)

def box6980_15_gram18 : Tree 12 := .split 0 0x0 3 5 (-74401312016588) box6980_15_gram19 box6980_15_gram26
private theorem box6980_15_gram18_checked : box6980_15_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram18_run box6980_15_gram18_left_eq box6980_15_gram18_right_eq box6980_15_gram19_checked box6980_15_gram26_checked

private def box6980_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram17_right.bind (run row6980Orientation.signs 8 0x539493845374935484738753435153415431548354738431))).map Grid.toRows)
private def box6980_15_gram27_run0 : Option (Grid 12) := box6980_15_gram27_run0Rows.map Grid.ofRows
private theorem box6980_15_gram27_run0_eq : (box6980_15_gram17_right.bind (run row6980Orientation.signs 8 0x539493845374935484738753435153415431548354738431)) = box6980_15_gram27_run0 := by decide +kernel

private def box6980_15_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram27_run0.bind (run row6980Orientation.signs 4 0x5394938453749354))).map Grid.toRows)
private def box6980_15_gram27_run8 : Option (Grid 12) := box6980_15_gram27_run8Rows.map Grid.ofRows
private theorem box6980_15_gram27_run8_eq : (box6980_15_gram27_run0.bind (run row6980Orientation.signs 4 0x5394938453749354)) = box6980_15_gram27_run8 := by decide +kernel

private theorem box6980_15_gram27_run : box6980_15_gram17_right.bind (run row6980Orientation.signs 12 0x539493845374935484738753435153415431548354738431) = box6980_15_gram27_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x539493845374935484738753435153415431548354738431 box6980_15_gram27_run0_eq (box6980_15_gram27_run8_eq)

def box6980_15_gram27 : Tree 12 := .close 12 0x539493845374935484738753435153415431548354738431
private theorem box6980_15_gram27_checked : box6980_15_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram27_run (by decide +kernel)

def box6980_15_gram17 : Tree 12 := .split 4 0x8175875353715173 3 4 (50928217492741) box6980_15_gram18 box6980_15_gram27
private theorem box6980_15_gram17_checked : box6980_15_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram17_run box6980_15_gram17_left_eq box6980_15_gram17_right_eq box6980_15_gram18_checked box6980_15_gram27_checked

def box6980_15_gram5 : Tree 12 := .split 1 0x6431 3 5 (-87553569051764) box6980_15_gram6 box6980_15_gram17
private theorem box6980_15_gram5_checked : box6980_15_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram5_run box6980_15_gram5_left_eq box6980_15_gram5_right_eq box6980_15_gram6_checked box6980_15_gram17_checked

private def box6980_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram4_right.bind (run row6980Orientation.signs 8 0x73657683658386738753765376436451435153415498954354714351653184319384518381538431817553745183534154315183547153415421743042304210547364314031))).map Grid.toRows)
private def box6980_15_gram28_run0 : Option (Grid 12) := box6980_15_gram28_run0Rows.map Grid.ofRows
private theorem box6980_15_gram28_run0_eq : (box6980_15_gram4_right.bind (run row6980Orientation.signs 8 0x73657683658386738753765376436451435153415498954354714351653184319384518381538431817553745183534154315183547153415421743042304210547364314031)) = box6980_15_gram28_run0 := by decide +kernel

private def box6980_15_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram28_run0.bind (run row6980Orientation.signs 8 0x736576836583867387537653764364514351534154989543547143516531843193845183815384318175537451835341543151835471))).map Grid.toRows)
private def box6980_15_gram28_run8 : Option (Grid 12) := box6980_15_gram28_run8Rows.map Grid.ofRows
private theorem box6980_15_gram28_run8_eq : (box6980_15_gram28_run0.bind (run row6980Orientation.signs 8 0x736576836583867387537653764364514351534154989543547143516531843193845183815384318175537451835341543151835471)) = box6980_15_gram28_run8 := by decide +kernel

private def box6980_15_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram28_run8.bind (run row6980Orientation.signs 8 0x7365768365838673875376537643645143515341549895435471435165318431938451838153))).map Grid.toRows)
private def box6980_15_gram28_run16 : Option (Grid 12) := box6980_15_gram28_run16Rows.map Grid.ofRows
private theorem box6980_15_gram28_run16_eq : (box6980_15_gram28_run8.bind (run row6980Orientation.signs 8 0x7365768365838673875376537643645143515341549895435471435165318431938451838153)) = box6980_15_gram28_run16 := by decide +kernel

private def box6980_15_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram28_run16.bind (run row6980Orientation.signs 8 0x73657683658386738753765376436451435153415498))).map Grid.toRows)
private def box6980_15_gram28_run24 : Option (Grid 12) := box6980_15_gram28_run24Rows.map Grid.ofRows
private theorem box6980_15_gram28_run24_eq : (box6980_15_gram28_run16.bind (run row6980Orientation.signs 8 0x73657683658386738753765376436451435153415498)) = box6980_15_gram28_run24 := by decide +kernel

private def box6980_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram28_run24.bind (run row6980Orientation.signs 3 0x736576836583))).map Grid.toRows)
private def box6980_15_gram28_run32 : Option (Grid 12) := box6980_15_gram28_run32Rows.map Grid.ofRows
private theorem box6980_15_gram28_run32_eq : (box6980_15_gram28_run24.bind (run row6980Orientation.signs 3 0x736576836583)) = box6980_15_gram28_run32 := by decide +kernel

private theorem box6980_15_gram28_run : box6980_15_gram4_right.bind (run row6980Orientation.signs 35 0x73657683658386738753765376436451435153415498954354714351653184319384518381538431817553745183534154315183547153415421743042304210547364314031) = box6980_15_gram28_run32 :=
  run_from_eq row6980Orientation.signs 8 27 0x73657683658386738753765376436451435153415498954354714351653184319384518381538431817553745183534154315183547153415421743042304210547364314031 box6980_15_gram28_run0_eq (run_from_eq row6980Orientation.signs 8 19 0x736576836583867387537653764364514351534154989543547143516531843193845183815384318175537451835341543151835471 box6980_15_gram28_run8_eq (run_from_eq row6980Orientation.signs 8 11 0x7365768365838673875376537643645143515341549895435471435165318431938451838153 box6980_15_gram28_run16_eq (run_from_eq row6980Orientation.signs 8 3 0x73657683658386738753765376436451435153415498 box6980_15_gram28_run24_eq (box6980_15_gram28_run32_eq))))

def box6980_15_gram28 : Tree 12 := .close 35 0x73657683658386738753765376436451435153415498954354714351653184319384518381538431817553745183534154315183547153415421743042304210547364314031
private theorem box6980_15_gram28_checked : box6980_15_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram28_run (by decide +kernel)

def box6980_15_gram4 : Tree 12 := .split 14 0x51868175657151866571518681756571518665715183537181755173 3 4 (71980063031881) box6980_15_gram5 box6980_15_gram28
private theorem box6980_15_gram4_checked : box6980_15_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram4_run box6980_15_gram4_left_eq box6980_15_gram4_right_eq box6980_15_gram5_checked box6980_15_gram28_checked

def box6980_15_gram2 : Tree 12 := .split 0 0x0 3 5 (-124912486704484) box6980_15_gram3 box6980_15_gram4
private theorem box6980_15_gram2_checked : box6980_15_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram2_run box6980_15_gram2_left_eq box6980_15_gram2_right_eq box6980_15_gram3_checked box6980_15_gram4_checked

private def box6980_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_15_gram29_run0 : Option (Grid 12) := box6980_15_gram29_run0Rows.map Grid.ofRows
private theorem box6980_15_gram29_run0_eq : (box6980_15_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_15_gram29_run0 := by decide +kernel

private theorem box6980_15_gram29_run : box6980_15_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_15_gram29_run0 :=
  box6980_15_gram29_run0_eq

def box6980_15_gram29 : Tree 12 := .close 1 0x3041
private theorem box6980_15_gram29_checked : box6980_15_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram29_run (by decide +kernel)

def box6980_15_gram1 : Tree 12 := .split 24 0x213032612130321086737063762121303210326121303210326121303210326121303210326121303210326121303210 3 4 (114083754110161) box6980_15_gram2 box6980_15_gram29
theorem box6980_15_gram1_checked : box6980_15_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram1_run box6980_15_gram1_left_eq box6980_15_gram1_right_eq box6980_15_gram2_checked box6980_15_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
