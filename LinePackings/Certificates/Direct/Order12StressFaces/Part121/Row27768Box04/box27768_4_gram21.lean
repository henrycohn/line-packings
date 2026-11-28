module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.Bounds

/-! # Gram checks for row 27768 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram1_right.bind (run row27768Orientation.signs 28 0x2130321082738032732150212130321082737321213032102130321073a2a271a32121303210a28782718231213032102130321021303210))).map Grid.toRows)
private def box27768_4_gram21_run0 : Option (Grid 12) := box27768_4_gram21_run0Rows.map Grid.ofRows
private theorem box27768_4_gram21_run0_eq : (box27768_4_gram1_right.bind (run row27768Orientation.signs 28 0x2130321082738032732150212130321082737321213032102130321073a2a271a32121303210a28782718231213032102130321021303210)) = box27768_4_gram21_run0 := by decide +kernel

private theorem box27768_4_gram21_run : box27768_4_gram1_right.bind (run row27768Orientation.signs 28 0x2130321082738032732150212130321082737321213032102130321073a2a271a32121303210a28782718231213032102130321021303210) = box27768_4_gram21_run0 :=
  box27768_4_gram21_run0_eq

private def box27768_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram21_run0 0 0 0 5 (68773185666994) false).map Grid.toRows)
private def box27768_4_gram21_left : Option (Grid 12) := box27768_4_gram21_leftRows.map Grid.ofRows
private theorem box27768_4_gram21_left_eq : splitChild? row27768Orientation.signs box27768_4_gram21_run0 0 0 0 5 (68773185666994) false = box27768_4_gram21_left := by decide +kernel

private def box27768_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram21_run0 0 0 0 5 (68773185666994) true).map Grid.toRows)
private def box27768_4_gram21_right : Option (Grid 12) := box27768_4_gram21_rightRows.map Grid.ofRows
private theorem box27768_4_gram21_right_eq : splitChild? row27768Orientation.signs box27768_4_gram21_run0 0 0 0 5 (68773185666994) true = box27768_4_gram21_right := by decide +kernel

private def box27768_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram21_left.bind (run row27768Orientation.signs 32 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a17321702195407094b2647154a9839783905360429832753242314031a32173214350954040317154849392539053635276427532435142515321435095405210))).map Grid.toRows)
private def box27768_4_gram22_run0 : Option (Grid 12) := box27768_4_gram22_run0Rows.map Grid.ofRows
private theorem box27768_4_gram22_run0_eq : (box27768_4_gram21_left.bind (run row27768Orientation.signs 32 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a17321702195407094b2647154a9839783905360429832753242314031a32173214350954040317154849392539053635276427532435142515321435095405210)) = box27768_4_gram22_run0 := by decide +kernel

private def box27768_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram22_run0.bind (run row27768Orientation.signs 23 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a1))).map Grid.toRows)
private def box27768_4_gram22_run32 : Option (Grid 12) := box27768_4_gram22_run32Rows.map Grid.ofRows
private theorem box27768_4_gram22_run32_eq : (box27768_4_gram22_run0.bind (run row27768Orientation.signs 23 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a1)) = box27768_4_gram22_run32 := by decide +kernel

private theorem box27768_4_gram22_run : box27768_4_gram21_left.bind (run row27768Orientation.signs 55 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a17321702195407094b2647154a9839783905360429832753242314031a32173214350954040317154849392539053635276427532435142515321435095405210) = box27768_4_gram22_run32 :=
  run_from_eq row27768Orientation.signs 32 23 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a17321702195407094b2647154a9839783905360429832753242314031a32173214350954040317154849392539053635276427532435142515321435095405210 box27768_4_gram22_run0_eq (box27768_4_gram22_run32_eq)

private def box27768_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram22_run32 0 0 0 5 (46126518897079) false).map Grid.toRows)
private def box27768_4_gram22_left : Option (Grid 12) := box27768_4_gram22_leftRows.map Grid.ofRows
private theorem box27768_4_gram22_left_eq : splitChild? row27768Orientation.signs box27768_4_gram22_run32 0 0 0 5 (46126518897079) false = box27768_4_gram22_left := by decide +kernel

private def box27768_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram22_run32 0 0 0 5 (46126518897079) true).map Grid.toRows)
private def box27768_4_gram22_right : Option (Grid 12) := box27768_4_gram22_rightRows.map Grid.ofRows
private theorem box27768_4_gram22_right_eq : splitChild? row27768Orientation.signs box27768_4_gram22_run32 0 0 0 5 (46126518897079) true = box27768_4_gram22_right := by decide +kernel

private def box27768_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram22_left.bind (run row27768Orientation.signs 27 0x863286b963b982b996b8b39898a582a5b3658593a983b28386739253b592b362a952a352635276325341852163504350925095405210))).map Grid.toRows)
private def box27768_4_gram23_run0 : Option (Grid 12) := box27768_4_gram23_run0Rows.map Grid.ofRows
private theorem box27768_4_gram23_run0_eq : (box27768_4_gram22_left.bind (run row27768Orientation.signs 27 0x863286b963b982b996b8b39898a582a5b3658593a983b28386739253b592b362a952a352635276325341852163504350925095405210)) = box27768_4_gram23_run0 := by decide +kernel

private theorem box27768_4_gram23_run : box27768_4_gram22_left.bind (run row27768Orientation.signs 27 0x863286b963b982b996b8b39898a582a5b3658593a983b28386739253b592b362a952a352635276325341852163504350925095405210) = box27768_4_gram23_run0 :=
  box27768_4_gram23_run0_eq

def box27768_4_gram23 : Tree 12 := .close 27 0x863286b963b982b996b8b39898a582a5b3658593a983b28386739253b592b362a952a352635276325341852163504350925095405210
private theorem box27768_4_gram23_checked : box27768_4_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram23_run (by decide +kernel)

private def box27768_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram22_right.bind (run row27768Orientation.signs 32 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432803287a1849096408640954086b982b9819380938273925390539832803287a18490915096409540819380939253905360428432405142319650435091509540))).map Grid.toRows)
private def box27768_4_gram24_run0 : Option (Grid 12) := box27768_4_gram24_run0Rows.map Grid.ofRows
private theorem box27768_4_gram24_run0_eq : (box27768_4_gram22_right.bind (run row27768Orientation.signs 32 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432803287a1849096408640954086b982b9819380938273925390539832803287a18490915096409540819380939253905360428432405142319650435091509540)) = box27768_4_gram24_run0 := by decide +kernel

private def box27768_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram24_run0.bind (run row27768Orientation.signs 28 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432))).map Grid.toRows)
private def box27768_4_gram24_run32 : Option (Grid 12) := box27768_4_gram24_run32Rows.map Grid.ofRows
private theorem box27768_4_gram24_run32_eq : (box27768_4_gram24_run0.bind (run row27768Orientation.signs 28 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432)) = box27768_4_gram24_run32 := by decide +kernel

private theorem box27768_4_gram24_run : box27768_4_gram22_right.bind (run row27768Orientation.signs 60 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432803287a1849096408640954086b982b9819380938273925390539832803287a18490915096409540819380939253905360428432405142319650435091509540) = box27768_4_gram24_run32 :=
  run_from_eq row27768Orientation.signs 32 28 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432803287a1849096408640954086b982b9819380938273925390539832803287a18490915096409540819380939253905360428432405142319650435091509540 box27768_4_gram24_run0_eq (box27768_4_gram24_run32_eq)

def box27768_4_gram24 : Tree 12 := .close 60 0x8263638286b996b898b682b6b2838673b3629832763286b982b996b863878273983287a19640864086b996b8819382739253905398328432803287a1849096408640954086b982b9819380938273925390539832803287a18490915096409540819380939253905360428432405142319650435091509540
private theorem box27768_4_gram24_checked : box27768_4_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram24_run (by decide +kernel)

def box27768_4_gram22 : Tree 12 := .split 55 0x86b982b996408273905363726072983276328032a2717321702196509540715482739253905363726072753287a17321702195407094b2647154a9839783905360429832753242314031a32173214350954040317154849392539053635276427532435142515321435095405210 0 5 (46126518897079) box27768_4_gram23 box27768_4_gram24
private theorem box27768_4_gram22_checked : box27768_4_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram22_run box27768_4_gram22_left_eq box27768_4_gram22_right_eq box27768_4_gram23_checked box27768_4_gram24_checked

private def box27768_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram21_right.bind (run row27768Orientation.signs 7 0x9832632092537642425140515210))).map Grid.toRows)
private def box27768_4_gram25_run0 : Option (Grid 12) := box27768_4_gram25_run0Rows.map Grid.ofRows
private theorem box27768_4_gram25_run0_eq : (box27768_4_gram21_right.bind (run row27768Orientation.signs 7 0x9832632092537642425140515210)) = box27768_4_gram25_run0 := by decide +kernel

private theorem box27768_4_gram25_run : box27768_4_gram21_right.bind (run row27768Orientation.signs 7 0x9832632092537642425140515210) = box27768_4_gram25_run0 :=
  box27768_4_gram25_run0_eq

private def box27768_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram25_run0 0 0 0 5 (91419852436909) false).map Grid.toRows)
private def box27768_4_gram25_left : Option (Grid 12) := box27768_4_gram25_leftRows.map Grid.ofRows
private theorem box27768_4_gram25_left_eq : splitChild? row27768Orientation.signs box27768_4_gram25_run0 0 0 0 5 (91419852436909) false = box27768_4_gram25_left := by decide +kernel

private def box27768_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram25_run0 0 0 0 5 (91419852436909) true).map Grid.toRows)
private def box27768_4_gram25_right : Option (Grid 12) := box27768_4_gram25_rightRows.map Grid.ofRows
private theorem box27768_4_gram25_right_eq : splitChild? row27768Orientation.signs box27768_4_gram25_run0 0 0 0 5 (91419852436909) true = box27768_4_gram25_right := by decide +kernel

private def box27768_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram25_left.bind (run row27768Orientation.signs 32 0x8276826585937683867382739862763287a1732186b963b996b8b39898b69832965096408640954071548493925390536352605263426042753284324051423153214350954053105210))).map Grid.toRows)
private def box27768_4_gram26_run0 : Option (Grid 12) := box27768_4_gram26_run0Rows.map Grid.ofRows
private theorem box27768_4_gram26_run0_eq : (box27768_4_gram25_left.bind (run row27768Orientation.signs 32 0x8276826585937683867382739862763287a1732186b963b996b8b39898b69832965096408640954071548493925390536352605263426042753284324051423153214350954053105210)) = box27768_4_gram26_run0 := by decide +kernel

private def box27768_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram26_run0.bind (run row27768Orientation.signs 5 0x82768265859376838673))).map Grid.toRows)
private def box27768_4_gram26_run32 : Option (Grid 12) := box27768_4_gram26_run32Rows.map Grid.ofRows
private theorem box27768_4_gram26_run32_eq : (box27768_4_gram26_run0.bind (run row27768Orientation.signs 5 0x82768265859376838673)) = box27768_4_gram26_run32 := by decide +kernel

private theorem box27768_4_gram26_run : box27768_4_gram25_left.bind (run row27768Orientation.signs 37 0x8276826585937683867382739862763287a1732186b963b996b8b39898b69832965096408640954071548493925390536352605263426042753284324051423153214350954053105210) = box27768_4_gram26_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x8276826585937683867382739862763287a1732186b963b996b8b39898b69832965096408640954071548493925390536352605263426042753284324051423153214350954053105210 box27768_4_gram26_run0_eq (box27768_4_gram26_run32_eq)

def box27768_4_gram26 : Tree 12 := .close 37 0x8276826585937683867382739862763287a1732186b963b996b8b39898b69832965096408640954071548493925390536352605263426042753284324051423153214350954053105210
private theorem box27768_4_gram26_checked : box27768_4_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram26_run (by decide +kernel)

private def box27768_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram25_right.bind (run row27768Orientation.signs 32 0x409898b684768064867390539832763284909640954086b963b996b8b39898b69253905398328671762163219640954084a5a475857392539053615260526342753242514051435053105210))).map Grid.toRows)
private def box27768_4_gram27_run0 : Option (Grid 12) := box27768_4_gram27_run0Rows.map Grid.ofRows
private theorem box27768_4_gram27_run0_eq : (box27768_4_gram25_right.bind (run row27768Orientation.signs 32 0x409898b684768064867390539832763284909640954086b963b996b8b39898b69253905398328671762163219640954084a5a475857392539053615260526342753242514051435053105210)) = box27768_4_gram27_run0 := by decide +kernel

private def box27768_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram27_run0.bind (run row27768Orientation.signs 6 0x409898b68476806486739053))).map Grid.toRows)
private def box27768_4_gram27_run32 : Option (Grid 12) := box27768_4_gram27_run32Rows.map Grid.ofRows
private theorem box27768_4_gram27_run32_eq : (box27768_4_gram27_run0.bind (run row27768Orientation.signs 6 0x409898b68476806486739053)) = box27768_4_gram27_run32 := by decide +kernel

private theorem box27768_4_gram27_run : box27768_4_gram25_right.bind (run row27768Orientation.signs 38 0x409898b684768064867390539832763284909640954086b963b996b8b39898b69253905398328671762163219640954084a5a475857392539053615260526342753242514051435053105210) = box27768_4_gram27_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x409898b684768064867390539832763284909640954086b963b996b8b39898b69253905398328671762163219640954084a5a475857392539053615260526342753242514051435053105210 box27768_4_gram27_run0_eq (box27768_4_gram27_run32_eq)

def box27768_4_gram27 : Tree 12 := .close 38 0x409898b684768064867390539832763284909640954086b963b996b8b39898b69253905398328671762163219640954084a5a475857392539053615260526342753242514051435053105210
private theorem box27768_4_gram27_checked : box27768_4_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram27_run (by decide +kernel)

def box27768_4_gram25 : Tree 12 := .split 7 0x9832632092537642425140515210 0 5 (91419852436909) box27768_4_gram26 box27768_4_gram27
private theorem box27768_4_gram25_checked : box27768_4_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram25_run box27768_4_gram25_left_eq box27768_4_gram25_right_eq box27768_4_gram26_checked box27768_4_gram27_checked

def box27768_4_gram21 : Tree 12 := .split 28 0x2130321082738032732150212130321082737321213032102130321073a2a271a32121303210a28782718231213032102130321021303210 0 5 (68773185666994) box27768_4_gram22 box27768_4_gram25
theorem box27768_4_gram21_checked : box27768_4_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram21_run box27768_4_gram21_left_eq box27768_4_gram21_right_eq box27768_4_gram22_checked box27768_4_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
