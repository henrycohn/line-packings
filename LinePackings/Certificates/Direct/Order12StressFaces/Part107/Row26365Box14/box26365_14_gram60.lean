module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram59_left.bind (run row26365Orientation.signs 3 0x913232402140))).map Grid.toRows)
private def box26365_14_gram60_run0 : Option (Grid 12) := box26365_14_gram60_run0Rows.map Grid.ofRows
private theorem box26365_14_gram60_run0_eq : (box26365_14_gram59_left.bind (run row26365Orientation.signs 3 0x913232402140)) = box26365_14_gram60_run0 := by decide +kernel

private theorem box26365_14_gram60_run : box26365_14_gram59_left.bind (run row26365Orientation.signs 3 0x913232402140) = box26365_14_gram60_run0 :=
  box26365_14_gram60_run0_eq

private def box26365_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram60_run0 0 0 2 9 (-152907215653820) false).map Grid.toRows)
private def box26365_14_gram60_left : Option (Grid 12) := box26365_14_gram60_leftRows.map Grid.ofRows
private theorem box26365_14_gram60_left_eq : splitChild? row26365Orientation.signs box26365_14_gram60_run0 0 0 2 9 (-152907215653820) false = box26365_14_gram60_left := by decide +kernel

private def box26365_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram60_run0 0 0 2 9 (-152907215653820) true).map Grid.toRows)
private def box26365_14_gram60_right : Option (Grid 12) := box26365_14_gram60_rightRows.map Grid.ofRows
private theorem box26365_14_gram60_right_eq : splitChild? row26365Orientation.signs box26365_14_gram60_run0 0 0 2 9 (-152907215653820) true = box26365_14_gram60_right := by decide +kernel

private def box26365_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram60_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_14_gram61_run0 : Option (Grid 12) := box26365_14_gram61_run0Rows.map Grid.ofRows
private theorem box26365_14_gram61_run0_eq : (box26365_14_gram60_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_14_gram61_run0 := by decide +kernel

private theorem box26365_14_gram61_run : box26365_14_gram60_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_14_gram61_run0 :=
  box26365_14_gram61_run0_eq

private def box26365_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram61_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram61_left : Option (Grid 12) := box26365_14_gram61_leftRows.map Grid.ofRows
private theorem box26365_14_gram61_left_eq : splitChild? row26365Orientation.signs box26365_14_gram61_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram61_left := by decide +kernel

private def box26365_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram61_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram61_right : Option (Grid 12) := box26365_14_gram61_rightRows.map Grid.ofRows
private theorem box26365_14_gram61_right_eq : splitChild? row26365Orientation.signs box26365_14_gram61_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram61_right := by decide +kernel

private def box26365_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram61_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram62_run0 : Option (Grid 12) := box26365_14_gram62_run0Rows.map Grid.ofRows
private theorem box26365_14_gram62_run0_eq : (box26365_14_gram61_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram62_run0 := by decide +kernel

private theorem box26365_14_gram62_run : box26365_14_gram61_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram62_run0 :=
  box26365_14_gram62_run0_eq

def box26365_14_gram62 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram62_checked : box26365_14_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram62_run (by decide +kernel)

private def box26365_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram61_right.bind (run row26365Orientation.signs 17 0x5321a3865293a821532163409140a297a16563945293964290426042843232402140))).map Grid.toRows)
private def box26365_14_gram63_run0 : Option (Grid 12) := box26365_14_gram63_run0Rows.map Grid.ofRows
private theorem box26365_14_gram63_run0_eq : (box26365_14_gram61_right.bind (run row26365Orientation.signs 17 0x5321a3865293a821532163409140a297a16563945293964290426042843232402140)) = box26365_14_gram63_run0 := by decide +kernel

private theorem box26365_14_gram63_run : box26365_14_gram61_right.bind (run row26365Orientation.signs 17 0x5321a3865293a821532163409140a297a16563945293964290426042843232402140) = box26365_14_gram63_run0 :=
  box26365_14_gram63_run0_eq

private def box26365_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram63_run0 0 0 2 9 (-158549436262689) false).map Grid.toRows)
private def box26365_14_gram63_left : Option (Grid 12) := box26365_14_gram63_leftRows.map Grid.ofRows
private theorem box26365_14_gram63_left_eq : splitChild? row26365Orientation.signs box26365_14_gram63_run0 0 0 2 9 (-158549436262689) false = box26365_14_gram63_left := by decide +kernel

private def box26365_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram63_run0 0 0 2 9 (-158549436262689) true).map Grid.toRows)
private def box26365_14_gram63_right : Option (Grid 12) := box26365_14_gram63_rightRows.map Grid.ofRows
private theorem box26365_14_gram63_right_eq : splitChild? row26365Orientation.signs box26365_14_gram63_run0 0 0 2 9 (-158549436262689) true = box26365_14_gram63_right := by decide +kernel

private def box26365_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram63_left.bind (run row26365Orientation.signs 22 0xa297b1a6a186b1a5a16561949162a742b5329140b287a1866194876465935293b69276927492907296429042))).map Grid.toRows)
private def box26365_14_gram64_run0 : Option (Grid 12) := box26365_14_gram64_run0Rows.map Grid.ofRows
private theorem box26365_14_gram64_run0_eq : (box26365_14_gram63_left.bind (run row26365Orientation.signs 22 0xa297b1a6a186b1a5a16561949162a742b5329140b287a1866194876465935293b69276927492907296429042)) = box26365_14_gram64_run0 := by decide +kernel

private theorem box26365_14_gram64_run : box26365_14_gram63_left.bind (run row26365Orientation.signs 22 0xa297b1a6a186b1a5a16561949162a742b5329140b287a1866194876465935293b69276927492907296429042) = box26365_14_gram64_run0 :=
  box26365_14_gram64_run0_eq

private def box26365_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram64_run0 0 0 2 4 (-125385727671053) false).map Grid.toRows)
private def box26365_14_gram64_left : Option (Grid 12) := box26365_14_gram64_leftRows.map Grid.ofRows
private theorem box26365_14_gram64_left_eq : splitChild? row26365Orientation.signs box26365_14_gram64_run0 0 0 2 4 (-125385727671053) false = box26365_14_gram64_left := by decide +kernel

private def box26365_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram64_run0 0 0 2 4 (-125385727671053) true).map Grid.toRows)
private def box26365_14_gram64_right : Option (Grid 12) := box26365_14_gram64_rightRows.map Grid.ofRows
private theorem box26365_14_gram64_right_eq : splitChild? row26365Orientation.signs box26365_14_gram64_run0 0 0 2 4 (-125385727671053) true = box26365_14_gram64_right := by decide +kernel

private def box26365_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram64_left.bind (run row26365Orientation.signs 23 0x852185ba82b752a6a29687646593a953a84381437692749296426342b53284328261a251b321a321532132402140))).map Grid.toRows)
private def box26365_14_gram65_run0 : Option (Grid 12) := box26365_14_gram65_run0Rows.map Grid.ofRows
private theorem box26365_14_gram65_run0_eq : (box26365_14_gram64_left.bind (run row26365Orientation.signs 23 0x852185ba82b752a6a29687646593a953a84381437692749296426342b53284328261a251b321a321532132402140)) = box26365_14_gram65_run0 := by decide +kernel

private theorem box26365_14_gram65_run : box26365_14_gram64_left.bind (run row26365Orientation.signs 23 0x852185ba82b752a6a29687646593a953a84381437692749296426342b53284328261a251b321a321532132402140) = box26365_14_gram65_run0 :=
  box26365_14_gram65_run0_eq

def box26365_14_gram65 : Tree 12 := .close 23 0x852185ba82b752a6a29687646593a953a84381437692749296426342b53284328261a251b321a321532132402140
private theorem box26365_14_gram65_checked : box26365_14_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram65_run (by decide +kernel)

private def box26365_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram64_right.bind (run row26365Orientation.signs 32 0x82b7b2818761714082b7b1a5a1656174764271427042b53265a18761b32153217140b287b1a6a186b1a57194619487645293b692769274929162964271427042b532532132402140))).map Grid.toRows)
private def box26365_14_gram66_run0 : Option (Grid 12) := box26365_14_gram66_run0Rows.map Grid.ofRows
private theorem box26365_14_gram66_run0_eq : (box26365_14_gram64_right.bind (run row26365Orientation.signs 32 0x82b7b2818761714082b7b1a5a1656174764271427042b53265a18761b32153217140b287b1a6a186b1a57194619487645293b692769274929162964271427042b532532132402140)) = box26365_14_gram66_run0 := by decide +kernel

private def box26365_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram66_run0.bind (run row26365Orientation.signs 4 0x82b7b28187617140))).map Grid.toRows)
private def box26365_14_gram66_run32 : Option (Grid 12) := box26365_14_gram66_run32Rows.map Grid.ofRows
private theorem box26365_14_gram66_run32_eq : (box26365_14_gram66_run0.bind (run row26365Orientation.signs 4 0x82b7b28187617140)) = box26365_14_gram66_run32 := by decide +kernel

private theorem box26365_14_gram66_run : box26365_14_gram64_right.bind (run row26365Orientation.signs 36 0x82b7b2818761714082b7b1a5a1656174764271427042b53265a18761b32153217140b287b1a6a186b1a57194619487645293b692769274929162964271427042b532532132402140) = box26365_14_gram66_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0x82b7b2818761714082b7b1a5a1656174764271427042b53265a18761b32153217140b287b1a6a186b1a57194619487645293b692769274929162964271427042b532532132402140 box26365_14_gram66_run0_eq (box26365_14_gram66_run32_eq)

def box26365_14_gram66 : Tree 12 := .close 36 0x82b7b2818761714082b7b1a5a1656174764271427042b53265a18761b32153217140b287b1a6a186b1a57194619487645293b692769274929162964271427042b532532132402140
private theorem box26365_14_gram66_checked : box26365_14_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram66_run (by decide +kernel)

def box26365_14_gram64 : Tree 12 := .split 22 0xa297b1a6a186b1a5a16561949162a742b5329140b287a1866194876465935293b69276927492907296429042 2 4 (-125385727671053) box26365_14_gram65 box26365_14_gram66
private theorem box26365_14_gram64_checked : box26365_14_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram64_run box26365_14_gram64_left_eq box26365_14_gram64_right_eq box26365_14_gram65_checked box26365_14_gram66_checked

private def box26365_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram63_right.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962a742a821a32153219140a297a186a16561945293a953a2539072a962a7427042a2516521a32153219140a297a386a18661948764529376927492639290729642))).map Grid.toRows)
private def box26365_14_gram67_run0 : Option (Grid 12) := box26365_14_gram67_run0Rows.map Grid.ofRows
private theorem box26365_14_gram67_run0_eq : (box26365_14_gram63_right.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962a742a821a32153219140a297a186a16561945293a953a2539072a962a7427042a2516521a32153219140a297a386a18661948764529376927492639290729642)) = box26365_14_gram67_run0 := by decide +kernel

private def box26365_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram67_run0.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962))).map Grid.toRows)
private def box26365_14_gram67_run32 : Option (Grid 12) := box26365_14_gram67_run32Rows.map Grid.ofRows
private theorem box26365_14_gram67_run32_eq : (box26365_14_gram67_run0.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962)) = box26365_14_gram67_run32 := by decide +kernel

private def box26365_14_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram67_run32.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297))).map Grid.toRows)
private def box26365_14_gram67_run64 : Option (Grid 12) := box26365_14_gram67_run64Rows.map Grid.ofRows
private theorem box26365_14_gram67_run64_eq : (box26365_14_gram67_run32.bind (run row26365Orientation.signs 32 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297)) = box26365_14_gram67_run64 := by decide +kernel

private def box26365_14_gram67_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram67_run64.bind (run row26365Orientation.signs 15 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861))).map Grid.toRows)
private def box26365_14_gram67_run96 : Option (Grid 12) := box26365_14_gram67_run96Rows.map Grid.ofRows
private theorem box26365_14_gram67_run96_eq : (box26365_14_gram67_run64.bind (run row26365Orientation.signs 15 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861)) = box26365_14_gram67_run96 := by decide +kernel

private theorem box26365_14_gram67_run : box26365_14_gram63_right.bind (run row26365Orientation.signs 111 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962a742a821a32153219140a297a186a16561945293a953a2539072a962a7427042a2516521a32153219140a297a386a18661948764529376927492639290729642) = box26365_14_gram67_run96 :=
  run_from_eq row26365Orientation.signs 32 79 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962a742a821a32153219140a297a186a16561945293a953a2539072a962a7427042a2516521a32153219140a297a386a18661948764529376927492639290729642 box26365_14_gram67_run0_eq (run_from_eq row26365Orientation.signs 32 47 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962 box26365_14_gram67_run32_eq (run_from_eq row26365Orientation.signs 32 15 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297 box26365_14_gram67_run64_eq (box26365_14_gram67_run96_eq)))

def box26365_14_gram67 : Tree 12 := .close 111 0x853252815321321085ba82a681a6a296a19521945293a953a962b532a861a2519341b32153219140b1a9b9a7a297b287a386a186b1a591a5a395a195619421945293a95387b2a962a742b5328761a2519041b3215321634091407140a297b28782a6b1a67196a186b1a591a5a395a195619421946094529387b27092a962a742b53287619041a821a297b28782a67196a18691a571946194a953a253a962a742a821a32153219140a297a186a16561945293a953a2539072a962a7427042a2516521a32153219140a297a386a18661948764529376927492639290729642
private theorem box26365_14_gram67_checked : box26365_14_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram67_run (by decide +kernel)

def box26365_14_gram63 : Tree 12 := .split 17 0x5321a3865293a821532163409140a297a16563945293964290426042843232402140 2 9 (-158549436262689) box26365_14_gram64 box26365_14_gram67
private theorem box26365_14_gram63_checked : box26365_14_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram63_run box26365_14_gram63_left_eq box26365_14_gram63_right_eq box26365_14_gram64_checked box26365_14_gram67_checked

def box26365_14_gram61 : Tree 12 := .split 3 0x907270427492 2 4 (-129134351804322) box26365_14_gram62 box26365_14_gram63
private theorem box26365_14_gram61_checked : box26365_14_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram61_run box26365_14_gram61_left_eq box26365_14_gram61_right_eq box26365_14_gram62_checked box26365_14_gram63_checked

private def box26365_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram60_right.bind (run row26365Orientation.signs 1 0x5293))).map Grid.toRows)
private def box26365_14_gram68_run0 : Option (Grid 12) := box26365_14_gram68_run0Rows.map Grid.ofRows
private theorem box26365_14_gram68_run0_eq : (box26365_14_gram60_right.bind (run row26365Orientation.signs 1 0x5293)) = box26365_14_gram68_run0 := by decide +kernel

private theorem box26365_14_gram68_run : box26365_14_gram60_right.bind (run row26365Orientation.signs 1 0x5293) = box26365_14_gram68_run0 :=
  box26365_14_gram68_run0_eq

private def box26365_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram68_run0 0 0 2 4 (-129134351804322) false).map Grid.toRows)
private def box26365_14_gram68_left : Option (Grid 12) := box26365_14_gram68_leftRows.map Grid.ofRows
private theorem box26365_14_gram68_left_eq : splitChild? row26365Orientation.signs box26365_14_gram68_run0 0 0 2 4 (-129134351804322) false = box26365_14_gram68_left := by decide +kernel

private def box26365_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram68_run0 0 0 2 4 (-129134351804322) true).map Grid.toRows)
private def box26365_14_gram68_right : Option (Grid 12) := box26365_14_gram68_rightRows.map Grid.ofRows
private theorem box26365_14_gram68_right_eq : splitChild? row26365Orientation.signs box26365_14_gram68_run0 0 0 2 4 (-129134351804322) true = box26365_14_gram68_right := by decide +kernel

private def box26365_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram68_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_14_gram69_run0 : Option (Grid 12) := box26365_14_gram69_run0Rows.map Grid.ofRows
private theorem box26365_14_gram69_run0_eq : (box26365_14_gram68_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_14_gram69_run0 := by decide +kernel

private theorem box26365_14_gram69_run : box26365_14_gram68_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_14_gram69_run0 :=
  box26365_14_gram69_run0_eq

def box26365_14_gram69 : Tree 12 := .close 1 0x4120
private theorem box26365_14_gram69_checked : box26365_14_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram69_run (by decide +kernel)

private def box26365_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram68_right.bind (run row26365Orientation.signs 27 0xa321a297a953a253a962a821a386a186a16561946593a821a321532163409140a297a165639452939642904260426521532132402140))).map Grid.toRows)
private def box26365_14_gram70_run0 : Option (Grid 12) := box26365_14_gram70_run0Rows.map Grid.ofRows
private theorem box26365_14_gram70_run0_eq : (box26365_14_gram68_right.bind (run row26365Orientation.signs 27 0xa321a297a953a253a962a821a386a186a16561946593a821a321532163409140a297a165639452939642904260426521532132402140)) = box26365_14_gram70_run0 := by decide +kernel

private theorem box26365_14_gram70_run : box26365_14_gram68_right.bind (run row26365Orientation.signs 27 0xa321a297a953a253a962a821a386a186a16561946593a821a321532163409140a297a165639452939642904260426521532132402140) = box26365_14_gram70_run0 :=
  box26365_14_gram70_run0_eq

private def box26365_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram70_run0 0 0 2 9 (-147264995044952) false).map Grid.toRows)
private def box26365_14_gram70_left : Option (Grid 12) := box26365_14_gram70_leftRows.map Grid.ofRows
private theorem box26365_14_gram70_left_eq : splitChild? row26365Orientation.signs box26365_14_gram70_run0 0 0 2 9 (-147264995044952) false = box26365_14_gram70_left := by decide +kernel

private def box26365_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram70_run0 0 0 2 9 (-147264995044952) true).map Grid.toRows)
private def box26365_14_gram70_right : Option (Grid 12) := box26365_14_gram70_rightRows.map Grid.ofRows
private theorem box26365_14_gram70_right_eq : splitChild? row26365Orientation.signs box26365_14_gram70_run0 0 0 2 9 (-147264995044952) true = box26365_14_gram70_right := by decide +kernel

private def box26365_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram70_left.bind (run row26365Orientation.signs 27 0xa195a9629140a297a296a18691a56194a953a962a251904153219140a297a386a18691a5a39563946194936452936392a96296429042))).map Grid.toRows)
private def box26365_14_gram71_run0 : Option (Grid 12) := box26365_14_gram71_run0Rows.map Grid.ofRows
private theorem box26365_14_gram71_run0_eq : (box26365_14_gram70_left.bind (run row26365Orientation.signs 27 0xa195a9629140a297a296a18691a56194a953a962a251904153219140a297a386a18691a5a39563946194936452936392a96296429042)) = box26365_14_gram71_run0 := by decide +kernel

private theorem box26365_14_gram71_run : box26365_14_gram70_left.bind (run row26365Orientation.signs 27 0xa195a9629140a297a296a18691a56194a953a962a251904153219140a297a386a18691a5a39563946194936452936392a96296429042) = box26365_14_gram71_run0 :=
  box26365_14_gram71_run0_eq

def box26365_14_gram71 : Tree 12 := .close 27 0xa195a9629140a297a296a18691a56194a953a962a251904153219140a297a386a18691a5a39563946194936452936392a96296429042
private theorem box26365_14_gram71_checked : box26365_14_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram71_run (by decide +kernel)

private def box26365_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram70_right.bind (run row26365Orientation.signs 20 0x91a6a18691a5a1956194a953a962a2519140a297a386a18691a5a395639461945293a96296429042))).map Grid.toRows)
private def box26365_14_gram72_run0 : Option (Grid 12) := box26365_14_gram72_run0Rows.map Grid.ofRows
private theorem box26365_14_gram72_run0_eq : (box26365_14_gram70_right.bind (run row26365Orientation.signs 20 0x91a6a18691a5a1956194a953a962a2519140a297a386a18691a5a395639461945293a96296429042)) = box26365_14_gram72_run0 := by decide +kernel

private theorem box26365_14_gram72_run : box26365_14_gram70_right.bind (run row26365Orientation.signs 20 0x91a6a18691a5a1956194a953a962a2519140a297a386a18691a5a395639461945293a96296429042) = box26365_14_gram72_run0 :=
  box26365_14_gram72_run0_eq

def box26365_14_gram72 : Tree 12 := .close 20 0x91a6a18691a5a1956194a953a962a2519140a297a386a18691a5a395639461945293a96296429042
private theorem box26365_14_gram72_checked : box26365_14_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram72_run (by decide +kernel)

def box26365_14_gram70 : Tree 12 := .split 27 0xa321a297a953a253a962a821a386a186a16561946593a821a321532163409140a297a165639452939642904260426521532132402140 2 9 (-147264995044952) box26365_14_gram71 box26365_14_gram72
private theorem box26365_14_gram70_checked : box26365_14_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram70_run box26365_14_gram70_left_eq box26365_14_gram70_right_eq box26365_14_gram71_checked box26365_14_gram72_checked

def box26365_14_gram68 : Tree 12 := .split 1 0x5293 2 4 (-129134351804322) box26365_14_gram69 box26365_14_gram70
private theorem box26365_14_gram68_checked : box26365_14_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram68_run box26365_14_gram68_left_eq box26365_14_gram68_right_eq box26365_14_gram69_checked box26365_14_gram70_checked

def box26365_14_gram60 : Tree 12 := .split 3 0x913232402140 2 9 (-152907215653820) box26365_14_gram61 box26365_14_gram68
theorem box26365_14_gram60_checked : box26365_14_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram60_run box26365_14_gram60_left_eq box26365_14_gram60_right_eq box26365_14_gram61_checked box26365_14_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
