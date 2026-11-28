module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18785_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18785Pattern row18785Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18785_9_start : Option (Grid 12) := box18785_9_startRows.map Grid.ofRows
private theorem box18785_9_start_eq : (some (angleStart row18785Pattern row18785Cuts (207851678114774, 208221114021707))) = box18785_9_start := by decide +kernel

private def box18785_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_start.bind (run row18785Orientation.signs 10 0x21532130321087b9659375639853215321303210))).map Grid.toRows)
private def box18785_9_gram0_run0 : Option (Grid 12) := box18785_9_gram0_run0Rows.map Grid.ofRows
private theorem box18785_9_gram0_run0_eq : (box18785_9_start.bind (run row18785Orientation.signs 10 0x21532130321087b9659375639853215321303210)) = box18785_9_gram0_run0 := by decide +kernel

private theorem box18785_9_gram0_run : box18785_9_start.bind (run row18785Orientation.signs 10 0x21532130321087b9659375639853215321303210) = box18785_9_gram0_run0 :=
  box18785_9_gram0_run0_eq

private def box18785_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram0_run0 0 0 7 8 (111424260850113) false).map Grid.toRows)
private def box18785_9_gram0_left : Option (Grid 12) := box18785_9_gram0_leftRows.map Grid.ofRows
private theorem box18785_9_gram0_left_eq : splitChild? row18785Orientation.signs box18785_9_gram0_run0 0 0 7 8 (111424260850113) false = box18785_9_gram0_left := by decide +kernel

private def box18785_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram0_run0 0 0 7 8 (111424260850113) true).map Grid.toRows)
private def box18785_9_gram0_right : Option (Grid 12) := box18785_9_gram0_rightRows.map Grid.ofRows
private theorem box18785_9_gram0_right_eq : splitChild? row18785Orientation.signs box18785_9_gram0_run0 0 0 7 8 (111424260850113) true = box18785_9_gram0_right := by decide +kernel

private def box18785_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram0_left.bind (run row18785Orientation.signs 32 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7618460847183a3416431403143926152653243a142312130321081a7a38761847183a9532153603287a143a1213042103210649881a7a3878173215321303210))).map Grid.toRows)
private def box18785_9_gram1_run0 : Option (Grid 12) := box18785_9_gram1_run0Rows.map Grid.ofRows
private theorem box18785_9_gram1_run0_eq : (box18785_9_gram0_left.bind (run row18785Orientation.signs 32 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7618460847183a3416431403143926152653243a142312130321081a7a38761847183a9532153603287a143a1213042103210649881a7a3878173215321303210)) = box18785_9_gram1_run0 := by decide +kernel

private def box18785_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram1_run0.bind (run row18785Orientation.signs 20 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7))).map Grid.toRows)
private def box18785_9_gram1_run32 : Option (Grid 12) := box18785_9_gram1_run32Rows.map Grid.ofRows
private theorem box18785_9_gram1_run32_eq : (box18785_9_gram1_run0.bind (run row18785Orientation.signs 20 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7)) = box18785_9_gram1_run32 := by decide +kernel

private theorem box18785_9_gram1_run : box18785_9_gram0_left.bind (run row18785Orientation.signs 52 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7618460847183a3416431403143926152653243a142312130321081a7a38761847183a9532153603287a143a1213042103210649881a7a3878173215321303210) = box18785_9_gram1_run32 :=
  run_from_eq row18785Orientation.signs 32 20 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7618460847183a3416431403143926152653243a142312130321081a7a38761847183a9532153603287a143a1213042103210649881a7a3878173215321303210 box18785_9_gram1_run0_eq (box18785_9_gram1_run32_eq)

def box18785_9_gram1 : Tree 12 := .close 52 0x632121303210618421636432613242312130321081a7428661848293718321636120321093a781a7618460847183a3416431403143926152653243a142312130321081a7a38761847183a9532153603287a143a1213042103210649881a7a3878173215321303210
private theorem box18785_9_gram1_checked : box18785_9_gram1.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box18785_9_gram1_run (by decide +kernel)

private def box18785_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram0_right.bind (run row18785Orientation.signs 21 0x603250212130321021532130321021532130321021532130321021532130321064878174215321303210))).map Grid.toRows)
private def box18785_9_gram2_run0 : Option (Grid 12) := box18785_9_gram2_run0Rows.map Grid.ofRows
private theorem box18785_9_gram2_run0_eq : (box18785_9_gram0_right.bind (run row18785Orientation.signs 21 0x603250212130321021532130321021532130321021532130321021532130321064878174215321303210)) = box18785_9_gram2_run0 := by decide +kernel

private theorem box18785_9_gram2_run : box18785_9_gram0_right.bind (run row18785Orientation.signs 21 0x603250212130321021532130321021532130321021532130321021532130321064878174215321303210) = box18785_9_gram2_run0 :=
  box18785_9_gram2_run0_eq

private def box18785_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram2_run0 0 0 7 8 (138734994098308) false).map Grid.toRows)
private def box18785_9_gram2_left : Option (Grid 12) := box18785_9_gram2_leftRows.map Grid.ofRows
private theorem box18785_9_gram2_left_eq : splitChild? row18785Orientation.signs box18785_9_gram2_run0 0 0 7 8 (138734994098308) false = box18785_9_gram2_left := by decide +kernel

private def box18785_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram2_run0 0 0 7 8 (138734994098308) true).map Grid.toRows)
private def box18785_9_gram2_right : Option (Grid 12) := box18785_9_gram2_rightRows.map Grid.ofRows
private theorem box18785_9_gram2_right_eq : splitChild? row18785Orientation.signs box18785_9_gram2_run0 0 0 7 8 (138734994098308) true = box18785_9_gram2_right := by decide +kernel

private def box18785_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram2_left.bind (run row18785Orientation.signs 10 0x608440314392423193a7a95343a1425154a7a387))).map Grid.toRows)
private def box18785_9_gram3_run0 : Option (Grid 12) := box18785_9_gram3_run0Rows.map Grid.ofRows
private theorem box18785_9_gram3_run0_eq : (box18785_9_gram2_left.bind (run row18785Orientation.signs 10 0x608440314392423193a7a95343a1425154a7a387)) = box18785_9_gram3_run0 := by decide +kernel

private theorem box18785_9_gram3_run : box18785_9_gram2_left.bind (run row18785Orientation.signs 10 0x608440314392423193a7a95343a1425154a7a387) = box18785_9_gram3_run0 :=
  box18785_9_gram3_run0_eq

private def box18785_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram3_run0 0 0 8 9 (49869501329611) false).map Grid.toRows)
private def box18785_9_gram3_left : Option (Grid 12) := box18785_9_gram3_leftRows.map Grid.ofRows
private theorem box18785_9_gram3_left_eq : splitChild? row18785Orientation.signs box18785_9_gram3_run0 0 0 8 9 (49869501329611) false = box18785_9_gram3_left := by decide +kernel

private def box18785_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram3_run0 0 0 8 9 (49869501329611) true).map Grid.toRows)
private def box18785_9_gram3_right : Option (Grid 12) := box18785_9_gram3_rightRows.map Grid.ofRows
private theorem box18785_9_gram3_right_eq : splitChild? row18785Orientation.signs box18785_9_gram3_run0 0 0 8 9 (49869501329611) true = box18785_9_gram3_right := by decide +kernel

private def box18785_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram3_left.bind (run row18785Orientation.signs 6 0x612021532130321021535398))).map Grid.toRows)
private def box18785_9_gram4_run0 : Option (Grid 12) := box18785_9_gram4_run0Rows.map Grid.ofRows
private theorem box18785_9_gram4_run0_eq : (box18785_9_gram3_left.bind (run row18785Orientation.signs 6 0x612021532130321021535398)) = box18785_9_gram4_run0 := by decide +kernel

private theorem box18785_9_gram4_run : box18785_9_gram3_left.bind (run row18785Orientation.signs 6 0x612021532130321021535398) = box18785_9_gram4_run0 :=
  box18785_9_gram4_run0_eq

private def box18785_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram4_run0 0 0 7 8 (125079627474210) false).map Grid.toRows)
private def box18785_9_gram4_left : Option (Grid 12) := box18785_9_gram4_leftRows.map Grid.ofRows
private theorem box18785_9_gram4_left_eq : splitChild? row18785Orientation.signs box18785_9_gram4_run0 0 0 7 8 (125079627474210) false = box18785_9_gram4_left := by decide +kernel

private def box18785_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_9_gram4_run0 0 0 7 8 (125079627474210) true).map Grid.toRows)
private def box18785_9_gram4_right : Option (Grid 12) := box18785_9_gram4_rightRows.map Grid.ofRows
private theorem box18785_9_gram4_right_eq : splitChild? row18785Orientation.signs box18785_9_gram4_run0 0 0 7 8 (125079627474210) true = box18785_9_gram4_right := by decide +kernel

private def box18785_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram4_left.bind (run row18785Orientation.signs 32 0x60424231403143212130642032104286219460848293809390426432913243a19051423140314321428692a5a195a2938293a983918392539132603243a12130321093a781a7a987a387))).map Grid.toRows)
private def box18785_9_gram5_run0 : Option (Grid 12) := box18785_9_gram5_run0Rows.map Grid.ofRows
private theorem box18785_9_gram5_run0_eq : (box18785_9_gram4_left.bind (run row18785Orientation.signs 32 0x60424231403143212130642032104286219460848293809390426432913243a19051423140314321428692a5a195a2938293a983918392539132603243a12130321093a781a7a987a387)) = box18785_9_gram5_run0 := by decide +kernel

private def box18785_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram5_run0.bind (run row18785Orientation.signs 5 0x60424231403143212130))).map Grid.toRows)
private def box18785_9_gram5_run32 : Option (Grid 12) := box18785_9_gram5_run32Rows.map Grid.ofRows
private theorem box18785_9_gram5_run32_eq : (box18785_9_gram5_run0.bind (run row18785Orientation.signs 5 0x60424231403143212130)) = box18785_9_gram5_run32 := by decide +kernel

private theorem box18785_9_gram5_run : box18785_9_gram4_left.bind (run row18785Orientation.signs 37 0x60424231403143212130642032104286219460848293809390426432913243a19051423140314321428692a5a195a2938293a983918392539132603243a12130321093a781a7a987a387) = box18785_9_gram5_run32 :=
  run_from_eq row18785Orientation.signs 32 5 0x60424231403143212130642032104286219460848293809390426432913243a19051423140314321428692a5a195a2938293a983918392539132603243a12130321093a781a7a987a387 box18785_9_gram5_run0_eq (box18785_9_gram5_run32_eq)

def box18785_9_gram5 : Tree 12 := .close 37 0x60424231403143212130642032104286219460848293809390426432913243a19051423140314321428692a5a195a2938293a983918392539132603243a12130321093a781a7a987a387
private theorem box18785_9_gram5_checked : box18785_9_gram5.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box18785_9_gram5_run (by decide +kernel)

private def box18785_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram4_right.bind (run row18785Orientation.signs 32 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a14321213032104286a1958293216391322130321092a56184a29321636132321081a792a56184a293718321532130321093a781a7a9876487a38781747183215321303210))).map Grid.toRows)
private def box18785_9_gram6_run0 : Option (Grid 12) := box18785_9_gram6_run0Rows.map Grid.ofRows
private theorem box18785_9_gram6_run0_eq : (box18785_9_gram4_right.bind (run row18785Orientation.signs 32 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a14321213032104286a1958293216391322130321092a56184a29321636132321081a792a56184a293718321532130321093a781a7a9876487a38781747183215321303210)) = box18785_9_gram6_run0 := by decide +kernel

private def box18785_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram6_run0.bind (run row18785Orientation.signs 27 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a143212130))).map Grid.toRows)
private def box18785_9_gram6_run32 : Option (Grid 12) := box18785_9_gram6_run32Rows.map Grid.ofRows
private theorem box18785_9_gram6_run32_eq : (box18785_9_gram6_run0.bind (run row18785Orientation.signs 27 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a143212130)) = box18785_9_gram6_run32 := by decide +kernel

private theorem box18785_9_gram6_run : box18785_9_gram4_right.bind (run row18785Orientation.signs 59 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a14321213032104286a1958293216391322130321092a56184a29321636132321081a792a56184a293718321532130321093a781a7a9876487a38781747183215321303210) = box18785_9_gram6_run32 :=
  run_from_eq row18785Orientation.signs 32 27 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a14321213032104286a1958293216391322130321092a56184a29321636132321081a792a56184a293718321532130321093a781a7a9876487a38781747183215321303210 box18785_9_gram6_run0_eq (box18785_9_gram6_run32_eq)

def box18785_9_gram6 : Tree 12 := .close 59 0x216021303210618481642163643261326032326142316031632143212130321063a881a7618471832163a6438143613243a14321213032104286a1958293216391322130321092a56184a29321636132321081a792a56184a293718321532130321093a781a7a9876487a38781747183215321303210
private theorem box18785_9_gram6_checked : box18785_9_gram6.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box18785_9_gram6_run (by decide +kernel)

def box18785_9_gram4 : Tree 12 := .split 6 0x612021532130321021535398 7 8 (125079627474210) box18785_9_gram5 box18785_9_gram6
private theorem box18785_9_gram4_checked : box18785_9_gram4.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box18785_9_gram4_run box18785_9_gram4_left_eq box18785_9_gram4_right_eq box18785_9_gram5_checked box18785_9_gram6_checked

private def box18785_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram3_right.bind (run row18785Orientation.signs 19 0x9084809398534051502154902150213032105398509840982195938590859184908485939083))).map Grid.toRows)
private def box18785_9_gram7_run0 : Option (Grid 12) := box18785_9_gram7_run0Rows.map Grid.ofRows
private theorem box18785_9_gram7_run0_eq : (box18785_9_gram3_right.bind (run row18785Orientation.signs 19 0x9084809398534051502154902150213032105398509840982195938590859184908485939083)) = box18785_9_gram7_run0 := by decide +kernel

private theorem box18785_9_gram7_run : box18785_9_gram3_right.bind (run row18785Orientation.signs 19 0x9084809398534051502154902150213032105398509840982195938590859184908485939083) = box18785_9_gram7_run0 :=
  box18785_9_gram7_run0_eq

def box18785_9_gram7 : Tree 12 := .close 19 0x9084809398534051502154902150213032105398509840982195938590859184908485939083
private theorem box18785_9_gram7_checked : box18785_9_gram7.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box18785_9_gram7_run (by decide +kernel)

def box18785_9_gram3 : Tree 12 := .split 10 0x608440314392423193a7a95343a1425154a7a387 8 9 (49869501329611) box18785_9_gram4 box18785_9_gram7
private theorem box18785_9_gram3_checked : box18785_9_gram3.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box18785_9_gram3_run box18785_9_gram3_left_eq box18785_9_gram3_right_eq box18785_9_gram4_checked box18785_9_gram7_checked

private def box18785_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram2_right.bind (run row18785Orientation.signs 32 0x617471838763746381636432613242713261632143212130321076b974b996b7b496437642762176618461324271725121306120321076b996b781a7217672a560846174a2937183a92176b9759896b791a781a7a9879687b4876487a38776848174))).map Grid.toRows)
private def box18785_9_gram8_run0 : Option (Grid 12) := box18785_9_gram8_run0Rows.map Grid.ofRows
private theorem box18785_9_gram8_run0_eq : (box18785_9_gram2_right.bind (run row18785Orientation.signs 32 0x617471838763746381636432613242713261632143212130321076b974b996b7b496437642762176618461324271725121306120321076b996b781a7217672a560846174a2937183a92176b9759896b791a781a7a9879687b4876487a38776848174)) = box18785_9_gram8_run0 := by decide +kernel

private def box18785_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_9_gram8_run0.bind (run row18785Orientation.signs 17 0x617471838763746381636432613242713261632143212130321076b974b996b7b496))).map Grid.toRows)
private def box18785_9_gram8_run32 : Option (Grid 12) := box18785_9_gram8_run32Rows.map Grid.ofRows
private theorem box18785_9_gram8_run32_eq : (box18785_9_gram8_run0.bind (run row18785Orientation.signs 17 0x617471838763746381636432613242713261632143212130321076b974b996b7b496)) = box18785_9_gram8_run32 := by decide +kernel

private theorem box18785_9_gram8_run : box18785_9_gram2_right.bind (run row18785Orientation.signs 49 0x617471838763746381636432613242713261632143212130321076b974b996b7b496437642762176618461324271725121306120321076b996b781a7217672a560846174a2937183a92176b9759896b791a781a7a9879687b4876487a38776848174) = box18785_9_gram8_run32 :=
  run_from_eq row18785Orientation.signs 32 17 0x617471838763746381636432613242713261632143212130321076b974b996b7b496437642762176618461324271725121306120321076b996b781a7217672a560846174a2937183a92176b9759896b791a781a7a9879687b4876487a38776848174 box18785_9_gram8_run0_eq (box18785_9_gram8_run32_eq)

def box18785_9_gram8 : Tree 12 := .close 49 0x617471838763746381636432613242713261632143212130321076b974b996b7b496437642762176618461324271725121306120321076b996b781a7217672a560846174a2937183a92176b9759896b791a781a7a9879687b4876487a38776848174
private theorem box18785_9_gram8_checked : box18785_9_gram8.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box18785_9_gram8_run (by decide +kernel)

def box18785_9_gram2 : Tree 12 := .split 21 0x603250212130321021532130321021532130321021532130321021532130321064878174215321303210 7 8 (138734994098308) box18785_9_gram3 box18785_9_gram8
private theorem box18785_9_gram2_checked : box18785_9_gram2.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18785_9_gram2_run box18785_9_gram2_left_eq box18785_9_gram2_right_eq box18785_9_gram3_checked box18785_9_gram8_checked

def box18785_9_gram0 : Tree 12 := .split 10 0x21532130321087b9659375639853215321303210 7 8 (111424260850113) box18785_9_gram1 box18785_9_gram2
private theorem box18785_9_gram0_checked : box18785_9_gram0.checkToFrom row18785Orientation.signs (fun _ => false) box18785_9_start = true :=
  Tree.checkToFrom_split_eq box18785_9_gram0_run box18785_9_gram0_left_eq box18785_9_gram0_right_eq box18785_9_gram1_checked box18785_9_gram2_checked

def box18785_9 : CoherenceTree 12 := .box box18785_9_gram0

theorem box18785_9_checked : box18785_9.withAngles row18785Pattern row18785Orientation.signs row18785Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18785Pattern) (s := row18785Orientation.signs) (cuts := row18785Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18785_9_gram0)
    box18785_9_start_eq box18785_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
