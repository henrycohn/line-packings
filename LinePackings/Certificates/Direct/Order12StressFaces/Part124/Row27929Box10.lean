module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27929_10_start : Option (Grid 12) := box27929_10_startRows.map Grid.ofRows
private theorem box27929_10_start_eq : (some (angleStart row27929Pattern row27929Cuts (207851678114774, 208221114021707))) = box27929_10_start := by decide +kernel

private def box27929_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481))).map Grid.toRows)
private def box27929_10_gram0_run0 : Option (Grid 12) := box27929_10_gram0_run0Rows.map Grid.ofRows
private theorem box27929_10_gram0_run0_eq : (box27929_10_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481)) = box27929_10_gram0_run0 := by decide +kernel

private theorem box27929_10_gram0_run : box27929_10_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481) = box27929_10_gram0_run0 :=
  box27929_10_gram0_run0_eq

private def box27929_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram0_run0 0 0 3 7 (118922601472234) false).map Grid.toRows)
private def box27929_10_gram0_left : Option (Grid 12) := box27929_10_gram0_leftRows.map Grid.ofRows
private theorem box27929_10_gram0_left_eq : splitChild? row27929Orientation.signs box27929_10_gram0_run0 0 0 3 7 (118922601472234) false = box27929_10_gram0_left := by decide +kernel

private def box27929_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram0_run0 0 0 3 7 (118922601472234) true).map Grid.toRows)
private def box27929_10_gram0_right : Option (Grid 12) := box27929_10_gram0_rightRows.map Grid.ofRows
private theorem box27929_10_gram0_right_eq : splitChild? row27929Orientation.signs box27929_10_gram0_run0 0 0 3 7 (118922601472234) true = box27929_10_gram0_right := by decide +kernel

private theorem box27929_10_gram1_run : box27929_10_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram0_left

private def box27929_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram0_left 0 0 0 7 (90526147917154) false).map Grid.toRows)
private def box27929_10_gram1_left : Option (Grid 12) := box27929_10_gram1_leftRows.map Grid.ofRows
private theorem box27929_10_gram1_left_eq : splitChild? row27929Orientation.signs box27929_10_gram0_left 0 0 0 7 (90526147917154) false = box27929_10_gram1_left := by decide +kernel

private def box27929_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram0_left 0 0 0 7 (90526147917154) true).map Grid.toRows)
private def box27929_10_gram1_right : Option (Grid 12) := box27929_10_gram1_rightRows.map Grid.ofRows
private theorem box27929_10_gram1_right_eq : splitChild? row27929Orientation.signs box27929_10_gram0_left 0 0 0 7 (90526147917154) true = box27929_10_gram1_right := by decide +kernel

private theorem box27929_10_gram2_run : box27929_10_gram1_left.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram1_left :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram1_left

private def box27929_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram1_left 0 0 3 7 (74273345197498) false).map Grid.toRows)
private def box27929_10_gram2_left : Option (Grid 12) := box27929_10_gram2_leftRows.map Grid.ofRows
private theorem box27929_10_gram2_left_eq : splitChild? row27929Orientation.signs box27929_10_gram1_left 0 0 3 7 (74273345197498) false = box27929_10_gram2_left := by decide +kernel

private def box27929_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram1_left 0 0 3 7 (74273345197498) true).map Grid.toRows)
private def box27929_10_gram2_right : Option (Grid 12) := box27929_10_gram2_rightRows.map Grid.ofRows
private theorem box27929_10_gram2_right_eq : splitChild? row27929Orientation.signs box27929_10_gram1_left 0 0 3 7 (74273345197498) true = box27929_10_gram2_right := by decide +kernel

private def box27929_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram2_left.bind (run row27929Orientation.signs 1 0x75b3))).map Grid.toRows)
private def box27929_10_gram3_run0 : Option (Grid 12) := box27929_10_gram3_run0Rows.map Grid.ofRows
private theorem box27929_10_gram3_run0_eq : (box27929_10_gram2_left.bind (run row27929Orientation.signs 1 0x75b3)) = box27929_10_gram3_run0 := by decide +kernel

private theorem box27929_10_gram3_run : box27929_10_gram2_left.bind (run row27929Orientation.signs 1 0x75b3) = box27929_10_gram3_run0 :=
  box27929_10_gram3_run0_eq

private def box27929_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram3_run0 0 0 0 7 (61481156907536) false).map Grid.toRows)
private def box27929_10_gram3_left : Option (Grid 12) := box27929_10_gram3_leftRows.map Grid.ofRows
private theorem box27929_10_gram3_left_eq : splitChild? row27929Orientation.signs box27929_10_gram3_run0 0 0 0 7 (61481156907536) false = box27929_10_gram3_left := by decide +kernel

private def box27929_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram3_run0 0 0 0 7 (61481156907536) true).map Grid.toRows)
private def box27929_10_gram3_right : Option (Grid 12) := box27929_10_gram3_rightRows.map Grid.ofRows
private theorem box27929_10_gram3_right_eq : splitChild? row27929Orientation.signs box27929_10_gram3_run0 0 0 0 7 (61481156907536) true = box27929_10_gram3_right := by decide +kernel

private def box27929_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram3_left.bind (run row27929Orientation.signs 32 0x716576a46174a754765471546132768175415470754064a954a885b794a6617475b3507354717541532171302130321064a954a894a6a59670929570947092702130951064a990735073526376818571947032707130))).map Grid.toRows)
private def box27929_10_gram4_run0 : Option (Grid 12) := box27929_10_gram4_run0Rows.map Grid.ofRows
private theorem box27929_10_gram4_run0_eq : (box27929_10_gram3_left.bind (run row27929Orientation.signs 32 0x716576a46174a754765471546132768175415470754064a954a885b794a6617475b3507354717541532171302130321064a954a894a6a59670929570947092702130951064a990735073526376818571947032707130)) = box27929_10_gram4_run0 := by decide +kernel

private def box27929_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram4_run0.bind (run row27929Orientation.signs 11 0x716576a46174a7547654715461327681754154707540))).map Grid.toRows)
private def box27929_10_gram4_run32 : Option (Grid 12) := box27929_10_gram4_run32Rows.map Grid.ofRows
private theorem box27929_10_gram4_run32_eq : (box27929_10_gram4_run0.bind (run row27929Orientation.signs 11 0x716576a46174a7547654715461327681754154707540)) = box27929_10_gram4_run32 := by decide +kernel

private theorem box27929_10_gram4_run : box27929_10_gram3_left.bind (run row27929Orientation.signs 43 0x716576a46174a754765471546132768175415470754064a954a885b794a6617475b3507354717541532171302130321064a954a894a6a59670929570947092702130951064a990735073526376818571947032707130) = box27929_10_gram4_run32 :=
  run_from_eq row27929Orientation.signs 32 11 0x716576a46174a754765471546132768175415470754064a954a885b794a6617475b3507354717541532171302130321064a954a894a6a59670929570947092702130951064a990735073526376818571947032707130 box27929_10_gram4_run0_eq (box27929_10_gram4_run32_eq)

def box27929_10_gram4 : Tree 12 := .close 43 0x716576a46174a754765471546132768175415470754064a954a885b794a6617475b3507354717541532171302130321064a954a894a6a59670929570947092702130951064a990735073526376818571947032707130
private theorem box27929_10_gram4_checked : box27929_10_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram4_run (by decide +kernel)

private theorem box27929_10_gram5_run : box27929_10_gram3_right.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram3_right :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram3_right

private def box27929_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram3_right 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27929_10_gram5_left : Option (Grid 12) := box27929_10_gram5_leftRows.map Grid.ofRows
private theorem box27929_10_gram5_left_eq : splitChild? row27929Orientation.signs box27929_10_gram3_right 0 0 3 7 (51948717060130) false = box27929_10_gram5_left := by decide +kernel

private def box27929_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram3_right 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27929_10_gram5_right : Option (Grid 12) := box27929_10_gram5_rightRows.map Grid.ofRows
private theorem box27929_10_gram5_right_eq : splitChild? row27929Orientation.signs box27929_10_gram3_right 0 0 3 7 (51948717060130) true = box27929_10_gram5_right := by decide +kernel

private def box27929_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram5_left.bind (run row27929Orientation.signs 26 0xa175a174a75471545471754154a885b7a78585a471545471754154a885b7a5967541951054a8a59675b395738573907350737130))).map Grid.toRows)
private def box27929_10_gram6_run0 : Option (Grid 12) := box27929_10_gram6_run0Rows.map Grid.ofRows
private theorem box27929_10_gram6_run0_eq : (box27929_10_gram5_left.bind (run row27929Orientation.signs 26 0xa175a174a75471545471754154a885b7a78585a471545471754154a885b7a5967541951054a8a59675b395738573907350737130)) = box27929_10_gram6_run0 := by decide +kernel

private theorem box27929_10_gram6_run : box27929_10_gram5_left.bind (run row27929Orientation.signs 26 0xa175a174a75471545471754154a885b7a78585a471545471754154a885b7a5967541951054a8a59675b395738573907350737130) = box27929_10_gram6_run0 :=
  box27929_10_gram6_run0_eq

def box27929_10_gram6 : Tree 12 := .close 26 0xa175a174a75471545471754154a885b7a78585a471545471754154a885b7a5967541951054a8a59675b395738573907350737130
private theorem box27929_10_gram6_checked : box27929_10_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram6_run (by decide +kernel)

private def box27929_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram5_right.bind (run row27929Orientation.signs 24 0x519895a785a791a7a785a17585a4a75471545471754154a8a596a78595738571951075b3917390735073b38797837130))).map Grid.toRows)
private def box27929_10_gram7_run0 : Option (Grid 12) := box27929_10_gram7_run0Rows.map Grid.ofRows
private theorem box27929_10_gram7_run0_eq : (box27929_10_gram5_right.bind (run row27929Orientation.signs 24 0x519895a785a791a7a785a17585a4a75471545471754154a8a596a78595738571951075b3917390735073b38797837130)) = box27929_10_gram7_run0 := by decide +kernel

private theorem box27929_10_gram7_run : box27929_10_gram5_right.bind (run row27929Orientation.signs 24 0x519895a785a791a7a785a17585a4a75471545471754154a8a596a78595738571951075b3917390735073b38797837130) = box27929_10_gram7_run0 :=
  box27929_10_gram7_run0_eq

def box27929_10_gram7 : Tree 12 := .close 24 0x519895a785a791a7a785a17585a4a75471545471754154a8a596a78595738571951075b3917390735073b38797837130
private theorem box27929_10_gram7_checked : box27929_10_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram7_run (by decide +kernel)

def box27929_10_gram5 : Tree 12 := .split 0 0x0 3 7 (51948717060130) box27929_10_gram6 box27929_10_gram7
private theorem box27929_10_gram5_checked : box27929_10_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram5_run box27929_10_gram5_left_eq box27929_10_gram5_right_eq box27929_10_gram6_checked box27929_10_gram7_checked

def box27929_10_gram3 : Tree 12 := .split 1 0x75b3 0 7 (61481156907536) box27929_10_gram4 box27929_10_gram5
private theorem box27929_10_gram3_checked : box27929_10_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram3_run box27929_10_gram3_left_eq box27929_10_gram3_right_eq box27929_10_gram4_checked box27929_10_gram5_checked

private def box27929_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram2_right.bind (run row27929Orientation.signs 22 0x327075b352b35073703253212130321032702130321052b376537032213032102130321075b32130b3873270))).map Grid.toRows)
private def box27929_10_gram8_run0 : Option (Grid 12) := box27929_10_gram8_run0Rows.map Grid.ofRows
private theorem box27929_10_gram8_run0_eq : (box27929_10_gram2_right.bind (run row27929Orientation.signs 22 0x327075b352b35073703253212130321032702130321052b376537032213032102130321075b32130b3873270)) = box27929_10_gram8_run0 := by decide +kernel

private theorem box27929_10_gram8_run : box27929_10_gram2_right.bind (run row27929Orientation.signs 22 0x327075b352b35073703253212130321032702130321052b376537032213032102130321075b32130b3873270) = box27929_10_gram8_run0 :=
  box27929_10_gram8_run0_eq

private def box27929_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram8_run0 0 0 0 7 (65868274832564) false).map Grid.toRows)
private def box27929_10_gram8_left : Option (Grid 12) := box27929_10_gram8_leftRows.map Grid.ofRows
private theorem box27929_10_gram8_left_eq : splitChild? row27929Orientation.signs box27929_10_gram8_run0 0 0 0 7 (65868274832564) false = box27929_10_gram8_left := by decide +kernel

private def box27929_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram8_run0 0 0 0 7 (65868274832564) true).map Grid.toRows)
private def box27929_10_gram8_right : Option (Grid 12) := box27929_10_gram8_rightRows.map Grid.ofRows
private theorem box27929_10_gram8_right_eq : splitChild? row27929Orientation.signs box27929_10_gram8_run0 0 0 0 7 (65868274832564) true = box27929_10_gram8_right := by decide +kernel

private def box27929_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram8_left.bind (run row27929Orientation.signs 11 0xb5735371735175315321537032707130213073203210))).map Grid.toRows)
private def box27929_10_gram9_run0 : Option (Grid 12) := box27929_10_gram9_run0Rows.map Grid.ofRows
private theorem box27929_10_gram9_run0_eq : (box27929_10_gram8_left.bind (run row27929Orientation.signs 11 0xb5735371735175315321537032707130213073203210)) = box27929_10_gram9_run0 := by decide +kernel

private theorem box27929_10_gram9_run : box27929_10_gram8_left.bind (run row27929Orientation.signs 11 0xb5735371735175315321537032707130213073203210) = box27929_10_gram9_run0 :=
  box27929_10_gram9_run0_eq

def box27929_10_gram9 : Tree 12 := .close 11 0xb5735371735175315321537032707130213073203210
private theorem box27929_10_gram9_checked : box27929_10_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram9_run (by decide +kernel)

private def box27929_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram8_right.bind (run row27929Orientation.signs 18 0x9510532191802130321075b352b353212130321052b36132213090738073507353213270))).map Grid.toRows)
private def box27929_10_gram10_run0 : Option (Grid 12) := box27929_10_gram10_run0Rows.map Grid.ofRows
private theorem box27929_10_gram10_run0_eq : (box27929_10_gram8_right.bind (run row27929Orientation.signs 18 0x9510532191802130321075b352b353212130321052b36132213090738073507353213270)) = box27929_10_gram10_run0 := by decide +kernel

private theorem box27929_10_gram10_run : box27929_10_gram8_right.bind (run row27929Orientation.signs 18 0x9510532191802130321075b352b353212130321052b36132213090738073507353213270) = box27929_10_gram10_run0 :=
  box27929_10_gram10_run0_eq

private def box27929_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram10_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27929_10_gram10_left : Option (Grid 12) := box27929_10_gram10_leftRows.map Grid.ofRows
private theorem box27929_10_gram10_left_eq : splitChild? row27929Orientation.signs box27929_10_gram10_run0 0 0 3 7 (96597973334866) false = box27929_10_gram10_left := by decide +kernel

private def box27929_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram10_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27929_10_gram10_right : Option (Grid 12) := box27929_10_gram10_rightRows.map Grid.ofRows
private theorem box27929_10_gram10_right_eq : splitChild? row27929Orientation.signs box27929_10_gram10_run0 0 0 3 7 (96597973334866) true = box27929_10_gram10_right := by decide +kernel

private def box27929_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram10_left.bind (run row27929Orientation.signs 32 0xa265a57452b375315231a790547053705097a596a2969576a075a08475b39573b27392739073a062a281547140517621532154a885b76097b387a796a596617575b352b3978395738573b2738273807350735471753176217130))).map Grid.toRows)
private def box27929_10_gram11_run0 : Option (Grid 12) := box27929_10_gram11_run0Rows.map Grid.ofRows
private theorem box27929_10_gram11_run0_eq : (box27929_10_gram10_left.bind (run row27929Orientation.signs 32 0xa265a57452b375315231a790547053705097a596a2969576a075a08475b39573b27392739073a062a281547140517621532154a885b76097b387a796a596617575b352b3978395738573b2738273807350735471753176217130)) = box27929_10_gram11_run0 := by decide +kernel

private def box27929_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram11_run0.bind (run row27929Orientation.signs 13 0xa265a57452b375315231a790547053705097a596a2969576a075))).map Grid.toRows)
private def box27929_10_gram11_run32 : Option (Grid 12) := box27929_10_gram11_run32Rows.map Grid.ofRows
private theorem box27929_10_gram11_run32_eq : (box27929_10_gram11_run0.bind (run row27929Orientation.signs 13 0xa265a57452b375315231a790547053705097a596a2969576a075)) = box27929_10_gram11_run32 := by decide +kernel

private theorem box27929_10_gram11_run : box27929_10_gram10_left.bind (run row27929Orientation.signs 45 0xa265a57452b375315231a790547053705097a596a2969576a075a08475b39573b27392739073a062a281547140517621532154a885b76097b387a796a596617575b352b3978395738573b2738273807350735471753176217130) = box27929_10_gram11_run32 :=
  run_from_eq row27929Orientation.signs 32 13 0xa265a57452b375315231a790547053705097a596a2969576a075a08475b39573b27392739073a062a281547140517621532154a885b76097b387a796a596617575b352b3978395738573b2738273807350735471753176217130 box27929_10_gram11_run0_eq (box27929_10_gram11_run32_eq)

def box27929_10_gram11 : Tree 12 := .close 45 0xa265a57452b375315231a790547053705097a596a2969576a075a08475b39573b27392739073a062a281547140517621532154a885b76097b387a796a596617575b352b3978395738573b2738273807350735471753176217130
private theorem box27929_10_gram11_checked : box27929_10_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram11_run (by decide +kernel)

private def box27929_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram10_right.bind (run row27929Orientation.signs 22 0x10b5b17575b35073715353b2b132523121307510b387b287b08775b352b38293b27382738073507332707130))).map Grid.toRows)
private def box27929_10_gram12_run0 : Option (Grid 12) := box27929_10_gram12_run0Rows.map Grid.ofRows
private theorem box27929_10_gram12_run0_eq : (box27929_10_gram10_right.bind (run row27929Orientation.signs 22 0x10b5b17575b35073715353b2b132523121307510b387b287b08775b352b38293b27382738073507332707130)) = box27929_10_gram12_run0 := by decide +kernel

private theorem box27929_10_gram12_run : box27929_10_gram10_right.bind (run row27929Orientation.signs 22 0x10b5b17575b35073715353b2b132523121307510b387b287b08775b352b38293b27382738073507332707130) = box27929_10_gram12_run0 :=
  box27929_10_gram12_run0_eq

def box27929_10_gram12 : Tree 12 := .close 22 0x10b5b17575b35073715353b2b132523121307510b387b287b08775b352b38293b27382738073507332707130
private theorem box27929_10_gram12_checked : box27929_10_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram12_run (by decide +kernel)

def box27929_10_gram10 : Tree 12 := .split 18 0x9510532191802130321075b352b353212130321052b36132213090738073507353213270 3 7 (96597973334866) box27929_10_gram11 box27929_10_gram12
private theorem box27929_10_gram10_checked : box27929_10_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram10_run box27929_10_gram10_left_eq box27929_10_gram10_right_eq box27929_10_gram11_checked box27929_10_gram12_checked

def box27929_10_gram8 : Tree 12 := .split 22 0x327075b352b35073703253212130321032702130321052b376537032213032102130321075b32130b3873270 0 7 (65868274832564) box27929_10_gram9 box27929_10_gram10
private theorem box27929_10_gram8_checked : box27929_10_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram8_run box27929_10_gram8_left_eq box27929_10_gram8_right_eq box27929_10_gram9_checked box27929_10_gram10_checked

def box27929_10_gram2 : Tree 12 := .split 0 0x0 3 7 (74273345197498) box27929_10_gram3 box27929_10_gram8
private theorem box27929_10_gram2_checked : box27929_10_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram2_run box27929_10_gram2_left_eq box27929_10_gram2_right_eq box27929_10_gram3_checked box27929_10_gram8_checked

private theorem box27929_10_gram13_run : box27929_10_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram1_right

private def box27929_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram1_right 0 0 3 7 (74273345197498) false).map Grid.toRows)
private def box27929_10_gram13_left : Option (Grid 12) := box27929_10_gram13_leftRows.map Grid.ofRows
private theorem box27929_10_gram13_left_eq : splitChild? row27929Orientation.signs box27929_10_gram1_right 0 0 3 7 (74273345197498) false = box27929_10_gram13_left := by decide +kernel

private def box27929_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram1_right 0 0 3 7 (74273345197498) true).map Grid.toRows)
private def box27929_10_gram13_right : Option (Grid 12) := box27929_10_gram13_rightRows.map Grid.ofRows
private theorem box27929_10_gram13_right_eq : splitChild? row27929Orientation.signs box27929_10_gram1_right 0 0 3 7 (74273345197498) true = box27929_10_gram13_right := by decide +kernel

private def box27929_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram13_left.bind (run row27929Orientation.signs 4 0x91759573213075b3))).map Grid.toRows)
private def box27929_10_gram14_run0 : Option (Grid 12) := box27929_10_gram14_run0Rows.map Grid.ofRows
private theorem box27929_10_gram14_run0_eq : (box27929_10_gram13_left.bind (run row27929Orientation.signs 4 0x91759573213075b3)) = box27929_10_gram14_run0 := by decide +kernel

private theorem box27929_10_gram14_run : box27929_10_gram13_left.bind (run row27929Orientation.signs 4 0x91759573213075b3) = box27929_10_gram14_run0 :=
  box27929_10_gram14_run0_eq

private def box27929_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram14_run0 0 0 0 7 (119571138926771) false).map Grid.toRows)
private def box27929_10_gram14_left : Option (Grid 12) := box27929_10_gram14_leftRows.map Grid.ofRows
private theorem box27929_10_gram14_left_eq : splitChild? row27929Orientation.signs box27929_10_gram14_run0 0 0 0 7 (119571138926771) false = box27929_10_gram14_left := by decide +kernel

private def box27929_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram14_run0 0 0 0 7 (119571138926771) true).map Grid.toRows)
private def box27929_10_gram14_right : Option (Grid 12) := box27929_10_gram14_rightRows.map Grid.ofRows
private theorem box27929_10_gram14_right_eq : splitChild? row27929Orientation.signs box27929_10_gram14_run0 0 0 0 7 (119571138926771) true = box27929_10_gram14_right := by decide +kernel

private theorem box27929_10_gram15_run : box27929_10_gram14_left.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram14_left :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram14_left

private def box27929_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram14_left 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27929_10_gram15_left : Option (Grid 12) := box27929_10_gram15_leftRows.map Grid.ofRows
private theorem box27929_10_gram15_left_eq : splitChild? row27929Orientation.signs box27929_10_gram14_left 0 0 3 7 (51948717060130) false = box27929_10_gram15_left := by decide +kernel

private def box27929_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram14_left 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27929_10_gram15_right : Option (Grid 12) := box27929_10_gram15_rightRows.map Grid.ofRows
private theorem box27929_10_gram15_right_eq : splitChild? row27929Orientation.signs box27929_10_gram14_left 0 0 3 7 (51948717060130) true = box27929_10_gram15_right := by decide +kernel

private def box27929_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram15_left.bind (run row27929Orientation.signs 5 0x219075b3917390737130))).map Grid.toRows)
private def box27929_10_gram16_run0 : Option (Grid 12) := box27929_10_gram16_run0Rows.map Grid.ofRows
private theorem box27929_10_gram16_run0_eq : (box27929_10_gram15_left.bind (run row27929Orientation.signs 5 0x219075b3917390737130)) = box27929_10_gram16_run0 := by decide +kernel

private theorem box27929_10_gram16_run : box27929_10_gram15_left.bind (run row27929Orientation.signs 5 0x219075b3917390737130) = box27929_10_gram16_run0 :=
  box27929_10_gram16_run0_eq

private def box27929_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram16_run0 0 0 0 7 (105048643421962) false).map Grid.toRows)
private def box27929_10_gram16_left : Option (Grid 12) := box27929_10_gram16_leftRows.map Grid.ofRows
private theorem box27929_10_gram16_left_eq : splitChild? row27929Orientation.signs box27929_10_gram16_run0 0 0 0 7 (105048643421962) false = box27929_10_gram16_left := by decide +kernel

private def box27929_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram16_run0 0 0 0 7 (105048643421962) true).map Grid.toRows)
private def box27929_10_gram16_right : Option (Grid 12) := box27929_10_gram16_rightRows.map Grid.ofRows
private theorem box27929_10_gram16_right_eq : splitChild? row27929Orientation.signs box27929_10_gram16_run0 0 0 0 7 (105048643421962) true = box27929_10_gram16_right := by decide +kernel

private def box27929_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram16_left.bind (run row27929Orientation.signs 22 0x71a5a174a754a793a362a2915471a751754154a885b7a174754154a8a796a596957695737632857132707130))).map Grid.toRows)
private def box27929_10_gram17_run0 : Option (Grid 12) := box27929_10_gram17_run0Rows.map Grid.ofRows
private theorem box27929_10_gram17_run0_eq : (box27929_10_gram16_left.bind (run row27929Orientation.signs 22 0x71a5a174a754a793a362a2915471a751754154a885b7a174754154a8a796a596957695737632857132707130)) = box27929_10_gram17_run0 := by decide +kernel

private theorem box27929_10_gram17_run : box27929_10_gram16_left.bind (run row27929Orientation.signs 22 0x71a5a174a754a793a362a2915471a751754154a885b7a174754154a8a796a596957695737632857132707130) = box27929_10_gram17_run0 :=
  box27929_10_gram17_run0_eq

def box27929_10_gram17 : Tree 12 := .close 22 0x71a5a174a754a793a362a2915471a751754154a885b7a174754154a8a796a596957695737632857132707130
private theorem box27929_10_gram17_checked : box27929_10_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram17_run (by decide +kernel)

private def box27929_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram16_right.bind (run row27929Orientation.signs 32 0xa15454a1a5715471a751a7417130731071a5a175a174a754a751a74154a8a19661b5a174b132913254712190a796a5969576b67395738573b27375637632913232707130))).map Grid.toRows)
private def box27929_10_gram18_run0 : Option (Grid 12) := box27929_10_gram18_run0Rows.map Grid.ofRows
private theorem box27929_10_gram18_run0_eq : (box27929_10_gram16_right.bind (run row27929Orientation.signs 32 0xa15454a1a5715471a751a7417130731071a5a175a174a754a751a74154a8a19661b5a174b132913254712190a796a5969576b67395738573b27375637632913232707130)) = box27929_10_gram18_run0 := by decide +kernel

private def box27929_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram18_run0.bind (run row27929Orientation.signs 2 0xa15454a1))).map Grid.toRows)
private def box27929_10_gram18_run32 : Option (Grid 12) := box27929_10_gram18_run32Rows.map Grid.ofRows
private theorem box27929_10_gram18_run32_eq : (box27929_10_gram18_run0.bind (run row27929Orientation.signs 2 0xa15454a1)) = box27929_10_gram18_run32 := by decide +kernel

private theorem box27929_10_gram18_run : box27929_10_gram16_right.bind (run row27929Orientation.signs 34 0xa15454a1a5715471a751a7417130731071a5a175a174a754a751a74154a8a19661b5a174b132913254712190a796a5969576b67395738573b27375637632913232707130) = box27929_10_gram18_run32 :=
  run_from_eq row27929Orientation.signs 32 2 0xa15454a1a5715471a751a7417130731071a5a175a174a754a751a74154a8a19661b5a174b132913254712190a796a5969576b67395738573b27375637632913232707130 box27929_10_gram18_run0_eq (box27929_10_gram18_run32_eq)

def box27929_10_gram18 : Tree 12 := .close 34 0xa15454a1a5715471a751a7417130731071a5a175a174a754a751a74154a8a19661b5a174b132913254712190a796a5969576b67395738573b27375637632913232707130
private theorem box27929_10_gram18_checked : box27929_10_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram18_run (by decide +kernel)

def box27929_10_gram16 : Tree 12 := .split 5 0x219075b3917390737130 0 7 (105048643421962) box27929_10_gram17 box27929_10_gram18
private theorem box27929_10_gram16_checked : box27929_10_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram16_run box27929_10_gram16_left_eq box27929_10_gram16_right_eq box27929_10_gram17_checked box27929_10_gram18_checked

private def box27929_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram15_right.bind (run row27929Orientation.signs 26 0x54a860737092a796a5969576907376323270709295739073709285b776b375b392739073b653a28121303297b387978382733270))).map Grid.toRows)
private def box27929_10_gram19_run0 : Option (Grid 12) := box27929_10_gram19_run0Rows.map Grid.ofRows
private theorem box27929_10_gram19_run0_eq : (box27929_10_gram15_right.bind (run row27929Orientation.signs 26 0x54a860737092a796a5969576907376323270709295739073709285b776b375b392739073b653a28121303297b387978382733270)) = box27929_10_gram19_run0 := by decide +kernel

private theorem box27929_10_gram19_run : box27929_10_gram15_right.bind (run row27929Orientation.signs 26 0x54a860737092a796a5969576907376323270709295739073709285b776b375b392739073b653a28121303297b387978382733270) = box27929_10_gram19_run0 :=
  box27929_10_gram19_run0_eq

private def box27929_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram19_run0 0 0 0 7 (104837299992138) false).map Grid.toRows)
private def box27929_10_gram19_left : Option (Grid 12) := box27929_10_gram19_leftRows.map Grid.ofRows
private theorem box27929_10_gram19_left_eq : splitChild? row27929Orientation.signs box27929_10_gram19_run0 0 0 0 7 (104837299992138) false = box27929_10_gram19_left := by decide +kernel

private def box27929_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram19_run0 0 0 0 7 (104837299992138) true).map Grid.toRows)
private def box27929_10_gram19_right : Option (Grid 12) := box27929_10_gram19_rightRows.map Grid.ofRows
private theorem box27929_10_gram19_right_eq : splitChild? row27929Orientation.signs box27929_10_gram19_run0 0 0 0 7 (104837299992138) true = box27929_10_gram19_right := by decide +kernel

private def box27929_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram19_left.bind (run row27929Orientation.signs 5 0x71a5a174a75454717130))).map Grid.toRows)
private def box27929_10_gram20_run0 : Option (Grid 12) := box27929_10_gram20_run0Rows.map Grid.ofRows
private theorem box27929_10_gram20_run0_eq : (box27929_10_gram19_left.bind (run row27929Orientation.signs 5 0x71a5a174a75454717130)) = box27929_10_gram20_run0 := by decide +kernel

private theorem box27929_10_gram20_run : box27929_10_gram19_left.bind (run row27929Orientation.signs 5 0x71a5a174a75454717130) = box27929_10_gram20_run0 :=
  box27929_10_gram20_run0_eq

def box27929_10_gram20 : Tree 12 := .close 5 0x71a5a174a75454717130
private theorem box27929_10_gram20_checked : box27929_10_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram20_run (by decide +kernel)

private def box27929_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram19_right.bind (run row27929Orientation.signs 16 0x706276a997a6a796a75476b3a793b6736092a362763254719270327071309720))).map Grid.toRows)
private def box27929_10_gram21_run0 : Option (Grid 12) := box27929_10_gram21_run0Rows.map Grid.ofRows
private theorem box27929_10_gram21_run0_eq : (box27929_10_gram19_right.bind (run row27929Orientation.signs 16 0x706276a997a6a796a75476b3a793b6736092a362763254719270327071309720)) = box27929_10_gram21_run0 := by decide +kernel

private theorem box27929_10_gram21_run : box27929_10_gram19_right.bind (run row27929Orientation.signs 16 0x706276a997a6a796a75476b3a793b6736092a362763254719270327071309720) = box27929_10_gram21_run0 :=
  box27929_10_gram21_run0_eq

def box27929_10_gram21 : Tree 12 := .close 16 0x706276a997a6a796a75476b3a793b6736092a362763254719270327071309720
private theorem box27929_10_gram21_checked : box27929_10_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram21_run (by decide +kernel)

def box27929_10_gram19 : Tree 12 := .split 26 0x54a860737092a796a5969576907376323270709295739073709285b776b375b392739073b653a28121303297b387978382733270 0 7 (104837299992138) box27929_10_gram20 box27929_10_gram21
private theorem box27929_10_gram19_checked : box27929_10_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram19_run box27929_10_gram19_left_eq box27929_10_gram19_right_eq box27929_10_gram20_checked box27929_10_gram21_checked

def box27929_10_gram15 : Tree 12 := .split 0 0x0 3 7 (51948717060130) box27929_10_gram16 box27929_10_gram19
private theorem box27929_10_gram15_checked : box27929_10_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram15_run box27929_10_gram15_left_eq box27929_10_gram15_right_eq box27929_10_gram16_checked box27929_10_gram19_checked

private def box27929_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram14_right.bind (run row27929Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27929_10_gram22_run0 : Option (Grid 12) := box27929_10_gram22_run0Rows.map Grid.ofRows
private theorem box27929_10_gram22_run0_eq : (box27929_10_gram14_right.bind (run row27929Orientation.signs 1 0x9072)) = box27929_10_gram22_run0 := by decide +kernel

private theorem box27929_10_gram22_run : box27929_10_gram14_right.bind (run row27929Orientation.signs 1 0x9072) = box27929_10_gram22_run0 :=
  box27929_10_gram22_run0_eq

private def box27929_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram22_run0 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27929_10_gram22_left : Option (Grid 12) := box27929_10_gram22_leftRows.map Grid.ofRows
private theorem box27929_10_gram22_left_eq : splitChild? row27929Orientation.signs box27929_10_gram22_run0 0 0 3 7 (51948717060130) false = box27929_10_gram22_left := by decide +kernel

private def box27929_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram22_run0 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27929_10_gram22_right : Option (Grid 12) := box27929_10_gram22_rightRows.map Grid.ofRows
private theorem box27929_10_gram22_right_eq : splitChild? row27929Orientation.signs box27929_10_gram22_run0 0 0 3 7 (51948717060130) true = box27929_10_gram22_right := by decide +kernel

private def box27929_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram22_left.bind (run row27929Orientation.signs 6 0x219075b3b273917332707130))).map Grid.toRows)
private def box27929_10_gram23_run0 : Option (Grid 12) := box27929_10_gram23_run0Rows.map Grid.ofRows
private theorem box27929_10_gram23_run0_eq : (box27929_10_gram22_left.bind (run row27929Orientation.signs 6 0x219075b3b273917332707130)) = box27929_10_gram23_run0 := by decide +kernel

private theorem box27929_10_gram23_run : box27929_10_gram22_left.bind (run row27929Orientation.signs 6 0x219075b3b273917332707130) = box27929_10_gram23_run0 :=
  box27929_10_gram23_run0_eq

private def box27929_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram23_run0 0 0 0 7 (134093634431580) false).map Grid.toRows)
private def box27929_10_gram23_left : Option (Grid 12) := box27929_10_gram23_leftRows.map Grid.ofRows
private theorem box27929_10_gram23_left_eq : splitChild? row27929Orientation.signs box27929_10_gram23_run0 0 0 0 7 (134093634431580) false = box27929_10_gram23_left := by decide +kernel

private def box27929_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram23_run0 0 0 0 7 (134093634431580) true).map Grid.toRows)
private def box27929_10_gram23_right : Option (Grid 12) := box27929_10_gram23_rightRows.map Grid.ofRows
private theorem box27929_10_gram23_right_eq : splitChild? row27929Orientation.signs box27929_10_gram23_run0 0 0 0 7 (134093634431580) true = box27929_10_gram23_right := by decide +kernel

private def box27929_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram23_left.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573b273917321637653b1326321219097b8b398537661b5b96575b3b6739573b2739173b132219097b8b3985376b965b6739573b273917361739732763232707130))).map Grid.toRows)
private def box27929_10_gram24_run0 : Option (Grid 12) := box27929_10_gram24_run0Rows.map Grid.ofRows
private theorem box27929_10_gram24_run0_eq : (box27929_10_gram23_left.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573b273917321637653b1326321219097b8b398537661b5b96575b3b6739573b2739173b132219097b8b3985376b965b6739573b273917361739732763232707130)) = box27929_10_gram24_run0 := by decide +kernel

private def box27929_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run0.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573))).map Grid.toRows)
private def box27929_10_gram24_run32 : Option (Grid 12) := box27929_10_gram24_run32Rows.map Grid.ofRows
private theorem box27929_10_gram24_run32_eq : (box27929_10_gram24_run0.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573)) = box27929_10_gram24_run32 := by decide +kernel

private def box27929_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run32.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b273))).map Grid.toRows)
private def box27929_10_gram24_run64 : Option (Grid 12) := box27929_10_gram24_run64Rows.map Grid.ofRows
private theorem box27929_10_gram24_run64_eq : (box27929_10_gram24_run32.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b273)) = box27929_10_gram24_run64 := by decide +kernel

private def box27929_10_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run64.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a196))).map Grid.toRows)
private def box27929_10_gram24_run96 : Option (Grid 12) := box27929_10_gram24_run96Rows.map Grid.ofRows
private theorem box27929_10_gram24_run96_eq : (box27929_10_gram24_run64.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a196)) = box27929_10_gram24_run96 := by decide +kernel

private def box27929_10_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run96.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a1964376))).map Grid.toRows)
private def box27929_10_gram24_run128 : Option (Grid 12) := box27929_10_gram24_run128Rows.map Grid.ofRows
private theorem box27929_10_gram24_run128_eq : (box27929_10_gram24_run96.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a1964376)) = box27929_10_gram24_run128 := by decide +kernel

private def box27929_10_gram24_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run128.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163))).map Grid.toRows)
private def box27929_10_gram24_run160 : Option (Grid 12) := box27929_10_gram24_run160Rows.map Grid.ofRows
private theorem box27929_10_gram24_run160_eq : (box27929_10_gram24_run128.bind (run row27929Orientation.signs 32 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163)) = box27929_10_gram24_run160 := by decide +kernel

private def box27929_10_gram24_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_run160.bind (run row27929Orientation.signs 14 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673))).map Grid.toRows)
private def box27929_10_gram24_run192 : Option (Grid 12) := box27929_10_gram24_run192Rows.map Grid.ofRows
private theorem box27929_10_gram24_run192_eq : (box27929_10_gram24_run160.bind (run row27929Orientation.signs 14 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673)) = box27929_10_gram24_run192 := by decide +kernel

private theorem box27929_10_gram24_run : box27929_10_gram23_left.bind (run row27929Orientation.signs 206 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573b273917321637653b1326321219097b8b398537661b5b96575b3b6739573b2739173b132219097b8b3985376b965b6739573b273917361739732763232707130) = box27929_10_gram24_run192 :=
  run_from_eq row27929Orientation.signs 32 174 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573b273917321637653b1326321219097b8b398537661b5b96575b3b6739573b2739173b132219097b8b3985376b965b6739573b273917361739732763232707130 box27929_10_gram24_run0_eq (run_from_eq row27929Orientation.signs 32 142 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573 box27929_10_gram24_run32_eq (run_from_eq row27929Orientation.signs 32 110 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b273 box27929_10_gram24_run64_eq (run_from_eq row27929Orientation.signs 32 78 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a196 box27929_10_gram24_run96_eq (run_from_eq row27929Orientation.signs 32 46 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a1964376 box27929_10_gram24_run128_eq (run_from_eq row27929Orientation.signs 32 14 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163 box27929_10_gram24_run160_eq (box27929_10_gram24_run192_eq))))))

private def box27929_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram24_run192 0 0 3 7 (40786402991446) false).map Grid.toRows)
private def box27929_10_gram24_left : Option (Grid 12) := box27929_10_gram24_leftRows.map Grid.ofRows
private theorem box27929_10_gram24_left_eq : splitChild? row27929Orientation.signs box27929_10_gram24_run192 0 0 3 7 (40786402991446) false = box27929_10_gram24_left := by decide +kernel

private def box27929_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram24_run192 0 0 3 7 (40786402991446) true).map Grid.toRows)
private def box27929_10_gram24_right : Option (Grid 12) := box27929_10_gram24_rightRows.map Grid.ofRows
private theorem box27929_10_gram24_right_eq : splitChild? row27929Orientation.signs box27929_10_gram24_run192 0 0 3 7 (40786402991446) true = box27929_10_gram24_right := by decide +kernel

private def box27929_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_left.bind (run row27929Orientation.signs 3 0x706276316031))).map Grid.toRows)
private def box27929_10_gram25_run0 : Option (Grid 12) := box27929_10_gram25_run0Rows.map Grid.ofRows
private theorem box27929_10_gram25_run0_eq : (box27929_10_gram24_left.bind (run row27929Orientation.signs 3 0x706276316031)) = box27929_10_gram25_run0 := by decide +kernel

private theorem box27929_10_gram25_run : box27929_10_gram24_left.bind (run row27929Orientation.signs 3 0x706276316031) = box27929_10_gram25_run0 :=
  box27929_10_gram25_run0_eq

def box27929_10_gram25 : Tree 12 := .close 3 0x706276316031
private theorem box27929_10_gram25_checked : box27929_10_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram25_run (by decide +kernel)

private def box27929_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram24_right.bind (run row27929Orientation.signs 15 0x765475b37693978364739763756376325471637143615341643132707130))).map Grid.toRows)
private def box27929_10_gram26_run0 : Option (Grid 12) := box27929_10_gram26_run0Rows.map Grid.ofRows
private theorem box27929_10_gram26_run0_eq : (box27929_10_gram24_right.bind (run row27929Orientation.signs 15 0x765475b37693978364739763756376325471637143615341643132707130)) = box27929_10_gram26_run0 := by decide +kernel

private theorem box27929_10_gram26_run : box27929_10_gram24_right.bind (run row27929Orientation.signs 15 0x765475b37693978364739763756376325471637143615341643132707130) = box27929_10_gram26_run0 :=
  box27929_10_gram26_run0_eq

def box27929_10_gram26 : Tree 12 := .close 15 0x765475b37693978364739763756376325471637143615341643132707130
private theorem box27929_10_gram26_checked : box27929_10_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram26_run (by decide +kernel)

def box27929_10_gram24 : Tree 12 := .split 206 0x61a964a854a885b784b7a5969576917661b571a4a17475b38693b673957391737563b4637163b653b132b4716371537143719761436164a8b39884b7a796a196537661b5b965b16571a475b3b6739573b27391736173756371632163b13286917691b471637153719761b45154a8b39885b7a796a596a196957661b5b965b16571a4b673957391736173756321637653b13263719761a796a196437661b571a475b3b673b2739173617321637653b132637197b864a8b398a196537661b5b96571a475b3b6739573b273917361732163b13286916371b398a796a19661b5b96571a4b6739173617321637653b1326321a19661b571a475b3b6739573b273917361732163b132632197b8b398a796a19661b5b96571a4b6739573b2739173617321637653b132632197b8b398a796a19661b5b96571a475b3b6739573b273917321637653b132632197b8b398a796a196537661b5b96575b3b6739573b273917321637653b1326321219097b8b398537661b5b96575b3b6739573b2739173b132219097b8b3985376b965b6739573b273917361739732763232707130 3 7 (40786402991446) box27929_10_gram25 box27929_10_gram26
private theorem box27929_10_gram24_checked : box27929_10_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram24_run box27929_10_gram24_left_eq box27929_10_gram24_right_eq box27929_10_gram25_checked box27929_10_gram26_checked

private def box27929_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram23_right.bind (run row27929Orientation.signs 13 0x7062769160319130917661b5b673617390727632b13232707130))).map Grid.toRows)
private def box27929_10_gram27_run0 : Option (Grid 12) := box27929_10_gram27_run0Rows.map Grid.ofRows
private theorem box27929_10_gram27_run0_eq : (box27929_10_gram23_right.bind (run row27929Orientation.signs 13 0x7062769160319130917661b5b673617390727632b13232707130)) = box27929_10_gram27_run0 := by decide +kernel

private theorem box27929_10_gram27_run : box27929_10_gram23_right.bind (run row27929Orientation.signs 13 0x7062769160319130917661b5b673617390727632b13232707130) = box27929_10_gram27_run0 :=
  box27929_10_gram27_run0_eq

def box27929_10_gram27 : Tree 12 := .close 13 0x7062769160319130917661b5b673617390727632b13232707130
private theorem box27929_10_gram27_checked : box27929_10_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram27_run (by decide +kernel)

def box27929_10_gram23 : Tree 12 := .split 6 0x219075b3b273917332707130 0 7 (134093634431580) box27929_10_gram24 box27929_10_gram27
private theorem box27929_10_gram23_checked : box27929_10_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram23_run box27929_10_gram23_left_eq box27929_10_gram23_right_eq box27929_10_gram24_checked box27929_10_gram27_checked

private def box27929_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram22_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073))).map Grid.toRows)
private def box27929_10_gram28_run0 : Option (Grid 12) := box27929_10_gram28_run0Rows.map Grid.ofRows
private theorem box27929_10_gram28_run0_eq : (box27929_10_gram22_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073)) = box27929_10_gram28_run0 := by decide +kernel

private theorem box27929_10_gram28_run : box27929_10_gram22_right.bind (run row27929Orientation.signs 6 0x907370929072978390838073) = box27929_10_gram28_run0 :=
  box27929_10_gram28_run0_eq

def box27929_10_gram28 : Tree 12 := .close 6 0x907370929072978390838073
private theorem box27929_10_gram28_checked : box27929_10_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram28_run (by decide +kernel)

def box27929_10_gram22 : Tree 12 := .split 1 0x9072 3 7 (51948717060130) box27929_10_gram23 box27929_10_gram28
private theorem box27929_10_gram22_checked : box27929_10_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram22_run box27929_10_gram22_left_eq box27929_10_gram22_right_eq box27929_10_gram23_checked box27929_10_gram28_checked

def box27929_10_gram14 : Tree 12 := .split 4 0x91759573213075b3 0 7 (119571138926771) box27929_10_gram15 box27929_10_gram22
private theorem box27929_10_gram14_checked : box27929_10_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram14_run box27929_10_gram14_left_eq box27929_10_gram14_right_eq box27929_10_gram15_checked box27929_10_gram22_checked

private def box27929_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram13_right.bind (run row27929Orientation.signs 7 0x321052b321303297b38797833270))).map Grid.toRows)
private def box27929_10_gram29_run0 : Option (Grid 12) := box27929_10_gram29_run0Rows.map Grid.ofRows
private theorem box27929_10_gram29_run0_eq : (box27929_10_gram13_right.bind (run row27929Orientation.signs 7 0x321052b321303297b38797833270)) = box27929_10_gram29_run0 := by decide +kernel

private theorem box27929_10_gram29_run : box27929_10_gram13_right.bind (run row27929Orientation.signs 7 0x321052b321303297b38797833270) = box27929_10_gram29_run0 :=
  box27929_10_gram29_run0_eq

private def box27929_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram29_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27929_10_gram29_left : Option (Grid 12) := box27929_10_gram29_leftRows.map Grid.ofRows
private theorem box27929_10_gram29_left_eq : splitChild? row27929Orientation.signs box27929_10_gram29_run0 0 0 3 7 (96597973334866) false = box27929_10_gram29_left := by decide +kernel

private def box27929_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram29_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27929_10_gram29_right : Option (Grid 12) := box27929_10_gram29_rightRows.map Grid.ofRows
private theorem box27929_10_gram29_right_eq : splitChild? row27929Orientation.signs box27929_10_gram29_run0 0 0 3 7 (96597973334866) true = box27929_10_gram29_right := by decide +kernel

private def box27929_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram29_left.bind (run row27929Orientation.signs 32 0xa75454717541713054a885b7a796a596957675b3957385737692709276215321927071302130972076b375b352b39073b653709290726132327021303297b387978390737092))).map Grid.toRows)
private def box27929_10_gram30_run0 : Option (Grid 12) := box27929_10_gram30_run0Rows.map Grid.ofRows
private theorem box27929_10_gram30_run0_eq : (box27929_10_gram29_left.bind (run row27929Orientation.signs 32 0xa75454717541713054a885b7a796a596957675b3957385737692709276215321927071302130972076b375b352b39073b653709290726132327021303297b387978390737092)) = box27929_10_gram30_run0 := by decide +kernel

private def box27929_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram30_run0.bind (run row27929Orientation.signs 3 0xa75454717541))).map Grid.toRows)
private def box27929_10_gram30_run32 : Option (Grid 12) := box27929_10_gram30_run32Rows.map Grid.ofRows
private theorem box27929_10_gram30_run32_eq : (box27929_10_gram30_run0.bind (run row27929Orientation.signs 3 0xa75454717541)) = box27929_10_gram30_run32 := by decide +kernel

private theorem box27929_10_gram30_run : box27929_10_gram29_left.bind (run row27929Orientation.signs 35 0xa75454717541713054a885b7a796a596957675b3957385737692709276215321927071302130972076b375b352b39073b653709290726132327021303297b387978390737092) = box27929_10_gram30_run32 :=
  run_from_eq row27929Orientation.signs 32 3 0xa75454717541713054a885b7a796a596957675b3957385737692709276215321927071302130972076b375b352b39073b653709290726132327021303297b387978390737092 box27929_10_gram30_run0_eq (box27929_10_gram30_run32_eq)

def box27929_10_gram30 : Tree 12 := .close 35 0xa75454717541713054a885b7a796a596957675b3957385737692709276215321927071302130972076b375b352b39073b653709290726132327021303297b387978390737092
private theorem box27929_10_gram30_checked : box27929_10_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram30_run (by decide +kernel)

private def box27929_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram29_right.bind (run row27929Orientation.signs 27 0xb37575b3759295729531523153219180957092702130321075b352b380937093b2739073807370929072532121303297b38797839073))).map Grid.toRows)
private def box27929_10_gram31_run0 : Option (Grid 12) := box27929_10_gram31_run0Rows.map Grid.ofRows
private theorem box27929_10_gram31_run0_eq : (box27929_10_gram29_right.bind (run row27929Orientation.signs 27 0xb37575b3759295729531523153219180957092702130321075b352b380937093b2739073807370929072532121303297b38797839073)) = box27929_10_gram31_run0 := by decide +kernel

private theorem box27929_10_gram31_run : box27929_10_gram29_right.bind (run row27929Orientation.signs 27 0xb37575b3759295729531523153219180957092702130321075b352b380937093b2739073807370929072532121303297b38797839073) = box27929_10_gram31_run0 :=
  box27929_10_gram31_run0_eq

def box27929_10_gram31 : Tree 12 := .close 27 0xb37575b3759295729531523153219180957092702130321075b352b380937093b2739073807370929072532121303297b38797839073
private theorem box27929_10_gram31_checked : box27929_10_gram31.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram31_run (by decide +kernel)

def box27929_10_gram29 : Tree 12 := .split 7 0x321052b321303297b38797833270 3 7 (96597973334866) box27929_10_gram30 box27929_10_gram31
private theorem box27929_10_gram29_checked : box27929_10_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram29_run box27929_10_gram29_left_eq box27929_10_gram29_right_eq box27929_10_gram30_checked box27929_10_gram31_checked

def box27929_10_gram13 : Tree 12 := .split 0 0x0 3 7 (74273345197498) box27929_10_gram14 box27929_10_gram29
private theorem box27929_10_gram13_checked : box27929_10_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram13_run box27929_10_gram13_left_eq box27929_10_gram13_right_eq box27929_10_gram14_checked box27929_10_gram29_checked

def box27929_10_gram1 : Tree 12 := .split 0 0x0 0 7 (90526147917154) box27929_10_gram2 box27929_10_gram13
private theorem box27929_10_gram1_checked : box27929_10_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram1_run box27929_10_gram1_left_eq box27929_10_gram1_right_eq box27929_10_gram2_checked box27929_10_gram13_checked

private def box27929_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271))).map Grid.toRows)
private def box27929_10_gram32_run0 : Option (Grid 12) := box27929_10_gram32_run0Rows.map Grid.ofRows
private theorem box27929_10_gram32_run0_eq : (box27929_10_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271)) = box27929_10_gram32_run0 := by decide +kernel

private theorem box27929_10_gram32_run : box27929_10_gram0_right.bind (run row27929Orientation.signs 5 0x32102130321021303271) = box27929_10_gram32_run0 :=
  box27929_10_gram32_run0_eq

private def box27929_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram32_run0 0 0 0 7 (92289002447250) false).map Grid.toRows)
private def box27929_10_gram32_left : Option (Grid 12) := box27929_10_gram32_leftRows.map Grid.ofRows
private theorem box27929_10_gram32_left_eq : splitChild? row27929Orientation.signs box27929_10_gram32_run0 0 0 0 7 (92289002447250) false = box27929_10_gram32_left := by decide +kernel

private def box27929_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram32_run0 0 0 0 7 (92289002447250) true).map Grid.toRows)
private def box27929_10_gram32_right : Option (Grid 12) := box27929_10_gram32_rightRows.map Grid.ofRows
private theorem box27929_10_gram32_right_eq : splitChild? row27929Orientation.signs box27929_10_gram32_run0 0 0 0 7 (92289002447250) true = box27929_10_gram32_right := by decide +kernel

private def box27929_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram32_left.bind (run row27929Orientation.signs 15 0x978397329261918021307320321080739162613232702130703232707320))).map Grid.toRows)
private def box27929_10_gram33_run0 : Option (Grid 12) := box27929_10_gram33_run0Rows.map Grid.ofRows
private theorem box27929_10_gram33_run0_eq : (box27929_10_gram32_left.bind (run row27929Orientation.signs 15 0x978397329261918021307320321080739162613232702130703232707320)) = box27929_10_gram33_run0 := by decide +kernel

private theorem box27929_10_gram33_run : box27929_10_gram32_left.bind (run row27929Orientation.signs 15 0x978397329261918021307320321080739162613232702130703232707320) = box27929_10_gram33_run0 :=
  box27929_10_gram33_run0_eq

def box27929_10_gram33 : Tree 12 := .close 15 0x978397329261918021307320321080739162613232702130703232707320
private theorem box27929_10_gram33_checked : box27929_10_gram33.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram33_run (by decide +kernel)

private theorem box27929_10_gram34_run : box27929_10_gram32_right.bind (run row27929Orientation.signs 0 0x0) = box27929_10_gram32_right :=
  run_from_zero row27929Orientation.signs 0 box27929_10_gram32_right

private def box27929_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram32_right 0 0 3 7 (163571857746970) false).map Grid.toRows)
private def box27929_10_gram34_left : Option (Grid 12) := box27929_10_gram34_leftRows.map Grid.ofRows
private theorem box27929_10_gram34_left_eq : splitChild? row27929Orientation.signs box27929_10_gram32_right 0 0 3 7 (163571857746970) false = box27929_10_gram34_left := by decide +kernel

private def box27929_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram32_right 0 0 3 7 (163571857746970) true).map Grid.toRows)
private def box27929_10_gram34_right : Option (Grid 12) := box27929_10_gram34_rightRows.map Grid.ofRows
private theorem box27929_10_gram34_right_eq : splitChild? row27929Orientation.signs box27929_10_gram32_right 0 0 3 7 (163571857746970) true = box27929_10_gram34_right := by decide +kernel

private def box27929_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram34_left.bind (run row27929Orientation.signs 10 0x2130321021303210916221303210213032979783))).map Grid.toRows)
private def box27929_10_gram35_run0 : Option (Grid 12) := box27929_10_gram35_run0Rows.map Grid.ofRows
private theorem box27929_10_gram35_run0_eq : (box27929_10_gram34_left.bind (run row27929Orientation.signs 10 0x2130321021303210916221303210213032979783)) = box27929_10_gram35_run0 := by decide +kernel

private theorem box27929_10_gram35_run : box27929_10_gram34_left.bind (run row27929Orientation.signs 10 0x2130321021303210916221303210213032979783) = box27929_10_gram35_run0 :=
  box27929_10_gram35_run0_eq

private def box27929_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram35_run0 0 0 0 7 (115939590559913) false).map Grid.toRows)
private def box27929_10_gram35_left : Option (Grid 12) := box27929_10_gram35_leftRows.map Grid.ofRows
private theorem box27929_10_gram35_left_eq : splitChild? row27929Orientation.signs box27929_10_gram35_run0 0 0 0 7 (115939590559913) false = box27929_10_gram35_left := by decide +kernel

private def box27929_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_10_gram35_run0 0 0 0 7 (115939590559913) true).map Grid.toRows)
private def box27929_10_gram35_right : Option (Grid 12) := box27929_10_gram35_rightRows.map Grid.ofRows
private theorem box27929_10_gram35_right_eq : splitChild? row27929Orientation.signs box27929_10_gram35_run0 0 0 0 7 (115939590559913) true = box27929_10_gram35_right := by decide +kernel

private def box27929_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram35_left.bind (run row27929Orientation.signs 29 0xb152b132b251523121303210b287328752b38293b132827121303210b387b2873287829381939132213073203210918021308273807332707130))).map Grid.toRows)
private def box27929_10_gram36_run0 : Option (Grid 12) := box27929_10_gram36_run0Rows.map Grid.ofRows
private theorem box27929_10_gram36_run0_eq : (box27929_10_gram35_left.bind (run row27929Orientation.signs 29 0xb152b132b251523121303210b287328752b38293b132827121303210b387b2873287829381939132213073203210918021308273807332707130)) = box27929_10_gram36_run0 := by decide +kernel

private theorem box27929_10_gram36_run : box27929_10_gram35_left.bind (run row27929Orientation.signs 29 0xb152b132b251523121303210b287328752b38293b132827121303210b387b2873287829381939132213073203210918021308273807332707130) = box27929_10_gram36_run0 :=
  box27929_10_gram36_run0_eq

def box27929_10_gram36 : Tree 12 := .close 29 0xb152b132b251523121303210b287328752b38293b132827121303210b387b2873287829381939132213073203210918021308273807332707130
private theorem box27929_10_gram36_checked : box27929_10_gram36.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27929_10_gram36_run (by decide +kernel)

private def box27929_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram35_right.bind (run row27929Orientation.signs 5 0x91809130807390729132))).map Grid.toRows)
private def box27929_10_gram37_run0 : Option (Grid 12) := box27929_10_gram37_run0Rows.map Grid.ofRows
private theorem box27929_10_gram37_run0_eq : (box27929_10_gram35_right.bind (run row27929Orientation.signs 5 0x91809130807390729132)) = box27929_10_gram37_run0 := by decide +kernel

private theorem box27929_10_gram37_run : box27929_10_gram35_right.bind (run row27929Orientation.signs 5 0x91809130807390729132) = box27929_10_gram37_run0 :=
  box27929_10_gram37_run0_eq

def box27929_10_gram37 : Tree 12 := .close 5 0x91809130807390729132
private theorem box27929_10_gram37_checked : box27929_10_gram37.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram37_run (by decide +kernel)

def box27929_10_gram35 : Tree 12 := .split 10 0x2130321021303210916221303210213032979783 0 7 (115939590559913) box27929_10_gram36 box27929_10_gram37
private theorem box27929_10_gram35_checked : box27929_10_gram35.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27929_10_gram35_run box27929_10_gram35_left_eq box27929_10_gram35_right_eq box27929_10_gram36_checked box27929_10_gram37_checked

private def box27929_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_10_gram34_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_10_gram38_run0 : Option (Grid 12) := box27929_10_gram38_run0Rows.map Grid.ofRows
private theorem box27929_10_gram38_run0_eq : (box27929_10_gram34_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_10_gram38_run0 := by decide +kernel

private theorem box27929_10_gram38_run : box27929_10_gram34_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_10_gram38_run0 :=
  box27929_10_gram38_run0_eq

def box27929_10_gram38 : Tree 12 := .close 1 0x7631
private theorem box27929_10_gram38_checked : box27929_10_gram38.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27929_10_gram38_run (by decide +kernel)

def box27929_10_gram34 : Tree 12 := .split 0 0x0 3 7 (163571857746970) box27929_10_gram35 box27929_10_gram38
private theorem box27929_10_gram34_checked : box27929_10_gram34.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram34_run box27929_10_gram34_left_eq box27929_10_gram34_right_eq box27929_10_gram35_checked box27929_10_gram38_checked

def box27929_10_gram32 : Tree 12 := .split 5 0x32102130321021303271 0 7 (92289002447250) box27929_10_gram33 box27929_10_gram34
private theorem box27929_10_gram32_checked : box27929_10_gram32.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_10_gram32_run box27929_10_gram32_left_eq box27929_10_gram32_right_eq box27929_10_gram33_checked box27929_10_gram34_checked

def box27929_10_gram0 : Tree 12 := .split 5 0xa784a184756370926481 3 7 (118922601472234) box27929_10_gram1 box27929_10_gram32
private theorem box27929_10_gram0_checked : box27929_10_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_10_start = true :=
  Tree.checkToFrom_split_eq box27929_10_gram0_run box27929_10_gram0_left_eq box27929_10_gram0_right_eq box27929_10_gram1_checked box27929_10_gram32_checked

def box27929_10 : CoherenceTree 12 := .box box27929_10_gram0

theorem box27929_10_checked : box27929_10.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27929_10_gram0)
    box27929_10_start_eq box27929_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
