module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box00.Bounds

/-! # Gram checks for row 21891 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram0_left.bind (run row21891Orientation.signs 8 0x95a62153a34132102153a14243515420))).map Grid.toRows)
private def box21891_0_gram1_run0 : Option (Grid 12) := box21891_0_gram1_run0Rows.map Grid.ofRows
private theorem box21891_0_gram1_run0_eq : (box21891_0_gram0_left.bind (run row21891Orientation.signs 8 0x95a62153a34132102153a14243515420)) = box21891_0_gram1_run0 := by decide +kernel

private theorem box21891_0_gram1_run : box21891_0_gram0_left.bind (run row21891Orientation.signs 8 0x95a62153a34132102153a14243515420) = box21891_0_gram1_run0 :=
  box21891_0_gram1_run0_eq

private def box21891_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram1_run0 0 0 2 4 (-145823990691587) false).map Grid.toRows)
private def box21891_0_gram1_left : Option (Grid 12) := box21891_0_gram1_leftRows.map Grid.ofRows
private theorem box21891_0_gram1_left_eq : splitChild? row21891Orientation.signs box21891_0_gram1_run0 0 0 2 4 (-145823990691587) false = box21891_0_gram1_left := by decide +kernel

private def box21891_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram1_run0 0 0 2 4 (-145823990691587) true).map Grid.toRows)
private def box21891_0_gram1_right : Option (Grid 12) := box21891_0_gram1_rightRows.map Grid.ofRows
private theorem box21891_0_gram1_right_eq : splitChild? row21891Orientation.signs box21891_0_gram1_run0 0 0 2 4 (-145823990691587) true = box21891_0_gram1_right := by decide +kernel

private def box21891_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram1_left.bind (run row21891Orientation.signs 7 0x51a050a1a051502121a4a142a042))).map Grid.toRows)
private def box21891_0_gram2_run0 : Option (Grid 12) := box21891_0_gram2_run0Rows.map Grid.ofRows
private theorem box21891_0_gram2_run0_eq : (box21891_0_gram1_left.bind (run row21891Orientation.signs 7 0x51a050a1a051502121a4a142a042)) = box21891_0_gram2_run0 := by decide +kernel

private theorem box21891_0_gram2_run : box21891_0_gram1_left.bind (run row21891Orientation.signs 7 0x51a050a1a051502121a4a142a042) = box21891_0_gram2_run0 :=
  box21891_0_gram2_run0_eq

def box21891_0_gram2 : Tree 12 := .close 7 0x51a050a1a051502121a4a142a042
private theorem box21891_0_gram2_checked : box21891_0_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram2_run (by decide +kernel)

private def box21891_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram1_right.bind (run row21891Orientation.signs 1 0xa042))).map Grid.toRows)
private def box21891_0_gram3_run0 : Option (Grid 12) := box21891_0_gram3_run0Rows.map Grid.ofRows
private theorem box21891_0_gram3_run0_eq : (box21891_0_gram1_right.bind (run row21891Orientation.signs 1 0xa042)) = box21891_0_gram3_run0 := by decide +kernel

private theorem box21891_0_gram3_run : box21891_0_gram1_right.bind (run row21891Orientation.signs 1 0xa042) = box21891_0_gram3_run0 :=
  box21891_0_gram3_run0_eq

private def box21891_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram3_run0 0 0 1 2 (76634095005883) false).map Grid.toRows)
private def box21891_0_gram3_left : Option (Grid 12) := box21891_0_gram3_leftRows.map Grid.ofRows
private theorem box21891_0_gram3_left_eq : splitChild? row21891Orientation.signs box21891_0_gram3_run0 0 0 1 2 (76634095005883) false = box21891_0_gram3_left := by decide +kernel

private def box21891_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram3_run0 0 0 1 2 (76634095005883) true).map Grid.toRows)
private def box21891_0_gram3_right : Option (Grid 12) := box21891_0_gram3_rightRows.map Grid.ofRows
private theorem box21891_0_gram3_right_eq : splitChild? row21891Orientation.signs box21891_0_gram3_run0 0 0 1 2 (76634095005883) true = box21891_0_gram3_right := by decide +kernel

private def box21891_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram3_left.bind (run row21891Orientation.signs 17 0x70215021a240321021538271a05153212153a1423210215370517321532150213210))).map Grid.toRows)
private def box21891_0_gram4_run0 : Option (Grid 12) := box21891_0_gram4_run0Rows.map Grid.ofRows
private theorem box21891_0_gram4_run0_eq : (box21891_0_gram3_left.bind (run row21891Orientation.signs 17 0x70215021a240321021538271a05153212153a1423210215370517321532150213210)) = box21891_0_gram4_run0 := by decide +kernel

private theorem box21891_0_gram4_run : box21891_0_gram3_left.bind (run row21891Orientation.signs 17 0x70215021a240321021538271a05153212153a1423210215370517321532150213210) = box21891_0_gram4_run0 :=
  box21891_0_gram4_run0_eq

private def box21891_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram4_run0 0 0 2 4 (-125082551713796) false).map Grid.toRows)
private def box21891_0_gram4_left : Option (Grid 12) := box21891_0_gram4_leftRows.map Grid.ofRows
private theorem box21891_0_gram4_left_eq : splitChild? row21891Orientation.signs box21891_0_gram4_run0 0 0 2 4 (-125082551713796) false = box21891_0_gram4_left := by decide +kernel

private def box21891_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram4_run0 0 0 2 4 (-125082551713796) true).map Grid.toRows)
private def box21891_0_gram4_right : Option (Grid 12) := box21891_0_gram4_rightRows.map Grid.ofRows
private theorem box21891_0_gram4_right_eq : splitChild? row21891Orientation.signs box21891_0_gram4_run0 0 0 2 4 (-125082551713796) true = box21891_0_gram4_right := by decide +kernel

private def box21891_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram4_left.bind (run row21891Orientation.signs 32 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a8328532867182717351a32173217021a960a7609760a6409540a24071a460727562a051a7609460a64061749764706465a2867261726072a7627642a142a04270425421a240))).map Grid.toRows)
private def box21891_0_gram5_run0 : Option (Grid 12) := box21891_0_gram5_run0Rows.map Grid.ofRows
private theorem box21891_0_gram5_run0_eq : (box21891_0_gram4_left.bind (run row21891Orientation.signs 32 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a8328532867182717351a32173217021a960a7609760a6409540a24071a460727562a051a7609460a64061749764706465a2867261726072a7627642a142a04270425421a240)) = box21891_0_gram5_run0 := by decide +kernel

private def box21891_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram5_run0.bind (run row21891Orientation.signs 26 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a83285328671))).map Grid.toRows)
private def box21891_0_gram5_run32 : Option (Grid 12) := box21891_0_gram5_run32Rows.map Grid.ofRows
private theorem box21891_0_gram5_run32_eq : (box21891_0_gram5_run0.bind (run row21891Orientation.signs 26 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a83285328671)) = box21891_0_gram5_run32 := by decide +kernel

private theorem box21891_0_gram5_run : box21891_0_gram4_left.bind (run row21891Orientation.signs 58 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a8328532867182717351a32173217021a960a7609760a6409540a24071a460727562a051a7609460a64061749764706465a2867261726072a7627642a142a04270425421a240) = box21891_0_gram5_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a8328532867182717351a32173217021a960a7609760a6409540a24071a460727562a051a7609460a64061749764706465a2867261726072a7627642a142a04270425421a240 box21891_0_gram5_run0_eq (box21891_0_gram5_run32_eq)

def box21891_0_gram5 : Tree 12 := .close 58 0x986098ba86baa8b9b6a9a9b8a8329871867182719861a9609760a64098ba86bab6a9917571a46174978398536072a8328532867182717351a32173217021a960a7609760a6409540a24071a460727562a051a7609460a64061749764706465a2867261726072a7627642a142a04270425421a240
private theorem box21891_0_gram5_checked : box21891_0_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram5_run (by decide +kernel)

private def box21891_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram4_right.bind (run row21891Orientation.signs 13 0xa94094606072a9607064867243726172607297627642a0429240))).map Grid.toRows)
private def box21891_0_gram6_run0 : Option (Grid 12) := box21891_0_gram6_run0Rows.map Grid.ofRows
private theorem box21891_0_gram6_run0_eq : (box21891_0_gram4_right.bind (run row21891Orientation.signs 13 0xa94094606072a9607064867243726172607297627642a0429240)) = box21891_0_gram6_run0 := by decide +kernel

private theorem box21891_0_gram6_run : box21891_0_gram4_right.bind (run row21891Orientation.signs 13 0xa94094606072a9607064867243726172607297627642a0429240) = box21891_0_gram6_run0 :=
  box21891_0_gram6_run0_eq

private def box21891_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram6_run0 0 0 1 2 (60820908172956) false).map Grid.toRows)
private def box21891_0_gram6_left : Option (Grid 12) := box21891_0_gram6_leftRows.map Grid.ofRows
private theorem box21891_0_gram6_left_eq : splitChild? row21891Orientation.signs box21891_0_gram6_run0 0 0 1 2 (60820908172956) false = box21891_0_gram6_left := by decide +kernel

private def box21891_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram6_run0 0 0 1 2 (60820908172956) true).map Grid.toRows)
private def box21891_0_gram6_right : Option (Grid 12) := box21891_0_gram6_rightRows.map Grid.ofRows
private theorem box21891_0_gram6_right_eq : splitChild? row21891Orientation.signs box21891_0_gram6_run0 0 0 1 2 (60820908172956) true = box21891_0_gram6_right := by decide +kernel

private def box21891_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram6_left.bind (run row21891Orientation.signs 32 0x40a9a9b8908398738053a83285328032978198718271a051a3217321532197609460215098ba71647064a354a15491439043607261427042a832543281328271a35143513251405154315421a3215321432150213210))).map Grid.toRows)
private def box21891_0_gram7_run0 : Option (Grid 12) := box21891_0_gram7_run0Rows.map Grid.ofRows
private theorem box21891_0_gram7_run0_eq : (box21891_0_gram6_left.bind (run row21891Orientation.signs 32 0x40a9a9b8908398738053a83285328032978198718271a051a3217321532197609460215098ba71647064a354a15491439043607261427042a832543281328271a35143513251405154315421a3215321432150213210)) = box21891_0_gram7_run0 := by decide +kernel

private def box21891_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram7_run0.bind (run row21891Orientation.signs 11 0x40a9a9b8908398738053a83285328032978198718271))).map Grid.toRows)
private def box21891_0_gram7_run32 : Option (Grid 12) := box21891_0_gram7_run32Rows.map Grid.ofRows
private theorem box21891_0_gram7_run32_eq : (box21891_0_gram7_run0.bind (run row21891Orientation.signs 11 0x40a9a9b8908398738053a83285328032978198718271)) = box21891_0_gram7_run32 := by decide +kernel

private theorem box21891_0_gram7_run : box21891_0_gram6_left.bind (run row21891Orientation.signs 43 0x40a9a9b8908398738053a83285328032978198718271a051a3217321532197609460215098ba71647064a354a15491439043607261427042a832543281328271a35143513251405154315421a3215321432150213210) = box21891_0_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 11 0x40a9a9b8908398738053a83285328032978198718271a051a3217321532197609460215098ba71647064a354a15491439043607261427042a832543281328271a35143513251405154315421a3215321432150213210 box21891_0_gram7_run0_eq (box21891_0_gram7_run32_eq)

def box21891_0_gram7 : Tree 12 := .close 43 0x40a9a9b8908398738053a83285328032978198718271a051a3217321532197609460215098ba71647064a354a15491439043607261427042a832543281328271a35143513251405154315421a3215321432150213210
private theorem box21891_0_gram7_checked : box21891_0_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram7_run (by decide +kernel)

private def box21891_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram6_right.bind (run row21891Orientation.signs 32 0x9076978198baa8b9a9b8987198baa8b997839861a8219760a94098ba86bab6a97064a2538671a051a821a321a9609460a6409163a253637261726072a342a1428271a32173215321432170213210))).map Grid.toRows)
private def box21891_0_gram8_run0 : Option (Grid 12) := box21891_0_gram8_run0Rows.map Grid.ofRows
private theorem box21891_0_gram8_run0_eq : (box21891_0_gram6_right.bind (run row21891Orientation.signs 32 0x9076978198baa8b9a9b8987198baa8b997839861a8219760a94098ba86bab6a97064a2538671a051a821a321a9609460a6409163a253637261726072a342a1428271a32173215321432170213210)) = box21891_0_gram8_run0 := by decide +kernel

private def box21891_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram8_run0.bind (run row21891Orientation.signs 7 0x9076978198baa8b9a9b8987198ba))).map Grid.toRows)
private def box21891_0_gram8_run32 : Option (Grid 12) := box21891_0_gram8_run32Rows.map Grid.ofRows
private theorem box21891_0_gram8_run32_eq : (box21891_0_gram8_run0.bind (run row21891Orientation.signs 7 0x9076978198baa8b9a9b8987198ba)) = box21891_0_gram8_run32 := by decide +kernel

private theorem box21891_0_gram8_run : box21891_0_gram6_right.bind (run row21891Orientation.signs 39 0x9076978198baa8b9a9b8987198baa8b997839861a8219760a94098ba86bab6a97064a2538671a051a821a321a9609460a6409163a253637261726072a342a1428271a32173215321432170213210) = box21891_0_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x9076978198baa8b9a9b8987198baa8b997839861a8219760a94098ba86bab6a97064a2538671a051a821a321a9609460a6409163a253637261726072a342a1428271a32173215321432170213210 box21891_0_gram8_run0_eq (box21891_0_gram8_run32_eq)

def box21891_0_gram8 : Tree 12 := .close 39 0x9076978198baa8b9a9b8987198baa8b997839861a8219760a94098ba86bab6a97064a2538671a051a821a321a9609460a6409163a253637261726072a342a1428271a32173215321432170213210
private theorem box21891_0_gram8_checked : box21891_0_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram8_run (by decide +kernel)

def box21891_0_gram6 : Tree 12 := .split 13 0xa94094606072a9607064867243726172607297627642a0429240 1 2 (60820908172956) box21891_0_gram7 box21891_0_gram8
private theorem box21891_0_gram6_checked : box21891_0_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram6_run box21891_0_gram6_left_eq box21891_0_gram6_right_eq box21891_0_gram7_checked box21891_0_gram8_checked

def box21891_0_gram4 : Tree 12 := .split 17 0x70215021a240321021538271a05153212153a1423210215370517321532150213210 2 4 (-125082551713796) box21891_0_gram5 box21891_0_gram6
private theorem box21891_0_gram4_checked : box21891_0_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram4_run box21891_0_gram4_left_eq box21891_0_gram4_right_eq box21891_0_gram5_checked box21891_0_gram6_checked

private def box21891_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram3_right.bind (run row21891Orientation.signs 32 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460a94021303210b2a6a2538132a051a34182314031a32153214321502121303210b6a9a253437221303210a321a94021303210a1428271a0517051502121303210))).map Grid.toRows)
private def box21891_0_gram9_run0 : Option (Grid 12) := box21891_0_gram9_run0Rows.map Grid.ofRows
private theorem box21891_0_gram9_run0_eq : (box21891_0_gram3_right.bind (run row21891Orientation.signs 32 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460a94021303210b2a6a2538132a051a34182314031a32153214321502121303210b6a9a253437221303210a321a94021303210a1428271a0517051502121303210)) = box21891_0_gram9_run0 := by decide +kernel

private def box21891_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram9_run0.bind (run row21891Orientation.signs 17 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460))).map Grid.toRows)
private def box21891_0_gram9_run32 : Option (Grid 12) := box21891_0_gram9_run32Rows.map Grid.ofRows
private theorem box21891_0_gram9_run32_eq : (box21891_0_gram9_run0.bind (run row21891Orientation.signs 17 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460)) = box21891_0_gram9_run32 := by decide +kernel

private theorem box21891_0_gram9_run : box21891_0_gram3_right.bind (run row21891Orientation.signs 49 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460a94021303210b2a6a2538132a051a34182314031a32153214321502121303210b6a9a253437221303210a321a94021303210a1428271a0517051502121303210) = box21891_0_gram9_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460a94021303210b2a6a2538132a051a34182314031a32153214321502121303210b6a9a253437221303210a321a94021303210a1428271a0517051502121303210 box21891_0_gram9_run0_eq (box21891_0_gram9_run32_eq)

private def box21891_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram9_run32 0 0 2 4 (-125082551713796) false).map Grid.toRows)
private def box21891_0_gram9_left : Option (Grid 12) := box21891_0_gram9_leftRows.map Grid.ofRows
private theorem box21891_0_gram9_left_eq : splitChild? row21891Orientation.signs box21891_0_gram9_run32 0 0 2 4 (-125082551713796) false = box21891_0_gram9_left := by decide +kernel

private def box21891_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_0_gram9_run32 0 0 2 4 (-125082551713796) true).map Grid.toRows)
private def box21891_0_gram9_right : Option (Grid 12) := box21891_0_gram9_rightRows.map Grid.ofRows
private theorem box21891_0_gram9_right_eq : splitChild? row21891Orientation.signs box21891_0_gram9_run32 0 0 2 4 (-125082551713796) true = box21891_0_gram9_right := by decide +kernel

private def box21891_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram9_left.bind (run row21891Orientation.signs 30 0xb983b3a298719761a3419721916098baa9b6b2a671a4a674617497647164b283a2539143b3a243a260a26172a7627642a342a142a042a732a2414321))).map Grid.toRows)
private def box21891_0_gram10_run0 : Option (Grid 12) := box21891_0_gram10_run0Rows.map Grid.ofRows
private theorem box21891_0_gram10_run0_eq : (box21891_0_gram9_left.bind (run row21891Orientation.signs 30 0xb983b3a298719761a3419721916098baa9b6b2a671a4a674617497647164b283a2539143b3a243a260a26172a7627642a342a142a042a732a2414321)) = box21891_0_gram10_run0 := by decide +kernel

private theorem box21891_0_gram10_run : box21891_0_gram9_left.bind (run row21891Orientation.signs 30 0xb983b3a298719761a3419721916098baa9b6b2a671a4a674617497647164b283a2539143b3a243a260a26172a7627642a342a142a042a732a2414321) = box21891_0_gram10_run0 :=
  box21891_0_gram10_run0_eq

def box21891_0_gram10 : Tree 12 := .close 30 0xb983b3a298719761a3419721916098baa9b6b2a671a4a674617497647164b283a2539143b3a243a260a26172a7627642a342a142a042a732a2414321
private theorem box21891_0_gram10_checked : box21891_0_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box21891_0_gram10_run (by decide +kernel)

private def box21891_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_0_gram9_right.bind (run row21891Orientation.signs 27 0x869098baa8b9a9b8607280328671827170216190a960986098ba86bab6a9a9b671a4a674706491638672637261726072a76276427042))).map Grid.toRows)
private def box21891_0_gram11_run0 : Option (Grid 12) := box21891_0_gram11_run0Rows.map Grid.ofRows
private theorem box21891_0_gram11_run0_eq : (box21891_0_gram9_right.bind (run row21891Orientation.signs 27 0x869098baa8b9a9b8607280328671827170216190a960986098ba86bab6a9a9b671a4a674706491638672637261726072a76276427042)) = box21891_0_gram11_run0 := by decide +kernel

private theorem box21891_0_gram11_run : box21891_0_gram9_right.bind (run row21891Orientation.signs 27 0x869098baa8b9a9b8607280328671827170216190a960986098ba86bab6a9a9b671a4a674706491638672637261726072a76276427042) = box21891_0_gram11_run0 :=
  box21891_0_gram11_run0_eq

def box21891_0_gram11 : Tree 12 := .close 27 0x869098baa8b9a9b8607280328671827170216190a960986098ba86bab6a9a9b671a4a674706491638672637261726072a76276427042
private theorem box21891_0_gram11_checked : box21891_0_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box21891_0_gram11_run (by decide +kernel)

def box21891_0_gram9 : Tree 12 := .split 49 0xa9409230b6a961a2a732813280328271a34182314031a821a3217321432170219460a94021303210b2a6a2538132a051a34182314031a32153214321502121303210b6a9a253437221303210a321a94021303210a1428271a0517051502121303210 2 4 (-125082551713796) box21891_0_gram10 box21891_0_gram11
private theorem box21891_0_gram9_checked : box21891_0_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram9_run box21891_0_gram9_left_eq box21891_0_gram9_right_eq box21891_0_gram10_checked box21891_0_gram11_checked

def box21891_0_gram3 : Tree 12 := .split 1 0xa042 1 2 (76634095005883) box21891_0_gram4 box21891_0_gram9
private theorem box21891_0_gram3_checked : box21891_0_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box21891_0_gram3_run box21891_0_gram3_left_eq box21891_0_gram3_right_eq box21891_0_gram4_checked box21891_0_gram9_checked

def box21891_0_gram1 : Tree 12 := .split 8 0x95a62153a34132102153a14243515420 2 4 (-145823990691587) box21891_0_gram2 box21891_0_gram3
theorem box21891_0_gram1_checked : box21891_0_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_0_gram1_run box21891_0_gram1_left_eq box21891_0_gram1_right_eq box21891_0_gram2_checked box21891_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
