module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box07.Bounds

/-! # Gram checks for row 22007 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram4_right.bind (run row22007Orientation.signs 13 0x2130321050212130321021306320321065425432432121303210))).map Grid.toRows)
private def box22007_7_gram22_run0 : Option (Grid 12) := box22007_7_gram22_run0Rows.map Grid.ofRows
private theorem box22007_7_gram22_run0_eq : (box22007_7_gram4_right.bind (run row22007Orientation.signs 13 0x2130321050212130321021306320321065425432432121303210)) = box22007_7_gram22_run0 := by decide +kernel

private theorem box22007_7_gram22_run : box22007_7_gram4_right.bind (run row22007Orientation.signs 13 0x2130321050212130321021306320321065425432432121303210) = box22007_7_gram22_run0 :=
  box22007_7_gram22_run0_eq

private def box22007_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram22_run0 0 0 0 7 (176894588692962) false).map Grid.toRows)
private def box22007_7_gram22_left : Option (Grid 12) := box22007_7_gram22_leftRows.map Grid.ofRows
private theorem box22007_7_gram22_left_eq : splitChild? row22007Orientation.signs box22007_7_gram22_run0 0 0 0 7 (176894588692962) false = box22007_7_gram22_left := by decide +kernel

private def box22007_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram22_run0 0 0 0 7 (176894588692962) true).map Grid.toRows)
private def box22007_7_gram22_right : Option (Grid 12) := box22007_7_gram22_rightRows.map Grid.ofRows
private theorem box22007_7_gram22_right_eq : splitChild? row22007Orientation.signs box22007_7_gram22_run0 0 0 0 7 (176894588692962) true = box22007_7_gram22_right := by decide +kernel

private def box22007_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram22_left.bind (run row22007Orientation.signs 4 0x8672827174207120))).map Grid.toRows)
private def box22007_7_gram23_run0 : Option (Grid 12) := box22007_7_gram23_run0Rows.map Grid.ofRows
private theorem box22007_7_gram23_run0_eq : (box22007_7_gram22_left.bind (run row22007Orientation.signs 4 0x8672827174207120)) = box22007_7_gram23_run0 := by decide +kernel

private theorem box22007_7_gram23_run : box22007_7_gram22_left.bind (run row22007Orientation.signs 4 0x8672827174207120) = box22007_7_gram23_run0 :=
  box22007_7_gram23_run0_eq

private def box22007_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram23_run0 0 0 0 7 (161970197842455) false).map Grid.toRows)
private def box22007_7_gram23_left : Option (Grid 12) := box22007_7_gram23_leftRows.map Grid.ofRows
private theorem box22007_7_gram23_left_eq : splitChild? row22007Orientation.signs box22007_7_gram23_run0 0 0 0 7 (161970197842455) false = box22007_7_gram23_left := by decide +kernel

private def box22007_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram23_run0 0 0 0 7 (161970197842455) true).map Grid.toRows)
private def box22007_7_gram23_right : Option (Grid 12) := box22007_7_gram23_rightRows.map Grid.ofRows
private theorem box22007_7_gram23_right_eq : splitChild? row22007Orientation.signs box22007_7_gram23_run0 0 0 0 7 (161970197842455) true = box22007_7_gram23_right := by decide +kernel

private def box22007_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421))).map Grid.toRows)
private def box22007_7_gram24_run0 : Option (Grid 12) := box22007_7_gram24_run0Rows.map Grid.ofRows
private theorem box22007_7_gram24_run0_eq : (box22007_7_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421)) = box22007_7_gram24_run0 := by decide +kernel

private theorem box22007_7_gram24_run : box22007_7_gram23_left.bind (run row22007Orientation.signs 9 0x421040624051542142604076607240515421) = box22007_7_gram24_run0 :=
  box22007_7_gram24_run0_eq

def box22007_7_gram24 : Tree 12 := .close 9 0x421040624051542142604076607240515421
private theorem box22007_7_gram24_checked : box22007_7_gram24.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram24_run (by decide +kernel)

private def box22007_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram23_right.bind (run row22007Orientation.signs 32 0x4276a674a76494607460904340515421432142769460746090434051542143214276946074604051542142767460405154214276746063726072813282714051542173207120))).map Grid.toRows)
private def box22007_7_gram25_run0 : Option (Grid 12) := box22007_7_gram25_run0Rows.map Grid.ofRows
private theorem box22007_7_gram25_run0_eq : (box22007_7_gram23_right.bind (run row22007Orientation.signs 32 0x4276a674a76494607460904340515421432142769460746090434051542143214276946074604051542142767460405154214276746063726072813282714051542173207120)) = box22007_7_gram25_run0 := by decide +kernel

private def box22007_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram25_run0.bind (run row22007Orientation.signs 3 0x4276a674a764))).map Grid.toRows)
private def box22007_7_gram25_run32 : Option (Grid 12) := box22007_7_gram25_run32Rows.map Grid.ofRows
private theorem box22007_7_gram25_run32_eq : (box22007_7_gram25_run0.bind (run row22007Orientation.signs 3 0x4276a674a764)) = box22007_7_gram25_run32 := by decide +kernel

private theorem box22007_7_gram25_run : box22007_7_gram23_right.bind (run row22007Orientation.signs 35 0x4276a674a76494607460904340515421432142769460746090434051542143214276946074604051542142767460405154214276746063726072813282714051542173207120) = box22007_7_gram25_run32 :=
  run_from_eq row22007Orientation.signs 32 3 0x4276a674a76494607460904340515421432142769460746090434051542143214276946074604051542142767460405154214276746063726072813282714051542173207120 box22007_7_gram25_run0_eq (box22007_7_gram25_run32_eq)

private def box22007_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram25_run32 0 0 1 2 (92144080694521) false).map Grid.toRows)
private def box22007_7_gram25_left : Option (Grid 12) := box22007_7_gram25_leftRows.map Grid.ofRows
private theorem box22007_7_gram25_left_eq : splitChild? row22007Orientation.signs box22007_7_gram25_run32 0 0 1 2 (92144080694521) false = box22007_7_gram25_left := by decide +kernel

private def box22007_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram25_run32 0 0 1 2 (92144080694521) true).map Grid.toRows)
private def box22007_7_gram25_right : Option (Grid 12) := box22007_7_gram25_rightRows.map Grid.ofRows
private theorem box22007_7_gram25_right_eq : splitChild? row22007Orientation.signs box22007_7_gram25_run32 0 0 1 2 (92144080694521) true = box22007_7_gram25_right := by decide +kernel

private def box22007_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram25_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a56095609460a940a6409510a086a674a76491439043a04281328032867182714051542143219460746042606520a287904340515421532143215021712061203210))).map Grid.toRows)
private def box22007_7_gram26_run0 : Option (Grid 12) := box22007_7_gram26_run0Rows.map Grid.ofRows
private theorem box22007_7_gram26_run0_eq : (box22007_7_gram25_left.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a56095609460a940a6409510a086a674a76491439043a04281328032867182714051542143219460746042606520a287904340515421532143215021712061203210)) = box22007_7_gram26_run0 := by decide +kernel

private def box22007_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram26_run0.bind (run row22007Orientation.signs 18 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a560))).map Grid.toRows)
private def box22007_7_gram26_run32 : Option (Grid 12) := box22007_7_gram26_run32Rows.map Grid.ofRows
private theorem box22007_7_gram26_run32_eq : (box22007_7_gram26_run0.bind (run row22007Orientation.signs 18 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a560)) = box22007_7_gram26_run32 := by decide +kernel

private theorem box22007_7_gram26_run : box22007_7_gram25_left.bind (run row22007Orientation.signs 50 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a56095609460a940a6409510a086a674a76491439043a04281328032867182714051542143219460746042606520a287904340515421532143215021712061203210) = box22007_7_gram26_run32 :=
  run_from_eq row22007Orientation.signs 32 18 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a56095609460a940a6409510a086a674a76491439043a04281328032867182714051542143219460746042606520a287904340515421532143215021712061203210 box22007_7_gram26_run0_eq (box22007_7_gram26_run32_eq)

def box22007_7_gram26 : Tree 12 := .close 50 0x95baa5b9a586a9b58671a560a940a64095baa5b9a586a086a0658532813286718271a56095609460a940a6409510a086a674a76491439043a04281328032867182714051542143219460746042606520a287904340515421532143215021712061203210
private theorem box22007_7_gram26_checked : box22007_7_gram26.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram26_run (by decide +kernel)

private def box22007_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram25_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a56094604260a940a64065402130652071203210a0868675a06480739043657285327532653281328271405185318231542173215321432150212130632071203210))).map Grid.toRows)
private def box22007_7_gram27_run0 : Option (Grid 12) := box22007_7_gram27_run0Rows.map Grid.ofRows
private theorem box22007_7_gram27_run0_eq : (box22007_7_gram25_right.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a56094604260a940a64065402130652071203210a0868675a06480739043657285327532653281328271405185318231542173215321432150212130632071203210)) = box22007_7_gram27_run0 := by decide +kernel

private def box22007_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram27_run0.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a560))).map Grid.toRows)
private def box22007_7_gram27_run32 : Option (Grid 12) := box22007_7_gram27_run32Rows.map Grid.ofRows
private theorem box22007_7_gram27_run32_eq : (box22007_7_gram27_run0.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a560)) = box22007_7_gram27_run32 := by decide +kernel

private def box22007_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram27_run32.bind (run row22007Orientation.signs 11 0x40a9a096a9b5a0549573904375324051542173215321))).map Grid.toRows)
private def box22007_7_gram27_run64 : Option (Grid 12) := box22007_7_gram27_run64Rows.map Grid.ofRows
private theorem box22007_7_gram27_run64_eq : (box22007_7_gram27_run32.bind (run row22007Orientation.signs 11 0x40a9a096a9b5a0549573904375324051542173215321)) = box22007_7_gram27_run64 := by decide +kernel

private theorem box22007_7_gram27_run : box22007_7_gram25_right.bind (run row22007Orientation.signs 75 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a56094604260a940a64065402130652071203210a0868675a06480739043657285327532653281328271405185318231542173215321432150212130632071203210) = box22007_7_gram27_run64 :=
  run_from_eq row22007Orientation.signs 32 43 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a56094604260a940a64065402130652071203210a0868675a06480739043657285327532653281328271405185318231542173215321432150212130632071203210 box22007_7_gram27_run0_eq (run_from_eq row22007Orientation.signs 32 11 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a560 box22007_7_gram27_run32_eq (box22007_7_gram27_run64_eq))

def box22007_7_gram27 : Tree 12 := .close 75 0x40a9a096a9b5a05495739043753240515421732153214321976094604260a940a640a54021307120321095baa5b9a586a086a9b58675957380739043853275328271405195418531542173215321432150219760a56094604260a940a64065402130652071203210a0868675a06480739043657285327532653281328271405185318231542173215321432150212130632071203210
private theorem box22007_7_gram27_checked : box22007_7_gram27.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram27_run (by decide +kernel)

def box22007_7_gram25 : Tree 12 := .split 35 0x4276a674a76494607460904340515421432142769460746090434051542143214276946074604051542142767460405154214276746063726072813282714051542173207120 1 2 (92144080694521) box22007_7_gram26 box22007_7_gram27
private theorem box22007_7_gram25_checked : box22007_7_gram25.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram25_run box22007_7_gram25_left_eq box22007_7_gram25_right_eq box22007_7_gram26_checked box22007_7_gram27_checked

def box22007_7_gram23 : Tree 12 := .split 4 0x8672827174207120 0 7 (161970197842455) box22007_7_gram24 box22007_7_gram25
private theorem box22007_7_gram23_checked : box22007_7_gram23.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram23_run box22007_7_gram23_left_eq box22007_7_gram23_right_eq box22007_7_gram24_checked box22007_7_gram25_checked

private def box22007_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_7_gram28_run0 : Option (Grid 12) := box22007_7_gram28_run0Rows.map Grid.ofRows
private theorem box22007_7_gram28_run0_eq : (box22007_7_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_7_gram28_run0 := by decide +kernel

private theorem box22007_7_gram28_run : box22007_7_gram22_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_7_gram28_run0 :=
  box22007_7_gram28_run0_eq

private def box22007_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram28_run0 0 0 0 7 (191818979543469) false).map Grid.toRows)
private def box22007_7_gram28_left : Option (Grid 12) := box22007_7_gram28_leftRows.map Grid.ofRows
private theorem box22007_7_gram28_left_eq : splitChild? row22007Orientation.signs box22007_7_gram28_run0 0 0 0 7 (191818979543469) false = box22007_7_gram28_left := by decide +kernel

private def box22007_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram28_run0 0 0 0 7 (191818979543469) true).map Grid.toRows)
private def box22007_7_gram28_right : Option (Grid 12) := box22007_7_gram28_rightRows.map Grid.ofRows
private theorem box22007_7_gram28_right_eq : splitChild? row22007Orientation.signs box22007_7_gram28_run0 0 0 0 7 (191818979543469) true = box22007_7_gram28_right := by decide +kernel

private def box22007_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram28_left.bind (run row22007Orientation.signs 2 0x60727320))).map Grid.toRows)
private def box22007_7_gram29_run0 : Option (Grid 12) := box22007_7_gram29_run0Rows.map Grid.ofRows
private theorem box22007_7_gram29_run0_eq : (box22007_7_gram28_left.bind (run row22007Orientation.signs 2 0x60727320)) = box22007_7_gram29_run0 := by decide +kernel

private theorem box22007_7_gram29_run : box22007_7_gram28_left.bind (run row22007Orientation.signs 2 0x60727320) = box22007_7_gram29_run0 :=
  box22007_7_gram29_run0_eq

private def box22007_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram29_run0 0 0 1 2 (92144080694521) false).map Grid.toRows)
private def box22007_7_gram29_left : Option (Grid 12) := box22007_7_gram29_leftRows.map Grid.ofRows
private theorem box22007_7_gram29_left_eq : splitChild? row22007Orientation.signs box22007_7_gram29_run0 0 0 1 2 (92144080694521) false = box22007_7_gram29_left := by decide +kernel

private def box22007_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram29_run0 0 0 1 2 (92144080694521) true).map Grid.toRows)
private def box22007_7_gram29_right : Option (Grid 12) := box22007_7_gram29_rightRows.map Grid.ofRows
private theorem box22007_7_gram29_right_eq : splitChild? row22007Orientation.signs box22007_7_gram29_run0 0 0 1 2 (92144080694521) true = box22007_7_gram29_right := by decide +kernel

private def box22007_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram29_left.bind (run row22007Orientation.signs 29 0x9143904340515421432194604276a684904384328132946074608671827140515421426090436172405165415421532143215021712061203210))).map Grid.toRows)
private def box22007_7_gram30_run0 : Option (Grid 12) := box22007_7_gram30_run0Rows.map Grid.ofRows
private theorem box22007_7_gram30_run0_eq : (box22007_7_gram29_left.bind (run row22007Orientation.signs 29 0x9143904340515421432194604276a684904384328132946074608671827140515421426090436172405165415421532143215021712061203210)) = box22007_7_gram30_run0 := by decide +kernel

private theorem box22007_7_gram30_run : box22007_7_gram29_left.bind (run row22007Orientation.signs 29 0x9143904340515421432194604276a684904384328132946074608671827140515421426090436172405165415421532143215021712061203210) = box22007_7_gram30_run0 :=
  box22007_7_gram30_run0_eq

private def box22007_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram30_run0 0 0 0 7 (184356784118215) false).map Grid.toRows)
private def box22007_7_gram30_left : Option (Grid 12) := box22007_7_gram30_leftRows.map Grid.ofRows
private theorem box22007_7_gram30_left_eq : splitChild? row22007Orientation.signs box22007_7_gram30_run0 0 0 0 7 (184356784118215) false = box22007_7_gram30_left := by decide +kernel

private def box22007_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram30_run0 0 0 0 7 (184356784118215) true).map Grid.toRows)
private def box22007_7_gram30_right : Option (Grid 12) := box22007_7_gram30_rightRows.map Grid.ofRows
private theorem box22007_7_gram30_right_eq : splitChild? row22007Orientation.signs box22007_7_gram30_run0 0 0 0 7 (184356784118215) true = box22007_7_gram30_right := by decide +kernel

private def box22007_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram30_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328671827140515421432194607460a64065206120a586a0864276a684a06484939043607285328432813280329871867182719760946074607120))).map Grid.toRows)
private def box22007_7_gram31_run0 : Option (Grid 12) := box22007_7_gram31_run0Rows.map Grid.ofRows
private theorem box22007_7_gram31_run0_eq : (box22007_7_gram30_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328671827140515421432194607460a64065206120a586a0864276a684a06484939043607285328432813280329871867182719760946074607120)) = box22007_7_gram31_run0 := by decide +kernel

private def box22007_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram31_run0.bind (run row22007Orientation.signs 18 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a065))).map Grid.toRows)
private def box22007_7_gram31_run32 : Option (Grid 12) := box22007_7_gram31_run32Rows.map Grid.ofRows
private theorem box22007_7_gram31_run32_eq : (box22007_7_gram31_run0.bind (run row22007Orientation.signs 18 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a065)) = box22007_7_gram31_run32 := by decide +kernel

private theorem box22007_7_gram31_run : box22007_7_gram30_left.bind (run row22007Orientation.signs 50 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328671827140515421432194607460a64065206120a586a0864276a684a06484939043607285328432813280329871867182719760946074607120) = box22007_7_gram31_run32 :=
  run_from_eq row22007Orientation.signs 32 18 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328671827140515421432194607460a64065206120a586a0864276a684a06484939043607285328432813280329871867182719760946074607120 box22007_7_gram31_run0_eq (box22007_7_gram31_run32_eq)

def box22007_7_gram31 : Tree 12 := .close 50 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328671827140515421432194607460a64065206120a586a0864276a684a06484939043607285328432813280329871867182719760946074607120
private theorem box22007_7_gram31_checked : box22007_7_gram31.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram31_run (by decide +kernel)

private def box22007_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram30_right.bind (run row22007Orientation.signs 31 0x95baa5b9a586a9b59560a940a640a586a086a065904385328032867182719460a64065206120a586a086a684a06460728532843281328032867182717120))).map Grid.toRows)
private def box22007_7_gram32_run0 : Option (Grid 12) := box22007_7_gram32_run0Rows.map Grid.ofRows
private theorem box22007_7_gram32_run0_eq : (box22007_7_gram30_right.bind (run row22007Orientation.signs 31 0x95baa5b9a586a9b59560a940a640a586a086a065904385328032867182719460a64065206120a586a086a684a06460728532843281328032867182717120)) = box22007_7_gram32_run0 := by decide +kernel

private theorem box22007_7_gram32_run : box22007_7_gram30_right.bind (run row22007Orientation.signs 31 0x95baa5b9a586a9b59560a940a640a586a086a065904385328032867182719460a64065206120a586a086a684a06460728532843281328032867182717120) = box22007_7_gram32_run0 :=
  box22007_7_gram32_run0_eq

def box22007_7_gram32 : Tree 12 := .close 31 0x95baa5b9a586a9b59560a940a640a586a086a065904385328032867182719460a64065206120a586a086a684a06460728532843281328032867182717120
private theorem box22007_7_gram32_checked : box22007_7_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram32_run (by decide +kernel)

def box22007_7_gram30 : Tree 12 := .split 29 0x9143904340515421432194604276a684904384328132946074608671827140515421426090436172405165415421532143215021712061203210 0 7 (184356784118215) box22007_7_gram31 box22007_7_gram32
private theorem box22007_7_gram30_checked : box22007_7_gram30.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram30_run box22007_7_gram30_left_eq box22007_7_gram30_right_eq box22007_7_gram31_checked box22007_7_gram32_checked

private def box22007_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram29_right.bind (run row22007Orientation.signs 32 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a15491739043637261728532653284328132b03286718271405154217321532143219460746042602130652071206120321063724051542173215021213071203210))).map Grid.toRows)
private def box22007_7_gram33_run0 : Option (Grid 12) := box22007_7_gram33_run0Rows.map Grid.ofRows
private theorem box22007_7_gram33_run0_eq : (box22007_7_gram29_right.bind (run row22007Orientation.signs 32 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a15491739043637261728532653284328132b03286718271405154217321532143219460746042602130652071206120321063724051542173215021213071203210)) = box22007_7_gram33_run0 := by decide +kernel

private def box22007_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram33_run0.bind (run row22007Orientation.signs 32 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a154))).map Grid.toRows)
private def box22007_7_gram33_run32 : Option (Grid 12) := box22007_7_gram33_run32Rows.map Grid.ofRows
private theorem box22007_7_gram33_run32_eq : (box22007_7_gram33_run0.bind (run row22007Orientation.signs 32 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a154)) = box22007_7_gram33_run32 := by decide +kernel

private def box22007_7_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram33_run32.bind (run row22007Orientation.signs 4 0xb4a0b490a086b065))).map Grid.toRows)
private def box22007_7_gram33_run64 : Option (Grid 12) := box22007_7_gram33_run64Rows.map Grid.ofRows
private theorem box22007_7_gram33_run64_eq : (box22007_7_gram33_run32.bind (run row22007Orientation.signs 4 0xb4a0b490a086b065)) = box22007_7_gram33_run64 := by decide +kernel

private theorem box22007_7_gram33_run : box22007_7_gram29_right.bind (run row22007Orientation.signs 68 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a15491739043637261728532653284328132b03286718271405154217321532143219460746042602130652071206120321063724051542173215021213071203210) = box22007_7_gram33_run64 :=
  run_from_eq row22007Orientation.signs 32 36 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a15491739043637261728532653284328132b03286718271405154217321532143219460746042602130652071206120321063724051542173215021213071203210 box22007_7_gram33_run0_eq (run_from_eq row22007Orientation.signs 32 4 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a154 box22007_7_gram33_run32_eq (box22007_7_gram33_run64_eq))

def box22007_7_gram33 : Tree 12 := .close 68 0xb4a0b490a086b065a065b690b640a640a086b065a684b05484939043b05265328432987186718271a05140515421432180215021b49094603210a586a1864276b265b065a684a15491739043637261728532653284328132b03286718271405154217321532143219460746042602130652071206120321063724051542173215021213071203210
private theorem box22007_7_gram33_checked : box22007_7_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram33_run (by decide +kernel)

def box22007_7_gram29 : Tree 12 := .split 2 0x60727320 1 2 (92144080694521) box22007_7_gram30 box22007_7_gram33
private theorem box22007_7_gram29_checked : box22007_7_gram29.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram29_run box22007_7_gram29_left_eq box22007_7_gram29_right_eq box22007_7_gram30_checked box22007_7_gram33_checked

private def box22007_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram28_right.bind (run row22007Orientation.signs 2 0x60727320))).map Grid.toRows)
private def box22007_7_gram34_run0 : Option (Grid 12) := box22007_7_gram34_run0Rows.map Grid.ofRows
private theorem box22007_7_gram34_run0_eq : (box22007_7_gram28_right.bind (run row22007Orientation.signs 2 0x60727320)) = box22007_7_gram34_run0 := by decide +kernel

private theorem box22007_7_gram34_run : box22007_7_gram28_right.bind (run row22007Orientation.signs 2 0x60727320) = box22007_7_gram34_run0 :=
  box22007_7_gram34_run0_eq

private def box22007_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram34_run0 0 0 1 2 (92144080694521) false).map Grid.toRows)
private def box22007_7_gram34_left : Option (Grid 12) := box22007_7_gram34_leftRows.map Grid.ofRows
private theorem box22007_7_gram34_left_eq : splitChild? row22007Orientation.signs box22007_7_gram34_run0 0 0 1 2 (92144080694521) false = box22007_7_gram34_left := by decide +kernel

private def box22007_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram34_run0 0 0 1 2 (92144080694521) true).map Grid.toRows)
private def box22007_7_gram34_right : Option (Grid 12) := box22007_7_gram34_rightRows.map Grid.ofRows
private theorem box22007_7_gram34_right_eq : splitChild? row22007Orientation.signs box22007_7_gram34_run0 0 0 1 2 (92144080694521) true = box22007_7_gram34_right := by decide +kernel

private def box22007_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram34_left.bind (run row22007Orientation.signs 30 0x4276a6849043843281328671827194607460904381328271405194605476653281326372617275328271745140515421732153214321502171203210))).map Grid.toRows)
private def box22007_7_gram35_run0 : Option (Grid 12) := box22007_7_gram35_run0Rows.map Grid.ofRows
private theorem box22007_7_gram35_run0_eq : (box22007_7_gram34_left.bind (run row22007Orientation.signs 30 0x4276a6849043843281328671827194607460904381328271405194605476653281326372617275328271745140515421732153214321502171203210)) = box22007_7_gram35_run0 := by decide +kernel

private theorem box22007_7_gram35_run : box22007_7_gram34_left.bind (run row22007Orientation.signs 30 0x4276a6849043843281328671827194607460904381328271405194605476653281326372617275328271745140515421732153214321502171203210) = box22007_7_gram35_run0 :=
  box22007_7_gram35_run0_eq

private def box22007_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram35_run0 0 0 0 7 (199281174968722) false).map Grid.toRows)
private def box22007_7_gram35_left : Option (Grid 12) := box22007_7_gram35_leftRows.map Grid.ofRows
private theorem box22007_7_gram35_left_eq : splitChild? row22007Orientation.signs box22007_7_gram35_run0 0 0 0 7 (199281174968722) false = box22007_7_gram35_left := by decide +kernel

private def box22007_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_7_gram35_run0 0 0 0 7 (199281174968722) true).map Grid.toRows)
private def box22007_7_gram35_right : Option (Grid 12) := box22007_7_gram35_rightRows.map Grid.ofRows
private theorem box22007_7_gram35_right_eq : splitChild? row22007Orientation.signs box22007_7_gram35_run0 0 0 0 7 (199281174968722) true = box22007_7_gram35_right := by decide +kernel

private def box22007_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram35_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032867182714051542143218021946074604260a6406520a586a0864276a684a0649043617260728532843281328032867182714051542143218021946074607120))).map Grid.toRows)
private def box22007_7_gram36_run0 : Option (Grid 12) := box22007_7_gram36_run0Rows.map Grid.ofRows
private theorem box22007_7_gram36_run0_eq : (box22007_7_gram35_left.bind (run row22007Orientation.signs 32 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032867182714051542143218021946074604260a6406520a586a0864276a684a0649043617260728532843281328032867182714051542143218021946074607120)) = box22007_7_gram36_run0 := by decide +kernel

private def box22007_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram36_run0.bind (run row22007Orientation.signs 22 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032))).map Grid.toRows)
private def box22007_7_gram36_run32 : Option (Grid 12) := box22007_7_gram36_run32Rows.map Grid.ofRows
private theorem box22007_7_gram36_run32_eq : (box22007_7_gram36_run0.bind (run row22007Orientation.signs 22 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032)) = box22007_7_gram36_run32 := by decide +kernel

private theorem box22007_7_gram36_run : box22007_7_gram35_left.bind (run row22007Orientation.signs 54 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032867182714051542143218021946074604260a6406520a586a0864276a684a0649043617260728532843281328032867182714051542143218021946074607120) = box22007_7_gram36_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032867182714051542143218021946074604260a6406520a586a0864276a684a0649043617260728532843281328032867182714051542143218021946074607120 box22007_7_gram36_run0_eq (box22007_7_gram36_run32_eq)

def box22007_7_gram36 : Tree 12 := .close 54 0x659095baa5b9a586a9b59043853286718271432195609460a940a640a586a0864276a0659043853281328032867182714051542143218021946074604260a6406520a586a0864276a684a0649043617260728532843281328032867182714051542143218021946074607120
private theorem box22007_7_gram36_checked : box22007_7_gram36.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box22007_7_gram36_run (by decide +kernel)

private def box22007_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram35_right.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032867182714051542143219460a6406520a586a08654764276a684a064904361726072853275328432813280328671827140515421432180219460746073207120))).map Grid.toRows)
private def box22007_7_gram37_run0 : Option (Grid 12) := box22007_7_gram37_run0Rows.map Grid.ofRows
private theorem box22007_7_gram37_run0_eq : (box22007_7_gram35_right.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032867182714051542143219460a6406520a586a08654764276a684a064904361726072853275328432813280328671827140515421432180219460746073207120)) = box22007_7_gram37_run0 := by decide +kernel

private def box22007_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram37_run0.bind (run row22007Orientation.signs 17 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032))).map Grid.toRows)
private def box22007_7_gram37_run32 : Option (Grid 12) := box22007_7_gram37_run32Rows.map Grid.ofRows
private theorem box22007_7_gram37_run32_eq : (box22007_7_gram37_run0.bind (run row22007Orientation.signs 17 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032)) = box22007_7_gram37_run32 := by decide +kernel

private theorem box22007_7_gram37_run : box22007_7_gram35_right.bind (run row22007Orientation.signs 49 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032867182714051542143219460a6406520a586a08654764276a684a064904361726072853275328432813280328671827140515421432180219460746073207120) = box22007_7_gram37_run32 :=
  run_from_eq row22007Orientation.signs 32 17 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032867182714051542143219460a6406520a586a08654764276a684a064904361726072853275328432813280328671827140515421432180219460746073207120 box22007_7_gram37_run0_eq (box22007_7_gram37_run32_eq)

def box22007_7_gram37 : Tree 12 := .close 49 0x65a06590a64095baa5b9a586a086a9b5a065a5609560a940a640a086a06590438032867182714051542143219460a6406520a586a08654764276a684a064904361726072853275328432813280328671827140515421432180219460746073207120
private theorem box22007_7_gram37_checked : box22007_7_gram37.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram37_run (by decide +kernel)

def box22007_7_gram35 : Tree 12 := .split 30 0x4276a6849043843281328671827194607460904381328271405194605476653281326372617275328271745140515421732153214321502171203210 0 7 (199281174968722) box22007_7_gram36 box22007_7_gram37
private theorem box22007_7_gram35_checked : box22007_7_gram35.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box22007_7_gram35_run box22007_7_gram35_left_eq box22007_7_gram35_right_eq box22007_7_gram36_checked box22007_7_gram37_checked

private def box22007_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram34_right.bind (run row22007Orientation.signs 32 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b0528532653284328032867182714051542143218021502194602130712032104276b265a68490436372617265328432813286718271432194607460426021307420712032106372617240515421732153215021213071203210))).map Grid.toRows)
private def box22007_7_gram38_run0 : Option (Grid 12) := box22007_7_gram38_run0Rows.map Grid.ofRows
private theorem box22007_7_gram38_run0_eq : (box22007_7_gram34_right.bind (run row22007Orientation.signs 32 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b0528532653284328032867182714051542143218021502194602130712032104276b265a68490436372617265328432813286718271432194607460426021307420712032106372617240515421732153215021213071203210)) = box22007_7_gram38_run0 := by decide +kernel

private def box22007_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_7_gram38_run0.bind (run row22007Orientation.signs 30 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b052853265328432803286718271405154214321802150219460))).map Grid.toRows)
private def box22007_7_gram38_run32 : Option (Grid 12) := box22007_7_gram38_run32Rows.map Grid.ofRows
private theorem box22007_7_gram38_run32_eq : (box22007_7_gram38_run0.bind (run row22007Orientation.signs 30 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b052853265328432803286718271405154214321802150219460)) = box22007_7_gram38_run32 := by decide +kernel

private theorem box22007_7_gram38_run : box22007_7_gram34_right.bind (run row22007Orientation.signs 62 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b0528532653284328032867182714051542143218021502194602130712032104276b265a68490436372617265328432813286718271432194607460426021307420712032106372617240515421732153215021213071203210) = box22007_7_gram38_run32 :=
  run_from_eq row22007Orientation.signs 32 30 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b0528532653284328032867182714051542143218021502194602130712032104276b265a68490436372617265328432813286718271432194607460426021307420712032106372617240515421732153215021213071203210 box22007_7_gram38_run0_eq (box22007_7_gram38_run32_eq)

def box22007_7_gram38 : Tree 12 := .close 62 0xa094a9b094b0b4a09460a086b065a065b690b640a640a586a086b065a684a0649043b0528532653284328032867182714051542143218021502194602130712032104276b265a68490436372617265328432813286718271432194607460426021307420712032106372617240515421732153215021213071203210
private theorem box22007_7_gram38_checked : box22007_7_gram38.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box22007_7_gram38_run (by decide +kernel)

def box22007_7_gram34 : Tree 12 := .split 2 0x60727320 1 2 (92144080694521) box22007_7_gram35 box22007_7_gram38
private theorem box22007_7_gram34_checked : box22007_7_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram34_run box22007_7_gram34_left_eq box22007_7_gram34_right_eq box22007_7_gram35_checked box22007_7_gram38_checked

def box22007_7_gram28 : Tree 12 := .split 3 0x863282717120 0 7 (191818979543469) box22007_7_gram29 box22007_7_gram34
private theorem box22007_7_gram28_checked : box22007_7_gram28.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram28_run box22007_7_gram28_left_eq box22007_7_gram28_right_eq box22007_7_gram29_checked box22007_7_gram34_checked

def box22007_7_gram22 : Tree 12 := .split 13 0x2130321050212130321021306320321065425432432121303210 0 7 (176894588692962) box22007_7_gram23 box22007_7_gram28
theorem box22007_7_gram22_checked : box22007_7_gram22.checkToFrom row22007Orientation.signs (fun _ => false) box22007_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_7_gram22_run box22007_7_gram22_left_eq box22007_7_gram22_right_eq box22007_7_gram23_checked box22007_7_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
