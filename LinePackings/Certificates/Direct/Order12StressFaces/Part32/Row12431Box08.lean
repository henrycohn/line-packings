module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12431Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12431 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12431_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12431Pattern row12431Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12431_8_start : Option (Grid 12) := box12431_8_startRows.map Grid.ofRows
private theorem box12431_8_start_eq : (some (angleStart row12431Pattern row12431Cuts (208590549928640, 208959985835573))) = box12431_8_start := by decide +kernel

private def box12431_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564))).map Grid.toRows)
private def box12431_8_gram0_run0 : Option (Grid 12) := box12431_8_gram0_run0Rows.map Grid.ofRows
private theorem box12431_8_gram0_run0_eq : (box12431_8_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564)) = box12431_8_gram0_run0 := by decide +kernel

private theorem box12431_8_gram0_run : box12431_8_start.bind (run row12431Orientation.signs 4 0x2130327061a4a564) = box12431_8_gram0_run0 :=
  box12431_8_gram0_run0_eq

private def box12431_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram0_run0 0 0 5 10 (112376880799928) false).map Grid.toRows)
private def box12431_8_gram0_left : Option (Grid 12) := box12431_8_gram0_leftRows.map Grid.ofRows
private theorem box12431_8_gram0_left_eq : splitChild? row12431Orientation.signs box12431_8_gram0_run0 0 0 5 10 (112376880799928) false = box12431_8_gram0_left := by decide +kernel

private def box12431_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram0_run0 0 0 5 10 (112376880799928) true).map Grid.toRows)
private def box12431_8_gram0_right : Option (Grid 12) := box12431_8_gram0_rightRows.map Grid.ofRows
private theorem box12431_8_gram0_right_eq : splitChild? row12431Orientation.signs box12431_8_gram0_run0 0 0 5 10 (112376880799928) true = box12431_8_gram0_right := by decide +kernel

private def box12431_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram0_left.bind (run row12431Orientation.signs 10 0x53a993b8b3a5b97595a4a354a57153a751a4a354))).map Grid.toRows)
private def box12431_8_gram1_run0 : Option (Grid 12) := box12431_8_gram1_run0Rows.map Grid.ofRows
private theorem box12431_8_gram1_run0_eq : (box12431_8_gram0_left.bind (run row12431Orientation.signs 10 0x53a993b8b3a5b97595a4a354a57153a751a4a354)) = box12431_8_gram1_run0 := by decide +kernel

private theorem box12431_8_gram1_run : box12431_8_gram0_left.bind (run row12431Orientation.signs 10 0x53a993b8b3a5b97595a4a354a57153a751a4a354) = box12431_8_gram1_run0 :=
  box12431_8_gram1_run0_eq

def box12431_8_gram1 : Tree 12 := .close 10 0x53a993b8b3a5b97595a4a354a57153a751a4a354
private theorem box12431_8_gram1_checked : box12431_8_gram1.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box12431_8_gram1_run (by decide +kernel)

private theorem box12431_8_gram2_run : box12431_8_gram0_right.bind (run row12431Orientation.signs 0 0x0) = box12431_8_gram0_right :=
  run_from_zero row12431Orientation.signs 0 box12431_8_gram0_right

private def box12431_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram0_right 0 0 5 10 (140484771221932) false).map Grid.toRows)
private def box12431_8_gram2_left : Option (Grid 12) := box12431_8_gram2_leftRows.map Grid.ofRows
private theorem box12431_8_gram2_left_eq : splitChild? row12431Orientation.signs box12431_8_gram0_right 0 0 5 10 (140484771221932) false = box12431_8_gram2_left := by decide +kernel

private def box12431_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram0_right 0 0 5 10 (140484771221932) true).map Grid.toRows)
private def box12431_8_gram2_right : Option (Grid 12) := box12431_8_gram2_rightRows.map Grid.ofRows
private theorem box12431_8_gram2_right_eq : splitChild? row12431Orientation.signs box12431_8_gram0_right 0 0 5 10 (140484771221932) true = box12431_8_gram2_right := by decide +kernel

private def box12431_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram2_left.bind (run row12431Orientation.signs 32 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a194819491649143615282712130321085ba84ba93b821a8b38787b5a2b5b1a581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4))).map Grid.toRows)
private def box12431_8_gram3_run0 : Option (Grid 12) := box12431_8_gram3_run0Rows.map Grid.ofRows
private theorem box12431_8_gram3_run0_eq : (box12431_8_gram2_left.bind (run row12431Orientation.signs 32 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a194819491649143615282712130321085ba84ba93b821a8b38787b5a2b5b1a581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4)) = box12431_8_gram3_run0 := by decide +kernel

private def box12431_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram3_run0.bind (run row12431Orientation.signs 22 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a1948194916491436152))).map Grid.toRows)
private def box12431_8_gram3_run32 : Option (Grid 12) := box12431_8_gram3_run32Rows.map Grid.ofRows
private theorem box12431_8_gram3_run32_eq : (box12431_8_gram3_run0.bind (run row12431Orientation.signs 22 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a1948194916491436152)) = box12431_8_gram3_run32 := by decide +kernel

private theorem box12431_8_gram3_run : box12431_8_gram2_left.bind (run row12431Orientation.signs 54 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a194819491649143615282712130321085ba84ba93b821a8b38787b5a2b5b1a581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4) = box12431_8_gram3_run32 :=
  run_from_eq row12431Orientation.signs 32 22 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a194819491649143615282712130321085ba84ba93b821a8b38787b5a2b5b1a581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4 box12431_8_gram3_run0_eq (box12431_8_gram3_run32_eq)

def box12431_8_gram3 : Tree 12 := .close 54 0xb1755164718365826152813282312130321085ba51bab1a821a8a286a89586958295a194819491649143615282712130321085ba84ba93b821a8b38787b5a2b5b1a581a5a89587954395b2958295b9859385b475915485ba85b9b39851a774a5ba75b975926595a465a451a4
private theorem box12431_8_gram3_checked : box12431_8_gram3.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12431_8_gram3_run (by decide +kernel)

private def box12431_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram2_right.bind (run row12431Orientation.signs 32 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5879585b787b5879585b787b5879585b787b5879585b787b58795b39885b787b58795b9a485b787b58795b47597a4915485ba85b951a774a57495ba75b97595a4))).map Grid.toRows)
private def box12431_8_gram4_run0 : Option (Grid 12) := box12431_8_gram4_run0Rows.map Grid.ofRows
private theorem box12431_8_gram4_run0_eq : (box12431_8_gram2_right.bind (run row12431Orientation.signs 32 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5879585b787b5879585b787b5879585b787b5879585b787b58795b39885b787b58795b9a485b787b58795b47597a4915485ba85b951a774a57495ba75b97595a4)) = box12431_8_gram4_run0 := by decide +kernel

private def box12431_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram4_run0.bind (run row12431Orientation.signs 21 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5))).map Grid.toRows)
private def box12431_8_gram4_run32 : Option (Grid 12) := box12431_8_gram4_run32Rows.map Grid.ofRows
private theorem box12431_8_gram4_run32_eq : (box12431_8_gram4_run0.bind (run row12431Orientation.signs 21 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5)) = box12431_8_gram4_run32 := by decide +kernel

private theorem box12431_8_gram4_run : box12431_8_gram2_right.bind (run row12431Orientation.signs 53 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5879585b787b5879585b787b5879585b787b5879585b787b58795b39885b787b58795b9a485b787b58795b47597a4915485ba85b951a774a57495ba75b97595a4) = box12431_8_gram4_run32 :=
  run_from_eq row12431Orientation.signs 32 21 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5879585b787b5879585b787b5879585b787b5879585b787b58795b39885b787b58795b9a485b787b58795b47597a4915485ba85b951a774a57495ba75b97595a4 box12431_8_gram4_run0_eq (box12431_8_gram4_run32_eq)

private def box12431_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram4_run32 0 0 5 10 (154538716432934) false).map Grid.toRows)
private def box12431_8_gram4_left : Option (Grid 12) := box12431_8_gram4_leftRows.map Grid.ofRows
private theorem box12431_8_gram4_left_eq : splitChild? row12431Orientation.signs box12431_8_gram4_run32 0 0 5 10 (154538716432934) false = box12431_8_gram4_left := by decide +kernel

private def box12431_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12431Orientation.signs box12431_8_gram4_run32 0 0 5 10 (154538716432934) true).map Grid.toRows)
private def box12431_8_gram4_right : Option (Grid 12) := box12431_8_gram4_rightRows.map Grid.ofRows
private theorem box12431_8_gram4_right_eq : splitChild? row12431Orientation.signs box12431_8_gram4_run32 0 0 5 10 (154538716432934) true = box12431_8_gram4_right := by decide +kernel

private def box12431_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram4_left.bind (run row12431Orientation.signs 32 0x21b5b295b98551645183856286526152b2a182a12130321085ba81ba51ba21bab1a8b1a751a753973297a2b572b597a5b2a5a8958695b2958295b985ba75926595a465a4b1832130))).map Grid.toRows)
private def box12431_8_gram5_run0 : Option (Grid 12) := box12431_8_gram5_run0Rows.map Grid.ofRows
private theorem box12431_8_gram5_run0_eq : (box12431_8_gram4_left.bind (run row12431Orientation.signs 32 0x21b5b295b98551645183856286526152b2a182a12130321085ba81ba51ba21bab1a8b1a751a753973297a2b572b597a5b2a5a8958695b2958295b985ba75926595a465a4b1832130)) = box12431_8_gram5_run0 := by decide +kernel

private def box12431_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram5_run0.bind (run row12431Orientation.signs 4 0x21b5b295b9855164))).map Grid.toRows)
private def box12431_8_gram5_run32 : Option (Grid 12) := box12431_8_gram5_run32Rows.map Grid.ofRows
private theorem box12431_8_gram5_run32_eq : (box12431_8_gram5_run0.bind (run row12431Orientation.signs 4 0x21b5b295b9855164)) = box12431_8_gram5_run32 := by decide +kernel

private theorem box12431_8_gram5_run : box12431_8_gram4_left.bind (run row12431Orientation.signs 36 0x21b5b295b98551645183856286526152b2a182a12130321085ba81ba51ba21bab1a8b1a751a753973297a2b572b597a5b2a5a8958695b2958295b985ba75926595a465a4b1832130) = box12431_8_gram5_run32 :=
  run_from_eq row12431Orientation.signs 32 4 0x21b5b295b98551645183856286526152b2a182a12130321085ba81ba51ba21bab1a8b1a751a753973297a2b572b597a5b2a5a8958695b2958295b985ba75926595a465a4b1832130 box12431_8_gram5_run0_eq (box12431_8_gram5_run32_eq)

def box12431_8_gram5 : Tree 12 := .close 36 0x21b5b295b98551645183856286526152b2a182a12130321085ba81ba51ba21bab1a8b1a751a753973297a2b572b597a5b2a5a8958695b2958295b985ba75926595a465a4b1832130
private theorem box12431_8_gram5_checked : box12431_8_gram5.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12431_8_gram5_run (by decide +kernel)

private def box12431_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12431_8_gram4_right.bind (run row12431Orientation.signs 9 0xa59797b5b98585b995b897a5b985b97595a4))).map Grid.toRows)
private def box12431_8_gram6_run0 : Option (Grid 12) := box12431_8_gram6_run0Rows.map Grid.ofRows
private theorem box12431_8_gram6_run0_eq : (box12431_8_gram4_right.bind (run row12431Orientation.signs 9 0xa59797b5b98585b995b897a5b985b97595a4)) = box12431_8_gram6_run0 := by decide +kernel

private theorem box12431_8_gram6_run : box12431_8_gram4_right.bind (run row12431Orientation.signs 9 0xa59797b5b98585b995b897a5b985b97595a4) = box12431_8_gram6_run0 :=
  box12431_8_gram6_run0_eq

def box12431_8_gram6 : Tree 12 := .close 9 0xa59797b5b98585b995b897a5b985b97595a4
private theorem box12431_8_gram6_checked : box12431_8_gram6.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box12431_8_gram6_run (by decide +kernel)

def box12431_8_gram4 : Tree 12 := .split 53 0x93b885b7b38787b587958193327093b885b7b38787b5879585b787b58795708385b787b5879585b787b5879585b787b5879585b787b5879585b787b5879585b787b58795b39885b787b58795b9a485b787b58795b47597a4915485ba85b951a774a57495ba75b97595a4 5 10 (154538716432934) box12431_8_gram5 box12431_8_gram6
private theorem box12431_8_gram4_checked : box12431_8_gram4.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12431_8_gram4_run box12431_8_gram4_left_eq box12431_8_gram4_right_eq box12431_8_gram5_checked box12431_8_gram6_checked

def box12431_8_gram2 : Tree 12 := .split 0 0x0 5 10 (140484771221932) box12431_8_gram3 box12431_8_gram4
private theorem box12431_8_gram2_checked : box12431_8_gram2.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12431_8_gram2_run box12431_8_gram2_left_eq box12431_8_gram2_right_eq box12431_8_gram3_checked box12431_8_gram4_checked

def box12431_8_gram0 : Tree 12 := .split 4 0x2130327061a4a564 5 10 (112376880799928) box12431_8_gram1 box12431_8_gram2
private theorem box12431_8_gram0_checked : box12431_8_gram0.checkToFrom row12431Orientation.signs (fun _ => false) box12431_8_start = true :=
  Tree.checkToFrom_split_eq box12431_8_gram0_run box12431_8_gram0_left_eq box12431_8_gram0_right_eq box12431_8_gram1_checked box12431_8_gram2_checked

def box12431_8 : CoherenceTree 12 := .box box12431_8_gram0

theorem box12431_8_checked : box12431_8.withAngles row12431Pattern row12431Orientation.signs row12431Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12431Pattern) (s := row12431Orientation.signs) (cuts := row12431Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12431_8_gram0)
    box12431_8_start_eq box12431_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
