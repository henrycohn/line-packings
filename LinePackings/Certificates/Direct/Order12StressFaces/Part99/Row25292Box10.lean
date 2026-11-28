module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box25292_10_start : Option (Grid 12) := box25292_10_startRows.map Grid.ofRows
private theorem box25292_10_start_eq : (some (angleStart row25292Pattern row25292Cuts (207482242207841, 207851678114774))) = box25292_10_start := by decide +kernel

private def box25292_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_start.bind (run row25292Orientation.signs 16 0x9864327121303210327121806074748380739153905390437681827187612160))).map Grid.toRows)
private def box25292_10_gram0_run0 : Option (Grid 12) := box25292_10_gram0_run0Rows.map Grid.ofRows
private theorem box25292_10_gram0_run0_eq : (box25292_10_start.bind (run row25292Orientation.signs 16 0x9864327121303210327121806074748380739153905390437681827187612160)) = box25292_10_gram0_run0 := by decide +kernel

private theorem box25292_10_gram0_run : box25292_10_start.bind (run row25292Orientation.signs 16 0x9864327121303210327121806074748380739153905390437681827187612160) = box25292_10_gram0_run0 :=
  box25292_10_gram0_run0_eq

private def box25292_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram0_run0 0 0 0 9 (-52526386177802) false).map Grid.toRows)
private def box25292_10_gram0_left : Option (Grid 12) := box25292_10_gram0_leftRows.map Grid.ofRows
private theorem box25292_10_gram0_left_eq : splitChild? row25292Orientation.signs box25292_10_gram0_run0 0 0 0 9 (-52526386177802) false = box25292_10_gram0_left := by decide +kernel

private def box25292_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram0_run0 0 0 0 9 (-52526386177802) true).map Grid.toRows)
private def box25292_10_gram0_right : Option (Grid 12) := box25292_10_gram0_rightRows.map Grid.ofRows
private theorem box25292_10_gram0_right_eq : splitChild? row25292Orientation.signs box25292_10_gram0_run0 0 0 0 9 (-52526386177802) true = box25292_10_gram0_right := by decide +kernel

private def box25292_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram0_left.bind (run row25292Orientation.signs 14 0x82612130321032712130321098643271923196409240914021303210))).map Grid.toRows)
private def box25292_10_gram1_run0 : Option (Grid 12) := box25292_10_gram1_run0Rows.map Grid.ofRows
private theorem box25292_10_gram1_run0_eq : (box25292_10_gram0_left.bind (run row25292Orientation.signs 14 0x82612130321032712130321098643271923196409240914021303210)) = box25292_10_gram1_run0 := by decide +kernel

private theorem box25292_10_gram1_run : box25292_10_gram0_left.bind (run row25292Orientation.signs 14 0x82612130321032712130321098643271923196409240914021303210) = box25292_10_gram1_run0 :=
  box25292_10_gram1_run0_eq

private def box25292_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram1_run0 0 0 0 9 (-94986086615825) false).map Grid.toRows)
private def box25292_10_gram1_left : Option (Grid 12) := box25292_10_gram1_leftRows.map Grid.ofRows
private theorem box25292_10_gram1_left_eq : splitChild? row25292Orientation.signs box25292_10_gram1_run0 0 0 0 9 (-94986086615825) false = box25292_10_gram1_left := by decide +kernel

private def box25292_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram1_run0 0 0 0 9 (-94986086615825) true).map Grid.toRows)
private def box25292_10_gram1_right : Option (Grid 12) := box25292_10_gram1_rightRows.map Grid.ofRows
private theorem box25292_10_gram1_right_eq : splitChild? row25292Orientation.signs box25292_10_gram1_run0 0 0 0 9 (-94986086615825) true = box25292_10_gram1_right := by decide +kernel

private def box25292_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram1_left.bind (run row25292Orientation.signs 11 0x72909280973098209720709290729761928098309130))).map Grid.toRows)
private def box25292_10_gram2_run0 : Option (Grid 12) := box25292_10_gram2_run0Rows.map Grid.ofRows
private theorem box25292_10_gram2_run0_eq : (box25292_10_gram1_left.bind (run row25292Orientation.signs 11 0x72909280973098209720709290729761928098309130)) = box25292_10_gram2_run0 := by decide +kernel

private theorem box25292_10_gram2_run : box25292_10_gram1_left.bind (run row25292Orientation.signs 11 0x72909280973098209720709290729761928098309130) = box25292_10_gram2_run0 :=
  box25292_10_gram2_run0_eq

def box25292_10_gram2 : Tree 12 := .close 11 0x72909280973098209720709290729761928098309130
private theorem box25292_10_gram2_checked : box25292_10_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_10_gram2_run (by decide +kernel)

private def box25292_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram1_right.bind (run row25292Orientation.signs 22 0x8073876182614280619496406074748380738761826176216194964060747043762191409280918098409340))).map Grid.toRows)
private def box25292_10_gram3_run0 : Option (Grid 12) := box25292_10_gram3_run0Rows.map Grid.ofRows
private theorem box25292_10_gram3_run0_eq : (box25292_10_gram1_right.bind (run row25292Orientation.signs 22 0x8073876182614280619496406074748380738761826176216194964060747043762191409280918098409340)) = box25292_10_gram3_run0 := by decide +kernel

private theorem box25292_10_gram3_run : box25292_10_gram1_right.bind (run row25292Orientation.signs 22 0x8073876182614280619496406074748380738761826176216194964060747043762191409280918098409340) = box25292_10_gram3_run0 :=
  box25292_10_gram3_run0_eq

private def box25292_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram3_run0 0 0 2 4 (-87698823688993) false).map Grid.toRows)
private def box25292_10_gram3_left : Option (Grid 12) := box25292_10_gram3_leftRows.map Grid.ofRows
private theorem box25292_10_gram3_left_eq : splitChild? row25292Orientation.signs box25292_10_gram3_run0 0 0 2 4 (-87698823688993) false = box25292_10_gram3_left := by decide +kernel

private def box25292_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram3_run0 0 0 2 4 (-87698823688993) true).map Grid.toRows)
private def box25292_10_gram3_right : Option (Grid 12) := box25292_10_gram3_rightRows.map Grid.ofRows
private theorem box25292_10_gram3_right_eq : splitChild? row25292Orientation.signs box25292_10_gram3_run0 0 0 2 4 (-87698823688993) true = box25292_10_gram3_right := by decide +kernel

private def box25292_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram3_left.bind (run row25292Orientation.signs 7 0x3271826192302130327121303240))).map Grid.toRows)
private def box25292_10_gram4_run0 : Option (Grid 12) := box25292_10_gram4_run0Rows.map Grid.ofRows
private theorem box25292_10_gram4_run0_eq : (box25292_10_gram3_left.bind (run row25292Orientation.signs 7 0x3271826192302130327121303240)) = box25292_10_gram4_run0 := by decide +kernel

private theorem box25292_10_gram4_run : box25292_10_gram3_left.bind (run row25292Orientation.signs 7 0x3271826192302130327121303240) = box25292_10_gram4_run0 :=
  box25292_10_gram4_run0_eq

private def box25292_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram4_run0 0 0 0 9 (-73756236396814) false).map Grid.toRows)
private def box25292_10_gram4_left : Option (Grid 12) := box25292_10_gram4_leftRows.map Grid.ofRows
private theorem box25292_10_gram4_left_eq : splitChild? row25292Orientation.signs box25292_10_gram4_run0 0 0 0 9 (-73756236396814) false = box25292_10_gram4_left := by decide +kernel

private def box25292_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram4_run0 0 0 0 9 (-73756236396814) true).map Grid.toRows)
private def box25292_10_gram4_right : Option (Grid 12) := box25292_10_gram4_rightRows.map Grid.ofRows
private theorem box25292_10_gram4_right_eq : splitChild? row25292Orientation.signs box25292_10_gram4_run0 0 0 0 9 (-73756236396814) true = box25292_10_gram4_right := by decide +kernel

private def box25292_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309820))).map Grid.toRows)
private def box25292_10_gram5_run0 : Option (Grid 12) := box25292_10_gram5_run0Rows.map Grid.ofRows
private theorem box25292_10_gram5_run0_eq : (box25292_10_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309820)) = box25292_10_gram5_run0 := by decide +kernel

private theorem box25292_10_gram5_run : box25292_10_gram4_left.bind (run row25292Orientation.signs 8 0x93209231329092809340914098309820) = box25292_10_gram5_run0 :=
  box25292_10_gram5_run0_eq

def box25292_10_gram5 : Tree 12 := .close 8 0x93209231329092809340914098309820
private theorem box25292_10_gram5_checked : box25292_10_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box25292_10_gram5_run (by decide +kernel)

private def box25292_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram4_right.bind (run row25292Orientation.signs 9 0x74b997207032329092309783329098409340))).map Grid.toRows)
private def box25292_10_gram6_run0 : Option (Grid 12) := box25292_10_gram6_run0Rows.map Grid.ofRows
private theorem box25292_10_gram6_run0_eq : (box25292_10_gram4_right.bind (run row25292Orientation.signs 9 0x74b997207032329092309783329098409340)) = box25292_10_gram6_run0 := by decide +kernel

private theorem box25292_10_gram6_run : box25292_10_gram4_right.bind (run row25292Orientation.signs 9 0x74b997207032329092309783329098409340) = box25292_10_gram6_run0 :=
  box25292_10_gram6_run0_eq

def box25292_10_gram6 : Tree 12 := .close 9 0x74b997207032329092309783329098409340
private theorem box25292_10_gram6_checked : box25292_10_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box25292_10_gram6_run (by decide +kernel)

def box25292_10_gram4 : Tree 12 := .split 7 0x3271826192302130327121303240 0 9 (-73756236396814) box25292_10_gram5 box25292_10_gram6
private theorem box25292_10_gram4_checked : box25292_10_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box25292_10_gram4_run box25292_10_gram4_left_eq box25292_10_gram4_right_eq box25292_10_gram5_checked box25292_10_gram6_checked

private def box25292_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram3_right.bind (run row25292Orientation.signs 2 0x82408420))).map Grid.toRows)
private def box25292_10_gram7_run0 : Option (Grid 12) := box25292_10_gram7_run0Rows.map Grid.ofRows
private theorem box25292_10_gram7_run0_eq : (box25292_10_gram3_right.bind (run row25292Orientation.signs 2 0x82408420)) = box25292_10_gram7_run0 := by decide +kernel

private theorem box25292_10_gram7_run : box25292_10_gram3_right.bind (run row25292Orientation.signs 2 0x82408420) = box25292_10_gram7_run0 :=
  box25292_10_gram7_run0_eq

def box25292_10_gram7 : Tree 12 := .close 2 0x82408420
private theorem box25292_10_gram7_checked : box25292_10_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_10_gram7_run (by decide +kernel)

def box25292_10_gram3 : Tree 12 := .split 22 0x8073876182614280619496406074748380738761826176216194964060747043762191409280918098409340 2 4 (-87698823688993) box25292_10_gram4 box25292_10_gram7
private theorem box25292_10_gram3_checked : box25292_10_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_10_gram3_run box25292_10_gram3_left_eq box25292_10_gram3_right_eq box25292_10_gram4_checked box25292_10_gram7_checked

def box25292_10_gram1 : Tree 12 := .split 14 0x82612130321032712130321098643271923196409240914021303210 0 9 (-94986086615825) box25292_10_gram2 box25292_10_gram3
private theorem box25292_10_gram1_checked : box25292_10_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_10_gram1_run box25292_10_gram1_left_eq box25292_10_gram1_right_eq box25292_10_gram2_checked box25292_10_gram3_checked

private def box25292_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram0_right.bind (run row25292Orientation.signs 3 0x428082619130))).map Grid.toRows)
private def box25292_10_gram8_run0 : Option (Grid 12) := box25292_10_gram8_run0Rows.map Grid.ofRows
private theorem box25292_10_gram8_run0_eq : (box25292_10_gram0_right.bind (run row25292Orientation.signs 3 0x428082619130)) = box25292_10_gram8_run0 := by decide +kernel

private theorem box25292_10_gram8_run : box25292_10_gram0_right.bind (run row25292Orientation.signs 3 0x428082619130) = box25292_10_gram8_run0 :=
  box25292_10_gram8_run0_eq

private def box25292_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram8_run0 0 0 2 4 (-87280393053903) false).map Grid.toRows)
private def box25292_10_gram8_left : Option (Grid 12) := box25292_10_gram8_leftRows.map Grid.ofRows
private theorem box25292_10_gram8_left_eq : splitChild? row25292Orientation.signs box25292_10_gram8_run0 0 0 2 4 (-87280393053903) false = box25292_10_gram8_left := by decide +kernel

private def box25292_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram8_run0 0 0 2 4 (-87280393053903) true).map Grid.toRows)
private def box25292_10_gram8_right : Option (Grid 12) := box25292_10_gram8_rightRows.map Grid.ofRows
private theorem box25292_10_gram8_right_eq : splitChild? row25292Orientation.signs box25292_10_gram8_run0 0 0 2 4 (-87280393053903) true = box25292_10_gram8_right := by decide +kernel

private def box25292_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram8_left.bind (run row25292Orientation.signs 5 0x76212130b27492743240))).map Grid.toRows)
private def box25292_10_gram9_run0 : Option (Grid 12) := box25292_10_gram9_run0Rows.map Grid.ofRows
private theorem box25292_10_gram9_run0_eq : (box25292_10_gram8_left.bind (run row25292Orientation.signs 5 0x76212130b27492743240)) = box25292_10_gram9_run0 := by decide +kernel

private theorem box25292_10_gram9_run : box25292_10_gram8_left.bind (run row25292Orientation.signs 5 0x76212130b27492743240) = box25292_10_gram9_run0 :=
  box25292_10_gram9_run0_eq

private def box25292_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram9_run0 0 0 0 9 (-10484681268294) false).map Grid.toRows)
private def box25292_10_gram9_left : Option (Grid 12) := box25292_10_gram9_leftRows.map Grid.ofRows
private theorem box25292_10_gram9_left_eq : splitChild? row25292Orientation.signs box25292_10_gram9_run0 0 0 0 9 (-10484681268294) false = box25292_10_gram9_left := by decide +kernel

private def box25292_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram9_run0 0 0 0 9 (-10484681268294) true).map Grid.toRows)
private def box25292_10_gram9_right : Option (Grid 12) := box25292_10_gram9_rightRows.map Grid.ofRows
private theorem box25292_10_gram9_right_eq : splitChild? row25292Orientation.signs box25292_10_gram9_run0 0 0 0 9 (-10484681268294) true = box25292_10_gram9_right := by decide +kernel

private def box25292_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram9_left.bind (run row25292Orientation.signs 5 0x54935093549193409140))).map Grid.toRows)
private def box25292_10_gram10_run0 : Option (Grid 12) := box25292_10_gram10_run0Rows.map Grid.ofRows
private theorem box25292_10_gram10_run0_eq : (box25292_10_gram9_left.bind (run row25292Orientation.signs 5 0x54935093549193409140)) = box25292_10_gram10_run0 := by decide +kernel

private theorem box25292_10_gram10_run : box25292_10_gram9_left.bind (run row25292Orientation.signs 5 0x54935093549193409140) = box25292_10_gram10_run0 :=
  box25292_10_gram10_run0_eq

private def box25292_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram10_run0 0 0 2 4 (-108311381386070) false).map Grid.toRows)
private def box25292_10_gram10_left : Option (Grid 12) := box25292_10_gram10_leftRows.map Grid.ofRows
private theorem box25292_10_gram10_left_eq : splitChild? row25292Orientation.signs box25292_10_gram10_run0 0 0 2 4 (-108311381386070) false = box25292_10_gram10_left := by decide +kernel

private def box25292_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram10_run0 0 0 2 4 (-108311381386070) true).map Grid.toRows)
private def box25292_10_gram10_right : Option (Grid 12) := box25292_10_gram10_rightRows.map Grid.ofRows
private theorem box25292_10_gram10_right_eq : splitChild? row25292Orientation.signs box25292_10_gram10_run0 0 0 2 4 (-108311381386070) true = box25292_10_gram10_right := by decide +kernel

private def box25292_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram10_left.bind (run row25292Orientation.signs 27 0x21b7b195b541b490b540b176b194b6746174b0747621b4902140b497427661742174b072974176214276b27461742174746271427042))).map Grid.toRows)
private def box25292_10_gram11_run0 : Option (Grid 12) := box25292_10_gram11_run0Rows.map Grid.ofRows
private theorem box25292_10_gram11_run0_eq : (box25292_10_gram10_left.bind (run row25292Orientation.signs 27 0x21b7b195b541b490b540b176b194b6746174b0747621b4902140b497427661742174b072974176214276b27461742174746271427042)) = box25292_10_gram11_run0 := by decide +kernel

private theorem box25292_10_gram11_run : box25292_10_gram10_left.bind (run row25292Orientation.signs 27 0x21b7b195b541b490b540b176b194b6746174b0747621b4902140b497427661742174b072974176214276b27461742174746271427042) = box25292_10_gram11_run0 :=
  box25292_10_gram11_run0_eq

def box25292_10_gram11 : Tree 12 := .close 27 0x21b7b195b541b490b540b176b194b6746174b0747621b4902140b497427661742174b072974176214276b27461742174746271427042
private theorem box25292_10_gram11_checked : box25292_10_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box25292_10_gram11_run (by decide +kernel)

private def box25292_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b6809740964093406140213032105293748380736082b472b07261429042604271327032524142318721924082409230213084203210607481327032826132402140))).map Grid.toRows)
private def box25292_10_gram12_run0 : Option (Grid 12) := box25292_10_gram12_run0Rows.map Grid.ofRows
private theorem box25292_10_gram12_run0_eq : (box25292_10_gram10_right.bind (run row25292Orientation.signs 32 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b6809740964093406140213032105293748380736082b472b07261429042604271327032524142318721924082409230213084203210607481327032826132402140)) = box25292_10_gram12_run0 := by decide +kernel

private def box25292_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram12_run0.bind (run row25292Orientation.signs 32 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b680))).map Grid.toRows)
private def box25292_10_gram12_run32 : Option (Grid 12) := box25292_10_gram12_run32Rows.map Grid.ofRows
private theorem box25292_10_gram12_run32_eq : (box25292_10_gram12_run0.bind (run row25292Orientation.signs 32 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b680)) = box25292_10_gram12_run32 := by decide +kernel

private theorem box25292_10_gram12_run : box25292_10_gram10_right.bind (run row25292Orientation.signs 64 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b6809740964093406140213032105293748380736082b472b07261429042604271327032524142318721924082409230213084203210607481327032826132402140) = box25292_10_gram12_run32 :=
  run_from_eq row25292Orientation.signs 32 32 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b6809740964093406140213032105293748380736082b472b07261429042604271327032524142318721924082409230213084203210607481327032826132402140 box25292_10_gram12_run0_eq (box25292_10_gram12_run32_eq)

def box25292_10_gram12 : Tree 12 := .close 64 0xb176b195b694b6746174b54271325241423176215421b4905490964091402130321074b9b076b694b2746174529390426042713270325041423176215421b6809740964093406140213032105293748380736082b472b07261429042604271327032524142318721924082409230213084203210607481327032826132402140
private theorem box25292_10_gram12_checked : box25292_10_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box25292_10_gram12_run (by decide +kernel)

def box25292_10_gram10 : Tree 12 := .split 5 0x54935093549193409140 2 4 (-108311381386070) box25292_10_gram11 box25292_10_gram12
private theorem box25292_10_gram10_checked : box25292_10_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box25292_10_gram10_run box25292_10_gram10_left_eq box25292_10_gram10_right_eq box25292_10_gram11_checked box25292_10_gram12_checked

private def box25292_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram9_right.bind (run row25292Orientation.signs 10 0x504185105210549350935491b190934091409230))).map Grid.toRows)
private def box25292_10_gram13_run0 : Option (Grid 12) := box25292_10_gram13_run0Rows.map Grid.ofRows
private theorem box25292_10_gram13_run0_eq : (box25292_10_gram9_right.bind (run row25292Orientation.signs 10 0x504185105210549350935491b190934091409230)) = box25292_10_gram13_run0 := by decide +kernel

private theorem box25292_10_gram13_run : box25292_10_gram9_right.bind (run row25292Orientation.signs 10 0x504185105210549350935491b190934091409230) = box25292_10_gram13_run0 :=
  box25292_10_gram13_run0_eq

private def box25292_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram13_run0 0 0 2 4 (-108311381386070) false).map Grid.toRows)
private def box25292_10_gram13_left : Option (Grid 12) := box25292_10_gram13_leftRows.map Grid.ofRows
private theorem box25292_10_gram13_left_eq : splitChild? row25292Orientation.signs box25292_10_gram13_run0 0 0 2 4 (-108311381386070) false = box25292_10_gram13_left := by decide +kernel

private def box25292_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_10_gram13_run0 0 0 2 4 (-108311381386070) true).map Grid.toRows)
private def box25292_10_gram13_right : Option (Grid 12) := box25292_10_gram13_rightRows.map Grid.ofRows
private theorem box25292_10_gram13_right_eq : splitChild? row25292Orientation.signs box25292_10_gram13_run0 0 0 2 4 (-108311381386070) true = box25292_10_gram13_right := by decide +kernel

private def box25292_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram13_left.bind (run row25292Orientation.signs 21 0x851085ba50b9b074b890b4909840b540b074b0548073b490b497b07287619741b2746174746271427042))).map Grid.toRows)
private def box25292_10_gram14_run0 : Option (Grid 12) := box25292_10_gram14_run0Rows.map Grid.ofRows
private theorem box25292_10_gram14_run0_eq : (box25292_10_gram13_left.bind (run row25292Orientation.signs 21 0x851085ba50b9b074b890b4909840b540b074b0548073b490b497b07287619741b2746174746271427042)) = box25292_10_gram14_run0 := by decide +kernel

private theorem box25292_10_gram14_run : box25292_10_gram13_left.bind (run row25292Orientation.signs 21 0x851085ba50b9b074b890b4909840b540b074b0548073b490b497b07287619741b2746174746271427042) = box25292_10_gram14_run0 :=
  box25292_10_gram14_run0_eq

def box25292_10_gram14 : Tree 12 := .close 21 0x851085ba50b9b074b890b4909840b540b074b0548073b490b497b07287619741b2746174746271427042
private theorem box25292_10_gram14_checked : box25292_10_gram14.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box25292_10_gram14_run (by decide +kernel)

private def box25292_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram13_right.bind (run row25292Orientation.signs 32 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082b372b172b07261426042813271327032a081872185218421b8909840824052304230213084203210a185607452938543b0728042843281327032826132402140))).map Grid.toRows)
private def box25292_10_gram15_run0 : Option (Grid 12) := box25292_10_gram15_run0Rows.map Grid.ofRows
private theorem box25292_10_gram15_run0_eq : (box25292_10_gram13_right.bind (run row25292Orientation.signs 32 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082b372b172b07261426042813271327032a081872185218421b8909840824052304230213084203210a185607452938543b0728042843281327032826132402140)) = box25292_10_gram15_run0 := by decide +kernel

private def box25292_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram15_run0.bind (run row25292Orientation.signs 24 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082))).map Grid.toRows)
private def box25292_10_gram15_run32 : Option (Grid 12) := box25292_10_gram15_run32Rows.map Grid.ofRows
private theorem box25292_10_gram15_run32_eq : (box25292_10_gram15_run0.bind (run row25292Orientation.signs 24 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082)) = box25292_10_gram15_run32 := by decide +kernel

private theorem box25292_10_gram15_run : box25292_10_gram13_right.bind (run row25292Orientation.signs 56 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082b372b172b07261426042813271327032a081872185218421b8909840824052304230213084203210a185607452938543b0728042843281327032826132402140) = box25292_10_gram15_run32 :=
  run_from_eq row25292Orientation.signs 32 24 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082b372b172b07261426042813271327032a081872185218421b8909840824052304230213084203210a185607452938543b0728042843281327032826132402140 box25292_10_gram15_run0_eq (box25292_10_gram15_run32_eq)

def box25292_10_gram15 : Tree 12 := .close 56 0xb1a8b176a195b6746174748381327132b6a1a6817621b890b490a9809840614021303210b1a5a185b674b48380736082b372b172b07261426042813271327032a081872185218421b8909840824052304230213084203210a185607452938543b0728042843281327032826132402140
private theorem box25292_10_gram15_checked : box25292_10_gram15.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box25292_10_gram15_run (by decide +kernel)

def box25292_10_gram13 : Tree 12 := .split 10 0x504185105210549350935491b190934091409230 2 4 (-108311381386070) box25292_10_gram14 box25292_10_gram15
private theorem box25292_10_gram13_checked : box25292_10_gram13.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box25292_10_gram13_run box25292_10_gram13_left_eq box25292_10_gram13_right_eq box25292_10_gram14_checked box25292_10_gram15_checked

def box25292_10_gram9 : Tree 12 := .split 5 0x76212130b27492743240 0 9 (-10484681268294) box25292_10_gram10 box25292_10_gram13
private theorem box25292_10_gram9_checked : box25292_10_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box25292_10_gram9_run box25292_10_gram9_left_eq box25292_10_gram9_right_eq box25292_10_gram10_checked box25292_10_gram13_checked

private def box25292_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_10_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420))).map Grid.toRows)
private def box25292_10_gram16_run0 : Option (Grid 12) := box25292_10_gram16_run0Rows.map Grid.ofRows
private theorem box25292_10_gram16_run0_eq : (box25292_10_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420)) = box25292_10_gram16_run0 := by decide +kernel

private theorem box25292_10_gram16_run : box25292_10_gram8_right.bind (run row25292Orientation.signs 4 0x8261824021408420) = box25292_10_gram16_run0 :=
  box25292_10_gram16_run0_eq

def box25292_10_gram16 : Tree 12 := .close 4 0x8261824021408420
private theorem box25292_10_gram16_checked : box25292_10_gram16.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_10_gram16_run (by decide +kernel)

def box25292_10_gram8 : Tree 12 := .split 3 0x428082619130 2 4 (-87280393053903) box25292_10_gram9 box25292_10_gram16
private theorem box25292_10_gram8_checked : box25292_10_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_10_gram8_run box25292_10_gram8_left_eq box25292_10_gram8_right_eq box25292_10_gram9_checked box25292_10_gram16_checked

def box25292_10_gram0 : Tree 12 := .split 16 0x9864327121303210327121806074748380739153905390437681827187612160 0 9 (-52526386177802) box25292_10_gram1 box25292_10_gram8
private theorem box25292_10_gram0_checked : box25292_10_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_10_start = true :=
  Tree.checkToFrom_split_eq box25292_10_gram0_run box25292_10_gram0_left_eq box25292_10_gram0_right_eq box25292_10_gram1_checked box25292_10_gram8_checked

def box25292_10 : CoherenceTree 12 := .box box25292_10_gram0

theorem box25292_10_checked : box25292_10.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box25292_10_gram0)
    box25292_10_start_eq box25292_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
