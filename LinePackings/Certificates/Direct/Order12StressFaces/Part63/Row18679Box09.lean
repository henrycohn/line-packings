module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18679_9_start : Option (Grid 12) := box18679_9_startRows.map Grid.ofRows
private theorem box18679_9_start_eq : (some (angleStart row18679Pattern row18679Cuts (207112806300908, 207482242207841))) = box18679_9_start := by decide +kernel

private def box18679_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_start.bind (run row18679Orientation.signs 13 0x215321303210215321303210b498215363519531438021303210))).map Grid.toRows)
private def box18679_9_gram0_run0 : Option (Grid 12) := box18679_9_gram0_run0Rows.map Grid.ofRows
private theorem box18679_9_gram0_run0_eq : (box18679_9_start.bind (run row18679Orientation.signs 13 0x215321303210215321303210b498215363519531438021303210)) = box18679_9_gram0_run0 := by decide +kernel

private theorem box18679_9_gram0_run : box18679_9_start.bind (run row18679Orientation.signs 13 0x215321303210215321303210b498215363519531438021303210) = box18679_9_gram0_run0 :=
  box18679_9_gram0_run0_eq

private def box18679_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram0_run0 0 0 3 9 (-115399824534878) false).map Grid.toRows)
private def box18679_9_gram0_left : Option (Grid 12) := box18679_9_gram0_leftRows.map Grid.ofRows
private theorem box18679_9_gram0_left_eq : splitChild? row18679Orientation.signs box18679_9_gram0_run0 0 0 3 9 (-115399824534878) false = box18679_9_gram0_left := by decide +kernel

private def box18679_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram0_run0 0 0 3 9 (-115399824534878) true).map Grid.toRows)
private def box18679_9_gram0_right : Option (Grid 12) := box18679_9_gram0_rightRows.map Grid.ofRows
private theorem box18679_9_gram0_right_eq : splitChild? row18679Orientation.signs box18679_9_gram0_run0 0 0 3 9 (-115399824534878) true = box18679_9_gram0_right := by decide +kernel

private def box18679_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram0_left.bind (run row18679Orientation.signs 4 0x8231823063978193))).map Grid.toRows)
private def box18679_9_gram1_run0 : Option (Grid 12) := box18679_9_gram1_run0Rows.map Grid.ofRows
private theorem box18679_9_gram1_run0_eq : (box18679_9_gram0_left.bind (run row18679Orientation.signs 4 0x8231823063978193)) = box18679_9_gram1_run0 := by decide +kernel

private theorem box18679_9_gram1_run : box18679_9_gram0_left.bind (run row18679Orientation.signs 4 0x8231823063978193) = box18679_9_gram1_run0 :=
  box18679_9_gram1_run0_eq

private def box18679_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram1_run0 0 0 3 9 (-161441033371360) false).map Grid.toRows)
private def box18679_9_gram1_left : Option (Grid 12) := box18679_9_gram1_leftRows.map Grid.ofRows
private theorem box18679_9_gram1_left_eq : splitChild? row18679Orientation.signs box18679_9_gram1_run0 0 0 3 9 (-161441033371360) false = box18679_9_gram1_left := by decide +kernel

private def box18679_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram1_run0 0 0 3 9 (-161441033371360) true).map Grid.toRows)
private def box18679_9_gram1_right : Option (Grid 12) := box18679_9_gram1_rightRows.map Grid.ofRows
private theorem box18679_9_gram1_right_eq : splitChild? row18679Orientation.signs box18679_9_gram1_run0 0 0 3 9 (-161441033371360) true = box18679_9_gram1_right := by decide +kernel

private def box18679_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_9_gram2_run0 : Option (Grid 12) := box18679_9_gram2_run0Rows.map Grid.ofRows
private theorem box18679_9_gram2_run0_eq : (box18679_9_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_9_gram2_run0 := by decide +kernel

private theorem box18679_9_gram2_run : box18679_9_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_9_gram2_run0 :=
  box18679_9_gram2_run0_eq

def box18679_9_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_9_gram2_checked : box18679_9_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram2_run (by decide +kernel)

private theorem box18679_9_gram3_run : box18679_9_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_9_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_9_gram1_right

private def box18679_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram1_right 0 0 3 4 (90210700237101) false).map Grid.toRows)
private def box18679_9_gram3_left : Option (Grid 12) := box18679_9_gram3_leftRows.map Grid.ofRows
private theorem box18679_9_gram3_left_eq : splitChild? row18679Orientation.signs box18679_9_gram1_right 0 0 3 4 (90210700237101) false = box18679_9_gram3_left := by decide +kernel

private def box18679_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram1_right 0 0 3 4 (90210700237101) true).map Grid.toRows)
private def box18679_9_gram3_right : Option (Grid 12) := box18679_9_gram3_rightRows.map Grid.ofRows
private theorem box18679_9_gram3_right_eq : splitChild? row18679Orientation.signs box18679_9_gram1_right 0 0 3 4 (90210700237101) true = box18679_9_gram3_right := by decide +kernel

private def box18679_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram3_left.bind (run row18679Orientation.signs 32 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b265928421538043864295326532543285414031438082403240b59882b68143804386429532854140314380b26592848043653254324031438082403240403143808043403143808143804354314031))).map Grid.toRows)
private def box18679_9_gram4_run0 : Option (Grid 12) := box18679_9_gram4_run0Rows.map Grid.ofRows
private theorem box18679_9_gram4_run0_eq : (box18679_9_gram3_left.bind (run row18679Orientation.signs 32 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b265928421538043864295326532543285414031438082403240b59882b68143804386429532854140314380b26592848043653254324031438082403240403143808043403143808143804354314031)) = box18679_9_gram4_run0 := by decide +kernel

private def box18679_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram4_run0.bind (run row18679Orientation.signs 28 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b2659284215380438642953265325432))).map Grid.toRows)
private def box18679_9_gram4_run32 : Option (Grid 12) := box18679_9_gram4_run32Rows.map Grid.ofRows
private theorem box18679_9_gram4_run32_eq : (box18679_9_gram4_run0.bind (run row18679Orientation.signs 28 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b2659284215380438642953265325432)) = box18679_9_gram4_run32 := by decide +kernel

private theorem box18679_9_gram4_run : box18679_9_gram3_left.bind (run row18679Orientation.signs 60 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b265928421538043864295326532543285414031438082403240b59882b68143804386429532854140314380b26592848043653254324031438082403240403143808043403143808143804354314031) = box18679_9_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 28 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b265928421538043864295326532543285414031438082403240b59882b68143804386429532854140314380b26592848043653254324031438082403240403143808043403143808143804354314031 box18679_9_gram4_run0_eq (box18679_9_gram4_run32_eq)

private def box18679_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram4_run32 0 0 3 9 (-138420428953119) false).map Grid.toRows)
private def box18679_9_gram4_left : Option (Grid 12) := box18679_9_gram4_leftRows.map Grid.ofRows
private theorem box18679_9_gram4_left_eq : splitChild? row18679Orientation.signs box18679_9_gram4_run32 0 0 3 9 (-138420428953119) false = box18679_9_gram4_left := by decide +kernel

private def box18679_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram4_run32 0 0 3 9 (-138420428953119) true).map Grid.toRows)
private def box18679_9_gram4_right : Option (Grid 12) := box18679_9_gram4_rightRows.map Grid.ofRows
private theorem box18679_9_gram4_right_eq : splitChild? row18679Orientation.signs box18679_9_gram4_run32 0 0 3 9 (-138420428953119) true = box18679_9_gram4_right := by decide +kernel

private def box18679_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram4_left.bind (run row18679Orientation.signs 32 0xb042b2919261403142b0b980b4804380428091302130321092b890b8b298b198b09882b621b692767263b06292b186917691b291b061903180319130b1986397608476938193918390839253864295319031))).map Grid.toRows)
private def box18679_9_gram5_run0 : Option (Grid 12) := box18679_9_gram5_run0Rows.map Grid.ofRows
private theorem box18679_9_gram5_run0_eq : (box18679_9_gram4_left.bind (run row18679Orientation.signs 32 0xb042b2919261403142b0b980b4804380428091302130321092b890b8b298b198b09882b621b692767263b06292b186917691b291b061903180319130b1986397608476938193918390839253864295319031)) = box18679_9_gram5_run0 := by decide +kernel

private def box18679_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram5_run0.bind (run row18679Orientation.signs 9 0xb042b2919261403142b0b980b48043804280))).map Grid.toRows)
private def box18679_9_gram5_run32 : Option (Grid 12) := box18679_9_gram5_run32Rows.map Grid.ofRows
private theorem box18679_9_gram5_run32_eq : (box18679_9_gram5_run0.bind (run row18679Orientation.signs 9 0xb042b2919261403142b0b980b48043804280)) = box18679_9_gram5_run32 := by decide +kernel

private theorem box18679_9_gram5_run : box18679_9_gram4_left.bind (run row18679Orientation.signs 41 0xb042b2919261403142b0b980b4804380428091302130321092b890b8b298b198b09882b621b692767263b06292b186917691b291b061903180319130b1986397608476938193918390839253864295319031) = box18679_9_gram5_run32 :=
  run_from_eq row18679Orientation.signs 32 9 0xb042b2919261403142b0b980b4804380428091302130321092b890b8b298b198b09882b621b692767263b06292b186917691b291b061903180319130b1986397608476938193918390839253864295319031 box18679_9_gram5_run0_eq (box18679_9_gram5_run32_eq)

def box18679_9_gram5 : Tree 12 := .close 41 0xb042b2919261403142b0b980b4804380428091302130321092b890b8b298b198b09882b621b692767263b06292b186917691b291b061903180319130b1986397608476938193918390839253864295319031
private theorem box18679_9_gram5_checked : box18679_9_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram5_run (by decide +kernel)

private theorem box18679_9_gram6_run : box18679_9_gram4_right.bind (run row18679Orientation.signs 0 0x0) = box18679_9_gram4_right :=
  run_from_zero row18679Orientation.signs 0 box18679_9_gram4_right

private def box18679_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram4_right 0 0 3 4 (70315751052440) false).map Grid.toRows)
private def box18679_9_gram6_left : Option (Grid 12) := box18679_9_gram6_leftRows.map Grid.ofRows
private theorem box18679_9_gram6_left_eq : splitChild? row18679Orientation.signs box18679_9_gram4_right 0 0 3 4 (70315751052440) false = box18679_9_gram6_left := by decide +kernel

private def box18679_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram4_right 0 0 3 4 (70315751052440) true).map Grid.toRows)
private def box18679_9_gram6_right : Option (Grid 12) := box18679_9_gram6_rightRows.map Grid.ofRows
private theorem box18679_9_gram6_right_eq : splitChild? row18679Orientation.signs box18679_9_gram4_right 0 0 3 4 (70315751052440) true = box18679_9_gram6_right := by decide +kernel

private def box18679_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram6_left.bind (run row18679Orientation.signs 11 0x3120219692639132324092b8b2984083926382436341))).map Grid.toRows)
private def box18679_9_gram7_run0 : Option (Grid 12) := box18679_9_gram7_run0Rows.map Grid.ofRows
private theorem box18679_9_gram7_run0_eq : (box18679_9_gram6_left.bind (run row18679Orientation.signs 11 0x3120219692639132324092b8b2984083926382436341)) = box18679_9_gram7_run0 := by decide +kernel

private theorem box18679_9_gram7_run : box18679_9_gram6_left.bind (run row18679Orientation.signs 11 0x3120219692639132324092b8b2984083926382436341) = box18679_9_gram7_run0 :=
  box18679_9_gram7_run0_eq

def box18679_9_gram7 : Tree 12 := .close 11 0x3120219692639132324092b8b2984083926382436341
private theorem box18679_9_gram7_checked : box18679_9_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram7_run (by decide +kernel)

private def box18679_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram6_right.bind (run row18679Orientation.signs 16 0x31202196913292b8b29882b6b26592848642653282403240b598953240313240))).map Grid.toRows)
private def box18679_9_gram8_run0 : Option (Grid 12) := box18679_9_gram8_run0Rows.map Grid.ofRows
private theorem box18679_9_gram8_run0_eq : (box18679_9_gram6_right.bind (run row18679Orientation.signs 16 0x31202196913292b8b29882b6b26592848642653282403240b598953240313240)) = box18679_9_gram8_run0 := by decide +kernel

private theorem box18679_9_gram8_run : box18679_9_gram6_right.bind (run row18679Orientation.signs 16 0x31202196913292b8b29882b6b26592848642653282403240b598953240313240) = box18679_9_gram8_run0 :=
  box18679_9_gram8_run0_eq

def box18679_9_gram8 : Tree 12 := .close 16 0x31202196913292b8b29882b6b26592848642653282403240b598953240313240
private theorem box18679_9_gram8_checked : box18679_9_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram8_run (by decide +kernel)

def box18679_9_gram6 : Tree 12 := .split 0 0x0 3 4 (70315751052440) box18679_9_gram7 box18679_9_gram8
private theorem box18679_9_gram6_checked : box18679_9_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_9_gram6_run box18679_9_gram6_left_eq box18679_9_gram6_right_eq box18679_9_gram7_checked box18679_9_gram8_checked

def box18679_9_gram4 : Tree 12 := .split 60 0x82b6b2656052864250212130b59882b6b265864295329132854140314380824032402130b59882b6b265928421538043864295326532543285414031438082403240b59882b68143804386429532854140314380b26592848043653254324031438082403240403143808043403143808143804354314031 3 9 (-138420428953119) box18679_9_gram5 box18679_9_gram6
private theorem box18679_9_gram4_checked : box18679_9_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram4_run box18679_9_gram4_left_eq box18679_9_gram4_right_eq box18679_9_gram5_checked box18679_9_gram6_checked

private def box18679_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram3_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_9_gram9_run0 : Option (Grid 12) := box18679_9_gram9_run0Rows.map Grid.ofRows
private theorem box18679_9_gram9_run0_eq : (box18679_9_gram3_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_9_gram9_run0 := by decide +kernel

private theorem box18679_9_gram9_run : box18679_9_gram3_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_9_gram9_run0 :=
  box18679_9_gram9_run0_eq

def box18679_9_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_9_gram9_checked : box18679_9_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram9_run (by decide +kernel)

def box18679_9_gram3 : Tree 12 := .split 0 0x0 3 4 (90210700237101) box18679_9_gram4 box18679_9_gram9
private theorem box18679_9_gram3_checked : box18679_9_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_9_gram3_run box18679_9_gram3_left_eq box18679_9_gram3_right_eq box18679_9_gram4_checked box18679_9_gram9_checked

def box18679_9_gram1 : Tree 12 := .split 4 0x8231823063978193 3 9 (-161441033371360) box18679_9_gram2 box18679_9_gram3
private theorem box18679_9_gram1_checked : box18679_9_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram1_run box18679_9_gram1_left_eq box18679_9_gram1_right_eq box18679_9_gram2_checked box18679_9_gram3_checked

private def box18679_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram0_right.bind (run row18679Orientation.signs 17 0x32102153823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_9_gram10_run0 : Option (Grid 12) := box18679_9_gram10_run0Rows.map Grid.ofRows
private theorem box18679_9_gram10_run0_eq : (box18679_9_gram0_right.bind (run row18679Orientation.signs 17 0x32102153823021303210215321303210215321303210215321303210215321303210)) = box18679_9_gram10_run0 := by decide +kernel

private theorem box18679_9_gram10_run : box18679_9_gram0_right.bind (run row18679Orientation.signs 17 0x32102153823021303210215321303210215321303210215321303210215321303210) = box18679_9_gram10_run0 :=
  box18679_9_gram10_run0_eq

private def box18679_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram10_run0 0 0 3 4 (126982558150671) false).map Grid.toRows)
private def box18679_9_gram10_left : Option (Grid 12) := box18679_9_gram10_leftRows.map Grid.ofRows
private theorem box18679_9_gram10_left_eq : splitChild? row18679Orientation.signs box18679_9_gram10_run0 0 0 3 4 (126982558150671) false = box18679_9_gram10_left := by decide +kernel

private def box18679_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram10_run0 0 0 3 4 (126982558150671) true).map Grid.toRows)
private def box18679_9_gram10_right : Option (Grid 12) := box18679_9_gram10_rightRows.map Grid.ofRows
private theorem box18679_9_gram10_right_eq : splitChild? row18679Orientation.signs box18679_9_gram10_run0 0 0 3 4 (126982558150671) true = box18679_9_gram10_right := by decide +kernel

private def box18679_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_9_gram11_run0 : Option (Grid 12) := box18679_9_gram11_run0Rows.map Grid.ofRows
private theorem box18679_9_gram11_run0_eq : (box18679_9_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_9_gram11_run0 := by decide +kernel

private theorem box18679_9_gram11_run : box18679_9_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_9_gram11_run0 :=
  box18679_9_gram11_run0_eq

private def box18679_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram11_run0 0 0 3 9 (-69358615698396) false).map Grid.toRows)
private def box18679_9_gram11_left : Option (Grid 12) := box18679_9_gram11_leftRows.map Grid.ofRows
private theorem box18679_9_gram11_left_eq : splitChild? row18679Orientation.signs box18679_9_gram11_run0 0 0 3 9 (-69358615698396) false = box18679_9_gram11_left := by decide +kernel

private def box18679_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram11_run0 0 0 3 9 (-69358615698396) true).map Grid.toRows)
private def box18679_9_gram11_right : Option (Grid 12) := box18679_9_gram11_rightRows.map Grid.ofRows
private theorem box18679_9_gram11_right_eq : splitChild? row18679Orientation.signs box18679_9_gram11_run0 0 0 3 9 (-69358615698396) true = box18679_9_gram11_right := by decide +kernel

private theorem box18679_9_gram12_run : box18679_9_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_9_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_9_gram11_left

private def box18679_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram11_left 0 0 3 4 (87260183285010) false).map Grid.toRows)
private def box18679_9_gram12_left : Option (Grid 12) := box18679_9_gram12_leftRows.map Grid.ofRows
private theorem box18679_9_gram12_left_eq : splitChild? row18679Orientation.signs box18679_9_gram11_left 0 0 3 4 (87260183285010) false = box18679_9_gram12_left := by decide +kernel

private def box18679_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram11_left 0 0 3 4 (87260183285010) true).map Grid.toRows)
private def box18679_9_gram12_right : Option (Grid 12) := box18679_9_gram12_rightRows.map Grid.ofRows
private theorem box18679_9_gram12_right_eq : splitChild? row18679Orientation.signs box18679_9_gram11_left 0 0 3 4 (87260183285010) true = box18679_9_gram12_right := by decide +kernel

private def box18679_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram12_left.bind (run row18679Orientation.signs 19 0x9174864295418541403143808240324074304031438082438143804354326341543140313240))).map Grid.toRows)
private def box18679_9_gram13_run0 : Option (Grid 12) := box18679_9_gram13_run0Rows.map Grid.ofRows
private theorem box18679_9_gram13_run0_eq : (box18679_9_gram12_left.bind (run row18679Orientation.signs 19 0x9174864295418541403143808240324074304031438082438143804354326341543140313240)) = box18679_9_gram13_run0 := by decide +kernel

private theorem box18679_9_gram13_run : box18679_9_gram12_left.bind (run row18679Orientation.signs 19 0x9174864295418541403143808240324074304031438082438143804354326341543140313240) = box18679_9_gram13_run0 :=
  box18679_9_gram13_run0_eq

private def box18679_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram13_run0 0 0 3 9 (-92379220116637) false).map Grid.toRows)
private def box18679_9_gram13_left : Option (Grid 12) := box18679_9_gram13_leftRows.map Grid.ofRows
private theorem box18679_9_gram13_left_eq : splitChild? row18679Orientation.signs box18679_9_gram13_run0 0 0 3 9 (-92379220116637) false = box18679_9_gram13_left := by decide +kernel

private def box18679_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram13_run0 0 0 3 9 (-92379220116637) true).map Grid.toRows)
private def box18679_9_gram13_right : Option (Grid 12) := box18679_9_gram13_rightRows.map Grid.ofRows
private theorem box18679_9_gram13_right_eq : splitChild? row18679Orientation.signs box18679_9_gram13_run0 0 0 3 9 (-92379220116637) true = box18679_9_gram13_right := by decide +kernel

private theorem box18679_9_gram14_run : box18679_9_gram13_left.bind (run row18679Orientation.signs 0 0x0) = box18679_9_gram13_left :=
  run_from_zero row18679Orientation.signs 0 box18679_9_gram13_left

private def box18679_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram13_left 0 0 3 4 (69369733692760) false).map Grid.toRows)
private def box18679_9_gram14_left : Option (Grid 12) := box18679_9_gram14_leftRows.map Grid.ofRows
private theorem box18679_9_gram14_left_eq : splitChild? row18679Orientation.signs box18679_9_gram13_left 0 0 3 4 (69369733692760) false = box18679_9_gram14_left := by decide +kernel

private def box18679_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram13_left 0 0 3 4 (69369733692760) true).map Grid.toRows)
private def box18679_9_gram14_right : Option (Grid 12) := box18679_9_gram14_rightRows.map Grid.ofRows
private theorem box18679_9_gram14_right_eq : splitChild? row18679Orientation.signs box18679_9_gram13_left 0 0 3 4 (69369733692760) true = box18679_9_gram14_right := by decide +kernel

private def box18679_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram14_left.bind (run row18679Orientation.signs 4 0x3296639492436341))).map Grid.toRows)
private def box18679_9_gram15_run0 : Option (Grid 12) := box18679_9_gram15_run0Rows.map Grid.ofRows
private theorem box18679_9_gram15_run0_eq : (box18679_9_gram14_left.bind (run row18679Orientation.signs 4 0x3296639492436341)) = box18679_9_gram15_run0 := by decide +kernel

private theorem box18679_9_gram15_run : box18679_9_gram14_left.bind (run row18679Orientation.signs 4 0x3296639492436341) = box18679_9_gram15_run0 :=
  box18679_9_gram15_run0_eq

def box18679_9_gram15 : Tree 12 := .close 4 0x3296639492436341
private theorem box18679_9_gram15_checked : box18679_9_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram15_run (by decide +kernel)

private def box18679_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram14_right.bind (run row18679Orientation.signs 24 0x32103296219691326321213092b8b29882b6b2659263864265326321824032402130b598638482432143953240313240))).map Grid.toRows)
private def box18679_9_gram16_run0 : Option (Grid 12) := box18679_9_gram16_run0Rows.map Grid.ofRows
private theorem box18679_9_gram16_run0_eq : (box18679_9_gram14_right.bind (run row18679Orientation.signs 24 0x32103296219691326321213092b8b29882b6b2659263864265326321824032402130b598638482432143953240313240)) = box18679_9_gram16_run0 := by decide +kernel

private theorem box18679_9_gram16_run : box18679_9_gram14_right.bind (run row18679Orientation.signs 24 0x32103296219691326321213092b8b29882b6b2659263864265326321824032402130b598638482432143953240313240) = box18679_9_gram16_run0 :=
  box18679_9_gram16_run0_eq

def box18679_9_gram16 : Tree 12 := .close 24 0x32103296219691326321213092b8b29882b6b2659263864265326321824032402130b598638482432143953240313240
private theorem box18679_9_gram16_checked : box18679_9_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram16_run (by decide +kernel)

def box18679_9_gram14 : Tree 12 := .split 0 0x0 3 4 (69369733692760) box18679_9_gram15 box18679_9_gram16
private theorem box18679_9_gram14_checked : box18679_9_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram14_run box18679_9_gram14_left_eq box18679_9_gram14_right_eq box18679_9_gram15_checked box18679_9_gram16_checked

private def box18679_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram13_right.bind (run row18679Orientation.signs 6 0x312032962196918392639243))).map Grid.toRows)
private def box18679_9_gram17_run0 : Option (Grid 12) := box18679_9_gram17_run0Rows.map Grid.ofRows
private theorem box18679_9_gram17_run0_eq : (box18679_9_gram13_right.bind (run row18679Orientation.signs 6 0x312032962196918392639243)) = box18679_9_gram17_run0 := by decide +kernel

private theorem box18679_9_gram17_run : box18679_9_gram13_right.bind (run row18679Orientation.signs 6 0x312032962196918392639243) = box18679_9_gram17_run0 :=
  box18679_9_gram17_run0_eq

def box18679_9_gram17 : Tree 12 := .close 6 0x312032962196918392639243
private theorem box18679_9_gram17_checked : box18679_9_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram17_run (by decide +kernel)

def box18679_9_gram13 : Tree 12 := .split 19 0x9174864295418541403143808240324074304031438082438143804354326341543140313240 3 9 (-92379220116637) box18679_9_gram14 box18679_9_gram17
private theorem box18679_9_gram13_checked : box18679_9_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram13_run box18679_9_gram13_left_eq box18679_9_gram13_right_eq box18679_9_gram14_checked box18679_9_gram17_checked

private def box18679_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram12_right.bind (run row18679Orientation.signs 6 0x928482404231213032404031))).map Grid.toRows)
private def box18679_9_gram18_run0 : Option (Grid 12) := box18679_9_gram18_run0Rows.map Grid.ofRows
private theorem box18679_9_gram18_run0_eq : (box18679_9_gram12_right.bind (run row18679Orientation.signs 6 0x928482404231213032404031)) = box18679_9_gram18_run0 := by decide +kernel

private theorem box18679_9_gram18_run : box18679_9_gram12_right.bind (run row18679Orientation.signs 6 0x928482404231213032404031) = box18679_9_gram18_run0 :=
  box18679_9_gram18_run0_eq

private def box18679_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram18_run0 0 0 3 9 (-92379220116637) false).map Grid.toRows)
private def box18679_9_gram18_left : Option (Grid 12) := box18679_9_gram18_leftRows.map Grid.ofRows
private theorem box18679_9_gram18_left_eq : splitChild? row18679Orientation.signs box18679_9_gram18_run0 0 0 3 9 (-92379220116637) false = box18679_9_gram18_left := by decide +kernel

private def box18679_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram18_run0 0 0 3 9 (-92379220116637) true).map Grid.toRows)
private def box18679_9_gram18_right : Option (Grid 12) := box18679_9_gram18_rightRows.map Grid.ofRows
private theorem box18679_9_gram18_right_eq : splitChild? row18679Orientation.signs box18679_9_gram18_run0 0 0 3 9 (-92379220116637) true = box18679_9_gram18_right := by decide +kernel

private def box18679_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram18_left.bind (run row18679Orientation.signs 2 0x63848642))).map Grid.toRows)
private def box18679_9_gram19_run0 : Option (Grid 12) := box18679_9_gram19_run0Rows.map Grid.ofRows
private theorem box18679_9_gram19_run0_eq : (box18679_9_gram18_left.bind (run row18679Orientation.signs 2 0x63848642)) = box18679_9_gram19_run0 := by decide +kernel

private theorem box18679_9_gram19_run : box18679_9_gram18_left.bind (run row18679Orientation.signs 2 0x63848642) = box18679_9_gram19_run0 :=
  box18679_9_gram19_run0_eq

private def box18679_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram19_run0 0 0 3 4 (107121370717840) false).map Grid.toRows)
private def box18679_9_gram19_left : Option (Grid 12) := box18679_9_gram19_leftRows.map Grid.ofRows
private theorem box18679_9_gram19_left_eq : splitChild? row18679Orientation.signs box18679_9_gram19_run0 0 0 3 4 (107121370717840) false = box18679_9_gram19_left := by decide +kernel

private def box18679_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram19_run0 0 0 3 4 (107121370717840) true).map Grid.toRows)
private def box18679_9_gram19_right : Option (Grid 12) := box18679_9_gram19_rightRows.map Grid.ofRows
private theorem box18679_9_gram19_right_eq : splitChild? row18679Orientation.signs box18679_9_gram19_run0 0 0 3 4 (107121370717840) true = box18679_9_gram19_right := by decide +kernel

private def box18679_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram19_left.bind (run row18679Orientation.signs 22 0x93626342423163214280213082b992b8b29882b6b2939263634242316321824032402130b384638440313240))).map Grid.toRows)
private def box18679_9_gram20_run0 : Option (Grid 12) := box18679_9_gram20_run0Rows.map Grid.ofRows
private theorem box18679_9_gram20_run0_eq : (box18679_9_gram19_left.bind (run row18679Orientation.signs 22 0x93626342423163214280213082b992b8b29882b6b2939263634242316321824032402130b384638440313240)) = box18679_9_gram20_run0 := by decide +kernel

private theorem box18679_9_gram20_run : box18679_9_gram19_left.bind (run row18679Orientation.signs 22 0x93626342423163214280213082b992b8b29882b6b2939263634242316321824032402130b384638440313240) = box18679_9_gram20_run0 :=
  box18679_9_gram20_run0_eq

def box18679_9_gram20 : Tree 12 := .close 22 0x93626342423163214280213082b992b8b29882b6b2939263634242316321824032402130b384638440313240
private theorem box18679_9_gram20_checked : box18679_9_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram20_run (by decide +kernel)

private def box18679_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram19_right.bind (run row18679Orientation.signs 9 0xb29882b6b296926492638243864263424231))).map Grid.toRows)
private def box18679_9_gram21_run0 : Option (Grid 12) := box18679_9_gram21_run0Rows.map Grid.ofRows
private theorem box18679_9_gram21_run0_eq : (box18679_9_gram19_right.bind (run row18679Orientation.signs 9 0xb29882b6b296926492638243864263424231)) = box18679_9_gram21_run0 := by decide +kernel

private theorem box18679_9_gram21_run : box18679_9_gram19_right.bind (run row18679Orientation.signs 9 0xb29882b6b296926492638243864263424231) = box18679_9_gram21_run0 :=
  box18679_9_gram21_run0_eq

def box18679_9_gram21 : Tree 12 := .close 9 0xb29882b6b296926492638243864263424231
private theorem box18679_9_gram21_checked : box18679_9_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram21_run (by decide +kernel)

def box18679_9_gram19 : Tree 12 := .split 2 0x63848642 3 4 (107121370717840) box18679_9_gram20 box18679_9_gram21
private theorem box18679_9_gram19_checked : box18679_9_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram19_run box18679_9_gram19_left_eq box18679_9_gram19_right_eq box18679_9_gram20_checked box18679_9_gram21_checked

private def box18679_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram18_right.bind (run row18679Orientation.signs 21 0x321032962196638492638692639292b8b29882b6b293926386426342324082b6638491747493b2938642))).map Grid.toRows)
private def box18679_9_gram22_run0 : Option (Grid 12) := box18679_9_gram22_run0Rows.map Grid.ofRows
private theorem box18679_9_gram22_run0_eq : (box18679_9_gram18_right.bind (run row18679Orientation.signs 21 0x321032962196638492638692639292b8b29882b6b293926386426342324082b6638491747493b2938642)) = box18679_9_gram22_run0 := by decide +kernel

private theorem box18679_9_gram22_run : box18679_9_gram18_right.bind (run row18679Orientation.signs 21 0x321032962196638492638692639292b8b29882b6b293926386426342324082b6638491747493b2938642) = box18679_9_gram22_run0 :=
  box18679_9_gram22_run0_eq

def box18679_9_gram22 : Tree 12 := .close 21 0x321032962196638492638692639292b8b29882b6b293926386426342324082b6638491747493b2938642
private theorem box18679_9_gram22_checked : box18679_9_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram22_run (by decide +kernel)

def box18679_9_gram18 : Tree 12 := .split 6 0x928482404231213032404031 3 9 (-92379220116637) box18679_9_gram19 box18679_9_gram22
private theorem box18679_9_gram18_checked : box18679_9_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_9_gram18_run box18679_9_gram18_left_eq box18679_9_gram18_right_eq box18679_9_gram19_checked box18679_9_gram22_checked

def box18679_9_gram12 : Tree 12 := .split 0 0x0 3 4 (87260183285010) box18679_9_gram13 box18679_9_gram18
private theorem box18679_9_gram12_checked : box18679_9_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram12_run box18679_9_gram12_left_eq box18679_9_gram12_right_eq box18679_9_gram13_checked box18679_9_gram18_checked

private def box18679_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram11_right.bind (run row18679Orientation.signs 16 0x312032b9b39821969284917474b392b3b293b932b4328240429692b3b293b398))).map Grid.toRows)
private def box18679_9_gram23_run0 : Option (Grid 12) := box18679_9_gram23_run0Rows.map Grid.ofRows
private theorem box18679_9_gram23_run0_eq : (box18679_9_gram11_right.bind (run row18679Orientation.signs 16 0x312032b9b39821969284917474b392b3b293b932b4328240429692b3b293b398)) = box18679_9_gram23_run0 := by decide +kernel

private theorem box18679_9_gram23_run : box18679_9_gram11_right.bind (run row18679Orientation.signs 16 0x312032b9b39821969284917474b392b3b293b932b4328240429692b3b293b398) = box18679_9_gram23_run0 :=
  box18679_9_gram23_run0_eq

def box18679_9_gram23 : Tree 12 := .close 16 0x312032b9b39821969284917474b392b3b293b932b4328240429692b3b293b398
private theorem box18679_9_gram23_checked : box18679_9_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram23_run (by decide +kernel)

def box18679_9_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-69358615698396) box18679_9_gram12 box18679_9_gram23
private theorem box18679_9_gram11_checked : box18679_9_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_9_gram11_run box18679_9_gram11_left_eq box18679_9_gram11_right_eq box18679_9_gram12_checked box18679_9_gram23_checked

private def box18679_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram10_right.bind (run row18679Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18679_9_gram24_run0 : Option (Grid 12) := box18679_9_gram24_run0Rows.map Grid.ofRows
private theorem box18679_9_gram24_run0_eq : (box18679_9_gram10_right.bind (run row18679Orientation.signs 1 0x4231)) = box18679_9_gram24_run0 := by decide +kernel

private theorem box18679_9_gram24_run : box18679_9_gram10_right.bind (run row18679Orientation.signs 1 0x4231) = box18679_9_gram24_run0 :=
  box18679_9_gram24_run0_eq

private def box18679_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram24_run0 0 0 3 9 (-69358615698396) false).map Grid.toRows)
private def box18679_9_gram24_left : Option (Grid 12) := box18679_9_gram24_leftRows.map Grid.ofRows
private theorem box18679_9_gram24_left_eq : splitChild? row18679Orientation.signs box18679_9_gram24_run0 0 0 3 9 (-69358615698396) false = box18679_9_gram24_left := by decide +kernel

private def box18679_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_9_gram24_run0 0 0 3 9 (-69358615698396) true).map Grid.toRows)
private def box18679_9_gram24_right : Option (Grid 12) := box18679_9_gram24_rightRows.map Grid.ofRows
private theorem box18679_9_gram24_right_eq : splitChild? row18679Orientation.signs box18679_9_gram24_run0 0 0 3 9 (-69358615698396) true = box18679_9_gram24_right := by decide +kernel

private def box18679_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram24_left.bind (run row18679Orientation.signs 9 0x429692649243324142314321213032414398))).map Grid.toRows)
private def box18679_9_gram25_run0 : Option (Grid 12) := box18679_9_gram25_run0Rows.map Grid.ofRows
private theorem box18679_9_gram25_run0_eq : (box18679_9_gram24_left.bind (run row18679Orientation.signs 9 0x429692649243324142314321213032414398)) = box18679_9_gram25_run0 := by decide +kernel

private theorem box18679_9_gram25_run : box18679_9_gram24_left.bind (run row18679Orientation.signs 9 0x429692649243324142314321213032414398) = box18679_9_gram25_run0 :=
  box18679_9_gram25_run0_eq

def box18679_9_gram25 : Tree 12 := .close 9 0x429692649243324142314321213032414398
private theorem box18679_9_gram25_checked : box18679_9_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_9_gram25_run (by decide +kernel)

private def box18679_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_9_gram24_right.bind (run row18679Orientation.signs 12 0x43212130429632b5b59392539532926495b392b3b293b398))).map Grid.toRows)
private def box18679_9_gram26_run0 : Option (Grid 12) := box18679_9_gram26_run0Rows.map Grid.ofRows
private theorem box18679_9_gram26_run0_eq : (box18679_9_gram24_right.bind (run row18679Orientation.signs 12 0x43212130429632b5b59392539532926495b392b3b293b398)) = box18679_9_gram26_run0 := by decide +kernel

private theorem box18679_9_gram26_run : box18679_9_gram24_right.bind (run row18679Orientation.signs 12 0x43212130429632b5b59392539532926495b392b3b293b398) = box18679_9_gram26_run0 :=
  box18679_9_gram26_run0_eq

def box18679_9_gram26 : Tree 12 := .close 12 0x43212130429632b5b59392539532926495b392b3b293b398
private theorem box18679_9_gram26_checked : box18679_9_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_9_gram26_run (by decide +kernel)

def box18679_9_gram24 : Tree 12 := .split 1 0x4231 3 9 (-69358615698396) box18679_9_gram25 box18679_9_gram26
private theorem box18679_9_gram24_checked : box18679_9_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_9_gram24_run box18679_9_gram24_left_eq box18679_9_gram24_right_eq box18679_9_gram25_checked box18679_9_gram26_checked

def box18679_9_gram10 : Tree 12 := .split 17 0x32102153823021303210215321303210215321303210215321303210215321303210 3 4 (126982558150671) box18679_9_gram11 box18679_9_gram24
private theorem box18679_9_gram10_checked : box18679_9_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_9_gram10_run box18679_9_gram10_left_eq box18679_9_gram10_right_eq box18679_9_gram11_checked box18679_9_gram24_checked

def box18679_9_gram0 : Tree 12 := .split 13 0x215321303210215321303210b498215363519531438021303210 3 9 (-115399824534878) box18679_9_gram1 box18679_9_gram10
private theorem box18679_9_gram0_checked : box18679_9_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_9_start = true :=
  Tree.checkToFrom_split_eq box18679_9_gram0_run box18679_9_gram0_left_eq box18679_9_gram0_right_eq box18679_9_gram1_checked box18679_9_gram10_checked

def box18679_9 : CoherenceTree 12 := .box box18679_9_gram0

theorem box18679_9_checked : box18679_9.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18679_9_gram0)
    box18679_9_start_eq box18679_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
