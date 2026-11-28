module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18679_8_start : Option (Grid 12) := box18679_8_startRows.map Grid.ofRows
private theorem box18679_8_start_eq : (some (angleStart row18679Pattern row18679Cuts (206743370393976, 207112806300908))) = box18679_8_start := by decide +kernel

private def box18679_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_start.bind (run row18679Orientation.signs 6 0xb49821536351953143802130))).map Grid.toRows)
private def box18679_8_gram0_run0 : Option (Grid 12) := box18679_8_gram0_run0Rows.map Grid.ofRows
private theorem box18679_8_gram0_run0_eq : (box18679_8_start.bind (run row18679Orientation.signs 6 0xb49821536351953143802130)) = box18679_8_gram0_run0 := by decide +kernel

private theorem box18679_8_gram0_run : box18679_8_start.bind (run row18679Orientation.signs 6 0xb49821536351953143802130) = box18679_8_gram0_run0 :=
  box18679_8_gram0_run0_eq

private def box18679_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram0_run0 0 0 3 9 (-114671920349500) false).map Grid.toRows)
private def box18679_8_gram0_left : Option (Grid 12) := box18679_8_gram0_leftRows.map Grid.ofRows
private theorem box18679_8_gram0_left_eq : splitChild? row18679Orientation.signs box18679_8_gram0_run0 0 0 3 9 (-114671920349500) false = box18679_8_gram0_left := by decide +kernel

private def box18679_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram0_run0 0 0 3 9 (-114671920349500) true).map Grid.toRows)
private def box18679_8_gram0_right : Option (Grid 12) := box18679_8_gram0_rightRows.map Grid.ofRows
private theorem box18679_8_gram0_right_eq : splitChild? row18679Orientation.signs box18679_8_gram0_run0 0 0 3 9 (-114671920349500) true = box18679_8_gram0_right := by decide +kernel

private def box18679_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210))).map Grid.toRows)
private def box18679_8_gram1_run0 : Option (Grid 12) := box18679_8_gram1_run0Rows.map Grid.ofRows
private theorem box18679_8_gram1_run0_eq : (box18679_8_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210)) = box18679_8_gram1_run0 := by decide +kernel

private theorem box18679_8_gram1_run : box18679_8_gram0_left.bind (run row18679Orientation.signs 11 0x82318230213032106397819390832153953121303210) = box18679_8_gram1_run0 :=
  box18679_8_gram1_run0_eq

private def box18679_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram1_run0 0 0 3 9 (-160892363325204) false).map Grid.toRows)
private def box18679_8_gram1_left : Option (Grid 12) := box18679_8_gram1_leftRows.map Grid.ofRows
private theorem box18679_8_gram1_left_eq : splitChild? row18679Orientation.signs box18679_8_gram1_run0 0 0 3 9 (-160892363325204) false = box18679_8_gram1_left := by decide +kernel

private def box18679_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram1_run0 0 0 3 9 (-160892363325204) true).map Grid.toRows)
private def box18679_8_gram1_right : Option (Grid 12) := box18679_8_gram1_rightRows.map Grid.ofRows
private theorem box18679_8_gram1_right_eq : splitChild? row18679Orientation.signs box18679_8_gram1_run0 0 0 3 9 (-160892363325204) true = box18679_8_gram1_right := by decide +kernel

private def box18679_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_8_gram2_run0 : Option (Grid 12) := box18679_8_gram2_run0Rows.map Grid.ofRows
private theorem box18679_8_gram2_run0_eq : (box18679_8_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_8_gram2_run0 := by decide +kernel

private theorem box18679_8_gram2_run : box18679_8_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_8_gram2_run0 :=
  box18679_8_gram2_run0_eq

def box18679_8_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_8_gram2_checked : box18679_8_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram2_run (by decide +kernel)

private theorem box18679_8_gram3_run : box18679_8_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_8_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_8_gram1_right

private def box18679_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram1_right 0 0 3 4 (90347170746042) false).map Grid.toRows)
private def box18679_8_gram3_left : Option (Grid 12) := box18679_8_gram3_leftRows.map Grid.ofRows
private theorem box18679_8_gram3_left_eq : splitChild? row18679Orientation.signs box18679_8_gram1_right 0 0 3 4 (90347170746042) false = box18679_8_gram3_left := by decide +kernel

private def box18679_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram1_right 0 0 3 4 (90347170746042) true).map Grid.toRows)
private def box18679_8_gram3_right : Option (Grid 12) := box18679_8_gram3_rightRows.map Grid.ofRows
private theorem box18679_8_gram3_right_eq : splitChild? row18679Orientation.signs box18679_8_gram1_right 0 0 3 4 (90347170746042) true = box18679_8_gram3_right := by decide +kernel

private def box18679_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram3_left.bind (run row18679Orientation.signs 32 0x60524031502143802130b19882b6b265908482403240b598215380438642953265328541403143808240324082b6b26540314380b598814380438642953265325432913285414031438082403240b1848243814380435432543140313240))).map Grid.toRows)
private def box18679_8_gram4_run0 : Option (Grid 12) := box18679_8_gram4_run0Rows.map Grid.ofRows
private theorem box18679_8_gram4_run0_eq : (box18679_8_gram3_left.bind (run row18679Orientation.signs 32 0x60524031502143802130b19882b6b265908482403240b598215380438642953265328541403143808240324082b6b26540314380b598814380438642953265325432913285414031438082403240b1848243814380435432543140313240)) = box18679_8_gram4_run0 := by decide +kernel

private def box18679_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram4_run0.bind (run row18679Orientation.signs 15 0x60524031502143802130b19882b6b265908482403240b598215380438642))).map Grid.toRows)
private def box18679_8_gram4_run32 : Option (Grid 12) := box18679_8_gram4_run32Rows.map Grid.ofRows
private theorem box18679_8_gram4_run32_eq : (box18679_8_gram4_run0.bind (run row18679Orientation.signs 15 0x60524031502143802130b19882b6b265908482403240b598215380438642)) = box18679_8_gram4_run32 := by decide +kernel

private theorem box18679_8_gram4_run : box18679_8_gram3_left.bind (run row18679Orientation.signs 47 0x60524031502143802130b19882b6b265908482403240b598215380438642953265328541403143808240324082b6b26540314380b598814380438642953265325432913285414031438082403240b1848243814380435432543140313240) = box18679_8_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 15 0x60524031502143802130b19882b6b265908482403240b598215380438642953265328541403143808240324082b6b26540314380b598814380438642953265325432913285414031438082403240b1848243814380435432543140313240 box18679_8_gram4_run0_eq (box18679_8_gram4_run32_eq)

private def box18679_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram4_run32 0 0 3 9 (-137782141837352) false).map Grid.toRows)
private def box18679_8_gram4_left : Option (Grid 12) := box18679_8_gram4_leftRows.map Grid.ofRows
private theorem box18679_8_gram4_left_eq : splitChild? row18679Orientation.signs box18679_8_gram4_run32 0 0 3 9 (-137782141837352) false = box18679_8_gram4_left := by decide +kernel

private def box18679_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram4_run32 0 0 3 9 (-137782141837352) true).map Grid.toRows)
private def box18679_8_gram4_right : Option (Grid 12) := box18679_8_gram4_rightRows.map Grid.ofRows
private theorem box18679_8_gram4_right_eq : splitChild? row18679Orientation.signs box18679_8_gram4_run32 0 0 3 9 (-137782141837352) true = box18679_8_gram4_right := by decide +kernel

private def box18679_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram4_left.bind (run row18679Orientation.signs 32 0xb042b2919261403142b0b290b980b4804380928042809130982092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b198608476938193709391839083925386426391953190319130))).map Grid.toRows)
private def box18679_8_gram5_run0 : Option (Grid 12) := box18679_8_gram5_run0Rows.map Grid.ofRows
private theorem box18679_8_gram5_run0_eq : (box18679_8_gram4_left.bind (run row18679Orientation.signs 32 0xb042b2919261403142b0b290b980b4804380928042809130982092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b198608476938193709391839083925386426391953190319130)) = box18679_8_gram5_run0 := by decide +kernel

private def box18679_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram5_run0.bind (run row18679Orientation.signs 11 0xb042b2919261403142b0b290b980b480438092804280))).map Grid.toRows)
private def box18679_8_gram5_run32 : Option (Grid 12) := box18679_8_gram5_run32Rows.map Grid.ofRows
private theorem box18679_8_gram5_run32_eq : (box18679_8_gram5_run0.bind (run row18679Orientation.signs 11 0xb042b2919261403142b0b290b980b480438092804280)) = box18679_8_gram5_run32 := by decide +kernel

private theorem box18679_8_gram5_run : box18679_8_gram4_left.bind (run row18679Orientation.signs 43 0xb042b2919261403142b0b290b980b4804380928042809130982092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b198608476938193709391839083925386426391953190319130) = box18679_8_gram5_run32 :=
  run_from_eq row18679Orientation.signs 32 11 0xb042b2919261403142b0b290b980b4804380928042809130982092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b198608476938193709391839083925386426391953190319130 box18679_8_gram5_run0_eq (box18679_8_gram5_run32_eq)

def box18679_8_gram5 : Tree 12 := .close 43 0xb042b2919261403142b0b290b980b4804380928042809130982092b890b8b198b09882b621b692767293b06286917691b291b0619031803172309130b198608476938193709391839083925386426391953190319130
private theorem box18679_8_gram5_checked : box18679_8_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram5_run (by decide +kernel)

private def box18679_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram4_right.bind (run row18679Orientation.signs 7 0xb0628642b265b061b59860849532))).map Grid.toRows)
private def box18679_8_gram6_run0 : Option (Grid 12) := box18679_8_gram6_run0Rows.map Grid.ofRows
private theorem box18679_8_gram6_run0_eq : (box18679_8_gram4_right.bind (run row18679Orientation.signs 7 0xb0628642b265b061b59860849532)) = box18679_8_gram6_run0 := by decide +kernel

private theorem box18679_8_gram6_run : box18679_8_gram4_right.bind (run row18679Orientation.signs 7 0xb0628642b265b061b59860849532) = box18679_8_gram6_run0 :=
  box18679_8_gram6_run0_eq

private def box18679_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram6_run0 0 0 3 4 (69832773936948) false).map Grid.toRows)
private def box18679_8_gram6_left : Option (Grid 12) := box18679_8_gram6_leftRows.map Grid.ofRows
private theorem box18679_8_gram6_left_eq : splitChild? row18679Orientation.signs box18679_8_gram6_run0 0 0 3 4 (69832773936948) false = box18679_8_gram6_left := by decide +kernel

private def box18679_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram6_run0 0 0 3 4 (69832773936948) true).map Grid.toRows)
private def box18679_8_gram6_right : Option (Grid 12) := box18679_8_gram6_rightRows.map Grid.ofRows
private theorem box18679_8_gram6_right_eq : splitChild? row18679Orientation.signs box18679_8_gram6_run0 0 0 3 4 (69832773936948) true = box18679_8_gram6_right := by decide +kernel

private def box18679_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram6_left.bind (run row18679Orientation.signs 28 0xb084b483b062b3526052b561b261b34150214380324021402130b420b298b198b098b0849084608440839263824391438143804363413240))).map Grid.toRows)
private def box18679_8_gram7_run0 : Option (Grid 12) := box18679_8_gram7_run0Rows.map Grid.ofRows
private theorem box18679_8_gram7_run0_eq : (box18679_8_gram6_left.bind (run row18679Orientation.signs 28 0xb084b483b062b3526052b561b261b34150214380324021402130b420b298b198b098b0849084608440839263824391438143804363413240)) = box18679_8_gram7_run0 := by decide +kernel

private theorem box18679_8_gram7_run : box18679_8_gram6_left.bind (run row18679Orientation.signs 28 0xb084b483b062b3526052b561b261b34150214380324021402130b420b298b198b098b0849084608440839263824391438143804363413240) = box18679_8_gram7_run0 :=
  box18679_8_gram7_run0_eq

def box18679_8_gram7 : Tree 12 := .close 28 0xb084b483b062b3526052b561b261b34150214380324021402130b420b298b198b098b0849084608440839263824391438143804363413240
private theorem box18679_8_gram7_checked : box18679_8_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram7_run (by decide +kernel)

private def box18679_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram6_right.bind (run row18679Orientation.signs 16 0x109391629062213092b8b29882b6b26592846084214386426532824032404031))).map Grid.toRows)
private def box18679_8_gram8_run0 : Option (Grid 12) := box18679_8_gram8_run0Rows.map Grid.ofRows
private theorem box18679_8_gram8_run0_eq : (box18679_8_gram6_right.bind (run row18679Orientation.signs 16 0x109391629062213092b8b29882b6b26592846084214386426532824032404031)) = box18679_8_gram8_run0 := by decide +kernel

private theorem box18679_8_gram8_run : box18679_8_gram6_right.bind (run row18679Orientation.signs 16 0x109391629062213092b8b29882b6b26592846084214386426532824032404031) = box18679_8_gram8_run0 :=
  box18679_8_gram8_run0_eq

def box18679_8_gram8 : Tree 12 := .close 16 0x109391629062213092b8b29882b6b26592846084214386426532824032404031
private theorem box18679_8_gram8_checked : box18679_8_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram8_run (by decide +kernel)

def box18679_8_gram6 : Tree 12 := .split 7 0xb0628642b265b061b59860849532 3 4 (69832773936948) box18679_8_gram7 box18679_8_gram8
private theorem box18679_8_gram6_checked : box18679_8_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_8_gram6_run box18679_8_gram6_left_eq box18679_8_gram6_right_eq box18679_8_gram7_checked box18679_8_gram8_checked

def box18679_8_gram4 : Tree 12 := .split 47 0x60524031502143802130b19882b6b265908482403240b598215380438642953265328541403143808240324082b6b26540314380b598814380438642953265325432913285414031438082403240b1848243814380435432543140313240 3 9 (-137782141837352) box18679_8_gram5 box18679_8_gram6
private theorem box18679_8_gram4_checked : box18679_8_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram4_run box18679_8_gram4_left_eq box18679_8_gram4_right_eq box18679_8_gram5_checked box18679_8_gram6_checked

private def box18679_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram3_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_8_gram9_run0 : Option (Grid 12) := box18679_8_gram9_run0Rows.map Grid.ofRows
private theorem box18679_8_gram9_run0_eq : (box18679_8_gram3_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_8_gram9_run0 := by decide +kernel

private theorem box18679_8_gram9_run : box18679_8_gram3_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_8_gram9_run0 :=
  box18679_8_gram9_run0_eq

def box18679_8_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_8_gram9_checked : box18679_8_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram9_run (by decide +kernel)

def box18679_8_gram3 : Tree 12 := .split 0 0x0 3 4 (90347170746042) box18679_8_gram4 box18679_8_gram9
private theorem box18679_8_gram3_checked : box18679_8_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_8_gram3_run box18679_8_gram3_left_eq box18679_8_gram3_right_eq box18679_8_gram4_checked box18679_8_gram9_checked

def box18679_8_gram1 : Tree 12 := .split 11 0x82318230213032106397819390832153953121303210 3 9 (-160892363325204) box18679_8_gram2 box18679_8_gram3
private theorem box18679_8_gram1_checked : box18679_8_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram1_run box18679_8_gram1_left_eq box18679_8_gram1_right_eq box18679_8_gram2_checked box18679_8_gram3_checked

private def box18679_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_8_gram10_run0 : Option (Grid 12) := box18679_8_gram10_run0Rows.map Grid.ofRows
private theorem box18679_8_gram10_run0_eq : (box18679_8_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210)) = box18679_8_gram10_run0 := by decide +kernel

private theorem box18679_8_gram10_run : box18679_8_gram0_right.bind (run row18679Orientation.signs 18 0x213032102153823021303210215321303210215321303210215321303210215321303210) = box18679_8_gram10_run0 :=
  box18679_8_gram10_run0_eq

private def box18679_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram10_run0 0 0 3 4 (126943906612381) false).map Grid.toRows)
private def box18679_8_gram10_left : Option (Grid 12) := box18679_8_gram10_leftRows.map Grid.ofRows
private theorem box18679_8_gram10_left_eq : splitChild? row18679Orientation.signs box18679_8_gram10_run0 0 0 3 4 (126943906612381) false = box18679_8_gram10_left := by decide +kernel

private def box18679_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram10_run0 0 0 3 4 (126943906612381) true).map Grid.toRows)
private def box18679_8_gram10_right : Option (Grid 12) := box18679_8_gram10_rightRows.map Grid.ofRows
private theorem box18679_8_gram10_right_eq : splitChild? row18679Orientation.signs box18679_8_gram10_run0 0 0 3 4 (126943906612381) true = box18679_8_gram10_right := by decide +kernel

private def box18679_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_8_gram11_run0 : Option (Grid 12) := box18679_8_gram11_run0Rows.map Grid.ofRows
private theorem box18679_8_gram11_run0_eq : (box18679_8_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_8_gram11_run0 := by decide +kernel

private theorem box18679_8_gram11_run : box18679_8_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_8_gram11_run0 :=
  box18679_8_gram11_run0_eq

private def box18679_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram11_run0 0 0 3 9 (-68451477373796) false).map Grid.toRows)
private def box18679_8_gram11_left : Option (Grid 12) := box18679_8_gram11_leftRows.map Grid.ofRows
private theorem box18679_8_gram11_left_eq : splitChild? row18679Orientation.signs box18679_8_gram11_run0 0 0 3 9 (-68451477373796) false = box18679_8_gram11_left := by decide +kernel

private def box18679_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram11_run0 0 0 3 9 (-68451477373796) true).map Grid.toRows)
private def box18679_8_gram11_right : Option (Grid 12) := box18679_8_gram11_rightRows.map Grid.ofRows
private theorem box18679_8_gram11_right_eq : splitChild? row18679Orientation.signs box18679_8_gram11_run0 0 0 3 9 (-68451477373796) true = box18679_8_gram11_right := by decide +kernel

private theorem box18679_8_gram12_run : box18679_8_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_8_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_8_gram11_left

private def box18679_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram11_left 0 0 3 4 (86859456768117) false).map Grid.toRows)
private def box18679_8_gram12_left : Option (Grid 12) := box18679_8_gram12_leftRows.map Grid.ofRows
private theorem box18679_8_gram12_left_eq : splitChild? row18679Orientation.signs box18679_8_gram11_left 0 0 3 4 (86859456768117) false = box18679_8_gram12_left := by decide +kernel

private def box18679_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram11_left 0 0 3 4 (86859456768117) true).map Grid.toRows)
private def box18679_8_gram12_right : Option (Grid 12) := box18679_8_gram12_rightRows.map Grid.ofRows
private theorem box18679_8_gram12_right_eq : splitChild? row18679Orientation.signs box18679_8_gram11_left 0 0 3 4 (86859456768117) true = box18679_8_gram12_right := by decide +kernel

private def box18679_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram12_left.bind (run row18679Orientation.signs 10 0x9174954185414031438081438043634154313240))).map Grid.toRows)
private def box18679_8_gram13_run0 : Option (Grid 12) := box18679_8_gram13_run0Rows.map Grid.ofRows
private theorem box18679_8_gram13_run0_eq : (box18679_8_gram12_left.bind (run row18679Orientation.signs 10 0x9174954185414031438081438043634154313240)) = box18679_8_gram13_run0 := by decide +kernel

private theorem box18679_8_gram13_run : box18679_8_gram12_left.bind (run row18679Orientation.signs 10 0x9174954185414031438081438043634154313240) = box18679_8_gram13_run0 :=
  box18679_8_gram13_run0_eq

private def box18679_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram13_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18679_8_gram13_left : Option (Grid 12) := box18679_8_gram13_leftRows.map Grid.ofRows
private theorem box18679_8_gram13_left_eq : splitChild? row18679Orientation.signs box18679_8_gram13_run0 0 0 3 9 (-91561698861648) false = box18679_8_gram13_left := by decide +kernel

private def box18679_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram13_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18679_8_gram13_right : Option (Grid 12) := box18679_8_gram13_rightRows.map Grid.ofRows
private theorem box18679_8_gram13_right_eq : splitChild? row18679Orientation.signs box18679_8_gram13_run0 0 0 3 9 (-91561698861648) true = box18679_8_gram13_right := by decide +kernel

private theorem box18679_8_gram14_run : box18679_8_gram13_left.bind (run row18679Orientation.signs 0 0x0) = box18679_8_gram13_left :=
  run_from_zero row18679Orientation.signs 0 box18679_8_gram13_left

private def box18679_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram13_left 0 0 3 4 (68676744127263) false).map Grid.toRows)
private def box18679_8_gram14_left : Option (Grid 12) := box18679_8_gram14_leftRows.map Grid.ofRows
private theorem box18679_8_gram14_left_eq : splitChild? row18679Orientation.signs box18679_8_gram13_left 0 0 3 4 (68676744127263) false = box18679_8_gram14_left := by decide +kernel

private def box18679_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram13_left 0 0 3 4 (68676744127263) true).map Grid.toRows)
private def box18679_8_gram14_right : Option (Grid 12) := box18679_8_gram14_rightRows.map Grid.ofRows
private theorem box18679_8_gram14_right_eq : splitChild? row18679Orientation.signs box18679_8_gram13_left 0 0 3 4 (68676744127263) true = box18679_8_gram14_right := by decide +kernel

private def box18679_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram14_left.bind (run row18679Orientation.signs 5 0x32966394924363413240))).map Grid.toRows)
private def box18679_8_gram15_run0 : Option (Grid 12) := box18679_8_gram15_run0Rows.map Grid.ofRows
private theorem box18679_8_gram15_run0_eq : (box18679_8_gram14_left.bind (run row18679Orientation.signs 5 0x32966394924363413240)) = box18679_8_gram15_run0 := by decide +kernel

private theorem box18679_8_gram15_run : box18679_8_gram14_left.bind (run row18679Orientation.signs 5 0x32966394924363413240) = box18679_8_gram15_run0 :=
  box18679_8_gram15_run0_eq

def box18679_8_gram15 : Tree 12 := .close 5 0x32966394924363413240
private theorem box18679_8_gram15_checked : box18679_8_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram15_run (by decide +kernel)

private def box18679_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram14_right.bind (run row18679Orientation.signs 21 0x926363926321213092b8b29882b6b2659263864265326321824032402130b59882432143953240313240))).map Grid.toRows)
private def box18679_8_gram16_run0 : Option (Grid 12) := box18679_8_gram16_run0Rows.map Grid.ofRows
private theorem box18679_8_gram16_run0_eq : (box18679_8_gram14_right.bind (run row18679Orientation.signs 21 0x926363926321213092b8b29882b6b2659263864265326321824032402130b59882432143953240313240)) = box18679_8_gram16_run0 := by decide +kernel

private theorem box18679_8_gram16_run : box18679_8_gram14_right.bind (run row18679Orientation.signs 21 0x926363926321213092b8b29882b6b2659263864265326321824032402130b59882432143953240313240) = box18679_8_gram16_run0 :=
  box18679_8_gram16_run0_eq

def box18679_8_gram16 : Tree 12 := .close 21 0x926363926321213092b8b29882b6b2659263864265326321824032402130b59882432143953240313240
private theorem box18679_8_gram16_checked : box18679_8_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram16_run (by decide +kernel)

def box18679_8_gram14 : Tree 12 := .split 0 0x0 3 4 (68676744127263) box18679_8_gram15 box18679_8_gram16
private theorem box18679_8_gram14_checked : box18679_8_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram14_run box18679_8_gram14_left_eq box18679_8_gram14_right_eq box18679_8_gram15_checked box18679_8_gram16_checked

private def box18679_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram13_right.bind (run row18679Orientation.signs 5 0x31203296219692639243))).map Grid.toRows)
private def box18679_8_gram17_run0 : Option (Grid 12) := box18679_8_gram17_run0Rows.map Grid.ofRows
private theorem box18679_8_gram17_run0_eq : (box18679_8_gram13_right.bind (run row18679Orientation.signs 5 0x31203296219692639243)) = box18679_8_gram17_run0 := by decide +kernel

private theorem box18679_8_gram17_run : box18679_8_gram13_right.bind (run row18679Orientation.signs 5 0x31203296219692639243) = box18679_8_gram17_run0 :=
  box18679_8_gram17_run0_eq

def box18679_8_gram17 : Tree 12 := .close 5 0x31203296219692639243
private theorem box18679_8_gram17_checked : box18679_8_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram17_run (by decide +kernel)

def box18679_8_gram13 : Tree 12 := .split 10 0x9174954185414031438081438043634154313240 3 9 (-91561698861648) box18679_8_gram14 box18679_8_gram17
private theorem box18679_8_gram13_checked : box18679_8_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram13_run box18679_8_gram13_left_eq box18679_8_gram13_right_eq box18679_8_gram14_checked box18679_8_gram17_checked

private def box18679_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram12_right.bind (run row18679Orientation.signs 8 0x82406384864242312130824032404031))).map Grid.toRows)
private def box18679_8_gram18_run0 : Option (Grid 12) := box18679_8_gram18_run0Rows.map Grid.ofRows
private theorem box18679_8_gram18_run0_eq : (box18679_8_gram12_right.bind (run row18679Orientation.signs 8 0x82406384864242312130824032404031)) = box18679_8_gram18_run0 := by decide +kernel

private theorem box18679_8_gram18_run : box18679_8_gram12_right.bind (run row18679Orientation.signs 8 0x82406384864242312130824032404031) = box18679_8_gram18_run0 :=
  box18679_8_gram18_run0_eq

private def box18679_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram18_run0 0 0 3 9 (-91561698861648) false).map Grid.toRows)
private def box18679_8_gram18_left : Option (Grid 12) := box18679_8_gram18_leftRows.map Grid.ofRows
private theorem box18679_8_gram18_left_eq : splitChild? row18679Orientation.signs box18679_8_gram18_run0 0 0 3 9 (-91561698861648) false = box18679_8_gram18_left := by decide +kernel

private def box18679_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram18_run0 0 0 3 9 (-91561698861648) true).map Grid.toRows)
private def box18679_8_gram18_right : Option (Grid 12) := box18679_8_gram18_rightRows.map Grid.ofRows
private theorem box18679_8_gram18_right_eq : splitChild? row18679Orientation.signs box18679_8_gram18_run0 0 0 3 9 (-91561698861648) true = box18679_8_gram18_right := by decide +kernel

private theorem box18679_8_gram19_run : box18679_8_gram18_left.bind (run row18679Orientation.signs 0 0x0) = box18679_8_gram18_left :=
  run_from_zero row18679Orientation.signs 0 box18679_8_gram18_left

private def box18679_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram18_left 0 0 3 4 (106901681690249) false).map Grid.toRows)
private def box18679_8_gram19_left : Option (Grid 12) := box18679_8_gram19_leftRows.map Grid.ofRows
private theorem box18679_8_gram19_left_eq : splitChild? row18679Orientation.signs box18679_8_gram18_left 0 0 3 4 (106901681690249) false = box18679_8_gram19_left := by decide +kernel

private def box18679_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram18_left 0 0 3 4 (106901681690249) true).map Grid.toRows)
private def box18679_8_gram19_right : Option (Grid 12) := box18679_8_gram19_rightRows.map Grid.ofRows
private theorem box18679_8_gram19_right_eq : splitChild? row18679Orientation.signs box18679_8_gram18_left 0 0 3 4 (106901681690249) true = box18679_8_gram19_right := by decide +kernel

private def box18679_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram19_left.bind (run row18679Orientation.signs 18 0x428082b992b8b29882b6b29392638243864263424231632132402130b384638440313240))).map Grid.toRows)
private def box18679_8_gram20_run0 : Option (Grid 12) := box18679_8_gram20_run0Rows.map Grid.ofRows
private theorem box18679_8_gram20_run0_eq : (box18679_8_gram19_left.bind (run row18679Orientation.signs 18 0x428082b992b8b29882b6b29392638243864263424231632132402130b384638440313240)) = box18679_8_gram20_run0 := by decide +kernel

private theorem box18679_8_gram20_run : box18679_8_gram19_left.bind (run row18679Orientation.signs 18 0x428082b992b8b29882b6b29392638243864263424231632132402130b384638440313240) = box18679_8_gram20_run0 :=
  box18679_8_gram20_run0_eq

def box18679_8_gram20 : Tree 12 := .close 18 0x428082b992b8b29882b6b29392638243864263424231632132402130b384638440313240
private theorem box18679_8_gram20_checked : box18679_8_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram20_run (by decide +kernel)

private def box18679_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram19_right.bind (run row18679Orientation.signs 8 0xb29882b6b29692649263824363424231))).map Grid.toRows)
private def box18679_8_gram21_run0 : Option (Grid 12) := box18679_8_gram21_run0Rows.map Grid.ofRows
private theorem box18679_8_gram21_run0_eq : (box18679_8_gram19_right.bind (run row18679Orientation.signs 8 0xb29882b6b29692649263824363424231)) = box18679_8_gram21_run0 := by decide +kernel

private theorem box18679_8_gram21_run : box18679_8_gram19_right.bind (run row18679Orientation.signs 8 0xb29882b6b29692649263824363424231) = box18679_8_gram21_run0 :=
  box18679_8_gram21_run0_eq

def box18679_8_gram21 : Tree 12 := .close 8 0xb29882b6b29692649263824363424231
private theorem box18679_8_gram21_checked : box18679_8_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram21_run (by decide +kernel)

def box18679_8_gram19 : Tree 12 := .split 0 0x0 3 4 (106901681690249) box18679_8_gram20 box18679_8_gram21
private theorem box18679_8_gram19_checked : box18679_8_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram19_run box18679_8_gram19_left_eq box18679_8_gram19_right_eq box18679_8_gram20_checked box18679_8_gram21_checked

private def box18679_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram18_right.bind (run row18679Orientation.signs 11 0x92839263639282b992b8b29882b6b293926386426342))).map Grid.toRows)
private def box18679_8_gram22_run0 : Option (Grid 12) := box18679_8_gram22_run0Rows.map Grid.ofRows
private theorem box18679_8_gram22_run0_eq : (box18679_8_gram18_right.bind (run row18679Orientation.signs 11 0x92839263639282b992b8b29882b6b293926386426342)) = box18679_8_gram22_run0 := by decide +kernel

private theorem box18679_8_gram22_run : box18679_8_gram18_right.bind (run row18679Orientation.signs 11 0x92839263639282b992b8b29882b6b293926386426342) = box18679_8_gram22_run0 :=
  box18679_8_gram22_run0_eq

def box18679_8_gram22 : Tree 12 := .close 11 0x92839263639282b992b8b29882b6b293926386426342
private theorem box18679_8_gram22_checked : box18679_8_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram22_run (by decide +kernel)

def box18679_8_gram18 : Tree 12 := .split 8 0x82406384864242312130824032404031 3 9 (-91561698861648) box18679_8_gram19 box18679_8_gram22
private theorem box18679_8_gram18_checked : box18679_8_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_8_gram18_run box18679_8_gram18_left_eq box18679_8_gram18_right_eq box18679_8_gram19_checked box18679_8_gram22_checked

def box18679_8_gram12 : Tree 12 := .split 0 0x0 3 4 (86859456768117) box18679_8_gram13 box18679_8_gram18
private theorem box18679_8_gram12_checked : box18679_8_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram12_run box18679_8_gram12_left_eq box18679_8_gram12_right_eq box18679_8_gram13_checked box18679_8_gram18_checked

private def box18679_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram11_right.bind (run row18679Orientation.signs 18 0x42b882b6b496869498428642b93282403210429621968294917474b392b3b293b432b398))).map Grid.toRows)
private def box18679_8_gram23_run0 : Option (Grid 12) := box18679_8_gram23_run0Rows.map Grid.ofRows
private theorem box18679_8_gram23_run0_eq : (box18679_8_gram11_right.bind (run row18679Orientation.signs 18 0x42b882b6b496869498428642b93282403210429621968294917474b392b3b293b432b398)) = box18679_8_gram23_run0 := by decide +kernel

private theorem box18679_8_gram23_run : box18679_8_gram11_right.bind (run row18679Orientation.signs 18 0x42b882b6b496869498428642b93282403210429621968294917474b392b3b293b432b398) = box18679_8_gram23_run0 :=
  box18679_8_gram23_run0_eq

def box18679_8_gram23 : Tree 12 := .close 18 0x42b882b6b496869498428642b93282403210429621968294917474b392b3b293b432b398
private theorem box18679_8_gram23_checked : box18679_8_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram23_run (by decide +kernel)

def box18679_8_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-68451477373796) box18679_8_gram12 box18679_8_gram23
private theorem box18679_8_gram11_checked : box18679_8_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_8_gram11_run box18679_8_gram11_left_eq box18679_8_gram11_right_eq box18679_8_gram12_checked box18679_8_gram23_checked

private def box18679_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram10_right.bind (run row18679Orientation.signs 1 0x4231))).map Grid.toRows)
private def box18679_8_gram24_run0 : Option (Grid 12) := box18679_8_gram24_run0Rows.map Grid.ofRows
private theorem box18679_8_gram24_run0_eq : (box18679_8_gram10_right.bind (run row18679Orientation.signs 1 0x4231)) = box18679_8_gram24_run0 := by decide +kernel

private theorem box18679_8_gram24_run : box18679_8_gram10_right.bind (run row18679Orientation.signs 1 0x4231) = box18679_8_gram24_run0 :=
  box18679_8_gram24_run0_eq

private def box18679_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram24_run0 0 0 3 9 (-68451477373796) false).map Grid.toRows)
private def box18679_8_gram24_left : Option (Grid 12) := box18679_8_gram24_leftRows.map Grid.ofRows
private theorem box18679_8_gram24_left_eq : splitChild? row18679Orientation.signs box18679_8_gram24_run0 0 0 3 9 (-68451477373796) false = box18679_8_gram24_left := by decide +kernel

private def box18679_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_8_gram24_run0 0 0 3 9 (-68451477373796) true).map Grid.toRows)
private def box18679_8_gram24_right : Option (Grid 12) := box18679_8_gram24_rightRows.map Grid.ofRows
private theorem box18679_8_gram24_right_eq : splitChild? row18679Orientation.signs box18679_8_gram24_run0 0 0 3 9 (-68451477373796) true = box18679_8_gram24_right := by decide +kernel

private def box18679_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram24_left.bind (run row18679Orientation.signs 4 0x4231213032414398))).map Grid.toRows)
private def box18679_8_gram25_run0 : Option (Grid 12) := box18679_8_gram25_run0Rows.map Grid.ofRows
private theorem box18679_8_gram25_run0_eq : (box18679_8_gram24_left.bind (run row18679Orientation.signs 4 0x4231213032414398)) = box18679_8_gram25_run0 := by decide +kernel

private theorem box18679_8_gram25_run : box18679_8_gram24_left.bind (run row18679Orientation.signs 4 0x4231213032414398) = box18679_8_gram25_run0 :=
  box18679_8_gram25_run0_eq

def box18679_8_gram25 : Tree 12 := .close 4 0x4231213032414398
private theorem box18679_8_gram25_checked : box18679_8_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_8_gram25_run (by decide +kernel)

private def box18679_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_8_gram24_right.bind (run row18679Orientation.signs 17 0x3120219632b59284b593b293829392539532823181949174926495b374b392b3b398))).map Grid.toRows)
private def box18679_8_gram26_run0 : Option (Grid 12) := box18679_8_gram26_run0Rows.map Grid.ofRows
private theorem box18679_8_gram26_run0_eq : (box18679_8_gram24_right.bind (run row18679Orientation.signs 17 0x3120219632b59284b593b293829392539532823181949174926495b374b392b3b398)) = box18679_8_gram26_run0 := by decide +kernel

private theorem box18679_8_gram26_run : box18679_8_gram24_right.bind (run row18679Orientation.signs 17 0x3120219632b59284b593b293829392539532823181949174926495b374b392b3b398) = box18679_8_gram26_run0 :=
  box18679_8_gram26_run0_eq

def box18679_8_gram26 : Tree 12 := .close 17 0x3120219632b59284b593b293829392539532823181949174926495b374b392b3b398
private theorem box18679_8_gram26_checked : box18679_8_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_8_gram26_run (by decide +kernel)

def box18679_8_gram24 : Tree 12 := .split 1 0x4231 3 9 (-68451477373796) box18679_8_gram25 box18679_8_gram26
private theorem box18679_8_gram24_checked : box18679_8_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_8_gram24_run box18679_8_gram24_left_eq box18679_8_gram24_right_eq box18679_8_gram25_checked box18679_8_gram26_checked

def box18679_8_gram10 : Tree 12 := .split 18 0x213032102153823021303210215321303210215321303210215321303210215321303210 3 4 (126943906612381) box18679_8_gram11 box18679_8_gram24
private theorem box18679_8_gram10_checked : box18679_8_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_8_gram10_run box18679_8_gram10_left_eq box18679_8_gram10_right_eq box18679_8_gram11_checked box18679_8_gram24_checked

def box18679_8_gram0 : Tree 12 := .split 6 0xb49821536351953143802130 3 9 (-114671920349500) box18679_8_gram1 box18679_8_gram10
private theorem box18679_8_gram0_checked : box18679_8_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_8_start = true :=
  Tree.checkToFrom_split_eq box18679_8_gram0_run box18679_8_gram0_left_eq box18679_8_gram0_right_eq box18679_8_gram1_checked box18679_8_gram10_checked

def box18679_8 : CoherenceTree 12 := .box box18679_8_gram0

theorem box18679_8_checked : box18679_8.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18679_8_gram0)
    box18679_8_start_eq box18679_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
