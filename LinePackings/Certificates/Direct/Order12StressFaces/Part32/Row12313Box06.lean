module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12313_6_start : Option (Grid 12) := box12313_6_startRows.map Grid.ofRows
private theorem box12313_6_start_eq : (some (angleStart row12313Pattern row12313Cuts (206004498580110, 206373934487043))) = box12313_6_start := by decide +kernel

private def box12313_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_start.bind (run row12313Orientation.signs 6 0x32102130321021303210a386))).map Grid.toRows)
private def box12313_6_gram0_run0 : Option (Grid 12) := box12313_6_gram0_run0Rows.map Grid.ofRows
private theorem box12313_6_gram0_run0_eq : (box12313_6_start.bind (run row12313Orientation.signs 6 0x32102130321021303210a386)) = box12313_6_gram0_run0 := by decide +kernel

private theorem box12313_6_gram0_run : box12313_6_start.bind (run row12313Orientation.signs 6 0x32102130321021303210a386) = box12313_6_gram0_run0 :=
  box12313_6_gram0_run0_eq

private def box12313_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram0_run0 0 0 6 11 (-113219021286511) false).map Grid.toRows)
private def box12313_6_gram0_left : Option (Grid 12) := box12313_6_gram0_leftRows.map Grid.ofRows
private theorem box12313_6_gram0_left_eq : splitChild? row12313Orientation.signs box12313_6_gram0_run0 0 0 6 11 (-113219021286511) false = box12313_6_gram0_left := by decide +kernel

private def box12313_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram0_run0 0 0 6 11 (-113219021286511) true).map Grid.toRows)
private def box12313_6_gram0_right : Option (Grid 12) := box12313_6_gram0_rightRows.map Grid.ofRows
private theorem box12313_6_gram0_right_eq : splitChild? row12313Orientation.signs box12313_6_gram0_run0 0 0 6 11 (-113219021286511) true = box12313_6_gram0_right := by decide +kernel

private def box12313_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram0_left.bind (run row12313Orientation.signs 16 0x3286829592b6b6828295617363b792b6b682829564ba85b692b682b6b386b976))).map Grid.toRows)
private def box12313_6_gram1_run0 : Option (Grid 12) := box12313_6_gram1_run0Rows.map Grid.ofRows
private theorem box12313_6_gram1_run0_eq : (box12313_6_gram0_left.bind (run row12313Orientation.signs 16 0x3286829592b6b6828295617363b792b6b682829564ba85b692b682b6b386b976)) = box12313_6_gram1_run0 := by decide +kernel

private theorem box12313_6_gram1_run : box12313_6_gram0_left.bind (run row12313Orientation.signs 16 0x3286829592b6b6828295617363b792b6b682829564ba85b692b682b6b386b976) = box12313_6_gram1_run0 :=
  box12313_6_gram1_run0_eq

private def box12313_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram1_run0 0 0 9 11 (-81550258884180) false).map Grid.toRows)
private def box12313_6_gram1_left : Option (Grid 12) := box12313_6_gram1_leftRows.map Grid.ofRows
private theorem box12313_6_gram1_left_eq : splitChild? row12313Orientation.signs box12313_6_gram1_run0 0 0 9 11 (-81550258884180) false = box12313_6_gram1_left := by decide +kernel

private def box12313_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram1_run0 0 0 9 11 (-81550258884180) true).map Grid.toRows)
private def box12313_6_gram1_right : Option (Grid 12) := box12313_6_gram1_rightRows.map Grid.ofRows
private theorem box12313_6_gram1_right_eq : splitChild? row12313Orientation.signs box12313_6_gram1_run0 0 0 9 11 (-81550258884180) true = box12313_6_gram1_right := by decide +kernel

private def box12313_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram1_left.bind (run row12313Orientation.signs 32 0x716551b461a45174a164b183618361b2b4a2b1a281a2a14251422130321074b932b8a197a7b6b9a674a64296b2958295a964659221303210a7b964b9b697b197a7b692b6b6822130))).map Grid.toRows)
private def box12313_6_gram2_run0 : Option (Grid 12) := box12313_6_gram2_run0Rows.map Grid.ofRows
private theorem box12313_6_gram2_run0_eq : (box12313_6_gram1_left.bind (run row12313Orientation.signs 32 0x716551b461a45174a164b183618361b2b4a2b1a281a2a14251422130321074b932b8a197a7b6b9a674a64296b2958295a964659221303210a7b964b9b697b197a7b692b6b6822130)) = box12313_6_gram2_run0 := by decide +kernel

private def box12313_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram2_run0.bind (run row12313Orientation.signs 4 0x716551b461a45174))).map Grid.toRows)
private def box12313_6_gram2_run32 : Option (Grid 12) := box12313_6_gram2_run32Rows.map Grid.ofRows
private theorem box12313_6_gram2_run32_eq : (box12313_6_gram2_run0.bind (run row12313Orientation.signs 4 0x716551b461a45174)) = box12313_6_gram2_run32 := by decide +kernel

private theorem box12313_6_gram2_run : box12313_6_gram1_left.bind (run row12313Orientation.signs 36 0x716551b461a45174a164b183618361b2b4a2b1a281a2a14251422130321074b932b8a197a7b6b9a674a64296b2958295a964659221303210a7b964b9b697b197a7b692b6b6822130) = box12313_6_gram2_run32 :=
  run_from_eq row12313Orientation.signs 32 4 0x716551b461a45174a164b183618361b2b4a2b1a281a2a14251422130321074b932b8a197a7b6b9a674a64296b2958295a964659221303210a7b964b9b697b197a7b692b6b6822130 box12313_6_gram2_run0_eq (box12313_6_gram2_run32_eq)

def box12313_6_gram2 : Tree 12 := .close 36 0x716551b461a45174a164b183618361b2b4a2b1a281a2a14251422130321074b932b8a197a7b6b9a674a64296b2958295a964659221303210a7b964b9b697b197a7b692b6b6822130
private theorem box12313_6_gram2_checked : box12313_6_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram2_run (by decide +kernel)

private def box12313_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram1_right.bind (run row12313Orientation.signs 32 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120321064b932b8a7b692b6b286a0865086a0768295b985b682608251422130321085b965b892b64296328642a58295b985a5b2213085b964b9a7b692b6b286b682))).map Grid.toRows)
private def box12313_6_gram3_run0 : Option (Grid 12) := box12313_6_gram3_run0Rows.map Grid.ofRows
private theorem box12313_6_gram3_run0_eq : (box12313_6_gram1_right.bind (run row12313Orientation.signs 32 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120321064b932b8a7b692b6b286a0865086a0768295b985b682608251422130321085b965b892b64296328642a58295b985a5b2213085b964b9a7b692b6b286b682)) = box12313_6_gram3_run0 := by decide +kernel

private def box12313_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram3_run0.bind (run row12313Orientation.signs 32 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120))).map Grid.toRows)
private def box12313_6_gram3_run32 : Option (Grid 12) := box12313_6_gram3_run32Rows.map Grid.ofRows
private theorem box12313_6_gram3_run32_eq : (box12313_6_gram3_run0.bind (run row12313Orientation.signs 32 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120)) = box12313_6_gram3_run32 := by decide +kernel

private def box12313_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram3_run32.bind (run row12313Orientation.signs 7 0x60316130631061ba63b7b3a6b176))).map Grid.toRows)
private def box12313_6_gram3_run64 : Option (Grid 12) := box12313_6_gram3_run64Rows.map Grid.ofRows
private theorem box12313_6_gram3_run64_eq : (box12313_6_gram3_run32.bind (run row12313Orientation.signs 7 0x60316130631061ba63b7b3a6b176)) = box12313_6_gram3_run64 := by decide +kernel

private theorem box12313_6_gram3_run : box12313_6_gram1_right.bind (run row12313Orientation.signs 71 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120321064b932b8a7b692b6b286a0865086a0768295b985b682608251422130321085b965b892b64296328642a58295b985a5b2213085b964b9a7b692b6b286b682) = box12313_6_gram3_run64 :=
  run_from_eq row12313Orientation.signs 32 39 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120321064b932b8a7b692b6b286a0865086a0768295b985b682608251422130321085b965b892b64296328642a58295b985a5b2213085b964b9a7b692b6b286b682 box12313_6_gram3_run0_eq (run_from_eq row12313Orientation.signs 32 7 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120 box12313_6_gram3_run32_eq (box12313_6_gram3_run64_eq))

def box12313_6_gram3 : Tree 12 := .close 71 0x60316130631061ba63b7b3a6b176a17661a4a142a1324251a3216130213032106082a142514242512130b120a1205120321032b84296a386b2865086a3768295b0826082b0625142425121305120321064b932b8a7b692b6b286a0865086a0768295b985b682608251422130321085b965b892b64296328642a58295b985a5b2213085b964b9a7b692b6b286b682
private theorem box12313_6_gram3_checked : box12313_6_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram3_run (by decide +kernel)

def box12313_6_gram1 : Tree 12 := .split 16 0x3286829592b6b6828295617363b792b6b682829564ba85b692b682b6b386b976 9 11 (-81550258884180) box12313_6_gram2 box12313_6_gram3
private theorem box12313_6_gram1_checked : box12313_6_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram1_run box12313_6_gram1_left_eq box12313_6_gram1_right_eq box12313_6_gram2_checked box12313_6_gram3_checked

private def box12313_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_6_gram4_run0 : Option (Grid 12) := box12313_6_gram4_run0Rows.map Grid.ofRows
private theorem box12313_6_gram4_run0_eq : (box12313_6_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_6_gram4_run0 := by decide +kernel

private theorem box12313_6_gram4_run : box12313_6_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_6_gram4_run0 :=
  box12313_6_gram4_run0_eq

private def box12313_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram4_run0 0 0 9 11 (-113065928756825) false).map Grid.toRows)
private def box12313_6_gram4_left : Option (Grid 12) := box12313_6_gram4_leftRows.map Grid.ofRows
private theorem box12313_6_gram4_left_eq : splitChild? row12313Orientation.signs box12313_6_gram4_run0 0 0 9 11 (-113065928756825) false = box12313_6_gram4_left := by decide +kernel

private def box12313_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram4_run0 0 0 9 11 (-113065928756825) true).map Grid.toRows)
private def box12313_6_gram4_right : Option (Grid 12) := box12313_6_gram4_rightRows.map Grid.ofRows
private theorem box12313_6_gram4_right_eq : splitChild? row12313Orientation.signs box12313_6_gram4_run0 0 0 9 11 (-113065928756825) true = box12313_6_gram4_right := by decide +kernel

private def box12313_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram4_left.bind (run row12313Orientation.signs 24 0xb29592a393b8b97474a664b9b97474a664b9b97474a664b9b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5))).map Grid.toRows)
private def box12313_6_gram5_run0 : Option (Grid 12) := box12313_6_gram5_run0Rows.map Grid.ofRows
private theorem box12313_6_gram5_run0_eq : (box12313_6_gram4_left.bind (run row12313Orientation.signs 24 0xb29592a393b8b97474a664b9b97474a664b9b97474a664b9b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5)) = box12313_6_gram5_run0 := by decide +kernel

private theorem box12313_6_gram5_run : box12313_6_gram4_left.bind (run row12313Orientation.signs 24 0xb29592a393b8b97474a664b9b97474a664b9b97474a664b9b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5) = box12313_6_gram5_run0 :=
  box12313_6_gram5_run0_eq

private def box12313_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram5_run0 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12313_6_gram5_left : Option (Grid 12) := box12313_6_gram5_leftRows.map Grid.ofRows
private theorem box12313_6_gram5_left_eq : splitChild? row12313Orientation.signs box12313_6_gram5_run0 0 0 6 11 (-66641564686245) false = box12313_6_gram5_left := by decide +kernel

private def box12313_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram5_run0 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12313_6_gram5_right : Option (Grid 12) := box12313_6_gram5_rightRows.map Grid.ofRows
private theorem box12313_6_gram5_right_eq : splitChild? row12313Orientation.signs box12313_6_gram5_run0 0 0 6 11 (-66641564686245) true = box12313_6_gram5_right := by decide +kernel

private def box12313_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram5_left.bind (run row12313Orientation.signs 23 0xb98393b2b3a2a392b962a93232412130321043b7b49774a64296b295213064b932a993b8a3b7a9b6a7b692b6b962))).map Grid.toRows)
private def box12313_6_gram6_run0 : Option (Grid 12) := box12313_6_gram6_run0Rows.map Grid.ofRows
private theorem box12313_6_gram6_run0_eq : (box12313_6_gram5_left.bind (run row12313Orientation.signs 23 0xb98393b2b3a2a392b962a93232412130321043b7b49774a64296b295213064b932a993b8a3b7a9b6a7b692b6b962)) = box12313_6_gram6_run0 := by decide +kernel

private theorem box12313_6_gram6_run : box12313_6_gram5_left.bind (run row12313Orientation.signs 23 0xb98393b2b3a2a392b962a93232412130321043b7b49774a64296b295213064b932a993b8a3b7a9b6a7b692b6b962) = box12313_6_gram6_run0 :=
  box12313_6_gram6_run0_eq

def box12313_6_gram6 : Tree 12 := .close 23 0xb98393b2b3a2a392b962a93232412130321043b7b49774a64296b295213064b932a993b8a3b7a9b6a7b692b6b962
private theorem box12313_6_gram6_checked : box12313_6_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram6_run (by decide +kernel)

private def box12313_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram5_right.bind (run row12313Orientation.signs 11 0x312032a8a3b7a7b682b682b5b29592a3a3b7b6a7a7b6))).map Grid.toRows)
private def box12313_6_gram7_run0 : Option (Grid 12) := box12313_6_gram7_run0Rows.map Grid.ofRows
private theorem box12313_6_gram7_run0_eq : (box12313_6_gram5_right.bind (run row12313Orientation.signs 11 0x312032a8a3b7a7b682b682b5b29592a3a3b7b6a7a7b6)) = box12313_6_gram7_run0 := by decide +kernel

private theorem box12313_6_gram7_run : box12313_6_gram5_right.bind (run row12313Orientation.signs 11 0x312032a8a3b7a7b682b682b5b29592a3a3b7b6a7a7b6) = box12313_6_gram7_run0 :=
  box12313_6_gram7_run0_eq

def box12313_6_gram7 : Tree 12 := .close 11 0x312032a8a3b7a7b682b682b5b29592a3a3b7b6a7a7b6
private theorem box12313_6_gram7_checked : box12313_6_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram7_run (by decide +kernel)

def box12313_6_gram5 : Tree 12 := .split 24 0xb29592a393b8b97474a664b9b97474a664b9b97474a664b9b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5 6 11 (-66641564686245) box12313_6_gram6 box12313_6_gram7
private theorem box12313_6_gram5_checked : box12313_6_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram5_run box12313_6_gram5_left_eq box12313_6_gram5_right_eq box12313_6_gram6_checked box12313_6_gram7_checked

private theorem box12313_6_gram8_run : box12313_6_gram4_right.bind (run row12313Orientation.signs 0 0x0) = box12313_6_gram4_right :=
  run_from_zero row12313Orientation.signs 0 box12313_6_gram4_right

private def box12313_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram4_right 0 0 6 11 (-66641564686245) false).map Grid.toRows)
private def box12313_6_gram8_left : Option (Grid 12) := box12313_6_gram8_leftRows.map Grid.ofRows
private theorem box12313_6_gram8_left_eq : splitChild? row12313Orientation.signs box12313_6_gram4_right 0 0 6 11 (-66641564686245) false = box12313_6_gram8_left := by decide +kernel

private def box12313_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram4_right 0 0 6 11 (-66641564686245) true).map Grid.toRows)
private def box12313_6_gram8_right : Option (Grid 12) := box12313_6_gram8_rightRows.map Grid.ofRows
private theorem box12313_6_gram8_right_eq : splitChild? row12313Orientation.signs box12313_6_gram4_right 0 0 6 11 (-66641564686245) true = box12313_6_gram8_right := by decide +kernel

private def box12313_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_6_gram9_run0 : Option (Grid 12) := box12313_6_gram9_run0Rows.map Grid.ofRows
private theorem box12313_6_gram9_run0_eq : (box12313_6_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_6_gram9_run0 := by decide +kernel

private theorem box12313_6_gram9_run : box12313_6_gram8_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_6_gram9_run0 :=
  box12313_6_gram9_run0_eq

private def box12313_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram9_run0 0 0 9 11 (-66565018421402) false).map Grid.toRows)
private def box12313_6_gram9_left : Option (Grid 12) := box12313_6_gram9_leftRows.map Grid.ofRows
private theorem box12313_6_gram9_left_eq : splitChild? row12313Orientation.signs box12313_6_gram9_run0 0 0 9 11 (-66565018421402) false = box12313_6_gram9_left := by decide +kernel

private def box12313_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram9_run0 0 0 9 11 (-66565018421402) true).map Grid.toRows)
private def box12313_6_gram9_right : Option (Grid 12) := box12313_6_gram9_rightRows.map Grid.ofRows
private theorem box12313_6_gram9_right_eq : splitChild? row12313Orientation.signs box12313_6_gram9_run0 0 0 9 11 (-66565018421402) true = box12313_6_gram9_right := by decide +kernel

private theorem box12313_6_gram10_run : box12313_6_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_6_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_6_gram9_left

private def box12313_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram9_left 0 0 6 11 (-89930292986378) false).map Grid.toRows)
private def box12313_6_gram10_left : Option (Grid 12) := box12313_6_gram10_leftRows.map Grid.ofRows
private theorem box12313_6_gram10_left_eq : splitChild? row12313Orientation.signs box12313_6_gram9_left 0 0 6 11 (-89930292986378) false = box12313_6_gram10_left := by decide +kernel

private def box12313_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram9_left 0 0 6 11 (-89930292986378) true).map Grid.toRows)
private def box12313_6_gram10_right : Option (Grid 12) := box12313_6_gram10_rightRows.map Grid.ofRows
private theorem box12313_6_gram10_right_eq : splitChild? row12313Orientation.signs box12313_6_gram9_left 0 0 6 11 (-89930292986378) true = box12313_6_gram10_right := by decide +kernel

private def box12313_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386))).map Grid.toRows)
private def box12313_6_gram11_run0 : Option (Grid 12) := box12313_6_gram11_run0Rows.map Grid.ofRows
private theorem box12313_6_gram11_run0_eq : (box12313_6_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386)) = box12313_6_gram11_run0 := by decide +kernel

private theorem box12313_6_gram11_run : box12313_6_gram10_left.bind (run row12313Orientation.signs 7 0x87a6b29593b8a7b692b682b6b386) = box12313_6_gram11_run0 :=
  box12313_6_gram11_run0_eq

private def box12313_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram11_run0 0 0 9 11 (-89815473589114) false).map Grid.toRows)
private def box12313_6_gram11_left : Option (Grid 12) := box12313_6_gram11_leftRows.map Grid.ofRows
private theorem box12313_6_gram11_left_eq : splitChild? row12313Orientation.signs box12313_6_gram11_run0 0 0 9 11 (-89815473589114) false = box12313_6_gram11_left := by decide +kernel

private def box12313_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram11_run0 0 0 9 11 (-89815473589114) true).map Grid.toRows)
private def box12313_6_gram11_right : Option (Grid 12) := box12313_6_gram11_rightRows.map Grid.ofRows
private theorem box12313_6_gram11_right_eq : splitChild? row12313Orientation.signs box12313_6_gram11_run0 0 0 9 11 (-89815473589114) true = box12313_6_gram11_right := by decide +kernel

private def box12313_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram11_left.bind (run row12313Orientation.signs 22 0x917491b2b1a2b182745121303210b18381a251a2a1425142213032b8a2b674a64296b295829585b964b992b6))).map Grid.toRows)
private def box12313_6_gram12_run0 : Option (Grid 12) := box12313_6_gram12_run0Rows.map Grid.ofRows
private theorem box12313_6_gram12_run0_eq : (box12313_6_gram11_left.bind (run row12313Orientation.signs 22 0x917491b2b1a2b182745121303210b18381a251a2a1425142213032b8a2b674a64296b295829585b964b992b6)) = box12313_6_gram12_run0 := by decide +kernel

private theorem box12313_6_gram12_run : box12313_6_gram11_left.bind (run row12313Orientation.signs 22 0x917491b2b1a2b182745121303210b18381a251a2a1425142213032b8a2b674a64296b295829585b964b992b6) = box12313_6_gram12_run0 :=
  box12313_6_gram12_run0_eq

def box12313_6_gram12 : Tree 12 := .close 22 0x917491b2b1a2b182745121303210b18381a251a2a1425142213032b8a2b674a64296b295829585b964b992b6
private theorem box12313_6_gram12_checked : box12313_6_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram12_run (by decide +kernel)

private def box12313_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram11_right.bind (run row12313Orientation.signs 8 0x4031437553b874a6829585b974b964b9))).map Grid.toRows)
private def box12313_6_gram13_run0 : Option (Grid 12) := box12313_6_gram13_run0Rows.map Grid.ofRows
private theorem box12313_6_gram13_run0_eq : (box12313_6_gram11_right.bind (run row12313Orientation.signs 8 0x4031437553b874a6829585b974b964b9)) = box12313_6_gram13_run0 := by decide +kernel

private theorem box12313_6_gram13_run : box12313_6_gram11_right.bind (run row12313Orientation.signs 8 0x4031437553b874a6829585b974b964b9) = box12313_6_gram13_run0 :=
  box12313_6_gram13_run0_eq

private def box12313_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram13_run0 0 0 6 11 (-101574657136445) false).map Grid.toRows)
private def box12313_6_gram13_left : Option (Grid 12) := box12313_6_gram13_leftRows.map Grid.ofRows
private theorem box12313_6_gram13_left_eq : splitChild? row12313Orientation.signs box12313_6_gram13_run0 0 0 6 11 (-101574657136445) false = box12313_6_gram13_left := by decide +kernel

private def box12313_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram13_run0 0 0 6 11 (-101574657136445) true).map Grid.toRows)
private def box12313_6_gram13_right : Option (Grid 12) := box12313_6_gram13_rightRows.map Grid.ofRows
private theorem box12313_6_gram13_right_eq : splitChild? row12313Orientation.signs box12313_6_gram13_run0 0 0 6 11 (-101574657136445) true = box12313_6_gram13_right := by decide +kernel

private def box12313_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram13_left.bind (run row12313Orientation.signs 25 0x519491745174718381a2a14251422130321032b874a64296a276b2957295213064ba87b964b932b8a7b687b692b682b6b386))).map Grid.toRows)
private def box12313_6_gram14_run0 : Option (Grid 12) := box12313_6_gram14_run0Rows.map Grid.ofRows
private theorem box12313_6_gram14_run0_eq : (box12313_6_gram13_left.bind (run row12313Orientation.signs 25 0x519491745174718381a2a14251422130321032b874a64296a276b2957295213064ba87b964b932b8a7b687b692b682b6b386)) = box12313_6_gram14_run0 := by decide +kernel

private theorem box12313_6_gram14_run : box12313_6_gram13_left.bind (run row12313Orientation.signs 25 0x519491745174718381a2a14251422130321032b874a64296a276b2957295213064ba87b964b932b8a7b687b692b682b6b386) = box12313_6_gram14_run0 :=
  box12313_6_gram14_run0_eq

def box12313_6_gram14 : Tree 12 := .close 25 0x519491745174718381a2a14251422130321032b874a64296a276b2957295213064ba87b964b932b8a7b687b692b682b6b386
private theorem box12313_6_gram14_checked : box12313_6_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram14_run (by decide +kernel)

private def box12313_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a394b1945194917451422130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b640314310))).map Grid.toRows)
private def box12313_6_gram15_run0 : Option (Grid 12) := box12313_6_gram15_run0Rows.map Grid.ofRows
private theorem box12313_6_gram15_run0_eq : (box12313_6_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a394b1945194917451422130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b640314310)) = box12313_6_gram15_run0 := by decide +kernel

private theorem box12313_6_gram15_run : box12313_6_gram13_right.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b197519797a6a394b1945194917451422130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b640314310) = box12313_6_gram15_run0 :=
  box12313_6_gram15_run0_eq

def box12313_6_gram15 : Tree 12 := .close 32 0x54212130321021b932a8b197519797a6a394b1945194917451422130431032a8a3b7a9b6a8b674a6429691a44031431086b9a9b7a197a9b6a7b697b640314310
private theorem box12313_6_gram15_checked : box12313_6_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram15_run (by decide +kernel)

def box12313_6_gram13 : Tree 12 := .split 8 0x4031437553b874a6829585b974b964b9 6 11 (-101574657136445) box12313_6_gram14 box12313_6_gram15
private theorem box12313_6_gram13_checked : box12313_6_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram13_run box12313_6_gram13_left_eq box12313_6_gram13_right_eq box12313_6_gram14_checked box12313_6_gram15_checked

def box12313_6_gram11 : Tree 12 := .split 7 0x87a6b29593b8a7b692b682b6b386 9 11 (-89815473589114) box12313_6_gram12 box12313_6_gram13
private theorem box12313_6_gram11_checked : box12313_6_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram11_run box12313_6_gram11_left_eq box12313_6_gram11_right_eq box12313_6_gram12_checked box12313_6_gram13_checked

private def box12313_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_6_gram16_run0 : Option (Grid 12) := box12313_6_gram16_run0Rows.map Grid.ofRows
private theorem box12313_6_gram16_run0_eq : (box12313_6_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_6_gram16_run0 := by decide +kernel

private theorem box12313_6_gram16_run : box12313_6_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_6_gram16_run0 :=
  box12313_6_gram16_run0_eq

private def box12313_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram16_run0 0 0 9 11 (-89815473589114) false).map Grid.toRows)
private def box12313_6_gram16_left : Option (Grid 12) := box12313_6_gram16_leftRows.map Grid.ofRows
private theorem box12313_6_gram16_left_eq : splitChild? row12313Orientation.signs box12313_6_gram16_run0 0 0 9 11 (-89815473589114) false = box12313_6_gram16_left := by decide +kernel

private def box12313_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram16_run0 0 0 9 11 (-89815473589114) true).map Grid.toRows)
private def box12313_6_gram16_right : Option (Grid 12) := box12313_6_gram16_rightRows.map Grid.ofRows
private theorem box12313_6_gram16_right_eq : splitChild? row12313Orientation.signs box12313_6_gram16_run0 0 0 9 11 (-89815473589114) true = box12313_6_gram16_right := by decide +kernel

private def box12313_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram16_left.bind (run row12313Orientation.signs 18 0xa1422130321021303210213072ba32a8b49774a64296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_6_gram17_run0 : Option (Grid 12) := box12313_6_gram17_run0Rows.map Grid.ofRows
private theorem box12313_6_gram17_run0_eq : (box12313_6_gram16_left.bind (run row12313Orientation.signs 18 0xa1422130321021303210213072ba32a8b49774a64296b295829585b964b9a3b7b39792b6)) = box12313_6_gram17_run0 := by decide +kernel

private theorem box12313_6_gram17_run : box12313_6_gram16_left.bind (run row12313Orientation.signs 18 0xa1422130321021303210213072ba32a8b49774a64296b295829585b964b9a3b7b39792b6) = box12313_6_gram17_run0 :=
  box12313_6_gram17_run0_eq

private def box12313_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram17_run0 0 0 6 11 (-78285928836312) false).map Grid.toRows)
private def box12313_6_gram17_left : Option (Grid 12) := box12313_6_gram17_leftRows.map Grid.ofRows
private theorem box12313_6_gram17_left_eq : splitChild? row12313Orientation.signs box12313_6_gram17_run0 0 0 6 11 (-78285928836312) false = box12313_6_gram17_left := by decide +kernel

private def box12313_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram17_run0 0 0 6 11 (-78285928836312) true).map Grid.toRows)
private def box12313_6_gram17_right : Option (Grid 12) := box12313_6_gram17_rightRows.map Grid.ofRows
private theorem box12313_6_gram17_right_eq : splitChild? row12313Orientation.signs box12313_6_gram17_run0 0 0 6 11 (-78285928836312) true = box12313_6_gram17_right := by decide +kernel

private def box12313_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram17_left.bind (run row12313Orientation.signs 24 0xb1a2b182a14282312130321032a842b6b4a64296a276b295b18381a2a142a321213064b932a8a3b7a7b6a2b692b672b6))).map Grid.toRows)
private def box12313_6_gram18_run0 : Option (Grid 12) := box12313_6_gram18_run0Rows.map Grid.ofRows
private theorem box12313_6_gram18_run0_eq : (box12313_6_gram17_left.bind (run row12313Orientation.signs 24 0xb1a2b182a14282312130321032a842b6b4a64296a276b295b18381a2a142a321213064b932a8a3b7a7b6a2b692b672b6)) = box12313_6_gram18_run0 := by decide +kernel

private theorem box12313_6_gram18_run : box12313_6_gram17_left.bind (run row12313Orientation.signs 24 0xb1a2b182a14282312130321032a842b6b4a64296a276b295b18381a2a142a321213064b932a8a3b7a7b6a2b692b672b6) = box12313_6_gram18_run0 :=
  box12313_6_gram18_run0_eq

def box12313_6_gram18 : Tree 12 := .close 24 0xb1a2b182a14282312130321032a842b6b4a64296a276b295b18381a2a142a321213064b932a8a3b7a7b6a2b692b672b6
private theorem box12313_6_gram18_checked : box12313_6_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram18_run (by decide +kernel)

private def box12313_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram17_right.bind (run row12313Orientation.signs 32 0x6321613021306320321032a8a397a2b62176b295829561a47194718391a281a2a1826082a1426032a321213072ba86b993b832a8a9b7a3b763b7b397a9b6a7b697b687b6a2b692b642b682a361203210))).map Grid.toRows)
private def box12313_6_gram19_run0 : Option (Grid 12) := box12313_6_gram19_run0Rows.map Grid.ofRows
private theorem box12313_6_gram19_run0_eq : (box12313_6_gram17_right.bind (run row12313Orientation.signs 32 0x6321613021306320321032a8a397a2b62176b295829561a47194718391a281a2a1826082a1426032a321213072ba86b993b832a8a9b7a3b763b7b397a9b6a7b697b687b6a2b692b642b682a361203210)) = box12313_6_gram19_run0 := by decide +kernel

private def box12313_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram19_run0.bind (run row12313Orientation.signs 8 0x6321613021306320321032a8a397a2b6))).map Grid.toRows)
private def box12313_6_gram19_run32 : Option (Grid 12) := box12313_6_gram19_run32Rows.map Grid.ofRows
private theorem box12313_6_gram19_run32_eq : (box12313_6_gram19_run0.bind (run row12313Orientation.signs 8 0x6321613021306320321032a8a397a2b6)) = box12313_6_gram19_run32 := by decide +kernel

private theorem box12313_6_gram19_run : box12313_6_gram17_right.bind (run row12313Orientation.signs 40 0x6321613021306320321032a8a397a2b62176b295829561a47194718391a281a2a1826082a1426032a321213072ba86b993b832a8a9b7a3b763b7b397a9b6a7b697b687b6a2b692b642b682a361203210) = box12313_6_gram19_run32 :=
  run_from_eq row12313Orientation.signs 32 8 0x6321613021306320321032a8a397a2b62176b295829561a47194718391a281a2a1826082a1426032a321213072ba86b993b832a8a9b7a3b763b7b397a9b6a7b697b687b6a2b692b642b682a361203210 box12313_6_gram19_run0_eq (box12313_6_gram19_run32_eq)

def box12313_6_gram19 : Tree 12 := .close 40 0x6321613021306320321032a8a397a2b62176b295829561a47194718391a281a2a1826082a1426032a321213072ba86b993b832a8a9b7a3b763b7b397a9b6a7b697b687b6a2b692b642b682a361203210
private theorem box12313_6_gram19_checked : box12313_6_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram19_run (by decide +kernel)

def box12313_6_gram17 : Tree 12 := .split 18 0xa1422130321021303210213072ba32a8b49774a64296b295829585b964b9a3b7b39792b6 6 11 (-78285928836312) box12313_6_gram18 box12313_6_gram19
private theorem box12313_6_gram17_checked : box12313_6_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram17_run box12313_6_gram17_left_eq box12313_6_gram17_right_eq box12313_6_gram18_checked box12313_6_gram19_checked

private def box12313_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6))).map Grid.toRows)
private def box12313_6_gram20_run0 : Option (Grid 12) := box12313_6_gram20_run0Rows.map Grid.ofRows
private theorem box12313_6_gram20_run0_eq : (box12313_6_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6)) = box12313_6_gram20_run0 := by decide +kernel

private theorem box12313_6_gram20_run : box12313_6_gram16_right.bind (run row12313Orientation.signs 5 0x829586b985b9a9b797b6) = box12313_6_gram20_run0 :=
  box12313_6_gram20_run0_eq

private def box12313_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram20_run0 0 0 6 11 (-78285928836312) false).map Grid.toRows)
private def box12313_6_gram20_left : Option (Grid 12) := box12313_6_gram20_leftRows.map Grid.ofRows
private theorem box12313_6_gram20_left_eq : splitChild? row12313Orientation.signs box12313_6_gram20_run0 0 0 6 11 (-78285928836312) false = box12313_6_gram20_left := by decide +kernel

private def box12313_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram20_run0 0 0 6 11 (-78285928836312) true).map Grid.toRows)
private def box12313_6_gram20_right : Option (Grid 12) := box12313_6_gram20_rightRows.map Grid.ofRows
private theorem box12313_6_gram20_right_eq : splitChild? row12313Orientation.signs box12313_6_gram20_run0 0 0 6 11 (-78285928836312) true = box12313_6_gram20_right := by decide +kernel

private def box12313_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram20_left.bind (run row12313Orientation.signs 32 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a2964296b1a491a461a451422130321065b964a965b832a8a197a9b6a8b642968295729591a4213086b964b932a8a9b7a3b7a197a9b6a8b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_6_gram21_run0 : Option (Grid 12) := box12313_6_gram21_run0Rows.map Grid.ofRows
private theorem box12313_6_gram21_run0_eq : (box12313_6_gram20_left.bind (run row12313Orientation.signs 32 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a2964296b1a491a461a451422130321065b964a965b832a8a197a9b6a8b642968295729591a4213086b964b932a8a9b7a3b7a197a9b6a8b6a7b697b692b672b6b386)) = box12313_6_gram21_run0 := by decide +kernel

private def box12313_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram21_run0.bind (run row12313Orientation.signs 20 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a296))).map Grid.toRows)
private def box12313_6_gram21_run32 : Option (Grid 12) := box12313_6_gram21_run32Rows.map Grid.ofRows
private theorem box12313_6_gram21_run32_eq : (box12313_6_gram21_run0.bind (run row12313Orientation.signs 20 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a296)) = box12313_6_gram21_run32 := by decide +kernel

private theorem box12313_6_gram21_run : box12313_6_gram20_left.bind (run row12313Orientation.signs 52 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a2964296b1a491a461a451422130321065b964a965b832a8a197a9b6a8b642968295729591a4213086b964b932a8a9b7a3b7a197a9b6a8b6a7b697b692b672b6b386) = box12313_6_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 20 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a2964296b1a491a461a451422130321065b964a965b832a8a197a9b6a8b642968295729591a4213086b964b932a8a9b7a3b7a197a9b6a8b6a7b697b692b672b6b386 box12313_6_gram21_run0_eq (box12313_6_gram21_run32_eq)

def box12313_6_gram21 : Tree 12 := .close 52 0x2176729571956195917591a451745142927142512130321032a851b7b197a197619797a674a6a2964296b1a491a461a451422130321065b964a965b832a8a197a9b6a8b642968295729591a4213086b964b932a8a9b7a3b7a197a9b6a8b6a7b697b692b672b6b386
private theorem box12313_6_gram21_checked : box12313_6_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram21_run (by decide +kernel)

private def box12313_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram20_right.bind (run row12313Orientation.signs 32 0x21a9a19792b6a296b295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6829572959265213086b965b965b832a8a9b7a3b7a7b697b692b672b6))).map Grid.toRows)
private def box12313_6_gram22_run0 : Option (Grid 12) := box12313_6_gram22_run0Rows.map Grid.ofRows
private theorem box12313_6_gram22_run0_eq : (box12313_6_gram20_right.bind (run row12313Orientation.signs 32 0x21a9a19792b6a296b295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6829572959265213086b965b965b832a8a9b7a3b7a7b697b692b672b6)) = box12313_6_gram22_run0 := by decide +kernel

private def box12313_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram22_run0.bind (run row12313Orientation.signs 14 0x21a9a19792b6a296b295917591a451a4a19491a2a142514292712130))).map Grid.toRows)
private def box12313_6_gram22_run32 : Option (Grid 12) := box12313_6_gram22_run32Rows.map Grid.ofRows
private theorem box12313_6_gram22_run32_eq : (box12313_6_gram22_run0.bind (run row12313Orientation.signs 14 0x21a9a19792b6a296b295917591a451a4a19491a2a142514292712130)) = box12313_6_gram22_run32 := by decide +kernel

private theorem box12313_6_gram22_run : box12313_6_gram20_right.bind (run row12313Orientation.signs 46 0x21a9a19792b6a296b295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6829572959265213086b965b965b832a8a9b7a3b7a7b697b692b672b6) = box12313_6_gram22_run32 :=
  run_from_eq row12313Orientation.signs 32 14 0x21a9a19792b6a296b295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6829572959265213086b965b965b832a8a9b7a3b7a7b697b692b672b6 box12313_6_gram22_run0_eq (box12313_6_gram22_run32_eq)

def box12313_6_gram22 : Tree 12 := .close 46 0x21a9a19792b6a296b295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b6829572959265213086b965b965b832a8a9b7a3b7a7b697b692b672b6
private theorem box12313_6_gram22_checked : box12313_6_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram22_run (by decide +kernel)

def box12313_6_gram20 : Tree 12 := .split 5 0x829586b985b9a9b797b6 6 11 (-78285928836312) box12313_6_gram21 box12313_6_gram22
private theorem box12313_6_gram20_checked : box12313_6_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram20_run box12313_6_gram20_left_eq box12313_6_gram20_right_eq box12313_6_gram21_checked box12313_6_gram22_checked

def box12313_6_gram16 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-89815473589114) box12313_6_gram17 box12313_6_gram20
private theorem box12313_6_gram16_checked : box12313_6_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram16_run box12313_6_gram16_left_eq box12313_6_gram16_right_eq box12313_6_gram17_checked box12313_6_gram20_checked

def box12313_6_gram10 : Tree 12 := .split 0 0x0 6 11 (-89930292986378) box12313_6_gram11 box12313_6_gram16
private theorem box12313_6_gram10_checked : box12313_6_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram10_run box12313_6_gram10_left_eq box12313_6_gram10_right_eq box12313_6_gram11_checked box12313_6_gram16_checked

private def box12313_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram9_right.bind (run row12313Orientation.signs 32 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b985b975b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_6_gram23_run0 : Option (Grid 12) := box12313_6_gram23_run0Rows.map Grid.ofRows
private theorem box12313_6_gram23_run0_eq : (box12313_6_gram9_right.bind (run row12313Orientation.signs 32 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b985b975b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7)) = box12313_6_gram23_run0 := by decide +kernel

private def box12313_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram23_run0.bind (run row12313Orientation.signs 32 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b9))).map Grid.toRows)
private def box12313_6_gram23_run32 : Option (Grid 12) := box12313_6_gram23_run32Rows.map Grid.ofRows
private theorem box12313_6_gram23_run32_eq : (box12313_6_gram23_run0.bind (run row12313Orientation.signs 32 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b9)) = box12313_6_gram23_run32 := by decide +kernel

private def box12313_6_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram23_run32.bind (run row12313Orientation.signs 30 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b9))).map Grid.toRows)
private def box12313_6_gram23_run64 : Option (Grid 12) := box12313_6_gram23_run64Rows.map Grid.ofRows
private theorem box12313_6_gram23_run64_eq : (box12313_6_gram23_run32.bind (run row12313Orientation.signs 30 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b9)) = box12313_6_gram23_run64 := by decide +kernel

private theorem box12313_6_gram23_run : box12313_6_gram9_right.bind (run row12313Orientation.signs 94 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b985b975b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7) = box12313_6_gram23_run64 :=
  run_from_eq row12313Orientation.signs 32 62 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b985b975b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7 box12313_6_gram23_run0_eq (run_from_eq row12313Orientation.signs 32 30 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b9 box12313_6_gram23_run32_eq (box12313_6_gram23_run64_eq))

def box12313_6_gram23 : Tree 12 := .close 94 0x409690a460a440a260829052a0425042403142a06480846043104296a286a08650868295437592656082a042403142a06480431086b975b965b984b965b853b8b387a9b684a674a64296a0868295b9854375926540316480431087b986b985b975b965b984b953b8b38774a6a076b985437584656082403187b986b985b975b965b964b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7
private theorem box12313_6_gram23_checked : box12313_6_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram23_run (by decide +kernel)

def box12313_6_gram9 : Tree 12 := .split 2 0xa7b6b386 9 11 (-66565018421402) box12313_6_gram10 box12313_6_gram23
private theorem box12313_6_gram9_checked : box12313_6_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_6_gram9_run box12313_6_gram9_left_eq box12313_6_gram9_right_eq box12313_6_gram10_checked box12313_6_gram23_checked

private def box12313_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram8_right.bind (run row12313Orientation.signs 17 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_6_gram24_run0 : Option (Grid 12) := box12313_6_gram24_run0Rows.map Grid.ofRows
private theorem box12313_6_gram24_run0_eq : (box12313_6_gram8_right.bind (run row12313Orientation.signs 17 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_6_gram24_run0 := by decide +kernel

private theorem box12313_6_gram24_run : box12313_6_gram8_right.bind (run row12313Orientation.signs 17 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_6_gram24_run0 :=
  box12313_6_gram24_run0_eq

private def box12313_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram24_run0 0 0 9 11 (-66565018421402) false).map Grid.toRows)
private def box12313_6_gram24_left : Option (Grid 12) := box12313_6_gram24_leftRows.map Grid.ofRows
private theorem box12313_6_gram24_left_eq : splitChild? row12313Orientation.signs box12313_6_gram24_run0 0 0 9 11 (-66565018421402) false = box12313_6_gram24_left := by decide +kernel

private def box12313_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_6_gram24_run0 0 0 9 11 (-66565018421402) true).map Grid.toRows)
private def box12313_6_gram24_right : Option (Grid 12) := box12313_6_gram24_rightRows.map Grid.ofRows
private theorem box12313_6_gram24_right_eq : splitChild? row12313Orientation.signs box12313_6_gram24_run0 0 0 9 11 (-66565018421402) true = box12313_6_gram24_right := by decide +kernel

private def box12313_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram24_left.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b3868295729591a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b62130321032a8a3b7b6a7a8b6a7b697b687b692b6b3868295213085b963b7b6a7b387a7b687b692b6))).map Grid.toRows)
private def box12313_6_gram25_run0 : Option (Grid 12) := box12313_6_gram25_run0Rows.map Grid.ofRows
private theorem box12313_6_gram25_run0_eq : (box12313_6_gram24_left.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b3868295729591a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b62130321032a8a3b7b6a7a8b6a7b697b687b692b6b3868295213085b963b7b6a7b387a7b687b692b6)) = box12313_6_gram25_run0 := by decide +kernel

private def box12313_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram25_run0.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b38682957295))).map Grid.toRows)
private def box12313_6_gram25_run32 : Option (Grid 12) := box12313_6_gram25_run32Rows.map Grid.ofRows
private theorem box12313_6_gram25_run32_eq : (box12313_6_gram25_run0.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b38682957295)) = box12313_6_gram25_run32 := by decide +kernel

private def box12313_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram25_run32.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132))).map Grid.toRows)
private def box12313_6_gram25_run64 : Option (Grid 12) := box12313_6_gram25_run64Rows.map Grid.ofRows
private theorem box12313_6_gram25_run64_eq : (box12313_6_gram25_run32.bind (run row12313Orientation.signs 32 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132)) = box12313_6_gram25_run64 := by decide +kernel

private def box12313_6_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram25_run64.bind (run row12313Orientation.signs 1 0x9174))).map Grid.toRows)
private def box12313_6_gram25_run96 : Option (Grid 12) := box12313_6_gram25_run96Rows.map Grid.ofRows
private theorem box12313_6_gram25_run96_eq : (box12313_6_gram25_run64.bind (run row12313Orientation.signs 1 0x9174)) = box12313_6_gram25_run96 := by decide +kernel

private theorem box12313_6_gram25_run : box12313_6_gram24_left.bind (run row12313Orientation.signs 97 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b3868295729591a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b62130321032a8a3b7b6a7a8b6a7b697b687b692b6b3868295213085b963b7b6a7b387a7b687b692b6) = box12313_6_gram25_run96 :=
  run_from_eq row12313Orientation.signs 32 65 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b3868295729591a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b62130321032a8a3b7b6a7a8b6a7b697b687b692b6b3868295213085b963b7b6a7b387a7b687b692b6 box12313_6_gram25_run0_eq (run_from_eq row12313Orientation.signs 32 33 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b38682957295 box12313_6_gram25_run32_eq (run_from_eq row12313Orientation.signs 32 1 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132 box12313_6_gram25_run64_eq (box12313_6_gram25_run96_eq)))

def box12313_6_gram25 : Tree 12 := .close 97 0x9174718391b2b182b16281629271742121306120321032a8a3b7b197a2b692b672b674a64296b386b28674a5b29582957295b1a491a4619482a3a5b260829172a132603292712130321072ba64a932a892b672b6b286b295829591a482a3a13292712130321032a8a9b7a3b763b7b387a9b6a8b6a7b697b687b672b6b3868295729591a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b62130321032a8a3b7b6a7a8b6a7b697b687b692b6b3868295213085b963b7b6a7b387a7b687b692b6
private theorem box12313_6_gram25_checked : box12313_6_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_6_gram25_run (by decide +kernel)

private def box12313_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_6_gram24_right.bind (run row12313Orientation.signs 24 0x219772b697a67296b286b2958295926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98585b9a9b792b5b2a5))).map Grid.toRows)
private def box12313_6_gram26_run0 : Option (Grid 12) := box12313_6_gram26_run0Rows.map Grid.ofRows
private theorem box12313_6_gram26_run0_eq : (box12313_6_gram24_right.bind (run row12313Orientation.signs 24 0x219772b697a67296b286b2958295926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98585b9a9b792b5b2a5)) = box12313_6_gram26_run0 := by decide +kernel

private theorem box12313_6_gram26_run : box12313_6_gram24_right.bind (run row12313Orientation.signs 24 0x219772b697a67296b286b2958295926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98585b9a9b792b5b2a5) = box12313_6_gram26_run0 :=
  box12313_6_gram26_run0_eq

def box12313_6_gram26 : Tree 12 := .close 24 0x219772b697a67296b286b2958295926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98585b9a9b792b5b2a5
private theorem box12313_6_gram26_checked : box12313_6_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_6_gram26_run (by decide +kernel)

def box12313_6_gram24 : Tree 12 := .split 17 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-66565018421402) box12313_6_gram25 box12313_6_gram26
private theorem box12313_6_gram24_checked : box12313_6_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram24_run box12313_6_gram24_left_eq box12313_6_gram24_right_eq box12313_6_gram25_checked box12313_6_gram26_checked

def box12313_6_gram8 : Tree 12 := .split 0 0x0 6 11 (-66641564686245) box12313_6_gram9 box12313_6_gram24
private theorem box12313_6_gram8_checked : box12313_6_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram8_run box12313_6_gram8_left_eq box12313_6_gram8_right_eq box12313_6_gram9_checked box12313_6_gram24_checked

def box12313_6_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113065928756825) box12313_6_gram5 box12313_6_gram8
private theorem box12313_6_gram4_checked : box12313_6_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_6_gram4_run box12313_6_gram4_left_eq box12313_6_gram4_right_eq box12313_6_gram5_checked box12313_6_gram8_checked

def box12313_6_gram0 : Tree 12 := .split 6 0x32102130321021303210a386 6 11 (-113219021286511) box12313_6_gram1 box12313_6_gram4
private theorem box12313_6_gram0_checked : box12313_6_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_6_start = true :=
  Tree.checkToFrom_split_eq box12313_6_gram0_run box12313_6_gram0_left_eq box12313_6_gram0_right_eq box12313_6_gram1_checked box12313_6_gram4_checked

def box12313_6 : CoherenceTree 12 := .box box12313_6_gram0

theorem box12313_6_checked : box12313_6.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12313_6_gram0)
    box12313_6_start_eq box12313_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
