module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram54_left.bind (run row27768Orientation.signs 2 0x82a7a271))).map Grid.toRows)
private def box27768_10_gram55_run0 : Option (Grid 12) := box27768_10_gram55_run0Rows.map Grid.ofRows
private theorem box27768_10_gram55_run0_eq : (box27768_10_gram54_left.bind (run row27768Orientation.signs 2 0x82a7a271)) = box27768_10_gram55_run0 := by decide +kernel

private theorem box27768_10_gram55_run : box27768_10_gram54_left.bind (run row27768Orientation.signs 2 0x82a7a271) = box27768_10_gram55_run0 :=
  box27768_10_gram55_run0_eq

private def box27768_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram55_run0 0 0 0 5 (140631616471862) false).map Grid.toRows)
private def box27768_10_gram55_left : Option (Grid 12) := box27768_10_gram55_leftRows.map Grid.ofRows
private theorem box27768_10_gram55_left_eq : splitChild? row27768Orientation.signs box27768_10_gram55_run0 0 0 0 5 (140631616471862) false = box27768_10_gram55_left := by decide +kernel

private def box27768_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram55_run0 0 0 0 5 (140631616471862) true).map Grid.toRows)
private def box27768_10_gram55_right : Option (Grid 12) := box27768_10_gram55_rightRows.map Grid.ofRows
private theorem box27768_10_gram55_right_eq : splitChild? row27768Orientation.signs box27768_10_gram55_run0 0 0 0 5 (140631616471862) true = box27768_10_gram55_right := by decide +kernel

private def box27768_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram55_left.bind (run row27768Orientation.signs 12 0x4390905373a2764240518431a32143503250915053105210))).map Grid.toRows)
private def box27768_10_gram56_run0 : Option (Grid 12) := box27768_10_gram56_run0Rows.map Grid.ofRows
private theorem box27768_10_gram56_run0_eq : (box27768_10_gram55_left.bind (run row27768Orientation.signs 12 0x4390905373a2764240518431a32143503250915053105210)) = box27768_10_gram56_run0 := by decide +kernel

private theorem box27768_10_gram56_run : box27768_10_gram55_left.bind (run row27768Orientation.signs 12 0x4390905373a2764240518431a32143503250915053105210) = box27768_10_gram56_run0 :=
  box27768_10_gram56_run0_eq

private def box27768_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram56_run0 0 0 1 2 (40591889804869) false).map Grid.toRows)
private def box27768_10_gram56_left : Option (Grid 12) := box27768_10_gram56_leftRows.map Grid.ofRows
private theorem box27768_10_gram56_left_eq : splitChild? row27768Orientation.signs box27768_10_gram56_run0 0 0 1 2 (40591889804869) false = box27768_10_gram56_left := by decide +kernel

private def box27768_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram56_run0 0 0 1 2 (40591889804869) true).map Grid.toRows)
private def box27768_10_gram56_right : Option (Grid 12) := box27768_10_gram56_rightRows.map Grid.ofRows
private theorem box27768_10_gram56_right_eq : splitChild? row27768Orientation.signs box27768_10_gram56_run0 0 0 1 2 (40591889804869) true = box27768_10_gram56_right := by decide +kernel

private def box27768_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram56_left.bind (run row27768Orientation.signs 19 0x82b68640849080216320b2646472615260529832843282a1a271425192318521821052103210))).map Grid.toRows)
private def box27768_10_gram57_run0 : Option (Grid 12) := box27768_10_gram57_run0Rows.map Grid.ofRows
private theorem box27768_10_gram57_run0_eq : (box27768_10_gram56_left.bind (run row27768Orientation.signs 19 0x82b68640849080216320b2646472615260529832843282a1a271425192318521821052103210)) = box27768_10_gram57_run0 := by decide +kernel

private theorem box27768_10_gram57_run : box27768_10_gram56_left.bind (run row27768Orientation.signs 19 0x82b68640849080216320b2646472615260529832843282a1a271425192318521821052103210) = box27768_10_gram57_run0 :=
  box27768_10_gram57_run0_eq

private def box27768_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram57_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27768_10_gram57_left : Option (Grid 12) := box27768_10_gram57_leftRows.map Grid.ofRows
private theorem box27768_10_gram57_left_eq : splitChild? row27768Orientation.signs box27768_10_gram57_run0 0 0 0 5 (129428272864710) false = box27768_10_gram57_left := by decide +kernel

private def box27768_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram57_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27768_10_gram57_right : Option (Grid 12) := box27768_10_gram57_rightRows.map Grid.ofRows
private theorem box27768_10_gram57_right_eq : splitChild? row27768Orientation.signs box27768_10_gram57_run0 0 0 0 5 (129428272864710) true = box27768_10_gram57_right := by decide +kernel

private def box27768_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram57_left.bind (run row27768Orientation.signs 32 0x92b898b682b6b285b5939853925385a2b36282a1a2718621964095406340b3a882b6b285b564715461548593905385a26472a152605298327532425140517521a3217321635092503250954053105210))).map Grid.toRows)
private def box27768_10_gram58_run0 : Option (Grid 12) := box27768_10_gram58_run0Rows.map Grid.ofRows
private theorem box27768_10_gram58_run0_eq : (box27768_10_gram57_left.bind (run row27768Orientation.signs 32 0x92b898b682b6b285b5939853925385a2b36282a1a2718621964095406340b3a882b6b285b564715461548593905385a26472a152605298327532425140517521a3217321635092503250954053105210)) = box27768_10_gram58_run0 := by decide +kernel

private def box27768_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram58_run0.bind (run row27768Orientation.signs 8 0x92b898b682b6b285b5939853925385a2))).map Grid.toRows)
private def box27768_10_gram58_run32 : Option (Grid 12) := box27768_10_gram58_run32Rows.map Grid.ofRows
private theorem box27768_10_gram58_run32_eq : (box27768_10_gram58_run0.bind (run row27768Orientation.signs 8 0x92b898b682b6b285b5939853925385a2)) = box27768_10_gram58_run32 := by decide +kernel

private theorem box27768_10_gram58_run : box27768_10_gram57_left.bind (run row27768Orientation.signs 40 0x92b898b682b6b285b5939853925385a2b36282a1a2718621964095406340b3a882b6b285b564715461548593905385a26472a152605298327532425140517521a3217321635092503250954053105210) = box27768_10_gram58_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0x92b898b682b6b285b5939853925385a2b36282a1a2718621964095406340b3a882b6b285b564715461548593905385a26472a152605298327532425140517521a3217321635092503250954053105210 box27768_10_gram58_run0_eq (box27768_10_gram58_run32_eq)

def box27768_10_gram58 : Tree 12 := .close 40 0x92b898b682b6b285b5939853925385a2b36282a1a2718621964095406340b3a882b6b285b564715461548593905385a26472a152605298327532425140517521a3217321635092503250954053105210
private theorem box27768_10_gram58_checked : box27768_10_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram58_run (by decide +kernel)

private def box27768_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram57_right.bind (run row27768Orientation.signs 32 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593905385a2954082b69053b762b28186409540b1628432b2818490439043506150b3a88593b19390539143b162605298324051a321635043509250325095405310))).map Grid.toRows)
private def box27768_10_gram59_run0 : Option (Grid 12) := box27768_10_gram59_run0Rows.map Grid.ofRows
private theorem box27768_10_gram59_run0_eq : (box27768_10_gram57_right.bind (run row27768Orientation.signs 32 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593905385a2954082b69053b762b28186409540b1628432b2818490439043506150b3a88593b19390539143b162605298324051a321635043509250325095405310)) = box27768_10_gram59_run0 := by decide +kernel

private def box27768_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram59_run0.bind (run row27768Orientation.signs 24 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593))).map Grid.toRows)
private def box27768_10_gram59_run32 : Option (Grid 12) := box27768_10_gram59_run32Rows.map Grid.ofRows
private theorem box27768_10_gram59_run32_eq : (box27768_10_gram59_run0.bind (run row27768Orientation.signs 24 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593)) = box27768_10_gram59_run32 := by decide +kernel

private theorem box27768_10_gram59_run : box27768_10_gram57_right.bind (run row27768Orientation.signs 56 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593905385a2954082b69053b762b28186409540b1628432b2818490439043506150b3a88593b19390539143b162605298324051a321635043509250325095405310) = box27768_10_gram59_run32 :=
  run_from_eq row27768Orientation.signs 32 24 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593905385a2954082b69053b762b28186409540b1628432b2818490439043506150b3a88593b19390539143b162605298324051a321635043509250325095405310 box27768_10_gram59_run0_eq (box27768_10_gram59_run32_eq)

private def box27768_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram59_run32 0 0 1 2 (32498804334559) false).map Grid.toRows)
private def box27768_10_gram59_left : Option (Grid 12) := box27768_10_gram59_leftRows.map Grid.ofRows
private theorem box27768_10_gram59_left_eq : splitChild? row27768Orientation.signs box27768_10_gram59_run32 0 0 1 2 (32498804334559) false = box27768_10_gram59_left := by decide +kernel

private def box27768_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram59_run32 0 0 1 2 (32498804334559) true).map Grid.toRows)
private def box27768_10_gram59_right : Option (Grid 12) := box27768_10_gram59_rightRows.map Grid.ofRows
private theorem box27768_10_gram59_right_eq : splitChild? row27768Orientation.signs box27768_10_gram59_run32 0 0 1 2 (32498804334559) true = box27768_10_gram59_right := by decide +kernel

private def box27768_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram59_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_10_gram60_run0 : Option (Grid 12) := box27768_10_gram60_run0Rows.map Grid.ofRows
private theorem box27768_10_gram60_run0_eq : (box27768_10_gram59_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_10_gram60_run0 := by decide +kernel

private theorem box27768_10_gram60_run : box27768_10_gram59_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_10_gram60_run0 :=
  box27768_10_gram60_run0_eq

def box27768_10_gram60 : Tree 12 := .close 3 0x647242515210
private theorem box27768_10_gram60_checked : box27768_10_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram60_run (by decide +kernel)

private def box27768_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram59_right.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a321732163218021849061508640b3a882b642767154b193a983925364726372b36261526052983275328432813282a1a27142519231862176217521a3217321802152103210))).map Grid.toRows)
private def box27768_10_gram61_run0 : Option (Grid 12) := box27768_10_gram61_run0Rows.map Grid.ofRows
private theorem box27768_10_gram61_run0_eq : (box27768_10_gram59_right.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a321732163218021849061508640b3a882b642767154b193a983925364726372b36261526052983275328432813282a1a27142519231862176217521a3217321802152103210)) = box27768_10_gram61_run0 := by decide +kernel

private def box27768_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram61_run0.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a32173216321))).map Grid.toRows)
private def box27768_10_gram61_run32 : Option (Grid 12) := box27768_10_gram61_run32Rows.map Grid.ofRows
private theorem box27768_10_gram61_run32_eq : (box27768_10_gram61_run0.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a32173216321)) = box27768_10_gram61_run32 := by decide +kernel

private def box27768_10_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram61_run32.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a3217321))).map Grid.toRows)
private def box27768_10_gram61_run64 : Option (Grid 12) := box27768_10_gram61_run64Rows.map Grid.ofRows
private theorem box27768_10_gram61_run64_eq : (box27768_10_gram61_run32.bind (run row27768Orientation.signs 32 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a3217321)) = box27768_10_gram61_run64 := by decide +kernel

private def box27768_10_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram61_run64.bind (run row27768Orientation.signs 16 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490))).map Grid.toRows)
private def box27768_10_gram61_run96 : Option (Grid 12) := box27768_10_gram61_run96Rows.map Grid.ofRows
private theorem box27768_10_gram61_run96_eq : (box27768_10_gram61_run64.bind (run row27768Orientation.signs 16 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490)) = box27768_10_gram61_run96 := by decide +kernel

private theorem box27768_10_gram61_run : box27768_10_gram59_right.bind (run row27768Orientation.signs 112 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a321732163218021849061508640b3a882b642767154b193a983925364726372b36261526052983275328432813282a1a27142519231862176217521a3217321802152103210) = box27768_10_gram61_run96 :=
  run_from_eq row27768Orientation.signs 32 80 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a321732163218021849061508640b3a882b642767154b193a983925364726372b36261526052983275328432813282a1a27142519231862176217521a3217321802152103210 box27768_10_gram61_run0_eq (run_from_eq row27768Orientation.signs 32 48 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a32173216321 box27768_10_gram61_run32_eq (run_from_eq row27768Orientation.signs 32 16 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a3217321 box27768_10_gram61_run64_eq (box27768_10_gram61_run96_eq)))

def box27768_10_gram61 : Tree 12 := .close 112 0xb286b27686b476b48674b764b472763287a182a1b781b281a271732184b0b490634063b9b3a896b797b682b6b764b364b0647154b193b043ba9263726072b362b162a9529742704275328432813287a182a1b781b281a27176217521a321732163218021b490615096408640b3a882b642767154b193ba92b49263726072b362b162b062a952704275328432813287a182a1b281a27176217521a321732163218021849061508640b3a882b642767154b193a983925364726372b36261526052983275328432813282a1a27142519231862176217521a3217321802152103210
private theorem box27768_10_gram61_checked : box27768_10_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram61_run (by decide +kernel)

def box27768_10_gram59 : Tree 12 := .split 56 0x82b6b285915485a2954082b6b2857084b593905385a286409540634082b6b285905385a284904390954082b6b285b593905385a2954082b69053b762b28186409540b1628432b2818490439043506150b3a88593b19390539143b162605298324051a321635043509250325095405310 1 2 (32498804334559) box27768_10_gram60 box27768_10_gram61
private theorem box27768_10_gram59_checked : box27768_10_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram59_run box27768_10_gram59_left_eq box27768_10_gram59_right_eq box27768_10_gram60_checked box27768_10_gram61_checked

def box27768_10_gram57 : Tree 12 := .split 19 0x82b68640849080216320b2646472615260529832843282a1a271425192318521821052103210 0 5 (129428272864710) box27768_10_gram58 box27768_10_gram59
private theorem box27768_10_gram57_checked : box27768_10_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram57_run box27768_10_gram57_left_eq box27768_10_gram57_right_eq box27768_10_gram58_checked box27768_10_gram59_checked

private def box27768_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram56_right.bind (run row27768Orientation.signs 7 0xb264637282a14251732182103210))).map Grid.toRows)
private def box27768_10_gram62_run0 : Option (Grid 12) := box27768_10_gram62_run0Rows.map Grid.ofRows
private theorem box27768_10_gram62_run0_eq : (box27768_10_gram56_right.bind (run row27768Orientation.signs 7 0xb264637282a14251732182103210)) = box27768_10_gram62_run0 := by decide +kernel

private theorem box27768_10_gram62_run : box27768_10_gram56_right.bind (run row27768Orientation.signs 7 0xb264637282a14251732182103210) = box27768_10_gram62_run0 :=
  box27768_10_gram62_run0_eq

private def box27768_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram62_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27768_10_gram62_left : Option (Grid 12) := box27768_10_gram62_leftRows.map Grid.ofRows
private theorem box27768_10_gram62_left_eq : splitChild? row27768Orientation.signs box27768_10_gram62_run0 0 0 0 5 (129428272864710) false = box27768_10_gram62_left := by decide +kernel

private def box27768_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram62_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27768_10_gram62_right : Option (Grid 12) := box27768_10_gram62_rightRows.map Grid.ofRows
private theorem box27768_10_gram62_right_eq : splitChild? row27768Orientation.signs box27768_10_gram62_run0 0 0 0 5 (129428272864710) true = box27768_10_gram62_right := by decide +kernel

private def box27768_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram62_left.bind (run row27768Orientation.signs 8 0x9540b264915442514051954053105210))).map Grid.toRows)
private def box27768_10_gram63_run0 : Option (Grid 12) := box27768_10_gram63_run0Rows.map Grid.ofRows
private theorem box27768_10_gram63_run0_eq : (box27768_10_gram62_left.bind (run row27768Orientation.signs 8 0x9540b264915442514051954053105210)) = box27768_10_gram63_run0 := by decide +kernel

private theorem box27768_10_gram63_run : box27768_10_gram62_left.bind (run row27768Orientation.signs 8 0x9540b264915442514051954053105210) = box27768_10_gram63_run0 :=
  box27768_10_gram63_run0_eq

private def box27768_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram63_run0 0 0 1 2 (48684975275178) false).map Grid.toRows)
private def box27768_10_gram63_left : Option (Grid 12) := box27768_10_gram63_leftRows.map Grid.ofRows
private theorem box27768_10_gram63_left_eq : splitChild? row27768Orientation.signs box27768_10_gram63_run0 0 0 1 2 (48684975275178) false = box27768_10_gram63_left := by decide +kernel

private def box27768_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram63_run0 0 0 1 2 (48684975275178) true).map Grid.toRows)
private def box27768_10_gram63_right : Option (Grid 12) := box27768_10_gram63_rightRows.map Grid.ofRows
private theorem box27768_10_gram63_right_eq : splitChild? row27768Orientation.signs box27768_10_gram63_run0 0 0 1 2 (48684975275178) true = box27768_10_gram63_right := by decide +kernel

private def box27768_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram63_left.bind (run row27768Orientation.signs 32 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b062974287a182a1b281a271862176217521a3217321632180217021b3a87154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210))).map Grid.toRows)
private def box27768_10_gram64_run0 : Option (Grid 12) := box27768_10_gram64_run0Rows.map Grid.ofRows
private theorem box27768_10_gram64_run0_eq : (box27768_10_gram63_left.bind (run row27768Orientation.signs 32 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b062974287a182a1b281a271862176217521a3217321632180217021b3a87154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210)) = box27768_10_gram64_run0 := by decide +kernel

private def box27768_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram64_run0.bind (run row27768Orientation.signs 32 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b0629742))).map Grid.toRows)
private def box27768_10_gram64_run32 : Option (Grid 12) := box27768_10_gram64_run32Rows.map Grid.ofRows
private theorem box27768_10_gram64_run32_eq : (box27768_10_gram64_run0.bind (run row27768Orientation.signs 32 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b0629742)) = box27768_10_gram64_run32 := by decide +kernel

private def box27768_10_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram64_run32.bind (run row27768Orientation.signs 22 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b193))).map Grid.toRows)
private def box27768_10_gram64_run64 : Option (Grid 12) := box27768_10_gram64_run64Rows.map Grid.ofRows
private theorem box27768_10_gram64_run64_eq : (box27768_10_gram64_run32.bind (run row27768Orientation.signs 22 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b193)) = box27768_10_gram64_run64 := by decide +kernel

private theorem box27768_10_gram64_run : box27768_10_gram63_left.bind (run row27768Orientation.signs 86 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b062974287a182a1b281a271862176217521a3217321632180217021b3a87154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210) = box27768_10_gram64_run64 :=
  run_from_eq row27768Orientation.signs 32 54 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b062974287a182a1b281a271862176217521a3217321632180217021b3a87154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210 box27768_10_gram64_run0_eq (run_from_eq row27768Orientation.signs 32 22 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b0629742 box27768_10_gram64_run32_eq (box27768_10_gram64_run64_eq))

def box27768_10_gram64 : Tree 12 := .close 86 0xb06560b4b094b593b563b472b562b362b781b281b490635063b9b3a896b797b682b6ba65b7647154b593b1936072b362b162b06287a182a1b781b281a271a621862176217521a3217021b49063509640b3a882b6b1767154b193b783b083b792b4926072b362b162b062974287a182a1b281a271862176217521a3217321632180217021b3a87154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210
private theorem box27768_10_gram64_checked : box27768_10_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram64_run (by decide +kernel)

private def box27768_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram63_right.bind (run row27768Orientation.signs 25 0x862186b996b898b682b6983282a18671a2717621965096409540b26471549053615260527532425192317321532152103210))).map Grid.toRows)
private def box27768_10_gram65_run0 : Option (Grid 12) := box27768_10_gram65_run0Rows.map Grid.ofRows
private theorem box27768_10_gram65_run0_eq : (box27768_10_gram63_right.bind (run row27768Orientation.signs 25 0x862186b996b898b682b6983282a18671a2717621965096409540b26471549053615260527532425192317321532152103210)) = box27768_10_gram65_run0 := by decide +kernel

private theorem box27768_10_gram65_run : box27768_10_gram63_right.bind (run row27768Orientation.signs 25 0x862186b996b898b682b6983282a18671a2717621965096409540b26471549053615260527532425192317321532152103210) = box27768_10_gram65_run0 :=
  box27768_10_gram65_run0_eq

def box27768_10_gram65 : Tree 12 := .close 25 0x862186b996b898b682b6983282a18671a2717621965096409540b26471549053615260527532425192317321532152103210
private theorem box27768_10_gram65_checked : box27768_10_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram65_run (by decide +kernel)

def box27768_10_gram63 : Tree 12 := .split 8 0x9540b264915442514051954053105210 1 2 (48684975275178) box27768_10_gram64 box27768_10_gram65
private theorem box27768_10_gram63_checked : box27768_10_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram63_run box27768_10_gram63_left_eq box27768_10_gram63_right_eq box27768_10_gram64_checked box27768_10_gram65_checked

private def box27768_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram62_right.bind (run row27768Orientation.signs 13 0x82b6915490538621954090539540905361524051954053105210))).map Grid.toRows)
private def box27768_10_gram66_run0 : Option (Grid 12) := box27768_10_gram66_run0Rows.map Grid.ofRows
private theorem box27768_10_gram66_run0_eq : (box27768_10_gram62_right.bind (run row27768Orientation.signs 13 0x82b6915490538621954090539540905361524051954053105210)) = box27768_10_gram66_run0 := by decide +kernel

private theorem box27768_10_gram66_run : box27768_10_gram62_right.bind (run row27768Orientation.signs 13 0x82b6915490538621954090539540905361524051954053105210) = box27768_10_gram66_run0 :=
  box27768_10_gram66_run0_eq

private def box27768_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram66_run0 0 0 1 2 (48684975275178) false).map Grid.toRows)
private def box27768_10_gram66_left : Option (Grid 12) := box27768_10_gram66_leftRows.map Grid.ofRows
private theorem box27768_10_gram66_left_eq : splitChild? row27768Orientation.signs box27768_10_gram66_run0 0 0 1 2 (48684975275178) false = box27768_10_gram66_left := by decide +kernel

private def box27768_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram66_run0 0 0 1 2 (48684975275178) true).map Grid.toRows)
private def box27768_10_gram66_right : Option (Grid 12) := box27768_10_gram66_rightRows.map Grid.ofRows
private theorem box27768_10_gram66_right_eq : splitChild? row27768Orientation.signs box27768_10_gram66_run0 0 0 1 2 (48684975275178) true = box27768_10_gram66_right := by decide +kernel

private def box27768_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram66_left.bind (run row27768Orientation.signs 23 0x86b996b898b6983282a1a27186219650964082b6b264715461526052753282a1a271425192318621732152103210))).map Grid.toRows)
private def box27768_10_gram67_run0 : Option (Grid 12) := box27768_10_gram67_run0Rows.map Grid.ofRows
private theorem box27768_10_gram67_run0_eq : (box27768_10_gram66_left.bind (run row27768Orientation.signs 23 0x86b996b898b6983282a1a27186219650964082b6b264715461526052753282a1a271425192318621732152103210)) = box27768_10_gram67_run0 := by decide +kernel

private theorem box27768_10_gram67_run : box27768_10_gram66_left.bind (run row27768Orientation.signs 23 0x86b996b898b6983282a1a27186219650964082b6b264715461526052753282a1a271425192318621732152103210) = box27768_10_gram67_run0 :=
  box27768_10_gram67_run0_eq

def box27768_10_gram67 : Tree 12 := .close 23 0x86b996b898b6983282a1a27186219650964082b6b264715461526052753282a1a271425192318621732152103210
private theorem box27768_10_gram67_checked : box27768_10_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram67_run (by decide +kernel)

private def box27768_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram66_right.bind (run row27768Orientation.signs 16 0x63b996b8b39898b6983282a1862163219650964061526052a271923152103210))).map Grid.toRows)
private def box27768_10_gram68_run0 : Option (Grid 12) := box27768_10_gram68_run0Rows.map Grid.ofRows
private theorem box27768_10_gram68_run0_eq : (box27768_10_gram66_right.bind (run row27768Orientation.signs 16 0x63b996b8b39898b6983282a1862163219650964061526052a271923152103210)) = box27768_10_gram68_run0 := by decide +kernel

private theorem box27768_10_gram68_run : box27768_10_gram66_right.bind (run row27768Orientation.signs 16 0x63b996b8b39898b6983282a1862163219650964061526052a271923152103210) = box27768_10_gram68_run0 :=
  box27768_10_gram68_run0_eq

def box27768_10_gram68 : Tree 12 := .close 16 0x63b996b8b39898b6983282a1862163219650964061526052a271923152103210
private theorem box27768_10_gram68_checked : box27768_10_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram68_run (by decide +kernel)

def box27768_10_gram66 : Tree 12 := .split 13 0x82b6915490538621954090539540905361524051954053105210 1 2 (48684975275178) box27768_10_gram67 box27768_10_gram68
private theorem box27768_10_gram66_checked : box27768_10_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram66_run box27768_10_gram66_left_eq box27768_10_gram66_right_eq box27768_10_gram67_checked box27768_10_gram68_checked

def box27768_10_gram62 : Tree 12 := .split 7 0xb264637282a14251732182103210 0 5 (129428272864710) box27768_10_gram63 box27768_10_gram66
private theorem box27768_10_gram62_checked : box27768_10_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram62_run box27768_10_gram62_left_eq box27768_10_gram62_right_eq box27768_10_gram63_checked box27768_10_gram66_checked

def box27768_10_gram56 : Tree 12 := .split 12 0x4390905373a2764240518431a32143503250915053105210 1 2 (40591889804869) box27768_10_gram57 box27768_10_gram62
private theorem box27768_10_gram56_checked : box27768_10_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram56_run box27768_10_gram56_left_eq box27768_10_gram56_right_eq box27768_10_gram57_checked box27768_10_gram62_checked

private def box27768_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram55_right.bind (run row27768Orientation.signs 32 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27768_10_gram69_run0 : Option (Grid 12) := box27768_10_gram69_run0Rows.map Grid.ofRows
private theorem box27768_10_gram69_run0_eq : (box27768_10_gram55_right.bind (run row27768Orientation.signs 32 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310)) = box27768_10_gram69_run0 := by decide +kernel

private def box27768_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram69_run0.bind (run row27768Orientation.signs 32 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094))).map Grid.toRows)
private def box27768_10_gram69_run32 : Option (Grid 12) := box27768_10_gram69_run32Rows.map Grid.ofRows
private theorem box27768_10_gram69_run32_eq : (box27768_10_gram69_run0.bind (run row27768Orientation.signs 32 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094)) = box27768_10_gram69_run32 := by decide +kernel

private def box27768_10_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram69_run32.bind (run row27768Orientation.signs 15 0x941040955093409390539051534153904390954043105094905391434051))).map Grid.toRows)
private def box27768_10_gram69_run64 : Option (Grid 12) := box27768_10_gram69_run64Rows.map Grid.ofRows
private theorem box27768_10_gram69_run64_eq : (box27768_10_gram69_run32.bind (run row27768Orientation.signs 15 0x941040955093409390539051534153904390954043105094905391434051)) = box27768_10_gram69_run64 := by decide +kernel

private theorem box27768_10_gram69_run : box27768_10_gram55_right.bind (run row27768Orientation.signs 79 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310) = box27768_10_gram69_run64 :=
  run_from_eq row27768Orientation.signs 32 47 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310 box27768_10_gram69_run0_eq (run_from_eq row27768Orientation.signs 32 15 0x94104095509340939053905153415390439095404310509490539143405153414031439095405310431050949053405153414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094 box27768_10_gram69_run32_eq (box27768_10_gram69_run64_eq))

def box27768_10_gram69 : Tree 12 := .close 79 0x9410409550934093905390515341539043909540431050949053914340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431090434031439090434390431090534051435095405310
private theorem box27768_10_gram69_checked : box27768_10_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram69_run (by decide +kernel)

def box27768_10_gram55 : Tree 12 := .split 2 0x82a7a271 0 5 (140631616471862) box27768_10_gram56 box27768_10_gram69
theorem box27768_10_gram55_checked : box27768_10_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram55_run box27768_10_gram55_left_eq box27768_10_gram55_right_eq box27768_10_gram56_checked box27768_10_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
