module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box29713_8_start : Option (Grid 12) := box29713_8_startRows.map Grid.ofRows
private theorem box29713_8_start_eq : (some (angleStart row29713Pattern row29713Cuts (206743370393976, 207112806300908))) = box29713_8_start := by decide +kernel

private def box29713_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_start.bind (run row29713Orientation.signs 4 0xb0a7a864b891a470))).map Grid.toRows)
private def box29713_8_gram0_run0 : Option (Grid 12) := box29713_8_gram0_run0Rows.map Grid.ofRows
private theorem box29713_8_gram0_run0_eq : (box29713_8_start.bind (run row29713Orientation.signs 4 0xb0a7a864b891a470)) = box29713_8_gram0_run0 := by decide +kernel

private theorem box29713_8_gram0_run : box29713_8_start.bind (run row29713Orientation.signs 4 0xb0a7a864b891a470) = box29713_8_gram0_run0 :=
  box29713_8_gram0_run0_eq

private def box29713_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_run0 0 0 1 10 (115467011413866) false).map Grid.toRows)
private def box29713_8_gram0_left : Option (Grid 12) := box29713_8_gram0_leftRows.map Grid.ofRows
private theorem box29713_8_gram0_left_eq : splitChild? row29713Orientation.signs box29713_8_gram0_run0 0 0 1 10 (115467011413866) false = box29713_8_gram0_left := by decide +kernel

private def box29713_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_run0 0 0 1 10 (115467011413866) true).map Grid.toRows)
private def box29713_8_gram0_right : Option (Grid 12) := box29713_8_gram0_rightRows.map Grid.ofRows
private theorem box29713_8_gram0_right_eq : splitChild? row29713Orientation.signs box29713_8_gram0_run0 0 0 1 10 (115467011413866) true = box29713_8_gram0_right := by decide +kernel

private theorem box29713_8_gram1_run : box29713_8_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram0_left

private def box29713_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_left 0 0 5 10 (-98667638894839) false).map Grid.toRows)
private def box29713_8_gram1_left : Option (Grid 12) := box29713_8_gram1_leftRows.map Grid.ofRows
private theorem box29713_8_gram1_left_eq : splitChild? row29713Orientation.signs box29713_8_gram0_left 0 0 5 10 (-98667638894839) false = box29713_8_gram1_left := by decide +kernel

private def box29713_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_left 0 0 5 10 (-98667638894839) true).map Grid.toRows)
private def box29713_8_gram1_right : Option (Grid 12) := box29713_8_gram1_rightRows.map Grid.ofRows
private theorem box29713_8_gram1_right_eq : splitChild? row29713Orientation.signs box29713_8_gram0_left 0 0 5 10 (-98667638894839) true = box29713_8_gram1_right := by decide +kernel

private theorem box29713_8_gram2_run : box29713_8_gram1_left.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram1_left :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram1_left

private def box29713_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram1_left 0 0 1 10 (71010625505894) false).map Grid.toRows)
private def box29713_8_gram2_left : Option (Grid 12) := box29713_8_gram2_leftRows.map Grid.ofRows
private theorem box29713_8_gram2_left_eq : splitChild? row29713Orientation.signs box29713_8_gram1_left 0 0 1 10 (71010625505894) false = box29713_8_gram2_left := by decide +kernel

private def box29713_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram1_left 0 0 1 10 (71010625505894) true).map Grid.toRows)
private def box29713_8_gram2_right : Option (Grid 12) := box29713_8_gram2_rightRows.map Grid.ofRows
private theorem box29713_8_gram2_right_eq : splitChild? row29713Orientation.signs box29713_8_gram1_left 0 0 1 10 (71010625505894) true = box29713_8_gram2_right := by decide +kernel

private def box29713_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram2_left.bind (run row29713Orientation.signs 20 0x954195baa5b9948696b5b6a596a5958494a1a451a541a93185a695a391a3a193a9b1a8b1a541a831))).map Grid.toRows)
private def box29713_8_gram3_run0 : Option (Grid 12) := box29713_8_gram3_run0Rows.map Grid.ofRows
private theorem box29713_8_gram3_run0_eq : (box29713_8_gram2_left.bind (run row29713Orientation.signs 20 0x954195baa5b9948696b5b6a596a5958494a1a451a541a93185a695a391a3a193a9b1a8b1a541a831)) = box29713_8_gram3_run0 := by decide +kernel

private theorem box29713_8_gram3_run : box29713_8_gram2_left.bind (run row29713Orientation.signs 20 0x954195baa5b9948696b5b6a596a5958494a1a451a541a93185a695a391a3a193a9b1a8b1a541a831) = box29713_8_gram3_run0 :=
  box29713_8_gram3_run0_eq

def box29713_8_gram3 : Tree 12 := .close 20 0x954195baa5b9948696b5b6a596a5958494a1a451a541a93185a695a391a3a193a9b1a8b1a541a831
private theorem box29713_8_gram3_checked : box29713_8_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram3_run (by decide +kernel)

private theorem box29713_8_gram4_run : box29713_8_gram2_right.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram2_right :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram2_right

private def box29713_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram2_right 0 0 1 10 (93238818459880) false).map Grid.toRows)
private def box29713_8_gram4_left : Option (Grid 12) := box29713_8_gram4_leftRows.map Grid.ofRows
private theorem box29713_8_gram4_left_eq : splitChild? row29713Orientation.signs box29713_8_gram2_right 0 0 1 10 (93238818459880) false = box29713_8_gram4_left := by decide +kernel

private def box29713_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram2_right 0 0 1 10 (93238818459880) true).map Grid.toRows)
private def box29713_8_gram4_right : Option (Grid 12) := box29713_8_gram4_rightRows.map Grid.ofRows
private theorem box29713_8_gram4_right_eq : splitChild? row29713Orientation.signs box29713_8_gram2_right 0 0 1 10 (93238818459880) true = box29713_8_gram4_right := by decide +kernel

private def box29713_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram4_left.bind (run row29713Orientation.signs 32 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a69486b07580a4a8747082a8b187b197a190a180a140a19681b8615041a93171a0a47096bab6a561a5a87497a391a3a9b1a8b187b140a1a451a541a931a03171a0))).map Grid.toRows)
private def box29713_8_gram5_run0 : Option (Grid 12) := box29713_8_gram5_run0Rows.map Grid.ofRows
private theorem box29713_8_gram5_run0_eq : (box29713_8_gram4_left.bind (run row29713Orientation.signs 32 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a69486b07580a4a8747082a8b187b197a190a180a140a19681b8615041a93171a0a47096bab6a561a5a87497a391a3a9b1a8b187b140a1a451a541a931a03171a0)) = box29713_8_gram5_run0 := by decide +kernel

private def box29713_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram5_run0.bind (run row29713Orientation.signs 32 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a6))).map Grid.toRows)
private def box29713_8_gram5_run32 : Option (Grid 12) := box29713_8_gram5_run32Rows.map Grid.ofRows
private theorem box29713_8_gram5_run32_eq : (box29713_8_gram5_run0.bind (run row29713Orientation.signs 32 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a6)) = box29713_8_gram5_run32 := by decide +kernel

private def box29713_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram5_run32.bind (run row29713Orientation.signs 21 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154))).map Grid.toRows)
private def box29713_8_gram5_run64 : Option (Grid 12) := box29713_8_gram5_run64Rows.map Grid.ofRows
private theorem box29713_8_gram5_run64_eq : (box29713_8_gram5_run32.bind (run row29713Orientation.signs 21 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154)) = box29713_8_gram5_run64 := by decide +kernel

private theorem box29713_8_gram5_run : box29713_8_gram4_left.bind (run row29713Orientation.signs 85 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a69486b07580a4a8747082a8b187b197a190a180a140a19681b8615041a93171a0a47096bab6a561a5a87497a391a3a9b1a8b187b140a1a451a541a931a03171a0) = box29713_8_gram5_run64 :=
  run_from_eq row29713Orientation.signs 32 53 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a69486b07580a4a8747082a8b187b197a190a180a140a19681b8615041a93171a0a47096bab6a561a5a87497a391a3a9b1a8b187b140a1a451a541a931a03171a0 box29713_8_gram5_run0_eq (run_from_eq row29713Orientation.signs 32 21 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a6 box29713_8_gram5_run32_eq (box29713_8_gram5_run64_eq))

def box29713_8_gram5 : Tree 12 := .close 85 0x549195ba9486a9b596b564b5a953b681b86195415341b4a0a47061b8b0974396948664b59784b8548154708294a143a180a1b891b6819681b4a0a4706198b09785a685949784a8748154708294a180a140a197a0a4708594a874708294a1b0a180a1a47096ba95ba85a69486b07580a4a8747082a8b187b197a190a180a140a19681b8615041a93171a0a47096bab6a561a5a87497a391a3a9b1a8b187b140a1a451a541a931a03171a0
private theorem box29713_8_gram5_checked : box29713_8_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram5_run (by decide +kernel)

private def box29713_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram4_right.bind (run row29713Orientation.signs 7 0xb891b86161b8b186b6a561a5a541))).map Grid.toRows)
private def box29713_8_gram6_run0 : Option (Grid 12) := box29713_8_gram6_run0Rows.map Grid.ofRows
private theorem box29713_8_gram6_run0_eq : (box29713_8_gram4_right.bind (run row29713Orientation.signs 7 0xb891b86161b8b186b6a561a5a541)) = box29713_8_gram6_run0 := by decide +kernel

private theorem box29713_8_gram6_run : box29713_8_gram4_right.bind (run row29713Orientation.signs 7 0xb891b86161b8b186b6a561a5a541) = box29713_8_gram6_run0 :=
  box29713_8_gram6_run0_eq

def box29713_8_gram6 : Tree 12 := .close 7 0xb891b86161b8b186b6a561a5a541
private theorem box29713_8_gram6_checked : box29713_8_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram6_run (by decide +kernel)

def box29713_8_gram4 : Tree 12 := .split 0 0x0 1 10 (93238818459880) box29713_8_gram5 box29713_8_gram6
private theorem box29713_8_gram4_checked : box29713_8_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram4_run box29713_8_gram4_left_eq box29713_8_gram4_right_eq box29713_8_gram5_checked box29713_8_gram6_checked

def box29713_8_gram2 : Tree 12 := .split 0 0x0 1 10 (71010625505894) box29713_8_gram3 box29713_8_gram4
private theorem box29713_8_gram2_checked : box29713_8_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram2_run box29713_8_gram2_left_eq box29713_8_gram2_right_eq box29713_8_gram3_checked box29713_8_gram4_checked

private theorem box29713_8_gram7_run : box29713_8_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram1_right

private def box29713_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram1_right 0 0 1 10 (71010625505894) false).map Grid.toRows)
private def box29713_8_gram7_left : Option (Grid 12) := box29713_8_gram7_leftRows.map Grid.ofRows
private theorem box29713_8_gram7_left_eq : splitChild? row29713Orientation.signs box29713_8_gram1_right 0 0 1 10 (71010625505894) false = box29713_8_gram7_left := by decide +kernel

private def box29713_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram1_right 0 0 1 10 (71010625505894) true).map Grid.toRows)
private def box29713_8_gram7_right : Option (Grid 12) := box29713_8_gram7_rightRows.map Grid.ofRows
private theorem box29713_8_gram7_right_eq : splitChild? row29713Orientation.signs box29713_8_gram1_right 0 0 1 10 (71010625505894) true = box29713_8_gram7_right := by decide +kernel

private def box29713_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram7_left.bind (run row29713Orientation.signs 13 0xa074708287a180a140a1a891a451a931a03171a091a3a193a9b1))).map Grid.toRows)
private def box29713_8_gram8_run0 : Option (Grid 12) := box29713_8_gram8_run0Rows.map Grid.ofRows
private theorem box29713_8_gram8_run0_eq : (box29713_8_gram7_left.bind (run row29713Orientation.signs 13 0xa074708287a180a140a1a891a451a931a03171a091a3a193a9b1)) = box29713_8_gram8_run0 := by decide +kernel

private theorem box29713_8_gram8_run : box29713_8_gram7_left.bind (run row29713Orientation.signs 13 0xa074708287a180a140a1a891a451a931a03171a091a3a193a9b1) = box29713_8_gram8_run0 :=
  box29713_8_gram8_run0_eq

def box29713_8_gram8 : Tree 12 := .close 13 0xa074708287a180a140a1a891a451a931a03171a091a3a193a9b1
private theorem box29713_8_gram8_checked : box29713_8_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram8_run (by decide +kernel)

private def box29713_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram7_right.bind (run row29713Orientation.signs 5 0xa541a47040a1a470a031))).map Grid.toRows)
private def box29713_8_gram9_run0 : Option (Grid 12) := box29713_8_gram9_run0Rows.map Grid.ofRows
private theorem box29713_8_gram9_run0_eq : (box29713_8_gram7_right.bind (run row29713Orientation.signs 5 0xa541a47040a1a470a031)) = box29713_8_gram9_run0 := by decide +kernel

private theorem box29713_8_gram9_run : box29713_8_gram7_right.bind (run row29713Orientation.signs 5 0xa541a47040a1a470a031) = box29713_8_gram9_run0 :=
  box29713_8_gram9_run0_eq

private def box29713_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram9_run0 0 0 5 10 (-62635843841520) false).map Grid.toRows)
private def box29713_8_gram9_left : Option (Grid 12) := box29713_8_gram9_leftRows.map Grid.ofRows
private theorem box29713_8_gram9_left_eq : splitChild? row29713Orientation.signs box29713_8_gram9_run0 0 0 5 10 (-62635843841520) false = box29713_8_gram9_left := by decide +kernel

private def box29713_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram9_run0 0 0 5 10 (-62635843841520) true).map Grid.toRows)
private def box29713_8_gram9_right : Option (Grid 12) := box29713_8_gram9_rightRows.map Grid.ofRows
private theorem box29713_8_gram9_right_eq : splitChild? row29713Orientation.signs box29713_8_gram9_run0 0 0 5 10 (-62635843841520) true = box29713_8_gram9_right := by decide +kernel

private theorem box29713_8_gram10_run : box29713_8_gram9_left.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram9_left :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram9_left

private def box29713_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram9_left 0 0 1 10 (93238818459880) false).map Grid.toRows)
private def box29713_8_gram10_left : Option (Grid 12) := box29713_8_gram10_leftRows.map Grid.ofRows
private theorem box29713_8_gram10_left_eq : splitChild? row29713Orientation.signs box29713_8_gram9_left 0 0 1 10 (93238818459880) false = box29713_8_gram10_left := by decide +kernel

private def box29713_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram9_left 0 0 1 10 (93238818459880) true).map Grid.toRows)
private def box29713_8_gram10_right : Option (Grid 12) := box29713_8_gram10_rightRows.map Grid.ofRows
private theorem box29713_8_gram10_right_eq : splitChild? row29713Orientation.signs box29713_8_gram9_left 0 0 1 10 (93238818459880) true = box29713_8_gram10_right := by decide +kernel

private def box29713_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram10_left.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a47096bab6a5b1a561a5b07581a480a4a874708287b197a180a150a140a1a5415041a93171a0a470a87497a391a3a9b1a8b187b140a1a451a03171a0))).map Grid.toRows)
private def box29713_8_gram11_run0 : Option (Grid 12) := box29713_8_gram11_run0Rows.map Grid.ofRows
private theorem box29713_8_gram11_run0_eq : (box29713_8_gram10_left.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a47096bab6a5b1a561a5b07581a480a4a874708287b197a180a150a140a1a5415041a93171a0a470a87497a391a3a9b1a8b187b140a1a451a03171a0)) = box29713_8_gram11_run0 := by decide +kernel

private def box29713_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram11_run0.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b891))).map Grid.toRows)
private def box29713_8_gram11_run32 : Option (Grid 12) := box29713_8_gram11_run32Rows.map Grid.ofRows
private theorem box29713_8_gram11_run32_eq : (box29713_8_gram11_run0.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b891)) = box29713_8_gram11_run32 := by decide +kernel

private def box29713_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram11_run32.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a5))).map Grid.toRows)
private def box29713_8_gram11_run64 : Option (Grid 12) := box29713_8_gram11_run64Rows.map Grid.ofRows
private theorem box29713_8_gram11_run64_eq : (box29713_8_gram11_run32.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a5)) = box29713_8_gram11_run64 := by decide +kernel

private def box29713_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram11_run64.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5))).map Grid.toRows)
private def box29713_8_gram11_run96 : Option (Grid 12) := box29713_8_gram11_run96Rows.map Grid.ofRows
private theorem box29713_8_gram11_run96_eq : (box29713_8_gram11_run64.bind (run row29713Orientation.signs 32 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5)) = box29713_8_gram11_run96 := by decide +kernel

private def box29713_8_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram11_run96.bind (run row29713Orientation.signs 14 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0))).map Grid.toRows)
private def box29713_8_gram11_run128 : Option (Grid 12) := box29713_8_gram11_run128Rows.map Grid.ofRows
private theorem box29713_8_gram11_run128_eq : (box29713_8_gram11_run96.bind (run row29713Orientation.signs 14 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0)) = box29713_8_gram11_run128 := by decide +kernel

private theorem box29713_8_gram11_run : box29713_8_gram10_left.bind (run row29713Orientation.signs 142 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a47096bab6a5b1a561a5b07581a480a4a874708287b197a180a150a140a1a5415041a93171a0a470a87497a391a3a9b1a8b187b140a1a451a03171a0) = box29713_8_gram11_run128 :=
  run_from_eq row29713Orientation.signs 32 110 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a47096bab6a5b1a561a5b07581a480a4a874708287b197a180a150a140a1a5415041a93171a0a470a87497a391a3a9b1a8b187b140a1a451a03171a0 box29713_8_gram11_run0_eq (run_from_eq row29713Orientation.signs 32 78 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b891 box29713_8_gram11_run32_eq (run_from_eq row29713Orientation.signs 32 46 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a5 box29713_8_gram11_run64_eq (run_from_eq row29713Orientation.signs 32 14 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5 box29713_8_gram11_run96_eq (box29713_8_gram11_run128_eq))))

def box29713_8_gram11 : Tree 12 := .close 142 0xa486a8b586b564b5b6a5b685b48585b4a864b854b891b491a541b4a0a470b09785a6948686b564b5b6a5b0a5b485b16585a450a49784a86481547082a8b194a140a1b891a541a931b7a097a0a47096bab097b8a685a6948664b5b6a5b4a5b1a561a5b0a5b48585a481a480a450a49784a87491a37082a9b1a8b194a1b891a541a9319031b7a097a0b4a0a47096ba61a8b097b8a685a69486b1a5b0a581a480a485949784a87491a350437082a9b1a8b194a143a190a180a140a1b891a541a47096ba95bab8a69486b6a5b1a581a4a8747082a9b1a8b180a140a1b8919681a541a47096bab6a5b1a561a5b07581a480a4a874708287b197a180a150a140a1a5415041a93171a0a470a87497a391a3a9b1a8b187b140a1a451a03171a0
private theorem box29713_8_gram11_checked : box29713_8_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram11_run (by decide +kernel)

private def box29713_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram10_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031))).map Grid.toRows)
private def box29713_8_gram12_run0 : Option (Grid 12) := box29713_8_gram12_run0Rows.map Grid.ofRows
private theorem box29713_8_gram12_run0_eq : (box29713_8_gram10_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031)) = box29713_8_gram12_run0 := by decide +kernel

private theorem box29713_8_gram12_run : box29713_8_gram10_right.bind (run row29713Orientation.signs 6 0x5041a470b0a140a1a931a031) = box29713_8_gram12_run0 :=
  box29713_8_gram12_run0_eq

private def box29713_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram12_run0 0 0 5 10 (-80651741368180) false).map Grid.toRows)
private def box29713_8_gram12_left : Option (Grid 12) := box29713_8_gram12_leftRows.map Grid.ofRows
private theorem box29713_8_gram12_left_eq : splitChild? row29713Orientation.signs box29713_8_gram12_run0 0 0 5 10 (-80651741368180) false = box29713_8_gram12_left := by decide +kernel

private def box29713_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram12_run0 0 0 5 10 (-80651741368180) true).map Grid.toRows)
private def box29713_8_gram12_right : Option (Grid 12) := box29713_8_gram12_rightRows.map Grid.ofRows
private theorem box29713_8_gram12_right_eq : splitChild? row29713Orientation.signs box29713_8_gram12_run0 0 0 5 10 (-80651741368180) true = box29713_8_gram12_right := by decide +kernel

private def box29713_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram12_left.bind (run row29713Orientation.signs 9 0x76a5b3a5b36596b1b86196ba76b5b6a561a5))).map Grid.toRows)
private def box29713_8_gram13_run0 : Option (Grid 12) := box29713_8_gram13_run0Rows.map Grid.ofRows
private theorem box29713_8_gram13_run0_eq : (box29713_8_gram12_left.bind (run row29713Orientation.signs 9 0x76a5b3a5b36596b1b86196ba76b5b6a561a5)) = box29713_8_gram13_run0 := by decide +kernel

private theorem box29713_8_gram13_run : box29713_8_gram12_left.bind (run row29713Orientation.signs 9 0x76a5b3a5b36596b1b86196ba76b5b6a561a5) = box29713_8_gram13_run0 :=
  box29713_8_gram13_run0_eq

private def box29713_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram13_run0 0 0 1 10 (104352914936873) false).map Grid.toRows)
private def box29713_8_gram13_left : Option (Grid 12) := box29713_8_gram13_leftRows.map Grid.ofRows
private theorem box29713_8_gram13_left_eq : splitChild? row29713Orientation.signs box29713_8_gram13_run0 0 0 1 10 (104352914936873) false = box29713_8_gram13_left := by decide +kernel

private def box29713_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram13_run0 0 0 1 10 (104352914936873) true).map Grid.toRows)
private def box29713_8_gram13_right : Option (Grid 12) := box29713_8_gram13_rightRows.map Grid.ofRows
private theorem box29713_8_gram13_right_eq : splitChild? row29713Orientation.signs box29713_8_gram13_run0 0 0 1 10 (104352914936873) true = box29713_8_gram13_right := by decide +kernel

private def box29713_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram13_left.bind (run row29713Orientation.signs 32 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0b4a071a0a47060bab0a5817483646093708287a143a1b0a190a180a150a19681504171a0a47063ba80a4a874b0a38672a9b1a8b187b1b3a140a1a931a03171a0))).map Grid.toRows)
private def box29713_8_gram14_run0 : Option (Grid 12) := box29713_8_gram14_run0Rows.map Grid.ofRows
private theorem box29713_8_gram14_run0_eq : (box29713_8_gram13_left.bind (run row29713Orientation.signs 32 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0b4a071a0a47060bab0a5817483646093708287a143a1b0a190a180a150a19681504171a0a47063ba80a4a874b0a38672a9b1a8b187b1b3a140a1a931a03171a0)) = box29713_8_gram14_run0 := by decide +kernel

private def box29713_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram14_run0.bind (run row29713Orientation.signs 32 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0))).map Grid.toRows)
private def box29713_8_gram14_run32 : Option (Grid 12) := box29713_8_gram14_run32Rows.map Grid.ofRows
private theorem box29713_8_gram14_run32_eq : (box29713_8_gram14_run0.bind (run row29713Orientation.signs 32 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0)) = box29713_8_gram14_run32 := by decide +kernel

private def box29713_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram14_run32.bind (run row29713Orientation.signs 18 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a6839643969486))).map Grid.toRows)
private def box29713_8_gram14_run64 : Option (Grid 12) := box29713_8_gram14_run64Rows.map Grid.ofRows
private theorem box29713_8_gram14_run64_eq : (box29713_8_gram14_run32.bind (run row29713Orientation.signs 18 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a6839643969486)) = box29713_8_gram14_run64 := by decide +kernel

private theorem box29713_8_gram14_run : box29713_8_gram13_left.bind (run row29713Orientation.signs 82 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0b4a071a0a47060bab0a5817483646093708287a143a1b0a190a180a150a19681504171a0a47063ba80a4a874b0a38672a9b1a8b187b1b3a140a1a931a03171a0) = box29713_8_gram14_run64 :=
  run_from_eq row29713Orientation.signs 32 50 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0b4a071a0a47060bab0a5817483646093708287a143a1b0a190a180a150a19681504171a0a47063ba80a4a874b0a38672a9b1a8b187b1b3a140a1a931a03171a0 box29713_8_gram14_run0_eq (run_from_eq row29713Orientation.signs 32 18 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0 box29713_8_gram14_run32_eq (box29713_8_gram14_run64_eq))

def box29713_8_gram14 : Tree 12 := .close 82 0x8063864360436082806286b180a1b891b681a83163ba83b961b8b398b8a683964396948686b564b5b18596848174a8648364946385436043a8b187b143a1b8919681b7a0b4a071a0a47085a6839664b585b4a87481747062a8b187b1b8919681b861b7a0b4a071a0a47060bab0a5817483646093708287a143a1b0a190a180a150a19681504171a0a47063ba80a4a874b0a38672a9b1a8b187b1b3a140a1a931a03171a0
private theorem box29713_8_gram14_checked : box29713_8_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram14_run (by decide +kernel)

private def box29713_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram13_right.bind (run row29713Orientation.signs 32 0x1063608286b180a1b8918051a83160ba83b961b885a6b186b0a58174854387a1b0a1b891b861a83183b9b065a87481748563604387b143a1b861504171a0a47061a5867287b1b3a150a140a1a03171a0))).map Grid.toRows)
private def box29713_8_gram15_run0 : Option (Grid 12) := box29713_8_gram15_run0Rows.map Grid.ofRows
private theorem box29713_8_gram15_run0_eq : (box29713_8_gram13_right.bind (run row29713Orientation.signs 32 0x1063608286b180a1b8918051a83160ba83b961b885a6b186b0a58174854387a1b0a1b891b861a83183b9b065a87481748563604387b143a1b861504171a0a47061a5867287b1b3a150a140a1a03171a0)) = box29713_8_gram15_run0 := by decide +kernel

private def box29713_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram15_run0.bind (run row29713Orientation.signs 8 0x1063608286b180a1b8918051a83160ba))).map Grid.toRows)
private def box29713_8_gram15_run32 : Option (Grid 12) := box29713_8_gram15_run32Rows.map Grid.ofRows
private theorem box29713_8_gram15_run32_eq : (box29713_8_gram15_run0.bind (run row29713Orientation.signs 8 0x1063608286b180a1b8918051a83160ba)) = box29713_8_gram15_run32 := by decide +kernel

private theorem box29713_8_gram15_run : box29713_8_gram13_right.bind (run row29713Orientation.signs 40 0x1063608286b180a1b8918051a83160ba83b961b885a6b186b0a58174854387a1b0a1b891b861a83183b9b065a87481748563604387b143a1b861504171a0a47061a5867287b1b3a150a140a1a03171a0) = box29713_8_gram15_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0x1063608286b180a1b8918051a83160ba83b961b885a6b186b0a58174854387a1b0a1b891b861a83183b9b065a87481748563604387b143a1b861504171a0a47061a5867287b1b3a150a140a1a03171a0 box29713_8_gram15_run0_eq (box29713_8_gram15_run32_eq)

def box29713_8_gram15 : Tree 12 := .close 40 0x1063608286b180a1b8918051a83160ba83b961b885a6b186b0a58174854387a1b0a1b891b861a83183b9b065a87481748563604387b143a1b861504171a0a47061a5867287b1b3a150a140a1a03171a0
private theorem box29713_8_gram15_checked : box29713_8_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram15_run (by decide +kernel)

def box29713_8_gram13 : Tree 12 := .split 9 0x76a5b3a5b36596b1b86196ba76b5b6a561a5 1 10 (104352914936873) box29713_8_gram14 box29713_8_gram15
private theorem box29713_8_gram13_checked : box29713_8_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram13_run box29713_8_gram13_left_eq box29713_8_gram13_right_eq box29713_8_gram14_checked box29713_8_gram15_checked

private def box29713_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram12_right.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b187b143a1b861b7a0b4a071a0a47085b4a8648672706287b164b576a5b4a5b3a5b36571a4b4a0a47060ba76b5b6a561a5b0a5b075504353a143a150a140a1a451))).map Grid.toRows)
private def box29713_8_gram16_run0 : Option (Grid 12) := box29713_8_gram16_run0Rows.map Grid.ofRows
private theorem box29713_8_gram16_run0_eq : (box29713_8_gram12_right.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b187b143a1b861b7a0b4a071a0a47085b4a8648672706287b164b576a5b4a5b3a5b36571a4b4a0a47060ba76b5b6a561a5b0a5b075504353a143a150a140a1a451)) = box29713_8_gram16_run0 := by decide +kernel

private def box29713_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram16_run0.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b1))).map Grid.toRows)
private def box29713_8_gram16_run32 : Option (Grid 12) := box29713_8_gram16_run32Rows.map Grid.ofRows
private theorem box29713_8_gram16_run32_eq : (box29713_8_gram16_run0.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b1)) = box29713_8_gram16_run32 := by decide +kernel

private def box29713_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram16_run32.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a4705310))).map Grid.toRows)
private def box29713_8_gram16_run64 : Option (Grid 12) := box29713_8_gram16_run64Rows.map Grid.ofRows
private theorem box29713_8_gram16_run64_eq : (box29713_8_gram16_run32.bind (run row29713Orientation.signs 32 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a4705310)) = box29713_8_gram16_run64 := by decide +kernel

private def box29713_8_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram16_run64.bind (run row29713Orientation.signs 4 0x81b9b8a686b5b185))).map Grid.toRows)
private def box29713_8_gram16_run96 : Option (Grid 12) := box29713_8_gram16_run96Rows.map Grid.ofRows
private theorem box29713_8_gram16_run96_eq : (box29713_8_gram16_run64.bind (run row29713Orientation.signs 4 0x81b9b8a686b5b185)) = box29713_8_gram16_run96 := by decide +kernel

private theorem box29713_8_gram16_run : box29713_8_gram12_right.bind (run row29713Orientation.signs 100 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b187b143a1b861b7a0b4a071a0a47085b4a8648672706287b164b576a5b4a5b3a5b36571a4b4a0a47060ba76b5b6a561a5b0a5b075504353a143a150a140a1a451) = box29713_8_gram16_run96 :=
  run_from_eq row29713Orientation.signs 32 68 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b187b143a1b861b7a0b4a071a0a47085b4a8648672706287b164b576a5b4a5b3a5b36571a4b4a0a47060ba76b5b6a561a5b0a5b075504353a143a150a140a1a451 box29713_8_gram16_run0_eq (run_from_eq row29713Orientation.signs 32 36 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b1 box29713_8_gram16_run32_eq (run_from_eq row29713Orientation.signs 32 4 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a4705310 box29713_8_gram16_run64_eq (box29713_8_gram16_run96_eq)))

def box29713_8_gram16 : Tree 12 := .close 100 0x81b9b8a686b5b185b86585a4a86481548563854343a1b8915341a831a47063ba83b9b398b8a6438664b5b4a5b3a58174a86483648753a8438543706243a1b8914051b4a0a470531063ba60ba83b9b8a6438664b5b3a573a560a450a48174a864a853854387b1b8914051b4a0531083b9b8a664b5b4a5b0a585a471a450a4a874817483648672a8b187b143a1b861b7a0b4a071a0a47085b4a8648672706287b164b576a5b4a5b3a5b36571a4b4a0a47060ba76b5b6a561a5b0a5b075504353a143a150a140a1a451
private theorem box29713_8_gram16_checked : box29713_8_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram16_run (by decide +kernel)

def box29713_8_gram12 : Tree 12 := .split 6 0x5041a470b0a140a1a931a031 5 10 (-80651741368180) box29713_8_gram13 box29713_8_gram16
private theorem box29713_8_gram12_checked : box29713_8_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram12_run box29713_8_gram12_left_eq box29713_8_gram12_right_eq box29713_8_gram13_checked box29713_8_gram16_checked

def box29713_8_gram10 : Tree 12 := .split 0 0x0 1 10 (93238818459880) box29713_8_gram11 box29713_8_gram12
private theorem box29713_8_gram10_checked : box29713_8_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram10_run box29713_8_gram10_left_eq box29713_8_gram10_right_eq box29713_8_gram11_checked box29713_8_gram12_checked

private def box29713_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram9_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_8_gram17_run0 : Option (Grid 12) := box29713_8_gram17_run0Rows.map Grid.ofRows
private theorem box29713_8_gram17_run0_eq : (box29713_8_gram9_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_8_gram17_run0 := by decide +kernel

private theorem box29713_8_gram17_run : box29713_8_gram9_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_8_gram17_run0 :=
  box29713_8_gram17_run0_eq

def box29713_8_gram17 : Tree 12 := .close 1 0xb6a5
private theorem box29713_8_gram17_checked : box29713_8_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram17_run (by decide +kernel)

def box29713_8_gram9 : Tree 12 := .split 5 0xa541a47040a1a470a031 5 10 (-62635843841520) box29713_8_gram10 box29713_8_gram17
private theorem box29713_8_gram9_checked : box29713_8_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram9_run box29713_8_gram9_left_eq box29713_8_gram9_right_eq box29713_8_gram10_checked box29713_8_gram17_checked

def box29713_8_gram7 : Tree 12 := .split 0 0x0 1 10 (71010625505894) box29713_8_gram8 box29713_8_gram9
private theorem box29713_8_gram7_checked : box29713_8_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram7_run box29713_8_gram7_left_eq box29713_8_gram7_right_eq box29713_8_gram8_checked box29713_8_gram9_checked

def box29713_8_gram1 : Tree 12 := .split 0 0x0 5 10 (-98667638894839) box29713_8_gram2 box29713_8_gram7
private theorem box29713_8_gram1_checked : box29713_8_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram1_run box29713_8_gram1_left_eq box29713_8_gram1_right_eq box29713_8_gram2_checked box29713_8_gram7_checked

private theorem box29713_8_gram18_run : box29713_8_gram0_right.bind (run row29713Orientation.signs 0 0x0) = box29713_8_gram0_right :=
  run_from_zero row29713Orientation.signs 0 box29713_8_gram0_right

private def box29713_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_right 0 0 5 10 (-73273804478163) false).map Grid.toRows)
private def box29713_8_gram18_left : Option (Grid 12) := box29713_8_gram18_leftRows.map Grid.ofRows
private theorem box29713_8_gram18_left_eq : splitChild? row29713Orientation.signs box29713_8_gram0_right 0 0 5 10 (-73273804478163) false = box29713_8_gram18_left := by decide +kernel

private def box29713_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram0_right 0 0 5 10 (-73273804478163) true).map Grid.toRows)
private def box29713_8_gram18_right : Option (Grid 12) := box29713_8_gram18_rightRows.map Grid.ofRows
private theorem box29713_8_gram18_right_eq : splitChild? row29713Orientation.signs box29713_8_gram0_right 0 0 5 10 (-73273804478163) true = box29713_8_gram18_right := by decide +kernel

private def box29713_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram18_left.bind (run row29713Orientation.signs 1 0x71a5))).map Grid.toRows)
private def box29713_8_gram19_run0 : Option (Grid 12) := box29713_8_gram19_run0Rows.map Grid.ofRows
private theorem box29713_8_gram19_run0_eq : (box29713_8_gram18_left.bind (run row29713Orientation.signs 1 0x71a5)) = box29713_8_gram19_run0 := by decide +kernel

private theorem box29713_8_gram19_run : box29713_8_gram18_left.bind (run row29713Orientation.signs 1 0x71a5) = box29713_8_gram19_run0 :=
  box29713_8_gram19_run0_eq

private def box29713_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram19_run0 0 0 1 10 (142536039826129) false).map Grid.toRows)
private def box29713_8_gram19_left : Option (Grid 12) := box29713_8_gram19_leftRows.map Grid.ofRows
private theorem box29713_8_gram19_left_eq : splitChild? row29713Orientation.signs box29713_8_gram19_run0 0 0 1 10 (142536039826129) false = box29713_8_gram19_left := by decide +kernel

private def box29713_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram19_run0 0 0 1 10 (142536039826129) true).map Grid.toRows)
private def box29713_8_gram19_right : Option (Grid 12) := box29713_8_gram19_rightRows.map Grid.ofRows
private theorem box29713_8_gram19_right_eq : splitChild? row29713Orientation.signs box29713_8_gram19_run0 0 0 1 10 (142536039826129) true = box29713_8_gram19_right := by decide +kernel

private def box29713_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram19_left.bind (run row29713Orientation.signs 3 0x71a0a451a031))).map Grid.toRows)
private def box29713_8_gram20_run0 : Option (Grid 12) := box29713_8_gram20_run0Rows.map Grid.ofRows
private theorem box29713_8_gram20_run0_eq : (box29713_8_gram19_left.bind (run row29713Orientation.signs 3 0x71a0a451a031)) = box29713_8_gram20_run0 := by decide +kernel

private theorem box29713_8_gram20_run : box29713_8_gram19_left.bind (run row29713Orientation.signs 3 0x71a0a451a031) = box29713_8_gram20_run0 :=
  box29713_8_gram20_run0_eq

private def box29713_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram20_run0 0 0 5 10 (-89054552016857) false).map Grid.toRows)
private def box29713_8_gram20_left : Option (Grid 12) := box29713_8_gram20_leftRows.map Grid.ofRows
private theorem box29713_8_gram20_left_eq : splitChild? row29713Orientation.signs box29713_8_gram20_run0 0 0 5 10 (-89054552016857) false = box29713_8_gram20_left := by decide +kernel

private def box29713_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram20_run0 0 0 5 10 (-89054552016857) true).map Grid.toRows)
private def box29713_8_gram20_right : Option (Grid 12) := box29713_8_gram20_rightRows.map Grid.ofRows
private theorem box29713_8_gram20_right_eq : splitChild? row29713Orientation.signs box29713_8_gram20_run0 0 0 5 10 (-89054552016857) true = box29713_8_gram20_right := by decide +kernel

private def box29713_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram20_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_8_gram21_run0 : Option (Grid 12) := box29713_8_gram21_run0Rows.map Grid.ofRows
private theorem box29713_8_gram21_run0_eq : (box29713_8_gram20_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_8_gram21_run0 := by decide +kernel

private theorem box29713_8_gram21_run : box29713_8_gram20_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_8_gram21_run0 :=
  box29713_8_gram21_run0_eq

def box29713_8_gram21 : Tree 12 := .close 1 0x41a5
private theorem box29713_8_gram21_checked : box29713_8_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram21_run (by decide +kernel)

private def box29713_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram20_right.bind (run row29713Orientation.signs 32 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364815461838543867296b143a1b861a831a43187a685a6438664b5a8748174867287a185a1b461a83163ba83b976a5b3a5b365a87487b1b86176b5b6a5b4a561a5))).map Grid.toRows)
private def box29713_8_gram22_run0 : Option (Grid 12) := box29713_8_gram22_run0Rows.map Grid.ofRows
private theorem box29713_8_gram22_run0_eq : (box29713_8_gram20_right.bind (run row29713Orientation.signs 32 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364815461838543867296b143a1b861a831a43187a685a6438664b5a8748174867287a185a1b461a83163ba83b976a5b3a5b365a87487b1b86176b5b6a5b4a561a5)) = box29713_8_gram22_run0 := by decide +kernel

private def box29713_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram22_run0.bind (run row29713Orientation.signs 15 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364))).map Grid.toRows)
private def box29713_8_gram22_run32 : Option (Grid 12) := box29713_8_gram22_run32Rows.map Grid.ofRows
private theorem box29713_8_gram22_run32_eq : (box29713_8_gram22_run0.bind (run row29713Orientation.signs 15 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364)) = box29713_8_gram22_run32 := by decide +kernel

private theorem box29713_8_gram22_run : box29713_8_gram20_right.bind (run row29713Orientation.signs 47 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364815461838543867296b143a1b861a831a43187a685a6438664b5a8748174867287a185a1b461a83163ba83b976a5b3a5b365a87487b1b86176b5b6a5b4a561a5) = box29713_8_gram22_run32 :=
  run_from_eq row29713Orientation.signs 32 15 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364815461838543867296b143a1b861a831a43187a685a6438664b5a8748174867287a185a1b461a83163ba83b976a5b3a5b365a87487b1b86176b5b6a5b4a561a5 box29713_8_gram22_run0_eq (box29713_8_gram22_run32_eq)

def box29713_8_gram22 : Tree 12 := .close 47 0x61b991b861b8b1868154854396b1b891968183b985a6b185a875a8748364815461838543867296b143a1b861a831a43187a685a6438664b5a8748174867287a185a1b461a83163ba83b976a5b3a5b365a87487b1b86176b5b6a5b4a561a5
private theorem box29713_8_gram22_checked : box29713_8_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram22_run (by decide +kernel)

def box29713_8_gram20 : Tree 12 := .split 3 0x71a0a451a031 5 10 (-89054552016857) box29713_8_gram21 box29713_8_gram22
private theorem box29713_8_gram20_checked : box29713_8_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram20_run box29713_8_gram20_left_eq box29713_8_gram20_right_eq box29713_8_gram21_checked box29713_8_gram22_checked

private def box29713_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram19_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_8_gram23_run0 : Option (Grid 12) := box29713_8_gram23_run0Rows.map Grid.ofRows
private theorem box29713_8_gram23_run0_eq : (box29713_8_gram19_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_8_gram23_run0 := by decide +kernel

private theorem box29713_8_gram23_run : box29713_8_gram19_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_8_gram23_run0 :=
  box29713_8_gram23_run0_eq

def box29713_8_gram23 : Tree 12 := .close 1 0xa051
private theorem box29713_8_gram23_checked : box29713_8_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram23_run (by decide +kernel)

def box29713_8_gram19 : Tree 12 := .split 1 0x71a5 1 10 (142536039826129) box29713_8_gram20 box29713_8_gram23
private theorem box29713_8_gram19_checked : box29713_8_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram19_run box29713_8_gram19_left_eq box29713_8_gram19_right_eq box29713_8_gram20_checked box29713_8_gram23_checked

private def box29713_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram18_right.bind (run row29713Orientation.signs 5 0xa5b676b5b6a5a5b6b6a5))).map Grid.toRows)
private def box29713_8_gram24_run0 : Option (Grid 12) := box29713_8_gram24_run0Rows.map Grid.ofRows
private theorem box29713_8_gram24_run0_eq : (box29713_8_gram18_right.bind (run row29713Orientation.signs 5 0xa5b676b5b6a5a5b6b6a5)) = box29713_8_gram24_run0 := by decide +kernel

private theorem box29713_8_gram24_run : box29713_8_gram18_right.bind (run row29713Orientation.signs 5 0xa5b676b5b6a5a5b6b6a5) = box29713_8_gram24_run0 :=
  box29713_8_gram24_run0_eq

private def box29713_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram24_run0 0 0 1 10 (152267304130375) false).map Grid.toRows)
private def box29713_8_gram24_left : Option (Grid 12) := box29713_8_gram24_leftRows.map Grid.ofRows
private theorem box29713_8_gram24_left_eq : splitChild? row29713Orientation.signs box29713_8_gram24_run0 0 0 1 10 (152267304130375) false = box29713_8_gram24_left := by decide +kernel

private def box29713_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram24_run0 0 0 1 10 (152267304130375) true).map Grid.toRows)
private def box29713_8_gram24_right : Option (Grid 12) := box29713_8_gram24_rightRows.map Grid.ofRows
private theorem box29713_8_gram24_right_eq : splitChild? row29713Orientation.signs box29713_8_gram24_run0 0 0 1 10 (152267304130375) true = box29713_8_gram24_right := by decide +kernel

private def box29713_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram24_left.bind (run row29713Orientation.signs 5 0xb86196b1b6a561a5b365))).map Grid.toRows)
private def box29713_8_gram25_run0 : Option (Grid 12) := box29713_8_gram25_run0Rows.map Grid.ofRows
private theorem box29713_8_gram25_run0_eq : (box29713_8_gram24_left.bind (run row29713Orientation.signs 5 0xb86196b1b6a561a5b365)) = box29713_8_gram25_run0 := by decide +kernel

private theorem box29713_8_gram25_run : box29713_8_gram24_left.bind (run row29713Orientation.signs 5 0xb86196b1b6a561a5b365) = box29713_8_gram25_run0 :=
  box29713_8_gram25_run0_eq

private def box29713_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram25_run0 0 0 1 10 (133867157772120) false).map Grid.toRows)
private def box29713_8_gram25_left : Option (Grid 12) := box29713_8_gram25_leftRows.map Grid.ofRows
private theorem box29713_8_gram25_left_eq : splitChild? row29713Orientation.signs box29713_8_gram25_run0 0 0 1 10 (133867157772120) false = box29713_8_gram25_left := by decide +kernel

private def box29713_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram25_run0 0 0 1 10 (133867157772120) true).map Grid.toRows)
private def box29713_8_gram25_right : Option (Grid 12) := box29713_8_gram25_rightRows.map Grid.ofRows
private theorem box29713_8_gram25_right_eq : splitChild? row29713Orientation.signs box29713_8_gram25_run0 0 0 1 10 (133867157772120) true = box29713_8_gram25_right := by decide +kernel

private def box29713_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram25_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031))).map Grid.toRows)
private def box29713_8_gram26_run0 : Option (Grid 12) := box29713_8_gram26_run0Rows.map Grid.ofRows
private theorem box29713_8_gram26_run0_eq : (box29713_8_gram25_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031)) = box29713_8_gram26_run0 := by decide +kernel

private theorem box29713_8_gram26_run : box29713_8_gram25_left.bind (run row29713Orientation.signs 6 0xa87487b143a171a0a470a031) = box29713_8_gram26_run0 :=
  box29713_8_gram26_run0_eq

private def box29713_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram26_run0 0 0 5 10 (-60684831532545) false).map Grid.toRows)
private def box29713_8_gram26_left : Option (Grid 12) := box29713_8_gram26_leftRows.map Grid.ofRows
private theorem box29713_8_gram26_left_eq : splitChild? row29713Orientation.signs box29713_8_gram26_run0 0 0 5 10 (-60684831532545) false = box29713_8_gram26_left := by decide +kernel

private def box29713_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_8_gram26_run0 0 0 5 10 (-60684831532545) true).map Grid.toRows)
private def box29713_8_gram26_right : Option (Grid 12) := box29713_8_gram26_rightRows.map Grid.ofRows
private theorem box29713_8_gram26_right_eq : splitChild? row29713Orientation.signs box29713_8_gram26_run0 0 0 5 10 (-60684831532545) true = box29713_8_gram26_right := by decide +kernel

private def box29713_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram26_left.bind (run row29713Orientation.signs 32 0x615464836183645343a15341a431a47083b9438683648154856385438672706287a1b861a83183b964b585636043867287a1b861b461a83163ba83b976a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_8_gram27_run0 : Option (Grid 12) := box29713_8_gram27_run0Rows.map Grid.ofRows
private theorem box29713_8_gram27_run0_eq : (box29713_8_gram26_left.bind (run row29713Orientation.signs 32 0x615464836183645343a15341a431a47083b9438683648154856385438672706287a1b861a83183b964b585636043867287a1b861b461a83163ba83b976a5b4a5b3a561a5)) = box29713_8_gram27_run0 := by decide +kernel

private def box29713_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram27_run0.bind (run row29713Orientation.signs 2 0x61546483))).map Grid.toRows)
private def box29713_8_gram27_run32 : Option (Grid 12) := box29713_8_gram27_run32Rows.map Grid.ofRows
private theorem box29713_8_gram27_run32_eq : (box29713_8_gram27_run0.bind (run row29713Orientation.signs 2 0x61546483)) = box29713_8_gram27_run32 := by decide +kernel

private theorem box29713_8_gram27_run : box29713_8_gram26_left.bind (run row29713Orientation.signs 34 0x615464836183645343a15341a431a47083b9438683648154856385438672706287a1b861a83183b964b585636043867287a1b861b461a83163ba83b976a5b4a5b3a561a5) = box29713_8_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 2 0x615464836183645343a15341a431a47083b9438683648154856385438672706287a1b861a83183b964b585636043867287a1b861b461a83163ba83b976a5b4a5b3a561a5 box29713_8_gram27_run0_eq (box29713_8_gram27_run32_eq)

def box29713_8_gram27 : Tree 12 := .close 34 0x615464836183645343a15341a431a47083b9438683648154856385438672706287a1b861a83183b964b585636043867287a1b861b461a83163ba83b976a5b4a5b3a561a5
private theorem box29713_8_gram27_checked : box29713_8_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box29713_8_gram27_run (by decide +kernel)

private def box29713_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram26_right.bind (run row29713Orientation.signs 1 0xba65))).map Grid.toRows)
private def box29713_8_gram28_run0 : Option (Grid 12) := box29713_8_gram28_run0Rows.map Grid.ofRows
private theorem box29713_8_gram28_run0_eq : (box29713_8_gram26_right.bind (run row29713Orientation.signs 1 0xba65)) = box29713_8_gram28_run0 := by decide +kernel

private theorem box29713_8_gram28_run : box29713_8_gram26_right.bind (run row29713Orientation.signs 1 0xba65) = box29713_8_gram28_run0 :=
  box29713_8_gram28_run0_eq

def box29713_8_gram28 : Tree 12 := .close 1 0xba65
private theorem box29713_8_gram28_checked : box29713_8_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram28_run (by decide +kernel)

def box29713_8_gram26 : Tree 12 := .split 6 0xa87487b143a171a0a470a031 5 10 (-60684831532545) box29713_8_gram27 box29713_8_gram28
private theorem box29713_8_gram26_checked : box29713_8_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram26_run box29713_8_gram26_left_eq box29713_8_gram26_right_eq box29713_8_gram27_checked box29713_8_gram28_checked

private def box29713_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram25_right.bind (run row29713Orientation.signs 8 0xb196b18696b1b891968161a591a3a9b1))).map Grid.toRows)
private def box29713_8_gram29_run0 : Option (Grid 12) := box29713_8_gram29_run0Rows.map Grid.ofRows
private theorem box29713_8_gram29_run0_eq : (box29713_8_gram25_right.bind (run row29713Orientation.signs 8 0xb196b18696b1b891968161a591a3a9b1)) = box29713_8_gram29_run0 := by decide +kernel

private theorem box29713_8_gram29_run : box29713_8_gram25_right.bind (run row29713Orientation.signs 8 0xb196b18696b1b891968161a591a3a9b1) = box29713_8_gram29_run0 :=
  box29713_8_gram29_run0_eq

def box29713_8_gram29 : Tree 12 := .close 8 0xb196b18696b1b891968161a591a3a9b1
private theorem box29713_8_gram29_checked : box29713_8_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram29_run (by decide +kernel)

def box29713_8_gram25 : Tree 12 := .split 5 0xb86196b1b6a561a5b365 1 10 (133867157772120) box29713_8_gram26 box29713_8_gram29
private theorem box29713_8_gram25_checked : box29713_8_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box29713_8_gram25_run box29713_8_gram25_left_eq box29713_8_gram25_right_eq box29713_8_gram26_checked box29713_8_gram29_checked

private def box29713_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_8_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1))).map Grid.toRows)
private def box29713_8_gram30_run0 : Option (Grid 12) := box29713_8_gram30_run0Rows.map Grid.ofRows
private theorem box29713_8_gram30_run0_eq : (box29713_8_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1)) = box29713_8_gram30_run0 := by decide +kernel

private theorem box29713_8_gram30_run : box29713_8_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1) = box29713_8_gram30_run0 :=
  box29713_8_gram30_run0_eq

def box29713_8_gram30 : Tree 12 := .close 1 0xb6a1
private theorem box29713_8_gram30_checked : box29713_8_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box29713_8_gram30_run (by decide +kernel)

def box29713_8_gram24 : Tree 12 := .split 5 0xa5b676b5b6a5a5b6b6a5 1 10 (152267304130375) box29713_8_gram25 box29713_8_gram30
private theorem box29713_8_gram24_checked : box29713_8_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram24_run box29713_8_gram24_left_eq box29713_8_gram24_right_eq box29713_8_gram25_checked box29713_8_gram30_checked

def box29713_8_gram18 : Tree 12 := .split 0 0x0 5 10 (-73273804478163) box29713_8_gram19 box29713_8_gram24
private theorem box29713_8_gram18_checked : box29713_8_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_8_gram18_run box29713_8_gram18_left_eq box29713_8_gram18_right_eq box29713_8_gram19_checked box29713_8_gram24_checked

def box29713_8_gram0 : Tree 12 := .split 4 0xb0a7a864b891a470 1 10 (115467011413866) box29713_8_gram1 box29713_8_gram18
private theorem box29713_8_gram0_checked : box29713_8_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_8_start = true :=
  Tree.checkToFrom_split_eq box29713_8_gram0_run box29713_8_gram0_left_eq box29713_8_gram0_right_eq box29713_8_gram1_checked box29713_8_gram18_checked

def box29713_8 : CoherenceTree 12 := .box box29713_8_gram0

theorem box29713_8_checked : box29713_8.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box29713_8_gram0)
    box29713_8_start_eq box29713_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
