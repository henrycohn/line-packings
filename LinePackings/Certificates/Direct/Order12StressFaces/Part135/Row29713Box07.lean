module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29713 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29713_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29713Pattern row29713Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box29713_7_start : Option (Grid 12) := box29713_7_startRows.map Grid.ofRows
private theorem box29713_7_start_eq : (some (angleStart row29713Pattern row29713Cuts (206373934487043, 206743370393976))) = box29713_7_start := by decide +kernel

private def box29713_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_start.bind (run row29713Orientation.signs 3 0xa864b891a470))).map Grid.toRows)
private def box29713_7_gram0_run0 : Option (Grid 12) := box29713_7_gram0_run0Rows.map Grid.ofRows
private theorem box29713_7_gram0_run0_eq : (box29713_7_start.bind (run row29713Orientation.signs 3 0xa864b891a470)) = box29713_7_gram0_run0 := by decide +kernel

private theorem box29713_7_gram0_run : box29713_7_start.bind (run row29713Orientation.signs 3 0xa864b891a470) = box29713_7_gram0_run0 :=
  box29713_7_gram0_run0_eq

private def box29713_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_run0 0 0 1 10 (115383091528045) false).map Grid.toRows)
private def box29713_7_gram0_left : Option (Grid 12) := box29713_7_gram0_leftRows.map Grid.ofRows
private theorem box29713_7_gram0_left_eq : splitChild? row29713Orientation.signs box29713_7_gram0_run0 0 0 1 10 (115383091528045) false = box29713_7_gram0_left := by decide +kernel

private def box29713_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_run0 0 0 1 10 (115383091528045) true).map Grid.toRows)
private def box29713_7_gram0_right : Option (Grid 12) := box29713_7_gram0_rightRows.map Grid.ofRows
private theorem box29713_7_gram0_right_eq : splitChild? row29713Orientation.signs box29713_7_gram0_run0 0 0 1 10 (115383091528045) true = box29713_7_gram0_right := by decide +kernel

private theorem box29713_7_gram1_run : box29713_7_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_7_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_7_gram0_left

private def box29713_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_left 0 0 5 10 (-99120182640169) false).map Grid.toRows)
private def box29713_7_gram1_left : Option (Grid 12) := box29713_7_gram1_leftRows.map Grid.ofRows
private theorem box29713_7_gram1_left_eq : splitChild? row29713Orientation.signs box29713_7_gram0_left 0 0 5 10 (-99120182640169) false = box29713_7_gram1_left := by decide +kernel

private def box29713_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_left 0 0 5 10 (-99120182640169) true).map Grid.toRows)
private def box29713_7_gram1_right : Option (Grid 12) := box29713_7_gram1_rightRows.map Grid.ofRows
private theorem box29713_7_gram1_right_eq : splitChild? row29713Orientation.signs box29713_7_gram0_left 0 0 5 10 (-99120182640169) true = box29713_7_gram1_right := by decide +kernel

private theorem box29713_7_gram2_run : box29713_7_gram1_left.bind (run row29713Orientation.signs 0 0x0) = box29713_7_gram1_left :=
  run_from_zero row29713Orientation.signs 0 box29713_7_gram1_left

private def box29713_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram1_left 0 0 1 10 (70459653446028) false).map Grid.toRows)
private def box29713_7_gram2_left : Option (Grid 12) := box29713_7_gram2_leftRows.map Grid.ofRows
private theorem box29713_7_gram2_left_eq : splitChild? row29713Orientation.signs box29713_7_gram1_left 0 0 1 10 (70459653446028) false = box29713_7_gram2_left := by decide +kernel

private def box29713_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram1_left 0 0 1 10 (70459653446028) true).map Grid.toRows)
private def box29713_7_gram2_right : Option (Grid 12) := box29713_7_gram2_rightRows.map Grid.ofRows
private theorem box29713_7_gram2_right_eq : splitChild? row29713Orientation.signs box29713_7_gram1_left 0 0 1 10 (70459653446028) true = box29713_7_gram2_right := by decide +kernel

private def box29713_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram2_left.bind (run row29713Orientation.signs 17 0x41b5b49594858594958494a1a45195bab1a985a691a3a193a9b1a8b1a541a931a831))).map Grid.toRows)
private def box29713_7_gram3_run0 : Option (Grid 12) := box29713_7_gram3_run0Rows.map Grid.ofRows
private theorem box29713_7_gram3_run0_eq : (box29713_7_gram2_left.bind (run row29713Orientation.signs 17 0x41b5b49594858594958494a1a45195bab1a985a691a3a193a9b1a8b1a541a931a831)) = box29713_7_gram3_run0 := by decide +kernel

private theorem box29713_7_gram3_run : box29713_7_gram2_left.bind (run row29713Orientation.signs 17 0x41b5b49594858594958494a1a45195bab1a985a691a3a193a9b1a8b1a541a931a831) = box29713_7_gram3_run0 :=
  box29713_7_gram3_run0_eq

def box29713_7_gram3 : Tree 12 := .close 17 0x41b5b49594858594958494a1a45195bab1a985a691a3a193a9b1a8b1a541a931a831
private theorem box29713_7_gram3_checked : box29713_7_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram3_run (by decide +kernel)

private def box29713_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram2_right.bind (run row29713Orientation.signs 3 0xb68161a5a541))).map Grid.toRows)
private def box29713_7_gram4_run0 : Option (Grid 12) := box29713_7_gram4_run0Rows.map Grid.ofRows
private theorem box29713_7_gram4_run0_eq : (box29713_7_gram2_right.bind (run row29713Orientation.signs 3 0xb68161a5a541)) = box29713_7_gram4_run0 := by decide +kernel

private theorem box29713_7_gram4_run : box29713_7_gram2_right.bind (run row29713Orientation.signs 3 0xb68161a5a541) = box29713_7_gram4_run0 :=
  box29713_7_gram4_run0_eq

private def box29713_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram4_run0 0 0 1 10 (92921372487036) false).map Grid.toRows)
private def box29713_7_gram4_left : Option (Grid 12) := box29713_7_gram4_leftRows.map Grid.ofRows
private theorem box29713_7_gram4_left_eq : splitChild? row29713Orientation.signs box29713_7_gram4_run0 0 0 1 10 (92921372487036) false = box29713_7_gram4_left := by decide +kernel

private def box29713_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram4_run0 0 0 1 10 (92921372487036) true).map Grid.toRows)
private def box29713_7_gram4_right : Option (Grid 12) := box29713_7_gram4_rightRows.map Grid.ofRows
private theorem box29713_7_gram4_right_eq : splitChild? row29713Orientation.signs box29713_7_gram4_run0 0 0 1 10 (92921372487036) true = box29713_7_gram4_right := by decide +kernel

private def box29713_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram4_left.bind (run row29713Orientation.signs 22 0x549195ba9486a9b596b5a9539541948694a19681a931a47096ba95bab6a591a3a9b140a1a451a541a931a031))).map Grid.toRows)
private def box29713_7_gram5_run0 : Option (Grid 12) := box29713_7_gram5_run0Rows.map Grid.ofRows
private theorem box29713_7_gram5_run0_eq : (box29713_7_gram4_left.bind (run row29713Orientation.signs 22 0x549195ba9486a9b596b5a9539541948694a19681a931a47096ba95bab6a591a3a9b140a1a451a541a931a031)) = box29713_7_gram5_run0 := by decide +kernel

private theorem box29713_7_gram5_run : box29713_7_gram4_left.bind (run row29713Orientation.signs 22 0x549195ba9486a9b596b5a9539541948694a19681a931a47096ba95bab6a591a3a9b140a1a451a541a931a031) = box29713_7_gram5_run0 :=
  box29713_7_gram5_run0_eq

def box29713_7_gram5 : Tree 12 := .close 22 0x549195ba9486a9b596b5a9539541948694a19681a931a47096ba95bab6a591a3a9b140a1a451a541a931a031
private theorem box29713_7_gram5_checked : box29713_7_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram5_run (by decide +kernel)

private def box29713_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram4_right.bind (run row29713Orientation.signs 8 0x6481645161b881b6b186b6a561a5a541))).map Grid.toRows)
private def box29713_7_gram6_run0 : Option (Grid 12) := box29713_7_gram6_run0Rows.map Grid.ofRows
private theorem box29713_7_gram6_run0_eq : (box29713_7_gram4_right.bind (run row29713Orientation.signs 8 0x6481645161b881b6b186b6a561a5a541)) = box29713_7_gram6_run0 := by decide +kernel

private theorem box29713_7_gram6_run : box29713_7_gram4_right.bind (run row29713Orientation.signs 8 0x6481645161b881b6b186b6a561a5a541) = box29713_7_gram6_run0 :=
  box29713_7_gram6_run0_eq

def box29713_7_gram6 : Tree 12 := .close 8 0x6481645161b881b6b186b6a561a5a541
private theorem box29713_7_gram6_checked : box29713_7_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram6_run (by decide +kernel)

def box29713_7_gram4 : Tree 12 := .split 3 0xb68161a5a541 1 10 (92921372487036) box29713_7_gram5 box29713_7_gram6
private theorem box29713_7_gram4_checked : box29713_7_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram4_run box29713_7_gram4_left_eq box29713_7_gram4_right_eq box29713_7_gram5_checked box29713_7_gram6_checked

def box29713_7_gram2 : Tree 12 := .split 0 0x0 1 10 (70459653446028) box29713_7_gram3 box29713_7_gram4
private theorem box29713_7_gram2_checked : box29713_7_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram2_run box29713_7_gram2_left_eq box29713_7_gram2_right_eq box29713_7_gram3_checked box29713_7_gram4_checked

private theorem box29713_7_gram7_run : box29713_7_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_7_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_7_gram1_right

private def box29713_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram1_right 0 0 1 10 (70459653446028) false).map Grid.toRows)
private def box29713_7_gram7_left : Option (Grid 12) := box29713_7_gram7_leftRows.map Grid.ofRows
private theorem box29713_7_gram7_left_eq : splitChild? row29713Orientation.signs box29713_7_gram1_right 0 0 1 10 (70459653446028) false = box29713_7_gram7_left := by decide +kernel

private def box29713_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram1_right 0 0 1 10 (70459653446028) true).map Grid.toRows)
private def box29713_7_gram7_right : Option (Grid 12) := box29713_7_gram7_rightRows.map Grid.ofRows
private theorem box29713_7_gram7_right_eq : splitChild? row29713Orientation.signs box29713_7_gram1_right 0 0 1 10 (70459653446028) true = box29713_7_gram7_right := by decide +kernel

private def box29713_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram7_left.bind (run row29713Orientation.signs 12 0xa074708287a180a140a1a891a451a931a03171a0a193a9b1))).map Grid.toRows)
private def box29713_7_gram8_run0 : Option (Grid 12) := box29713_7_gram8_run0Rows.map Grid.ofRows
private theorem box29713_7_gram8_run0_eq : (box29713_7_gram7_left.bind (run row29713Orientation.signs 12 0xa074708287a180a140a1a891a451a931a03171a0a193a9b1)) = box29713_7_gram8_run0 := by decide +kernel

private theorem box29713_7_gram8_run : box29713_7_gram7_left.bind (run row29713Orientation.signs 12 0xa074708287a180a140a1a891a451a931a03171a0a193a9b1) = box29713_7_gram8_run0 :=
  box29713_7_gram8_run0_eq

def box29713_7_gram8 : Tree 12 := .close 12 0xa074708287a180a140a1a891a451a931a03171a0a193a9b1
private theorem box29713_7_gram8_checked : box29713_7_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram8_run (by decide +kernel)

private def box29713_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram7_right.bind (run row29713Orientation.signs 2 0xa470a031))).map Grid.toRows)
private def box29713_7_gram9_run0 : Option (Grid 12) := box29713_7_gram9_run0Rows.map Grid.ofRows
private theorem box29713_7_gram9_run0_eq : (box29713_7_gram7_right.bind (run row29713Orientation.signs 2 0xa470a031)) = box29713_7_gram9_run0 := by decide +kernel

private theorem box29713_7_gram9_run : box29713_7_gram7_right.bind (run row29713Orientation.signs 2 0xa470a031) = box29713_7_gram9_run0 :=
  box29713_7_gram9_run0_eq

private def box29713_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram9_run0 0 0 5 10 (-64844910631722) false).map Grid.toRows)
private def box29713_7_gram9_left : Option (Grid 12) := box29713_7_gram9_leftRows.map Grid.ofRows
private theorem box29713_7_gram9_left_eq : splitChild? row29713Orientation.signs box29713_7_gram9_run0 0 0 5 10 (-64844910631722) false = box29713_7_gram9_left := by decide +kernel

private def box29713_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram9_run0 0 0 5 10 (-64844910631722) true).map Grid.toRows)
private def box29713_7_gram9_right : Option (Grid 12) := box29713_7_gram9_rightRows.map Grid.ofRows
private theorem box29713_7_gram9_right_eq : splitChild? row29713Orientation.signs box29713_7_gram9_run0 0 0 5 10 (-64844910631722) true = box29713_7_gram9_right := by decide +kernel

private def box29713_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram9_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5))).map Grid.toRows)
private def box29713_7_gram10_run0 : Option (Grid 12) := box29713_7_gram10_run0Rows.map Grid.ofRows
private theorem box29713_7_gram10_run0_eq : (box29713_7_gram9_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5)) = box29713_7_gram10_run0 := by decide +kernel

private theorem box29713_7_gram10_run : box29713_7_gram9_left.bind (run row29713Orientation.signs 3 0xb36576b5b6a5) = box29713_7_gram10_run0 :=
  box29713_7_gram10_run0_eq

private def box29713_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram10_run0 0 0 1 10 (92921372487036) false).map Grid.toRows)
private def box29713_7_gram10_left : Option (Grid 12) := box29713_7_gram10_leftRows.map Grid.ofRows
private theorem box29713_7_gram10_left_eq : splitChild? row29713Orientation.signs box29713_7_gram10_run0 0 0 1 10 (92921372487036) false = box29713_7_gram10_left := by decide +kernel

private def box29713_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram10_run0 0 0 1 10 (92921372487036) true).map Grid.toRows)
private def box29713_7_gram10_right : Option (Grid 12) := box29713_7_gram10_rightRows.map Grid.ofRows
private theorem box29713_7_gram10_right_eq : splitChild? row29713Orientation.signs box29713_7_gram10_run0 0 0 1 10 (92921372487036) true = box29713_7_gram10_right := by decide +kernel

private def box29713_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram10_left.bind (run row29713Orientation.signs 32 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891a541b4a0a47095ba9486b1a5b07581a49684a874708294a180a150a140a1b091a5415041a47096baa87497a3a9b1a8b187b1b0a190a140a1a451a931a03171a0))).map Grid.toRows)
private def box29713_7_gram11_run0 : Option (Grid 12) := box29713_7_gram11_run0Rows.map Grid.ofRows
private theorem box29713_7_gram11_run0_eq : (box29713_7_gram10_left.bind (run row29713Orientation.signs 32 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891a541b4a0a47095ba9486b1a5b07581a49684a874708294a180a150a140a1b091a5415041a47096baa87497a3a9b1a8b187b1b0a190a140a1a451a931a03171a0)) = box29713_7_gram11_run0 := by decide +kernel

private def box29713_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram11_run0.bind (run row29713Orientation.signs 32 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891))).map Grid.toRows)
private def box29713_7_gram11_run32 : Option (Grid 12) := box29713_7_gram11_run32Rows.map Grid.ofRows
private theorem box29713_7_gram11_run32_eq : (box29713_7_gram11_run0.bind (run row29713Orientation.signs 32 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891)) = box29713_7_gram11_run32 := by decide +kernel

private def box29713_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram11_run32.bind (run row29713Orientation.signs 7 0x40bab097b48686b564b5b6a5b4a5))).map Grid.toRows)
private def box29713_7_gram11_run64 : Option (Grid 12) := box29713_7_gram11_run64Rows.map Grid.ofRows
private theorem box29713_7_gram11_run64_eq : (box29713_7_gram11_run32.bind (run row29713Orientation.signs 7 0x40bab097b48686b564b5b6a5b4a5)) = box29713_7_gram11_run64 := by decide +kernel

private theorem box29713_7_gram11_run : box29713_7_gram10_left.bind (run row29713Orientation.signs 71 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891a541b4a0a47095ba9486b1a5b07581a49684a874708294a180a150a140a1b091a5415041a47096baa87497a3a9b1a8b187b1b0a190a140a1a451a931a03171a0) = box29713_7_gram11_run64 :=
  run_from_eq row29713Orientation.signs 32 39 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891a541b4a0a47095ba9486b1a5b07581a49684a874708294a180a150a140a1b091a5415041a47096baa87497a3a9b1a8b187b1b0a190a140a1a451a931a03171a0 box29713_7_gram11_run0_eq (run_from_eq row29713Orientation.signs 32 7 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891 box29713_7_gram11_run32_eq (box29713_7_gram11_run64_eq))

def box29713_7_gram11 : Tree 12 := .close 71 0x40bab097b48686b564b5b6a5b4a5b0a5b685b485b86585a450a49784a8b197b194a1b891a541a93171a0a47085a6948664b5b6a5b4a5b1a581a471a48594a87491a37082a9b1a8b180a140a1b891a541b4a0a47095ba9486b1a5b07581a49684a874708294a180a150a140a1b091a5415041a47096baa87497a3a9b1a8b187b1b0a190a140a1a451a931a03171a0
private theorem box29713_7_gram11_checked : box29713_7_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram11_run (by decide +kernel)

private def box29713_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram10_right.bind (run row29713Orientation.signs 11 0xa87487b1a891504171a0a47096baa9b1b0a140a1a031))).map Grid.toRows)
private def box29713_7_gram12_run0 : Option (Grid 12) := box29713_7_gram12_run0Rows.map Grid.ofRows
private theorem box29713_7_gram12_run0_eq : (box29713_7_gram10_right.bind (run row29713Orientation.signs 11 0xa87487b1a891504171a0a47096baa9b1b0a140a1a031)) = box29713_7_gram12_run0 := by decide +kernel

private theorem box29713_7_gram12_run : box29713_7_gram10_right.bind (run row29713Orientation.signs 11 0xa87487b1a891504171a0a47096baa9b1b0a140a1a031) = box29713_7_gram12_run0 :=
  box29713_7_gram12_run0_eq

private def box29713_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram12_run0 0 0 5 10 (-81982546635946) false).map Grid.toRows)
private def box29713_7_gram12_left : Option (Grid 12) := box29713_7_gram12_leftRows.map Grid.ofRows
private theorem box29713_7_gram12_left_eq : splitChild? row29713Orientation.signs box29713_7_gram12_run0 0 0 5 10 (-81982546635946) false = box29713_7_gram12_left := by decide +kernel

private def box29713_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram12_run0 0 0 5 10 (-81982546635946) true).map Grid.toRows)
private def box29713_7_gram12_right : Option (Grid 12) := box29713_7_gram12_rightRows.map Grid.ofRows
private theorem box29713_7_gram12_right_eq : splitChild? row29713Orientation.signs box29713_7_gram12_run0 0 0 5 10 (-81982546635946) true = box29713_7_gram12_right := by decide +kernel

private def box29713_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram12_left.bind (run row29713Orientation.signs 17 0x85a64386a831839696b161b8968185638672b86163ba61b8b6a576a5b3a573a561a5))).map Grid.toRows)
private def box29713_7_gram13_run0 : Option (Grid 12) := box29713_7_gram13_run0Rows.map Grid.ofRows
private theorem box29713_7_gram13_run0_eq : (box29713_7_gram12_left.bind (run row29713Orientation.signs 17 0x85a64386a831839696b161b8968185638672b86163ba61b8b6a576a5b3a573a561a5)) = box29713_7_gram13_run0 := by decide +kernel

private theorem box29713_7_gram13_run : box29713_7_gram12_left.bind (run row29713Orientation.signs 17 0x85a64386a831839696b161b8968185638672b86163ba61b8b6a576a5b3a573a561a5) = box29713_7_gram13_run0 :=
  box29713_7_gram13_run0_eq

private def box29713_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram13_run0 0 0 1 10 (104152232007540) false).map Grid.toRows)
private def box29713_7_gram13_left : Option (Grid 12) := box29713_7_gram13_leftRows.map Grid.ofRows
private theorem box29713_7_gram13_left_eq : splitChild? row29713Orientation.signs box29713_7_gram13_run0 0 0 1 10 (104152232007540) false = box29713_7_gram13_left := by decide +kernel

private def box29713_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram13_run0 0 0 1 10 (104152232007540) true).map Grid.toRows)
private def box29713_7_gram13_right : Option (Grid 12) := box29713_7_gram13_rightRows.map Grid.ofRows
private theorem box29713_7_gram13_right_eq : splitChild? row29713Orientation.signs box29713_7_gram13_run0 0 0 1 10 (104152232007540) true = box29713_7_gram13_right := by decide +kernel

private def box29713_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram13_left.bind (run row29713Orientation.signs 32 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5b1856185b865a8658174836487536453854373a143a1b89171a0a47063ba61b885a6839686b58174875385437082a8b187b1b3a173a143a180a140a1a03171a0))).map Grid.toRows)
private def box29713_7_gram14_run0 : Option (Grid 12) := box29713_7_gram14_run0Rows.map Grid.ofRows
private theorem box29713_7_gram14_run0_eq : (box29713_7_gram13_left.bind (run row29713Orientation.signs 32 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5b1856185b865a8658174836487536453854373a143a1b89171a0a47063ba61b885a6839686b58174875385437082a8b187b1b3a173a143a180a140a1a03171a0)) = box29713_7_gram14_run0 := by decide +kernel

private def box29713_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram14_run0.bind (run row29713Orientation.signs 21 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5))).map Grid.toRows)
private def box29713_7_gram14_run32 : Option (Grid 12) := box29713_7_gram14_run32Rows.map Grid.ofRows
private theorem box29713_7_gram14_run32_eq : (box29713_7_gram14_run0.bind (run row29713Orientation.signs 21 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5)) = box29713_7_gram14_run32 := by decide +kernel

private theorem box29713_7_gram14_run : box29713_7_gram13_left.bind (run row29713Orientation.signs 53 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5b1856185b865a8658174836487536453854373a143a1b89171a0a47063ba61b885a6839686b58174875385437082a8b187b1b3a173a143a180a140a1a03171a0) = box29713_7_gram14_run32 :=
  run_from_eq row29713Orientation.signs 32 21 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5b1856185b865a8658174836487536453854373a143a1b89171a0a47063ba61b885a6839686b58174875385437082a8b187b1b3a173a143a180a140a1a03171a0 box29713_7_gram14_run0_eq (box29713_7_gram14_run32_eq)

def box29713_7_gram14 : Tree 12 := .close 53 0x863286b183a1b891b68132812130321063ba83b981b961b8b398b19821a7b8a6839632862186a8b586b5b1856185b865a8658174836487536453854373a143a1b89171a0a47063ba61b885a6839686b58174875385437082a8b187b1b3a173a143a180a140a1a03171a0
private theorem box29713_7_gram14_checked : box29713_7_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram14_run (by decide +kernel)

private def box29713_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram13_right.bind (run row29713Orientation.signs 16 0x854181b9b8a685a6b18686b561a5a86581748753854373a143a1a451a83171a0))).map Grid.toRows)
private def box29713_7_gram15_run0 : Option (Grid 12) := box29713_7_gram15_run0Rows.map Grid.ofRows
private theorem box29713_7_gram15_run0_eq : (box29713_7_gram13_right.bind (run row29713Orientation.signs 16 0x854181b9b8a685a6b18686b561a5a86581748753854373a143a1a451a83171a0)) = box29713_7_gram15_run0 := by decide +kernel

private theorem box29713_7_gram15_run : box29713_7_gram13_right.bind (run row29713Orientation.signs 16 0x854181b9b8a685a6b18686b561a5a86581748753854373a143a1a451a83171a0) = box29713_7_gram15_run0 :=
  box29713_7_gram15_run0_eq

def box29713_7_gram15 : Tree 12 := .close 16 0x854181b9b8a685a6b18686b561a5a86581748753854373a143a1a451a83171a0
private theorem box29713_7_gram15_checked : box29713_7_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram15_run (by decide +kernel)

def box29713_7_gram13 : Tree 12 := .split 17 0x85a64386a831839696b161b8968185638672b86163ba61b8b6a576a5b3a573a561a5 1 10 (104152232007540) box29713_7_gram14 box29713_7_gram15
private theorem box29713_7_gram13_checked : box29713_7_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram13_run box29713_7_gram13_left_eq box29713_7_gram13_right_eq box29713_7_gram14_checked box29713_7_gram15_checked

private def box29713_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram12_right.bind (run row29713Orientation.signs 32 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1b4a071a0a47083b9b8a664b58672706276a5b4a585a4a8748563a8b1b4a0a47063ba60ba76b5b6a5b3a573a5b0a5b075b365b065504353a143a150a140a1a451))).map Grid.toRows)
private def box29713_7_gram16_run0 : Option (Grid 12) := box29713_7_gram16_run0Rows.map Grid.ofRows
private theorem box29713_7_gram16_run0_eq : (box29713_7_gram12_right.bind (run row29713Orientation.signs 32 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1b4a071a0a47083b9b8a664b58672706276a5b4a585a4a8748563a8b1b4a0a47063ba60ba76b5b6a5b3a573a5b0a5b075b365b065504353a143a150a140a1a451)) = box29713_7_gram16_run0 := by decide +kernel

private def box29713_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram16_run0.bind (run row29713Orientation.signs 30 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1))).map Grid.toRows)
private def box29713_7_gram16_run32 : Option (Grid 12) := box29713_7_gram16_run32Rows.map Grid.ofRows
private theorem box29713_7_gram16_run32_eq : (box29713_7_gram16_run0.bind (run row29713Orientation.signs 30 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1)) = box29713_7_gram16_run32 := by decide +kernel

private theorem box29713_7_gram16_run : box29713_7_gram12_right.bind (run row29713Orientation.signs 62 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1b4a071a0a47083b9b8a664b58672706276a5b4a585a4a8748563a8b1b4a0a47063ba60ba76b5b6a5b3a573a5b0a5b075b365b065504353a143a150a140a1a451) = box29713_7_gram16_run32 :=
  run_from_eq row29713Orientation.signs 32 30 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1b4a071a0a47083b9b8a664b58672706276a5b4a585a4a8748563a8b1b4a0a47063ba60ba76b5b6a5b3a573a5b0a5b075b365b065504353a143a150a140a1a451 box29713_7_gram16_run0_eq (box29713_7_gram16_run32_eq)

def box29713_7_gram16 : Tree 12 := .close 62 0x61546483618343a1a47063ba83b961a8b398b8a6b3a58174a86483648753b8914051a831531083b9b8a664b5b4a550a48174a86487538543a8b143a1b4a071a0a47083b9b8a664b58672706276a5b4a585a4a8748563a8b1b4a0a47063ba60ba76b5b6a5b3a573a5b0a5b075b365b065504353a143a150a140a1a451
private theorem box29713_7_gram16_checked : box29713_7_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram16_run (by decide +kernel)

def box29713_7_gram12 : Tree 12 := .split 11 0xa87487b1a891504171a0a47096baa9b1b0a140a1a031 5 10 (-81982546635946) box29713_7_gram13 box29713_7_gram16
private theorem box29713_7_gram12_checked : box29713_7_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram12_run box29713_7_gram12_left_eq box29713_7_gram12_right_eq box29713_7_gram13_checked box29713_7_gram16_checked

def box29713_7_gram10 : Tree 12 := .split 3 0xb36576b5b6a5 1 10 (92921372487036) box29713_7_gram11 box29713_7_gram12
private theorem box29713_7_gram10_checked : box29713_7_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram10_run box29713_7_gram10_left_eq box29713_7_gram10_right_eq box29713_7_gram11_checked box29713_7_gram12_checked

private def box29713_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram9_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_7_gram17_run0 : Option (Grid 12) := box29713_7_gram17_run0Rows.map Grid.ofRows
private theorem box29713_7_gram17_run0_eq : (box29713_7_gram9_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_7_gram17_run0 := by decide +kernel

private theorem box29713_7_gram17_run : box29713_7_gram9_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_7_gram17_run0 :=
  box29713_7_gram17_run0_eq

def box29713_7_gram17 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_7_gram17_checked : box29713_7_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram17_run (by decide +kernel)

def box29713_7_gram9 : Tree 12 := .split 2 0xa470a031 5 10 (-64844910631722) box29713_7_gram10 box29713_7_gram17
private theorem box29713_7_gram9_checked : box29713_7_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram9_run box29713_7_gram9_left_eq box29713_7_gram9_right_eq box29713_7_gram10_checked box29713_7_gram17_checked

def box29713_7_gram7 : Tree 12 := .split 0 0x0 1 10 (70459653446028) box29713_7_gram8 box29713_7_gram9
private theorem box29713_7_gram7_checked : box29713_7_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram7_run box29713_7_gram7_left_eq box29713_7_gram7_right_eq box29713_7_gram8_checked box29713_7_gram9_checked

def box29713_7_gram1 : Tree 12 := .split 0 0x0 5 10 (-99120182640169) box29713_7_gram2 box29713_7_gram7
private theorem box29713_7_gram1_checked : box29713_7_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram1_run box29713_7_gram1_left_eq box29713_7_gram1_right_eq box29713_7_gram2_checked box29713_7_gram7_checked

private theorem box29713_7_gram18_run : box29713_7_gram0_right.bind (run row29713Orientation.signs 0 0x0) = box29713_7_gram0_right :=
  run_from_zero row29713Orientation.signs 0 box29713_7_gram0_right

private def box29713_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_right 0 0 5 10 (-73532051877275) false).map Grid.toRows)
private def box29713_7_gram18_left : Option (Grid 12) := box29713_7_gram18_leftRows.map Grid.ofRows
private theorem box29713_7_gram18_left_eq : splitChild? row29713Orientation.signs box29713_7_gram0_right 0 0 5 10 (-73532051877275) false = box29713_7_gram18_left := by decide +kernel

private def box29713_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram0_right 0 0 5 10 (-73532051877275) true).map Grid.toRows)
private def box29713_7_gram18_right : Option (Grid 12) := box29713_7_gram18_rightRows.map Grid.ofRows
private theorem box29713_7_gram18_right_eq : splitChild? row29713Orientation.signs box29713_7_gram0_right 0 0 5 10 (-73532051877275) true = box29713_7_gram18_right := by decide +kernel

private def box29713_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram18_left.bind (run row29713Orientation.signs 4 0xb68161a5a54171a5))).map Grid.toRows)
private def box29713_7_gram19_run0 : Option (Grid 12) := box29713_7_gram19_run0Rows.map Grid.ofRows
private theorem box29713_7_gram19_run0_eq : (box29713_7_gram18_left.bind (run row29713Orientation.signs 4 0xb68161a5a54171a5)) = box29713_7_gram19_run0 := by decide +kernel

private theorem box29713_7_gram19_run : box29713_7_gram18_left.bind (run row29713Orientation.signs 4 0xb68161a5a54171a5) = box29713_7_gram19_run0 :=
  box29713_7_gram19_run0_eq

private def box29713_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram19_run0 0 0 1 10 (142516688778462) false).map Grid.toRows)
private def box29713_7_gram19_left : Option (Grid 12) := box29713_7_gram19_leftRows.map Grid.ofRows
private theorem box29713_7_gram19_left_eq : splitChild? row29713Orientation.signs box29713_7_gram19_run0 0 0 1 10 (142516688778462) false = box29713_7_gram19_left := by decide +kernel

private def box29713_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram19_run0 0 0 1 10 (142516688778462) true).map Grid.toRows)
private def box29713_7_gram19_right : Option (Grid 12) := box29713_7_gram19_rightRows.map Grid.ofRows
private theorem box29713_7_gram19_right_eq : splitChild? row29713Orientation.signs box29713_7_gram19_run0 0 0 1 10 (142516688778462) true = box29713_7_gram19_right := by decide +kernel

private def box29713_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram19_left.bind (run row29713Orientation.signs 10 0x76b5b365b681b86171a061a543a1a451a541a031))).map Grid.toRows)
private def box29713_7_gram20_run0 : Option (Grid 12) := box29713_7_gram20_run0Rows.map Grid.ofRows
private theorem box29713_7_gram20_run0_eq : (box29713_7_gram19_left.bind (run row29713Orientation.signs 10 0x76b5b365b681b86171a061a543a1a451a541a031)) = box29713_7_gram20_run0 := by decide +kernel

private theorem box29713_7_gram20_run : box29713_7_gram19_left.bind (run row29713Orientation.signs 10 0x76b5b365b681b86171a061a543a1a451a541a031) = box29713_7_gram20_run0 :=
  box29713_7_gram20_run0_eq

private def box29713_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram20_run0 0 0 5 10 (-89875422017037) false).map Grid.toRows)
private def box29713_7_gram20_left : Option (Grid 12) := box29713_7_gram20_leftRows.map Grid.ofRows
private theorem box29713_7_gram20_left_eq : splitChild? row29713Orientation.signs box29713_7_gram20_run0 0 0 5 10 (-89875422017037) false = box29713_7_gram20_left := by decide +kernel

private def box29713_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram20_run0 0 0 5 10 (-89875422017037) true).map Grid.toRows)
private def box29713_7_gram20_right : Option (Grid 12) := box29713_7_gram20_rightRows.map Grid.ofRows
private theorem box29713_7_gram20_right_eq : splitChild? row29713Orientation.signs box29713_7_gram20_run0 0 0 5 10 (-89875422017037) true = box29713_7_gram20_right := by decide +kernel

private def box29713_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram20_left.bind (run row29713Orientation.signs 1 0x41a5))).map Grid.toRows)
private def box29713_7_gram21_run0 : Option (Grid 12) := box29713_7_gram21_run0Rows.map Grid.ofRows
private theorem box29713_7_gram21_run0_eq : (box29713_7_gram20_left.bind (run row29713Orientation.signs 1 0x41a5)) = box29713_7_gram21_run0 := by decide +kernel

private theorem box29713_7_gram21_run : box29713_7_gram20_left.bind (run row29713Orientation.signs 1 0x41a5) = box29713_7_gram21_run0 :=
  box29713_7_gram21_run0_eq

def box29713_7_gram21 : Tree 12 := .close 1 0x41a5
private theorem box29713_7_gram21_checked : box29713_7_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram21_run (by decide +kernel)

private def box29713_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram20_right.bind (run row29713Orientation.signs 32 0x854181b985a686b5b185a8658154854343a1b891b861a43185a6438664b56183867286b1a83183b9a87481748753854385a1b861b461a83163ba83b9b6a576a5b4a5b3a573a561a5))).map Grid.toRows)
private def box29713_7_gram22_run0 : Option (Grid 12) := box29713_7_gram22_run0Rows.map Grid.ofRows
private theorem box29713_7_gram22_run0_eq : (box29713_7_gram20_right.bind (run row29713Orientation.signs 32 0x854181b985a686b5b185a8658154854343a1b891b861a43185a6438664b56183867286b1a83183b9a87481748753854385a1b861b461a83163ba83b9b6a576a5b4a5b3a573a561a5)) = box29713_7_gram22_run0 := by decide +kernel

private def box29713_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram22_run0.bind (run row29713Orientation.signs 4 0x854181b985a686b5))).map Grid.toRows)
private def box29713_7_gram22_run32 : Option (Grid 12) := box29713_7_gram22_run32Rows.map Grid.ofRows
private theorem box29713_7_gram22_run32_eq : (box29713_7_gram22_run0.bind (run row29713Orientation.signs 4 0x854181b985a686b5)) = box29713_7_gram22_run32 := by decide +kernel

private theorem box29713_7_gram22_run : box29713_7_gram20_right.bind (run row29713Orientation.signs 36 0x854181b985a686b5b185a8658154854343a1b891b861a43185a6438664b56183867286b1a83183b9a87481748753854385a1b861b461a83163ba83b9b6a576a5b4a5b3a573a561a5) = box29713_7_gram22_run32 :=
  run_from_eq row29713Orientation.signs 32 4 0x854181b985a686b5b185a8658154854343a1b891b861a43185a6438664b56183867286b1a83183b9a87481748753854385a1b861b461a83163ba83b9b6a576a5b4a5b3a573a561a5 box29713_7_gram22_run0_eq (box29713_7_gram22_run32_eq)

def box29713_7_gram22 : Tree 12 := .close 36 0x854181b985a686b5b185a8658154854343a1b891b861a43185a6438664b56183867286b1a83183b9a87481748753854385a1b861b461a83163ba83b9b6a576a5b4a5b3a573a561a5
private theorem box29713_7_gram22_checked : box29713_7_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram22_run (by decide +kernel)

def box29713_7_gram20 : Tree 12 := .split 10 0x76b5b365b681b86171a061a543a1a451a541a031 5 10 (-89875422017037) box29713_7_gram21 box29713_7_gram22
private theorem box29713_7_gram20_checked : box29713_7_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram20_run box29713_7_gram20_left_eq box29713_7_gram20_right_eq box29713_7_gram21_checked box29713_7_gram22_checked

private def box29713_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram19_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_7_gram23_run0 : Option (Grid 12) := box29713_7_gram23_run0Rows.map Grid.ofRows
private theorem box29713_7_gram23_run0_eq : (box29713_7_gram19_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_7_gram23_run0 := by decide +kernel

private theorem box29713_7_gram23_run : box29713_7_gram19_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_7_gram23_run0 :=
  box29713_7_gram23_run0_eq

def box29713_7_gram23 : Tree 12 := .close 1 0xa051
private theorem box29713_7_gram23_checked : box29713_7_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram23_run (by decide +kernel)

def box29713_7_gram19 : Tree 12 := .split 4 0xb68161a5a54171a5 1 10 (142516688778462) box29713_7_gram20 box29713_7_gram23
private theorem box29713_7_gram19_checked : box29713_7_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram19_run box29713_7_gram19_left_eq box29713_7_gram19_right_eq box29713_7_gram20_checked box29713_7_gram23_checked

private def box29713_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram18_right.bind (run row29713Orientation.signs 6 0xa5b6b6a5b365a5b676b5b6a5))).map Grid.toRows)
private def box29713_7_gram24_run0 : Option (Grid 12) := box29713_7_gram24_run0Rows.map Grid.ofRows
private theorem box29713_7_gram24_run0_eq : (box29713_7_gram18_right.bind (run row29713Orientation.signs 6 0xa5b6b6a5b365a5b676b5b6a5)) = box29713_7_gram24_run0 := by decide +kernel

private theorem box29713_7_gram24_run : box29713_7_gram18_right.bind (run row29713Orientation.signs 6 0xa5b6b6a5b365a5b676b5b6a5) = box29713_7_gram24_run0 :=
  box29713_7_gram24_run0_eq

private def box29713_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram24_run0 0 0 1 10 (154002538158324) false).map Grid.toRows)
private def box29713_7_gram24_left : Option (Grid 12) := box29713_7_gram24_leftRows.map Grid.ofRows
private theorem box29713_7_gram24_left_eq : splitChild? row29713Orientation.signs box29713_7_gram24_run0 0 0 1 10 (154002538158324) false = box29713_7_gram24_left := by decide +kernel

private def box29713_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram24_run0 0 0 1 10 (154002538158324) true).map Grid.toRows)
private def box29713_7_gram24_right : Option (Grid 12) := box29713_7_gram24_rightRows.map Grid.ofRows
private theorem box29713_7_gram24_right_eq : splitChild? row29713Orientation.signs box29713_7_gram24_run0 0 0 1 10 (154002538158324) true = box29713_7_gram24_right := by decide +kernel

private theorem box29713_7_gram25_run : box29713_7_gram24_left.bind (run row29713Orientation.signs 0 0x0) = box29713_7_gram24_left :=
  run_from_zero row29713Orientation.signs 0 box29713_7_gram24_left

private def box29713_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram24_left 0 0 1 10 (134692814843184) false).map Grid.toRows)
private def box29713_7_gram25_left : Option (Grid 12) := box29713_7_gram25_leftRows.map Grid.ofRows
private theorem box29713_7_gram25_left_eq : splitChild? row29713Orientation.signs box29713_7_gram24_left 0 0 1 10 (134692814843184) false = box29713_7_gram25_left := by decide +kernel

private def box29713_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram24_left 0 0 1 10 (134692814843184) true).map Grid.toRows)
private def box29713_7_gram25_right : Option (Grid 12) := box29713_7_gram25_rightRows.map Grid.ofRows
private theorem box29713_7_gram25_right_eq : splitChild? row29713Orientation.signs box29713_7_gram24_left 0 0 1 10 (134692814843184) true = box29713_7_gram25_right := by decide +kernel

private def box29713_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram25_left.bind (run row29713Orientation.signs 4 0x604343a1a470a031))).map Grid.toRows)
private def box29713_7_gram26_run0 : Option (Grid 12) := box29713_7_gram26_run0Rows.map Grid.ofRows
private theorem box29713_7_gram26_run0_eq : (box29713_7_gram25_left.bind (run row29713Orientation.signs 4 0x604343a1a470a031)) = box29713_7_gram26_run0 := by decide +kernel

private theorem box29713_7_gram26_run : box29713_7_gram25_left.bind (run row29713Orientation.signs 4 0x604343a1a470a031) = box29713_7_gram26_run0 :=
  box29713_7_gram26_run0_eq

private def box29713_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram26_run0 0 0 5 10 (-58513052997389) false).map Grid.toRows)
private def box29713_7_gram26_left : Option (Grid 12) := box29713_7_gram26_leftRows.map Grid.ofRows
private theorem box29713_7_gram26_left_eq : splitChild? row29713Orientation.signs box29713_7_gram26_run0 0 0 5 10 (-58513052997389) false = box29713_7_gram26_left := by decide +kernel

private def box29713_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_7_gram26_run0 0 0 5 10 (-58513052997389) true).map Grid.toRows)
private def box29713_7_gram26_right : Option (Grid 12) := box29713_7_gram26_rightRows.map Grid.ofRows
private theorem box29713_7_gram26_right_eq : splitChild? row29713Orientation.signs box29713_7_gram26_run0 0 0 5 10 (-58513052997389) true = box29713_7_gram26_right := by decide +kernel

private def box29713_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram26_left.bind (run row29713Orientation.signs 32 0x815481a38563854343a15341a431a47083b9b8a6438686b5a8758563875385438672706287a143a1a83171a0a47083b9a874836485636043706287b1b86163bab6a576a5b3a573a561a5))).map Grid.toRows)
private def box29713_7_gram27_run0 : Option (Grid 12) := box29713_7_gram27_run0Rows.map Grid.ofRows
private theorem box29713_7_gram27_run0_eq : (box29713_7_gram26_left.bind (run row29713Orientation.signs 32 0x815481a38563854343a15341a431a47083b9b8a6438686b5a8758563875385438672706287a143a1a83171a0a47083b9a874836485636043706287b1b86163bab6a576a5b3a573a561a5)) = box29713_7_gram27_run0 := by decide +kernel

private def box29713_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram27_run0.bind (run row29713Orientation.signs 5 0x815481a38563854343a1))).map Grid.toRows)
private def box29713_7_gram27_run32 : Option (Grid 12) := box29713_7_gram27_run32Rows.map Grid.ofRows
private theorem box29713_7_gram27_run32_eq : (box29713_7_gram27_run0.bind (run row29713Orientation.signs 5 0x815481a38563854343a1)) = box29713_7_gram27_run32 := by decide +kernel

private theorem box29713_7_gram27_run : box29713_7_gram26_left.bind (run row29713Orientation.signs 37 0x815481a38563854343a15341a431a47083b9b8a6438686b5a8758563875385438672706287a143a1a83171a0a47083b9a874836485636043706287b1b86163bab6a576a5b3a573a561a5) = box29713_7_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 5 0x815481a38563854343a15341a431a47083b9b8a6438686b5a8758563875385438672706287a143a1a83171a0a47083b9a874836485636043706287b1b86163bab6a576a5b3a573a561a5 box29713_7_gram27_run0_eq (box29713_7_gram27_run32_eq)

def box29713_7_gram27 : Tree 12 := .close 37 0x815481a38563854343a15341a431a47083b9b8a6438686b5a8758563875385438672706287a143a1a83171a0a47083b9a874836485636043706287b1b86163bab6a576a5b3a573a561a5
private theorem box29713_7_gram27_checked : box29713_7_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box29713_7_gram27_run (by decide +kernel)

private def box29713_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram26_right.bind (run row29713Orientation.signs 1 0xba65))).map Grid.toRows)
private def box29713_7_gram28_run0 : Option (Grid 12) := box29713_7_gram28_run0Rows.map Grid.ofRows
private theorem box29713_7_gram28_run0_eq : (box29713_7_gram26_right.bind (run row29713Orientation.signs 1 0xba65)) = box29713_7_gram28_run0 := by decide +kernel

private theorem box29713_7_gram28_run : box29713_7_gram26_right.bind (run row29713Orientation.signs 1 0xba65) = box29713_7_gram28_run0 :=
  box29713_7_gram28_run0_eq

def box29713_7_gram28 : Tree 12 := .close 1 0xba65
private theorem box29713_7_gram28_checked : box29713_7_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram28_run (by decide +kernel)

def box29713_7_gram26 : Tree 12 := .split 4 0x604343a1a470a031 5 10 (-58513052997389) box29713_7_gram27 box29713_7_gram28
private theorem box29713_7_gram26_checked : box29713_7_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram26_run box29713_7_gram26_left_eq box29713_7_gram26_right_eq box29713_7_gram27_checked box29713_7_gram28_checked

private def box29713_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram25_right.bind (run row29713Orientation.signs 6 0xb18686b1b89161ba91a3a9b1))).map Grid.toRows)
private def box29713_7_gram29_run0 : Option (Grid 12) := box29713_7_gram29_run0Rows.map Grid.ofRows
private theorem box29713_7_gram29_run0_eq : (box29713_7_gram25_right.bind (run row29713Orientation.signs 6 0xb18686b1b89161ba91a3a9b1)) = box29713_7_gram29_run0 := by decide +kernel

private theorem box29713_7_gram29_run : box29713_7_gram25_right.bind (run row29713Orientation.signs 6 0xb18686b1b89161ba91a3a9b1) = box29713_7_gram29_run0 :=
  box29713_7_gram29_run0_eq

def box29713_7_gram29 : Tree 12 := .close 6 0xb18686b1b89161ba91a3a9b1
private theorem box29713_7_gram29_checked : box29713_7_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram29_run (by decide +kernel)

def box29713_7_gram25 : Tree 12 := .split 0 0x0 1 10 (134692814843184) box29713_7_gram26 box29713_7_gram29
private theorem box29713_7_gram25_checked : box29713_7_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box29713_7_gram25_run box29713_7_gram25_left_eq box29713_7_gram25_right_eq box29713_7_gram26_checked box29713_7_gram29_checked

private def box29713_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_7_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1))).map Grid.toRows)
private def box29713_7_gram30_run0 : Option (Grid 12) := box29713_7_gram30_run0Rows.map Grid.ofRows
private theorem box29713_7_gram30_run0_eq : (box29713_7_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1)) = box29713_7_gram30_run0 := by decide +kernel

private theorem box29713_7_gram30_run : box29713_7_gram24_right.bind (run row29713Orientation.signs 1 0xb6a1) = box29713_7_gram30_run0 :=
  box29713_7_gram30_run0_eq

def box29713_7_gram30 : Tree 12 := .close 1 0xb6a1
private theorem box29713_7_gram30_checked : box29713_7_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box29713_7_gram30_run (by decide +kernel)

def box29713_7_gram24 : Tree 12 := .split 6 0xa5b6b6a5b365a5b676b5b6a5 1 10 (154002538158324) box29713_7_gram25 box29713_7_gram30
private theorem box29713_7_gram24_checked : box29713_7_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram24_run box29713_7_gram24_left_eq box29713_7_gram24_right_eq box29713_7_gram25_checked box29713_7_gram30_checked

def box29713_7_gram18 : Tree 12 := .split 0 0x0 5 10 (-73532051877275) box29713_7_gram19 box29713_7_gram24
private theorem box29713_7_gram18_checked : box29713_7_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_7_gram18_run box29713_7_gram18_left_eq box29713_7_gram18_right_eq box29713_7_gram19_checked box29713_7_gram24_checked

def box29713_7_gram0 : Tree 12 := .split 3 0xa864b891a470 1 10 (115383091528045) box29713_7_gram1 box29713_7_gram18
private theorem box29713_7_gram0_checked : box29713_7_gram0.checkToFrom row29713Orientation.signs (fun _ => false) box29713_7_start = true :=
  Tree.checkToFrom_split_eq box29713_7_gram0_run box29713_7_gram0_left_eq box29713_7_gram0_right_eq box29713_7_gram1_checked box29713_7_gram18_checked

def box29713_7 : CoherenceTree 12 := .box box29713_7_gram0

theorem box29713_7_checked : box29713_7.withAngles row29713Pattern row29713Orientation.signs row29713Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29713Pattern) (s := row29713Orientation.signs) (cuts := row29713Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29713_7_gram0)
    box29713_7_start_eq box29713_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
