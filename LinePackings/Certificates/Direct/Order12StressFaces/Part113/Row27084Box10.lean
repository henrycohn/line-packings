module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27084_10_start : Option (Grid 12) := box27084_10_startRows.map Grid.ofRows
private theorem box27084_10_start_eq : (some (angleStart row27084Pattern row27084Cuts (207482242207841, 207851678114774))) = box27084_10_start := by decide +kernel

private def box27084_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_start.bind (run row27084Orientation.signs 19 0xa25342313210b98282912150b4a864a8b3a84297a5b3a0436152b05260528491908190415021))).map Grid.toRows)
private def box27084_10_gram0_run0 : Option (Grid 12) := box27084_10_gram0_run0Rows.map Grid.ofRows
private theorem box27084_10_gram0_run0_eq : (box27084_10_start.bind (run row27084Orientation.signs 19 0xa25342313210b98282912150b4a864a8b3a84297a5b3a0436152b05260528491908190415021)) = box27084_10_gram0_run0 := by decide +kernel

private theorem box27084_10_gram0_run : box27084_10_start.bind (run row27084Orientation.signs 19 0xa25342313210b98282912150b4a864a8b3a84297a5b3a0436152b05260528491908190415021) = box27084_10_gram0_run0 :=
  box27084_10_gram0_run0_eq

private def box27084_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram0_run0 0 0 0 6 (119709687726510) false).map Grid.toRows)
private def box27084_10_gram0_left : Option (Grid 12) := box27084_10_gram0_leftRows.map Grid.ofRows
private theorem box27084_10_gram0_left_eq : splitChild? row27084Orientation.signs box27084_10_gram0_run0 0 0 0 6 (119709687726510) false = box27084_10_gram0_left := by decide +kernel

private def box27084_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram0_run0 0 0 0 6 (119709687726510) true).map Grid.toRows)
private def box27084_10_gram0_right : Option (Grid 12) := box27084_10_gram0_rightRows.map Grid.ofRows
private theorem box27084_10_gram0_right_eq : splitChild? row27084Orientation.signs box27084_10_gram0_run0 0 0 0 6 (119709687726510) true = box27084_10_gram0_right := by decide +kernel

private def box27084_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram0_left.bind (run row27084Orientation.signs 1 0xa062))).map Grid.toRows)
private def box27084_10_gram1_run0 : Option (Grid 12) := box27084_10_gram1_run0Rows.map Grid.ofRows
private theorem box27084_10_gram1_run0_eq : (box27084_10_gram0_left.bind (run row27084Orientation.signs 1 0xa062)) = box27084_10_gram1_run0 := by decide +kernel

private theorem box27084_10_gram1_run : box27084_10_gram0_left.bind (run row27084Orientation.signs 1 0xa062) = box27084_10_gram1_run0 :=
  box27084_10_gram1_run0_eq

private def box27084_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram1_run0 0 0 4 6 (-126746536451952) false).map Grid.toRows)
private def box27084_10_gram1_left : Option (Grid 12) := box27084_10_gram1_leftRows.map Grid.ofRows
private theorem box27084_10_gram1_left_eq : splitChild? row27084Orientation.signs box27084_10_gram1_run0 0 0 4 6 (-126746536451952) false = box27084_10_gram1_left := by decide +kernel

private def box27084_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram1_run0 0 0 4 6 (-126746536451952) true).map Grid.toRows)
private def box27084_10_gram1_right : Option (Grid 12) := box27084_10_gram1_rightRows.map Grid.ofRows
private theorem box27084_10_gram1_right_eq : splitChild? row27084Orientation.signs box27084_10_gram1_run0 0 0 4 6 (-126746536451952) true = box27084_10_gram1_right := by decide +kernel

private def box27084_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram1_left.bind (run row27084Orientation.signs 31 0x109890b680b6b0966094b9a3b043904286914290a940614090b642a6b496b09660a4b0a38692b982a06282916490219090b660a4b0a3b043a062b49660a4))).map Grid.toRows)
private def box27084_10_gram2_run0 : Option (Grid 12) := box27084_10_gram2_run0Rows.map Grid.ofRows
private theorem box27084_10_gram2_run0_eq : (box27084_10_gram1_left.bind (run row27084Orientation.signs 31 0x109890b680b6b0966094b9a3b043904286914290a940614090b642a6b496b09660a4b0a38692b982a06282916490219090b660a4b0a3b043a062b49660a4)) = box27084_10_gram2_run0 := by decide +kernel

private theorem box27084_10_gram2_run : box27084_10_gram1_left.bind (run row27084Orientation.signs 31 0x109890b680b6b0966094b9a3b043904286914290a940614090b642a6b496b09660a4b0a38692b982a06282916490219090b660a4b0a3b043a062b49660a4) = box27084_10_gram2_run0 :=
  box27084_10_gram2_run0_eq

def box27084_10_gram2 : Tree 12 := .close 31 0x109890b680b6b0966094b9a3b043904286914290a940614090b642a6b496b09660a4b0a38692b982a06282916490219090b660a4b0a3b043a062b49660a4
private theorem box27084_10_gram2_checked : box27084_10_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27084_10_gram2_run (by decide +kernel)

private def box27084_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram1_right.bind (run row27084Orientation.signs 10 0x90a6a096a09490b690a4b0a3b043b9a8b4a6a964))).map Grid.toRows)
private def box27084_10_gram3_run0 : Option (Grid 12) := box27084_10_gram3_run0Rows.map Grid.ofRows
private theorem box27084_10_gram3_run0_eq : (box27084_10_gram1_right.bind (run row27084Orientation.signs 10 0x90a6a096a09490b690a4b0a3b043b9a8b4a6a964)) = box27084_10_gram3_run0 := by decide +kernel

private theorem box27084_10_gram3_run : box27084_10_gram1_right.bind (run row27084Orientation.signs 10 0x90a6a096a09490b690a4b0a3b043b9a8b4a6a964) = box27084_10_gram3_run0 :=
  box27084_10_gram3_run0_eq

def box27084_10_gram3 : Tree 12 := .close 10 0x90a6a096a09490b690a4b0a3b043b9a8b4a6a964
private theorem box27084_10_gram3_checked : box27084_10_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27084_10_gram3_run (by decide +kernel)

def box27084_10_gram1 : Tree 12 := .split 1 0xa062 4 6 (-126746536451952) box27084_10_gram2 box27084_10_gram3
private theorem box27084_10_gram1_checked : box27084_10_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27084_10_gram1_run box27084_10_gram1_left_eq box27084_10_gram1_right_eq box27084_10_gram2_checked box27084_10_gram3_checked

private def box27084_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram0_right.bind (run row27084Orientation.signs 2 0x70626120))).map Grid.toRows)
private def box27084_10_gram4_run0 : Option (Grid 12) := box27084_10_gram4_run0Rows.map Grid.ofRows
private theorem box27084_10_gram4_run0_eq : (box27084_10_gram0_right.bind (run row27084Orientation.signs 2 0x70626120)) = box27084_10_gram4_run0 := by decide +kernel

private theorem box27084_10_gram4_run : box27084_10_gram0_right.bind (run row27084Orientation.signs 2 0x70626120) = box27084_10_gram4_run0 :=
  box27084_10_gram4_run0_eq

private def box27084_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram4_run0 0 0 4 6 (-126746536451952) false).map Grid.toRows)
private def box27084_10_gram4_left : Option (Grid 12) := box27084_10_gram4_leftRows.map Grid.ofRows
private theorem box27084_10_gram4_left_eq : splitChild? row27084Orientation.signs box27084_10_gram4_run0 0 0 4 6 (-126746536451952) false = box27084_10_gram4_left := by decide +kernel

private def box27084_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram4_run0 0 0 4 6 (-126746536451952) true).map Grid.toRows)
private def box27084_10_gram4_right : Option (Grid 12) := box27084_10_gram4_rightRows.map Grid.ofRows
private theorem box27084_10_gram4_right_eq : splitChild? row27084Orientation.signs box27084_10_gram4_run0 0 0 4 6 (-126746536451952) true = box27084_10_gram4_right := by decide +kernel

private def box27084_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496))).map Grid.toRows)
private def box27084_10_gram5_run0 : Option (Grid 12) := box27084_10_gram5_run0Rows.map Grid.ofRows
private theorem box27084_10_gram5_run0_eq : (box27084_10_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496)) = box27084_10_gram5_run0 := by decide +kernel

private theorem box27084_10_gram5_run : box27084_10_gram4_left.bind (run row27084Orientation.signs 2 0xb043b496) = box27084_10_gram5_run0 :=
  box27084_10_gram5_run0_eq

private def box27084_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram5_run0 0 0 0 6 (163780682920642) false).map Grid.toRows)
private def box27084_10_gram5_left : Option (Grid 12) := box27084_10_gram5_leftRows.map Grid.ofRows
private theorem box27084_10_gram5_left_eq : splitChild? row27084Orientation.signs box27084_10_gram5_run0 0 0 0 6 (163780682920642) false = box27084_10_gram5_left := by decide +kernel

private def box27084_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram5_run0 0 0 0 6 (163780682920642) true).map Grid.toRows)
private def box27084_10_gram5_right : Option (Grid 12) := box27084_10_gram5_rightRows.map Grid.ofRows
private theorem box27084_10_gram5_right_eq : splitChild? row27084Orientation.signs box27084_10_gram5_run0 0 0 0 6 (163780682920642) true = box27084_10_gram5_right := by decide +kernel

private def box27084_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram5_left.bind (run row27084Orientation.signs 32 0x42a7a297423197a074a07490a290a94021404230321090b6a0b43294b043a06242319321a2902190a940321090b642a6b496b9867092869186a0219090b6b0a380a3a0626140))).map Grid.toRows)
private def box27084_10_gram6_run0 : Option (Grid 12) := box27084_10_gram6_run0Rows.map Grid.ofRows
private theorem box27084_10_gram6_run0_eq : (box27084_10_gram5_left.bind (run row27084Orientation.signs 32 0x42a7a297423197a074a07490a290a94021404230321090b6a0b43294b043a06242319321a2902190a940321090b642a6b496b9867092869186a0219090b6b0a380a3a0626140)) = box27084_10_gram6_run0 := by decide +kernel

private def box27084_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram6_run0.bind (run row27084Orientation.signs 3 0x42a7a2974231))).map Grid.toRows)
private def box27084_10_gram6_run32 : Option (Grid 12) := box27084_10_gram6_run32Rows.map Grid.ofRows
private theorem box27084_10_gram6_run32_eq : (box27084_10_gram6_run0.bind (run row27084Orientation.signs 3 0x42a7a2974231)) = box27084_10_gram6_run32 := by decide +kernel

private theorem box27084_10_gram6_run : box27084_10_gram5_left.bind (run row27084Orientation.signs 35 0x42a7a297423197a074a07490a290a94021404230321090b6a0b43294b043a06242319321a2902190a940321090b642a6b496b9867092869186a0219090b6b0a380a3a0626140) = box27084_10_gram6_run32 :=
  run_from_eq row27084Orientation.signs 32 3 0x42a7a297423197a074a07490a290a94021404230321090b6a0b43294b043a06242319321a2902190a940321090b642a6b496b9867092869186a0219090b6b0a380a3a0626140 box27084_10_gram6_run0_eq (box27084_10_gram6_run32_eq)

def box27084_10_gram6 : Tree 12 := .close 35 0x42a7a297423197a074a07490a290a94021404230321090b6a0b43294b043a06242319321a2902190a940321090b642a6b496b9867092869186a0219090b6b0a380a3a0626140
private theorem box27084_10_gram6_checked : box27084_10_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27084_10_gram6_run (by decide +kernel)

private def box27084_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram5_right.bind (run row27084Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27084_10_gram7_run0 : Option (Grid 12) := box27084_10_gram7_run0Rows.map Grid.ofRows
private theorem box27084_10_gram7_run0_eq : (box27084_10_gram5_right.bind (run row27084Orientation.signs 1 0x6120)) = box27084_10_gram7_run0 := by decide +kernel

private theorem box27084_10_gram7_run : box27084_10_gram5_right.bind (run row27084Orientation.signs 1 0x6120) = box27084_10_gram7_run0 :=
  box27084_10_gram7_run0_eq

private def box27084_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram7_run0 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box27084_10_gram7_left : Option (Grid 12) := box27084_10_gram7_leftRows.map Grid.ofRows
private theorem box27084_10_gram7_left_eq : splitChild? row27084Orientation.signs box27084_10_gram7_run0 0 0 4 6 (-167299107283363) false = box27084_10_gram7_left := by decide +kernel

private def box27084_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram7_run0 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box27084_10_gram7_right : Option (Grid 12) := box27084_10_gram7_rightRows.map Grid.ofRows
private theorem box27084_10_gram7_right_eq : splitChild? row27084Orientation.signs box27084_10_gram7_run0 0 0 4 6 (-167299107283363) true = box27084_10_gram7_right := by decide +kernel

private def box27084_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram7_left.bind (run row27084Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27084_10_gram8_run0 : Option (Grid 12) := box27084_10_gram8_run0Rows.map Grid.ofRows
private theorem box27084_10_gram8_run0_eq : (box27084_10_gram7_left.bind (run row27084Orientation.signs 1 0x6041)) = box27084_10_gram8_run0 := by decide +kernel

private theorem box27084_10_gram8_run : box27084_10_gram7_left.bind (run row27084Orientation.signs 1 0x6041) = box27084_10_gram8_run0 :=
  box27084_10_gram8_run0_eq

def box27084_10_gram8 : Tree 12 := .close 1 0x6041
private theorem box27084_10_gram8_checked : box27084_10_gram8.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27084_10_gram8_run (by decide +kernel)

private def box27084_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram7_right.bind (run row27084Orientation.signs 9 0x32404230321032944231214093ba42a6a964))).map Grid.toRows)
private def box27084_10_gram9_run0 : Option (Grid 12) := box27084_10_gram9_run0Rows.map Grid.ofRows
private theorem box27084_10_gram9_run0_eq : (box27084_10_gram7_right.bind (run row27084Orientation.signs 9 0x32404230321032944231214093ba42a6a964)) = box27084_10_gram9_run0 := by decide +kernel

private theorem box27084_10_gram9_run : box27084_10_gram7_right.bind (run row27084Orientation.signs 9 0x32404230321032944231214093ba42a6a964) = box27084_10_gram9_run0 :=
  box27084_10_gram9_run0_eq

def box27084_10_gram9 : Tree 12 := .close 9 0x32404230321032944231214093ba42a6a964
private theorem box27084_10_gram9_checked : box27084_10_gram9.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27084_10_gram9_run (by decide +kernel)

def box27084_10_gram7 : Tree 12 := .split 1 0x6120 4 6 (-167299107283363) box27084_10_gram8 box27084_10_gram9
private theorem box27084_10_gram7_checked : box27084_10_gram7.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27084_10_gram7_run box27084_10_gram7_left_eq box27084_10_gram7_right_eq box27084_10_gram8_checked box27084_10_gram9_checked

def box27084_10_gram5 : Tree 12 := .split 2 0xb043b496 0 6 (163780682920642) box27084_10_gram6 box27084_10_gram7
private theorem box27084_10_gram5_checked : box27084_10_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27084_10_gram5_run box27084_10_gram5_left_eq box27084_10_gram5_right_eq box27084_10_gram6_checked box27084_10_gram7_checked

private def box27084_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram4_right.bind (run row27084Orientation.signs 2 0xb9a8a964))).map Grid.toRows)
private def box27084_10_gram10_run0 : Option (Grid 12) := box27084_10_gram10_run0Rows.map Grid.ofRows
private theorem box27084_10_gram10_run0_eq : (box27084_10_gram4_right.bind (run row27084Orientation.signs 2 0xb9a8a964)) = box27084_10_gram10_run0 := by decide +kernel

private theorem box27084_10_gram10_run : box27084_10_gram4_right.bind (run row27084Orientation.signs 2 0xb9a8a964) = box27084_10_gram10_run0 :=
  box27084_10_gram10_run0_eq

private def box27084_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram10_run0 0 0 0 6 (163780682920642) false).map Grid.toRows)
private def box27084_10_gram10_left : Option (Grid 12) := box27084_10_gram10_leftRows.map Grid.ofRows
private theorem box27084_10_gram10_left_eq : splitChild? row27084Orientation.signs box27084_10_gram10_run0 0 0 0 6 (163780682920642) false = box27084_10_gram10_left := by decide +kernel

private def box27084_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram10_run0 0 0 0 6 (163780682920642) true).map Grid.toRows)
private def box27084_10_gram10_right : Option (Grid 12) := box27084_10_gram10_rightRows.map Grid.ofRows
private theorem box27084_10_gram10_right_eq : splitChild? row27084Orientation.signs box27084_10_gram10_run0 0 0 0 6 (163780682920642) true = box27084_10_gram10_right := by decide +kernel

private def box27084_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram10_left.bind (run row27084Orientation.signs 8 0x8130812080bab096a09690a4b0a3a062))).map Grid.toRows)
private def box27084_10_gram11_run0 : Option (Grid 12) := box27084_10_gram11_run0Rows.map Grid.ofRows
private theorem box27084_10_gram11_run0_eq : (box27084_10_gram10_left.bind (run row27084Orientation.signs 8 0x8130812080bab096a09690a4b0a3a062)) = box27084_10_gram11_run0 := by decide +kernel

private theorem box27084_10_gram11_run : box27084_10_gram10_left.bind (run row27084Orientation.signs 8 0x8130812080bab096a09690a4b0a3a062) = box27084_10_gram11_run0 :=
  box27084_10_gram11_run0_eq

def box27084_10_gram11 : Tree 12 := .close 8 0x8130812080bab096a09690a4b0a3a062
private theorem box27084_10_gram11_checked : box27084_10_gram11.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27084_10_gram11_run (by decide +kernel)

private theorem box27084_10_gram12_run : box27084_10_gram10_right.bind (run row27084Orientation.signs 0 0x0) = box27084_10_gram10_right :=
  run_from_zero row27084Orientation.signs 0 box27084_10_gram10_right

private def box27084_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram10_right 0 0 4 6 (-86193965620541) false).map Grid.toRows)
private def box27084_10_gram12_left : Option (Grid 12) := box27084_10_gram12_leftRows.map Grid.ofRows
private theorem box27084_10_gram12_left_eq : splitChild? row27084Orientation.signs box27084_10_gram10_right 0 0 4 6 (-86193965620541) false = box27084_10_gram12_left := by decide +kernel

private def box27084_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_10_gram10_right 0 0 4 6 (-86193965620541) true).map Grid.toRows)
private def box27084_10_gram12_right : Option (Grid 12) := box27084_10_gram12_rightRows.map Grid.ofRows
private theorem box27084_10_gram12_right_eq : splitChild? row27084Orientation.signs box27084_10_gram10_right 0 0 4 6 (-86193965620541) true = box27084_10_gram12_right := by decide +kernel

private def box27084_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram12_left.bind (run row27084Orientation.signs 9 0x32404230321032944231214093a842a6a964))).map Grid.toRows)
private def box27084_10_gram13_run0 : Option (Grid 12) := box27084_10_gram13_run0Rows.map Grid.ofRows
private theorem box27084_10_gram13_run0_eq : (box27084_10_gram12_left.bind (run row27084Orientation.signs 9 0x32404230321032944231214093a842a6a964)) = box27084_10_gram13_run0 := by decide +kernel

private theorem box27084_10_gram13_run : box27084_10_gram12_left.bind (run row27084Orientation.signs 9 0x32404230321032944231214093a842a6a964) = box27084_10_gram13_run0 :=
  box27084_10_gram13_run0_eq

def box27084_10_gram13 : Tree 12 := .close 9 0x32404230321032944231214093a842a6a964
private theorem box27084_10_gram13_checked : box27084_10_gram13.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27084_10_gram13_run (by decide +kernel)

private def box27084_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_10_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964))).map Grid.toRows)
private def box27084_10_gram14_run0 : Option (Grid 12) := box27084_10_gram14_run0Rows.map Grid.ofRows
private theorem box27084_10_gram14_run0_eq : (box27084_10_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964)) = box27084_10_gram14_run0 := by decide +kernel

private theorem box27084_10_gram14_run : box27084_10_gram12_right.bind (run row27084Orientation.signs 2 0xa097a964) = box27084_10_gram14_run0 :=
  box27084_10_gram14_run0_eq

def box27084_10_gram14 : Tree 12 := .close 2 0xa097a964
private theorem box27084_10_gram14_checked : box27084_10_gram14.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27084_10_gram14_run (by decide +kernel)

def box27084_10_gram12 : Tree 12 := .split 0 0x0 4 6 (-86193965620541) box27084_10_gram13 box27084_10_gram14
private theorem box27084_10_gram12_checked : box27084_10_gram12.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27084_10_gram12_run box27084_10_gram12_left_eq box27084_10_gram12_right_eq box27084_10_gram13_checked box27084_10_gram14_checked

def box27084_10_gram10 : Tree 12 := .split 2 0xb9a8a964 0 6 (163780682920642) box27084_10_gram11 box27084_10_gram12
private theorem box27084_10_gram10_checked : box27084_10_gram10.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27084_10_gram10_run box27084_10_gram10_left_eq box27084_10_gram10_right_eq box27084_10_gram11_checked box27084_10_gram12_checked

def box27084_10_gram4 : Tree 12 := .split 2 0x70626120 4 6 (-126746536451952) box27084_10_gram5 box27084_10_gram10
private theorem box27084_10_gram4_checked : box27084_10_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_10_gram4_run box27084_10_gram4_left_eq box27084_10_gram4_right_eq box27084_10_gram5_checked box27084_10_gram10_checked

def box27084_10_gram0 : Tree 12 := .split 19 0xa25342313210b98282912150b4a864a8b3a84297a5b3a0436152b05260528491908190415021 0 6 (119709687726510) box27084_10_gram1 box27084_10_gram4
private theorem box27084_10_gram0_checked : box27084_10_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_10_start = true :=
  Tree.checkToFrom_split_eq box27084_10_gram0_run box27084_10_gram0_left_eq box27084_10_gram0_right_eq box27084_10_gram1_checked box27084_10_gram4_checked

def box27084_10 : CoherenceTree 12 := .box box27084_10_gram0

theorem box27084_10_checked : box27084_10.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27084_10_gram0)
    box27084_10_start_eq box27084_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
