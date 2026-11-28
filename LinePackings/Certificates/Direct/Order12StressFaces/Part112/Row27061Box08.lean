module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27061_8_start : Option (Grid 12) := box27061_8_startRows.map Grid.ofRows
private theorem box27061_8_start_eq : (some (angleStart row27061Pattern row27061Cuts (206743370393976, 207112806300908))) = box27061_8_start := by decide +kernel

private def box27061_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_start.bind (run row27061Orientation.signs 11 0xa041924061a4a964a653a04390438491b06190416031))).map Grid.toRows)
private def box27061_8_gram0_run0 : Option (Grid 12) := box27061_8_gram0_run0Rows.map Grid.ofRows
private theorem box27061_8_gram0_run0_eq : (box27061_8_start.bind (run row27061Orientation.signs 11 0xa041924061a4a964a653a04390438491b06190416031)) = box27061_8_gram0_run0 := by decide +kernel

private theorem box27061_8_gram0_run : box27061_8_start.bind (run row27061Orientation.signs 11 0xa041924061a4a964a653a04390438491b06190416031) = box27061_8_gram0_run0 :=
  box27061_8_gram0_run0_eq

private def box27061_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram0_run0 0 0 4 11 (-110427928860421) false).map Grid.toRows)
private def box27061_8_gram0_left : Option (Grid 12) := box27061_8_gram0_leftRows.map Grid.ofRows
private theorem box27061_8_gram0_left_eq : splitChild? row27061Orientation.signs box27061_8_gram0_run0 0 0 4 11 (-110427928860421) false = box27061_8_gram0_left := by decide +kernel

private def box27061_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram0_run0 0 0 4 11 (-110427928860421) true).map Grid.toRows)
private def box27061_8_gram0_right : Option (Grid 12) := box27061_8_gram0_rightRows.map Grid.ofRows
private theorem box27061_8_gram0_right_eq : splitChild? row27061Orientation.signs box27061_8_gram0_run0 0 0 4 11 (-110427928860421) true = box27061_8_gram0_right := by decide +kernel

private def box27061_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_8_gram1_run0 : Option (Grid 12) := box27061_8_gram1_run0Rows.map Grid.ofRows
private theorem box27061_8_gram1_run0_eq : (box27061_8_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64)) = box27061_8_gram1_run0 := by decide +kernel

private theorem box27061_8_gram1_run : box27061_8_gram0_left.bind (run row27061Orientation.signs 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64) = box27061_8_gram1_run0 :=
  box27061_8_gram1_run0_eq

def box27061_8_gram1 : Tree 12 := .close 13 0xb4a0b490a0b490b4b094b4a39043b3a993b6b3a4b0a4b394ba64
private theorem box27061_8_gram1_checked : box27061_8_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_8_gram1_run (by decide +kernel)

private theorem box27061_8_gram2_run : box27061_8_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_8_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_8_gram0_right

private def box27061_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram0_right 0 0 1 11 (76946456735438) false).map Grid.toRows)
private def box27061_8_gram2_left : Option (Grid 12) := box27061_8_gram2_leftRows.map Grid.ofRows
private theorem box27061_8_gram2_left_eq : splitChild? row27061Orientation.signs box27061_8_gram0_right 0 0 1 11 (76946456735438) false = box27061_8_gram2_left := by decide +kernel

private def box27061_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram0_right 0 0 1 11 (76946456735438) true).map Grid.toRows)
private def box27061_8_gram2_right : Option (Grid 12) := box27061_8_gram2_rightRows.map Grid.ofRows
private theorem box27061_8_gram2_right_eq : splitChild? row27061Orientation.signs box27061_8_gram0_right 0 0 1 11 (76946456735438) true = box27061_8_gram2_right := by decide +kernel

private def box27061_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1))).map Grid.toRows)
private def box27061_8_gram3_run0 : Option (Grid 12) := box27061_8_gram3_run0Rows.map Grid.ofRows
private theorem box27061_8_gram3_run0_eq : (box27061_8_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1)) = box27061_8_gram3_run0 := by decide +kernel

private theorem box27061_8_gram3_run : box27061_8_gram2_left.bind (run row27061Orientation.signs 2 0xb96496b1) = box27061_8_gram3_run0 :=
  box27061_8_gram3_run0_eq

def box27061_8_gram3 : Tree 12 := .close 2 0xb96496b1
private theorem box27061_8_gram3_checked : box27061_8_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_8_gram3_run (by decide +kernel)

private def box27061_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_8_gram4_run0 : Option (Grid 12) := box27061_8_gram4_run0Rows.map Grid.ofRows
private theorem box27061_8_gram4_run0_eq : (box27061_8_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_8_gram4_run0 := by decide +kernel

private theorem box27061_8_gram4_run : box27061_8_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_8_gram4_run0 :=
  box27061_8_gram4_run0_eq

private def box27061_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram4_run0 0 0 4 11 (-66329481629257) false).map Grid.toRows)
private def box27061_8_gram4_left : Option (Grid 12) := box27061_8_gram4_leftRows.map Grid.ofRows
private theorem box27061_8_gram4_left_eq : splitChild? row27061Orientation.signs box27061_8_gram4_run0 0 0 4 11 (-66329481629257) false = box27061_8_gram4_left := by decide +kernel

private def box27061_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram4_run0 0 0 4 11 (-66329481629257) true).map Grid.toRows)
private def box27061_8_gram4_right : Option (Grid 12) := box27061_8_gram4_rightRows.map Grid.ofRows
private theorem box27061_8_gram4_right_eq : splitChild? row27061Orientation.signs box27061_8_gram4_run0 0 0 4 11 (-66329481629257) true = box27061_8_gram4_right := by decide +kernel

private def box27061_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394))).map Grid.toRows)
private def box27061_8_gram5_run0 : Option (Grid 12) := box27061_8_gram5_run0Rows.map Grid.ofRows
private theorem box27061_8_gram5_run0_eq : (box27061_8_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394)) = box27061_8_gram5_run0 := by decide +kernel

private theorem box27061_8_gram5_run : box27061_8_gram4_left.bind (run row27061Orientation.signs 3 0x96b4b3a4b394) = box27061_8_gram5_run0 :=
  box27061_8_gram5_run0_eq

private def box27061_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram5_run0 0 0 1 11 (104036677440555) false).map Grid.toRows)
private def box27061_8_gram5_left : Option (Grid 12) := box27061_8_gram5_leftRows.map Grid.ofRows
private theorem box27061_8_gram5_left_eq : splitChild? row27061Orientation.signs box27061_8_gram5_run0 0 0 1 11 (104036677440555) false = box27061_8_gram5_left := by decide +kernel

private def box27061_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram5_run0 0 0 1 11 (104036677440555) true).map Grid.toRows)
private def box27061_8_gram5_right : Option (Grid 12) := box27061_8_gram5_rightRows.map Grid.ofRows
private theorem box27061_8_gram5_right_eq : splitChild? row27061Orientation.signs box27061_8_gram5_run0 0 0 1 11 (104036677440555) true = box27061_8_gram5_right := by decide +kernel

private def box27061_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram5_left.bind (run row27061Orientation.signs 32 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a290219082a792b693a490a46394a194a094a96496b1a891869182919281a290216082a761a490a4a194a094a964a653a8916031a29092b690a46394a194a094a96496b1))).map Grid.toRows)
private def box27061_8_gram6_run0 : Option (Grid 12) := box27061_8_gram6_run0Rows.map Grid.ofRows
private theorem box27061_8_gram6_run0_eq : (box27061_8_gram5_left.bind (run row27061Orientation.signs 32 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a290219082a792b693a490a46394a194a094a96496b1a891869182919281a290216082a761a490a4a194a094a964a653a8916031a29092b690a46394a194a094a96496b1)) = box27061_8_gram6_run0 := by decide +kernel

private def box27061_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram6_run0.bind (run row27061Orientation.signs 32 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a2902190))).map Grid.toRows)
private def box27061_8_gram6_run32 : Option (Grid 12) := box27061_8_gram6_run32Rows.map Grid.ofRows
private theorem box27061_8_gram6_run32_eq : (box27061_8_gram6_run0.bind (run row27061Orientation.signs 32 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a2902190)) = box27061_8_gram6_run32 := by decide +kernel

private def box27061_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram6_run32.bind (run row27061Orientation.signs 10 0xa087a86370828062869182919681926160318621))).map Grid.toRows)
private def box27061_8_gram6_run64 : Option (Grid 12) := box27061_8_gram6_run64Rows.map Grid.ofRows
private theorem box27061_8_gram6_run64_eq : (box27061_8_gram6_run32.bind (run row27061Orientation.signs 10 0xa087a86370828062869182919681926160318621)) = box27061_8_gram6_run64 := by decide +kernel

private theorem box27061_8_gram6_run : box27061_8_gram5_left.bind (run row27061Orientation.signs 74 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a290219082a792b693a490a46394a194a094a96496b1a891869182919281a290216082a761a490a4a194a094a964a653a8916031a29092b690a46394a194a094a96496b1) = box27061_8_gram6_run64 :=
  run_from_eq row27061Orientation.signs 32 42 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a290219082a792b693a490a46394a194a094a96496b1a891869182919281a290216082a761a490a4a194a094a964a653a8916031a29092b690a46394a194a094a96496b1 box27061_8_gram6_run0_eq (run_from_eq row27061Orientation.signs 32 10 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a2902190 box27061_8_gram6_run32_eq (box27061_8_gram6_run64_eq))

def box27061_8_gram6 : Tree 12 := .close 74 0xa087a86370828062869182919681926160318621602121306120321082a7a28732b66394804396b1a891b29180919281b36192616031a2902190612082a790a4a9648493a653a8919281926182616031a290219082a792b693a490a46394a194a094a96496b1a891869182919281a290216082a761a490a4a194a094a964a653a8916031a29092b690a46394a194a094a96496b1
private theorem box27061_8_gram6_checked : box27061_8_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_8_gram6_run (by decide +kernel)

private def box27061_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram5_right.bind (run row27061Orientation.signs 9 0x3210216090a48691a0416031a1b561b5b261))).map Grid.toRows)
private def box27061_8_gram7_run0 : Option (Grid 12) := box27061_8_gram7_run0Rows.map Grid.ofRows
private theorem box27061_8_gram7_run0_eq : (box27061_8_gram5_right.bind (run row27061Orientation.signs 9 0x3210216090a48691a0416031a1b561b5b261)) = box27061_8_gram7_run0 := by decide +kernel

private theorem box27061_8_gram7_run : box27061_8_gram5_right.bind (run row27061Orientation.signs 9 0x3210216090a48691a0416031a1b561b5b261) = box27061_8_gram7_run0 :=
  box27061_8_gram7_run0_eq

private def box27061_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram7_run0 0 0 4 11 (-88378705244839) false).map Grid.toRows)
private def box27061_8_gram7_left : Option (Grid 12) := box27061_8_gram7_leftRows.map Grid.ofRows
private theorem box27061_8_gram7_left_eq : splitChild? row27061Orientation.signs box27061_8_gram7_run0 0 0 4 11 (-88378705244839) false = box27061_8_gram7_left := by decide +kernel

private def box27061_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_8_gram7_run0 0 0 4 11 (-88378705244839) true).map Grid.toRows)
private def box27061_8_gram7_right : Option (Grid 12) := box27061_8_gram7_rightRows.map Grid.ofRows
private theorem box27061_8_gram7_right_eq : splitChild? row27061Orientation.signs box27061_8_gram7_run0 0 0 4 11 (-88378705244839) true = box27061_8_gram7_right := by decide +kernel

private def box27061_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram7_left.bind (run row27061Orientation.signs 23 0xa287a86386918291928192618621a2909240914021404230213092b642b632b6a6b496b4a0b490b4b3a4b0a4b041))).map Grid.toRows)
private def box27061_8_gram8_run0 : Option (Grid 12) := box27061_8_gram8_run0Rows.map Grid.ofRows
private theorem box27061_8_gram8_run0_eq : (box27061_8_gram7_left.bind (run row27061Orientation.signs 23 0xa287a86386918291928192618621a2909240914021404230213092b642b632b6a6b496b4a0b490b4b3a4b0a4b041)) = box27061_8_gram8_run0 := by decide +kernel

private theorem box27061_8_gram8_run : box27061_8_gram7_left.bind (run row27061Orientation.signs 23 0xa287a86386918291928192618621a2909240914021404230213092b642b632b6a6b496b4a0b490b4b3a4b0a4b041) = box27061_8_gram8_run0 :=
  box27061_8_gram8_run0_eq

def box27061_8_gram8 : Tree 12 := .close 23 0xa287a86386918291928192618621a2909240914021404230213092b642b632b6a6b496b4a0b490b4b3a4b0a4b041
private theorem box27061_8_gram8_checked : box27061_8_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27061_8_gram8_run (by decide +kernel)

private def box27061_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram7_right.bind (run row27061Orientation.signs 22 0x31202186826132618621219082a7a89186919281a29082a790a4a094a964a86381638691a29092b6a6b496b4))).map Grid.toRows)
private def box27061_8_gram9_run0 : Option (Grid 12) := box27061_8_gram9_run0Rows.map Grid.ofRows
private theorem box27061_8_gram9_run0_eq : (box27061_8_gram7_right.bind (run row27061Orientation.signs 22 0x31202186826132618621219082a7a89186919281a29082a790a4a094a964a86381638691a29092b6a6b496b4)) = box27061_8_gram9_run0 := by decide +kernel

private theorem box27061_8_gram9_run : box27061_8_gram7_right.bind (run row27061Orientation.signs 22 0x31202186826132618621219082a7a89186919281a29082a790a4a094a964a86381638691a29092b6a6b496b4) = box27061_8_gram9_run0 :=
  box27061_8_gram9_run0_eq

def box27061_8_gram9 : Tree 12 := .close 22 0x31202186826132618621219082a7a89186919281a29082a790a4a094a964a86381638691a29092b6a6b496b4
private theorem box27061_8_gram9_checked : box27061_8_gram9.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27061_8_gram9_run (by decide +kernel)

def box27061_8_gram7 : Tree 12 := .split 9 0x3210216090a48691a0416031a1b561b5b261 4 11 (-88378705244839) box27061_8_gram8 box27061_8_gram9
private theorem box27061_8_gram7_checked : box27061_8_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27061_8_gram7_run box27061_8_gram7_left_eq box27061_8_gram7_right_eq box27061_8_gram8_checked box27061_8_gram9_checked

def box27061_8_gram5 : Tree 12 := .split 3 0x96b4b3a4b394 1 11 (104036677440555) box27061_8_gram6 box27061_8_gram7
private theorem box27061_8_gram5_checked : box27061_8_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_8_gram5_run box27061_8_gram5_left_eq box27061_8_gram5_right_eq box27061_8_gram6_checked box27061_8_gram7_checked

private def box27061_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_8_gram4_right.bind (run row27061Orientation.signs 3 0x96b4b49696b4))).map Grid.toRows)
private def box27061_8_gram10_run0 : Option (Grid 12) := box27061_8_gram10_run0Rows.map Grid.ofRows
private theorem box27061_8_gram10_run0_eq : (box27061_8_gram4_right.bind (run row27061Orientation.signs 3 0x96b4b49696b4)) = box27061_8_gram10_run0 := by decide +kernel

private theorem box27061_8_gram10_run : box27061_8_gram4_right.bind (run row27061Orientation.signs 3 0x96b4b49696b4) = box27061_8_gram10_run0 :=
  box27061_8_gram10_run0_eq

def box27061_8_gram10 : Tree 12 := .close 3 0x96b4b49696b4
private theorem box27061_8_gram10_checked : box27061_8_gram10.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_8_gram10_run (by decide +kernel)

def box27061_8_gram4 : Tree 12 := .split 1 0xb261 4 11 (-66329481629257) box27061_8_gram5 box27061_8_gram10
private theorem box27061_8_gram4_checked : box27061_8_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_8_gram4_run box27061_8_gram4_left_eq box27061_8_gram4_right_eq box27061_8_gram5_checked box27061_8_gram10_checked

def box27061_8_gram2 : Tree 12 := .split 0 0x0 1 11 (76946456735438) box27061_8_gram3 box27061_8_gram4
private theorem box27061_8_gram2_checked : box27061_8_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_8_gram2_run box27061_8_gram2_left_eq box27061_8_gram2_right_eq box27061_8_gram3_checked box27061_8_gram4_checked

def box27061_8_gram0 : Tree 12 := .split 11 0xa041924061a4a964a653a04390438491b06190416031 4 11 (-110427928860421) box27061_8_gram1 box27061_8_gram2
private theorem box27061_8_gram0_checked : box27061_8_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_8_start = true :=
  Tree.checkToFrom_split_eq box27061_8_gram0_run box27061_8_gram0_left_eq box27061_8_gram0_right_eq box27061_8_gram1_checked box27061_8_gram2_checked

def box27061_8 : CoherenceTree 12 := .box box27061_8_gram0

theorem box27061_8_checked : box27061_8.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27061_8_gram0)
    box27061_8_start_eq box27061_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
