module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22827_9_start : Option (Grid 12) := box22827_9_startRows.map Grid.ofRows
private theorem box22827_9_start_eq : (some (angleStart row22827Pattern row22827Cuts (207851678114774, 208221114021707))) = box22827_9_start := by decide +kernel

private def box22827_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_start.bind (run row22827Orientation.signs 12 0xb375a674649064b9b3a9b1756184a3827382735143903280))).map Grid.toRows)
private def box22827_9_gram0_run0 : Option (Grid 12) := box22827_9_gram0_run0Rows.map Grid.ofRows
private theorem box22827_9_gram0_run0_eq : (box22827_9_start.bind (run row22827Orientation.signs 12 0xb375a674649064b9b3a9b1756184a3827382735143903280)) = box22827_9_gram0_run0 := by decide +kernel

private theorem box22827_9_gram0_run : box22827_9_start.bind (run row22827Orientation.signs 12 0xb375a674649064b9b3a9b1756184a3827382735143903280) = box22827_9_gram0_run0 :=
  box22827_9_gram0_run0_eq

private def box22827_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram0_run0 0 0 6 10 (96873342595088) false).map Grid.toRows)
private def box22827_9_gram0_left : Option (Grid 12) := box22827_9_gram0_leftRows.map Grid.ofRows
private theorem box22827_9_gram0_left_eq : splitChild? row22827Orientation.signs box22827_9_gram0_run0 0 0 6 10 (96873342595088) false = box22827_9_gram0_left := by decide +kernel

private def box22827_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram0_run0 0 0 6 10 (96873342595088) true).map Grid.toRows)
private def box22827_9_gram0_right : Option (Grid 12) := box22827_9_gram0_rightRows.map Grid.ofRows
private theorem box22827_9_gram0_right_eq : splitChild? row22827Orientation.signs box22827_9_gram0_run0 0 0 6 10 (96873342595088) true = box22827_9_gram0_right := by decide +kernel

private def box22827_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram0_left.bind (run row22827Orientation.signs 17 0x50213210215380322130321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box22827_9_gram1_run0 : Option (Grid 12) := box22827_9_gram1_run0Rows.map Grid.ofRows
private theorem box22827_9_gram1_run0_eq : (box22827_9_gram0_left.bind (run row22827Orientation.signs 17 0x50213210215380322130321021532130321021532130321021532130321021532130)) = box22827_9_gram1_run0 := by decide +kernel

private theorem box22827_9_gram1_run : box22827_9_gram0_left.bind (run row22827Orientation.signs 17 0x50213210215380322130321021532130321021532130321021532130321021532130) = box22827_9_gram1_run0 :=
  box22827_9_gram1_run0_eq

private def box22827_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram1_run0 0 0 6 10 (61184656500093) false).map Grid.toRows)
private def box22827_9_gram1_left : Option (Grid 12) := box22827_9_gram1_leftRows.map Grid.ofRows
private theorem box22827_9_gram1_left_eq : splitChild? row22827Orientation.signs box22827_9_gram1_run0 0 0 6 10 (61184656500093) false = box22827_9_gram1_left := by decide +kernel

private def box22827_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram1_run0 0 0 6 10 (61184656500093) true).map Grid.toRows)
private def box22827_9_gram1_right : Option (Grid 12) := box22827_9_gram1_rightRows.map Grid.ofRows
private theorem box22827_9_gram1_right_eq : splitChild? row22827Orientation.signs box22827_9_gram1_run0 0 0 6 10 (61184656500093) true = box22827_9_gram1_right := by decide +kernel

private def box22827_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_9_gram2_run0 : Option (Grid 12) := box22827_9_gram2_run0Rows.map Grid.ofRows
private theorem box22827_9_gram2_run0_eq : (box22827_9_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_9_gram2_run0 := by decide +kernel

private theorem box22827_9_gram2_run : box22827_9_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_9_gram2_run0 :=
  box22827_9_gram2_run0_eq

def box22827_9_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_9_gram2_checked : box22827_9_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_9_gram2_run (by decide +kernel)

private theorem box22827_9_gram3_run : box22827_9_gram1_right.bind (run row22827Orientation.signs 0 0x0) = box22827_9_gram1_right :=
  run_from_zero row22827Orientation.signs 0 box22827_9_gram1_right

private def box22827_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram1_right 0 0 4 6 (-56522518067879) false).map Grid.toRows)
private def box22827_9_gram3_left : Option (Grid 12) := box22827_9_gram3_leftRows.map Grid.ofRows
private theorem box22827_9_gram3_left_eq : splitChild? row22827Orientation.signs box22827_9_gram1_right 0 0 4 6 (-56522518067879) false = box22827_9_gram3_left := by decide +kernel

private def box22827_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram1_right 0 0 4 6 (-56522518067879) true).map Grid.toRows)
private def box22827_9_gram3_right : Option (Grid 12) := box22827_9_gram3_rightRows.map Grid.ofRows
private theorem box22827_9_gram3_right_eq : splitChild? row22827Orientation.signs box22827_9_gram1_right 0 0 4 6 (-56522518067879) true = box22827_9_gram3_right := by decide +kernel

private theorem box22827_9_gram4_run : box22827_9_gram3_left.bind (run row22827Orientation.signs 0 0x0) = box22827_9_gram3_left :=
  run_from_zero row22827Orientation.signs 0 box22827_9_gram3_left

private def box22827_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram3_left 0 0 6 10 (79028999547590) false).map Grid.toRows)
private def box22827_9_gram4_left : Option (Grid 12) := box22827_9_gram4_leftRows.map Grid.ofRows
private theorem box22827_9_gram4_left_eq : splitChild? row22827Orientation.signs box22827_9_gram3_left 0 0 6 10 (79028999547590) false = box22827_9_gram4_left := by decide +kernel

private def box22827_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram3_left 0 0 6 10 (79028999547590) true).map Grid.toRows)
private def box22827_9_gram4_right : Option (Grid 12) := box22827_9_gram4_rightRows.map Grid.ofRows
private theorem box22827_9_gram4_right_eq : splitChild? row22827Orientation.signs box22827_9_gram3_left 0 0 6 10 (79028999547590) true = box22827_9_gram4_right := by decide +kernel

private def box22827_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram4_left.bind (run row22827Orientation.signs 9 0x6194918485b698a6618498ba65b7b8a676a4))).map Grid.toRows)
private def box22827_9_gram5_run0 : Option (Grid 12) := box22827_9_gram5_run0Rows.map Grid.ofRows
private theorem box22827_9_gram5_run0_eq : (box22827_9_gram4_left.bind (run row22827Orientation.signs 9 0x6194918485b698a6618498ba65b7b8a676a4)) = box22827_9_gram5_run0 := by decide +kernel

private theorem box22827_9_gram5_run : box22827_9_gram4_left.bind (run row22827Orientation.signs 9 0x6194918485b698a6618498ba65b7b8a676a4) = box22827_9_gram5_run0 :=
  box22827_9_gram5_run0_eq

private def box22827_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram5_run0 0 0 4 6 (-72035791899269) false).map Grid.toRows)
private def box22827_9_gram5_left : Option (Grid 12) := box22827_9_gram5_leftRows.map Grid.ofRows
private theorem box22827_9_gram5_left_eq : splitChild? row22827Orientation.signs box22827_9_gram5_run0 0 0 4 6 (-72035791899269) false = box22827_9_gram5_left := by decide +kernel

private def box22827_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram5_run0 0 0 4 6 (-72035791899269) true).map Grid.toRows)
private def box22827_9_gram5_right : Option (Grid 12) := box22827_9_gram5_rightRows.map Grid.ofRows
private theorem box22827_9_gram5_right_eq : splitChild? row22827Orientation.signs box22827_9_gram5_run0 0 0 4 6 (-72035791899269) true = box22827_9_gram5_right := by decide +kernel

private def box22827_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram5_left.bind (run row22827Orientation.signs 6 0x60747062409676a460949064))).map Grid.toRows)
private def box22827_9_gram6_run0 : Option (Grid 12) := box22827_9_gram6_run0Rows.map Grid.ofRows
private theorem box22827_9_gram6_run0_eq : (box22827_9_gram5_left.bind (run row22827Orientation.signs 6 0x60747062409676a460949064)) = box22827_9_gram6_run0 := by decide +kernel

private theorem box22827_9_gram6_run : box22827_9_gram5_left.bind (run row22827Orientation.signs 6 0x60747062409676a460949064) = box22827_9_gram6_run0 :=
  box22827_9_gram6_run0_eq

def box22827_9_gram6 : Tree 12 := .close 6 0x60747062409676a460949064
private theorem box22827_9_gram6_checked : box22827_9_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_9_gram6_run (by decide +kernel)

private def box22827_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram5_right.bind (run row22827Orientation.signs 32 0xb18787b5b1758532753287617321321073b9b3a8738521857194618481938571913085b7b9869186618497648764819384ba98a6b4a6b48676a491a4a964a1649064))).map Grid.toRows)
private def box22827_9_gram7_run0 : Option (Grid 12) := box22827_9_gram7_run0Rows.map Grid.ofRows
private theorem box22827_9_gram7_run0_eq : (box22827_9_gram5_right.bind (run row22827Orientation.signs 32 0xb18787b5b1758532753287617321321073b9b3a8738521857194618481938571913085b7b9869186618497648764819384ba98a6b4a6b48676a491a4a964a1649064)) = box22827_9_gram7_run0 := by decide +kernel

private def box22827_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram7_run0.bind (run row22827Orientation.signs 1 0xb187))).map Grid.toRows)
private def box22827_9_gram7_run32 : Option (Grid 12) := box22827_9_gram7_run32Rows.map Grid.ofRows
private theorem box22827_9_gram7_run32_eq : (box22827_9_gram7_run0.bind (run row22827Orientation.signs 1 0xb187)) = box22827_9_gram7_run32 := by decide +kernel

private theorem box22827_9_gram7_run : box22827_9_gram5_right.bind (run row22827Orientation.signs 33 0xb18787b5b1758532753287617321321073b9b3a8738521857194618481938571913085b7b9869186618497648764819384ba98a6b4a6b48676a491a4a964a1649064) = box22827_9_gram7_run32 :=
  run_from_eq row22827Orientation.signs 32 1 0xb18787b5b1758532753287617321321073b9b3a8738521857194618481938571913085b7b9869186618497648764819384ba98a6b4a6b48676a491a4a964a1649064 box22827_9_gram7_run0_eq (box22827_9_gram7_run32_eq)

def box22827_9_gram7 : Tree 12 := .close 33 0xb18787b5b1758532753287617321321073b9b3a8738521857194618481938571913085b7b9869186618497648764819384ba98a6b4a6b48676a491a4a964a1649064
private theorem box22827_9_gram7_checked : box22827_9_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_9_gram7_run (by decide +kernel)

def box22827_9_gram5 : Tree 12 := .split 9 0x6194918485b698a6618498ba65b7b8a676a4 4 6 (-72035791899269) box22827_9_gram6 box22827_9_gram7
private theorem box22827_9_gram5_checked : box22827_9_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_9_gram5_run box22827_9_gram5_left_eq box22827_9_gram5_right_eq box22827_9_gram6_checked box22827_9_gram7_checked

private def box22827_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram4_right.bind (run row22827Orientation.signs 10 0x91b7b37573b9b3a8a396976498ba63a8b8a676a4))).map Grid.toRows)
private def box22827_9_gram8_run0 : Option (Grid 12) := box22827_9_gram8_run0Rows.map Grid.ofRows
private theorem box22827_9_gram8_run0_eq : (box22827_9_gram4_right.bind (run row22827Orientation.signs 10 0x91b7b37573b9b3a8a396976498ba63a8b8a676a4)) = box22827_9_gram8_run0 := by decide +kernel

private theorem box22827_9_gram8_run : box22827_9_gram4_right.bind (run row22827Orientation.signs 10 0x91b7b37573b9b3a8a396976498ba63a8b8a676a4) = box22827_9_gram8_run0 :=
  box22827_9_gram8_run0_eq

private def box22827_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram8_run0 0 0 4 6 (-72035791899269) false).map Grid.toRows)
private def box22827_9_gram8_left : Option (Grid 12) := box22827_9_gram8_leftRows.map Grid.ofRows
private theorem box22827_9_gram8_left_eq : splitChild? row22827Orientation.signs box22827_9_gram8_run0 0 0 4 6 (-72035791899269) false = box22827_9_gram8_left := by decide +kernel

private def box22827_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram8_run0 0 0 4 6 (-72035791899269) true).map Grid.toRows)
private def box22827_9_gram8_right : Option (Grid 12) := box22827_9_gram8_rightRows.map Grid.ofRows
private theorem box22827_9_gram8_right_eq : splitChild? row22827Orientation.signs box22827_9_gram8_run0 0 0 4 6 (-72035791899269) true = box22827_9_gram8_right := by decide +kernel

private def box22827_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram8_left.bind (run row22827Orientation.signs 25 0x63b963b8b3a863a8a3b6b986b37563947532649043906310431073b9b9a698a64096b3866194609463846184a96497649064))).map Grid.toRows)
private def box22827_9_gram9_run0 : Option (Grid 12) := box22827_9_gram9_run0Rows.map Grid.ofRows
private theorem box22827_9_gram9_run0_eq : (box22827_9_gram8_left.bind (run row22827Orientation.signs 25 0x63b963b8b3a863a8a3b6b986b37563947532649043906310431073b9b9a698a64096b3866194609463846184a96497649064)) = box22827_9_gram9_run0 := by decide +kernel

private theorem box22827_9_gram9_run : box22827_9_gram8_left.bind (run row22827Orientation.signs 25 0x63b963b8b3a863a8a3b6b986b37563947532649043906310431073b9b9a698a64096b3866194609463846184a96497649064) = box22827_9_gram9_run0 :=
  box22827_9_gram9_run0_eq

def box22827_9_gram9 : Tree 12 := .close 25 0x63b963b8b3a863a8a3b6b986b37563947532649043906310431073b9b9a698a64096b3866194609463846184a96497649064
private theorem box22827_9_gram9_checked : box22827_9_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box22827_9_gram9_run (by decide +kernel)

private def box22827_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram8_right.bind (run row22827Orientation.signs 20 0x63b8b3a863a8a386b375b8937532a3b973b963b9b986b386b375753273b963b9b9a698a6a9649764))).map Grid.toRows)
private def box22827_9_gram10_run0 : Option (Grid 12) := box22827_9_gram10_run0Rows.map Grid.ofRows
private theorem box22827_9_gram10_run0_eq : (box22827_9_gram8_right.bind (run row22827Orientation.signs 20 0x63b8b3a863a8a386b375b8937532a3b973b963b9b986b386b375753273b963b9b9a698a6a9649764)) = box22827_9_gram10_run0 := by decide +kernel

private theorem box22827_9_gram10_run : box22827_9_gram8_right.bind (run row22827Orientation.signs 20 0x63b8b3a863a8a386b375b8937532a3b973b963b9b986b386b375753273b963b9b9a698a6a9649764) = box22827_9_gram10_run0 :=
  box22827_9_gram10_run0_eq

def box22827_9_gram10 : Tree 12 := .close 20 0x63b8b3a863a8a386b375b8937532a3b973b963b9b986b386b375753273b963b9b9a698a6a9649764
private theorem box22827_9_gram10_checked : box22827_9_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box22827_9_gram10_run (by decide +kernel)

def box22827_9_gram8 : Tree 12 := .split 10 0x91b7b37573b9b3a8a396976498ba63a8b8a676a4 4 6 (-72035791899269) box22827_9_gram9 box22827_9_gram10
private theorem box22827_9_gram8_checked : box22827_9_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box22827_9_gram8_run box22827_9_gram8_left_eq box22827_9_gram8_right_eq box22827_9_gram9_checked box22827_9_gram10_checked

def box22827_9_gram4 : Tree 12 := .split 0 0x0 6 10 (79028999547590) box22827_9_gram5 box22827_9_gram8
private theorem box22827_9_gram4_checked : box22827_9_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_9_gram4_run box22827_9_gram4_left_eq box22827_9_gram4_right_eq box22827_9_gram5_checked box22827_9_gram8_checked

private def box22827_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram3_right.bind (run row22827Orientation.signs 1 0x6194))).map Grid.toRows)
private def box22827_9_gram11_run0 : Option (Grid 12) := box22827_9_gram11_run0Rows.map Grid.ofRows
private theorem box22827_9_gram11_run0_eq : (box22827_9_gram3_right.bind (run row22827Orientation.signs 1 0x6194)) = box22827_9_gram11_run0 := by decide +kernel

private theorem box22827_9_gram11_run : box22827_9_gram3_right.bind (run row22827Orientation.signs 1 0x6194) = box22827_9_gram11_run0 :=
  box22827_9_gram11_run0_eq

private def box22827_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram11_run0 0 0 6 10 (79028999547590) false).map Grid.toRows)
private def box22827_9_gram11_left : Option (Grid 12) := box22827_9_gram11_leftRows.map Grid.ofRows
private theorem box22827_9_gram11_left_eq : splitChild? row22827Orientation.signs box22827_9_gram11_run0 0 0 6 10 (79028999547590) false = box22827_9_gram11_left := by decide +kernel

private def box22827_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram11_run0 0 0 6 10 (79028999547590) true).map Grid.toRows)
private def box22827_9_gram11_right : Option (Grid 12) := box22827_9_gram11_rightRows.map Grid.ofRows
private theorem box22827_9_gram11_right_eq : splitChild? row22827Orientation.signs box22827_9_gram11_run0 0 0 6 10 (79028999547590) true = box22827_9_gram11_right := by decide +kernel

private def box22827_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4))).map Grid.toRows)
private def box22827_9_gram12_run0 : Option (Grid 12) := box22827_9_gram12_run0Rows.map Grid.ofRows
private theorem box22827_9_gram12_run0_eq : (box22827_9_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4)) = box22827_9_gram12_run0 := by decide +kernel

private theorem box22827_9_gram12_run : box22827_9_gram11_left.bind (run row22827Orientation.signs 4 0x85b665b7b8a676a4) = box22827_9_gram12_run0 :=
  box22827_9_gram12_run0_eq

private def box22827_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram12_run0 0 0 4 6 (-41009244236489) false).map Grid.toRows)
private def box22827_9_gram12_left : Option (Grid 12) := box22827_9_gram12_leftRows.map Grid.ofRows
private theorem box22827_9_gram12_left_eq : splitChild? row22827Orientation.signs box22827_9_gram12_run0 0 0 4 6 (-41009244236489) false = box22827_9_gram12_left := by decide +kernel

private def box22827_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram12_run0 0 0 4 6 (-41009244236489) true).map Grid.toRows)
private def box22827_9_gram12_right : Option (Grid 12) := box22827_9_gram12_rightRows.map Grid.ofRows
private theorem box22827_9_gram12_right_eq : splitChild? row22827Orientation.signs box22827_9_gram12_run0 0 0 4 6 (-41009244236489) true = box22827_9_gram12_right := by decide +kernel

private def box22827_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram12_left.bind (run row22827Orientation.signs 12 0x825353828532857185b78764826484bab4a6b486427676a4))).map Grid.toRows)
private def box22827_9_gram13_run0 : Option (Grid 12) := box22827_9_gram13_run0Rows.map Grid.ofRows
private theorem box22827_9_gram13_run0_eq : (box22827_9_gram12_left.bind (run row22827Orientation.signs 12 0x825353828532857185b78764826484bab4a6b486427676a4)) = box22827_9_gram13_run0 := by decide +kernel

private theorem box22827_9_gram13_run : box22827_9_gram12_left.bind (run row22827Orientation.signs 12 0x825353828532857185b78764826484bab4a6b486427676a4) = box22827_9_gram13_run0 :=
  box22827_9_gram13_run0_eq

def box22827_9_gram13 : Tree 12 := .close 12 0x825353828532857185b78764826484bab4a6b486427676a4
private theorem box22827_9_gram13_checked : box22827_9_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box22827_9_gram13_run (by decide +kernel)

private def box22827_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram12_right.bind (run row22827Orientation.signs 10 0x82535382853285b7876482648510427676a48064))).map Grid.toRows)
private def box22827_9_gram14_run0 : Option (Grid 12) := box22827_9_gram14_run0Rows.map Grid.ofRows
private theorem box22827_9_gram14_run0_eq : (box22827_9_gram12_right.bind (run row22827Orientation.signs 10 0x82535382853285b7876482648510427676a48064)) = box22827_9_gram14_run0 := by decide +kernel

private theorem box22827_9_gram14_run : box22827_9_gram12_right.bind (run row22827Orientation.signs 10 0x82535382853285b7876482648510427676a48064) = box22827_9_gram14_run0 :=
  box22827_9_gram14_run0_eq

def box22827_9_gram14 : Tree 12 := .close 10 0x82535382853285b7876482648510427676a48064
private theorem box22827_9_gram14_checked : box22827_9_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box22827_9_gram14_run (by decide +kernel)

def box22827_9_gram12 : Tree 12 := .split 4 0x85b665b7b8a676a4 4 6 (-41009244236489) box22827_9_gram13 box22827_9_gram14
private theorem box22827_9_gram12_checked : box22827_9_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box22827_9_gram12_run box22827_9_gram12_left_eq box22827_9_gram12_right_eq box22827_9_gram13_checked box22827_9_gram14_checked

private def box22827_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6))).map Grid.toRows)
private def box22827_9_gram15_run0 : Option (Grid 12) := box22827_9_gram15_run0Rows.map Grid.ofRows
private theorem box22827_9_gram15_run0_eq : (box22827_9_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6)) = box22827_9_gram15_run0 := by decide +kernel

private theorem box22827_9_gram15_run : box22827_9_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6) = box22827_9_gram15_run0 :=
  box22827_9_gram15_run0_eq

private def box22827_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram15_run0 0 0 4 6 (-41009244236489) false).map Grid.toRows)
private def box22827_9_gram15_left : Option (Grid 12) := box22827_9_gram15_leftRows.map Grid.ofRows
private theorem box22827_9_gram15_left_eq : splitChild? row22827Orientation.signs box22827_9_gram15_run0 0 0 4 6 (-41009244236489) false = box22827_9_gram15_left := by decide +kernel

private def box22827_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_9_gram15_run0 0 0 4 6 (-41009244236489) true).map Grid.toRows)
private def box22827_9_gram15_right : Option (Grid 12) := box22827_9_gram15_rightRows.map Grid.ofRows
private theorem box22827_9_gram15_right_eq : splitChild? row22827Orientation.signs box22827_9_gram15_run0 0 0 4 6 (-41009244236489) true = box22827_9_gram15_right := by decide +kernel

private def box22827_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram15_left.bind (run row22827Orientation.signs 32 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986b386b375b175719481938032657173b963b991b798a6b986b386b186b175719491846184a9749864976487648264806484ba63a998a6b4a6b486427676a4a964))).map Grid.toRows)
private def box22827_9_gram16_run0 : Option (Grid 12) := box22827_9_gram16_run0Rows.map Grid.ofRows
private theorem box22827_9_gram16_run0_eq : (box22827_9_gram15_left.bind (run row22827Orientation.signs 32 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986b386b375b175719481938032657173b963b991b798a6b986b386b186b175719491846184a9749864976487648264806484ba63a998a6b4a6b486427676a4a964)) = box22827_9_gram16_run0 := by decide +kernel

private def box22827_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram16_run0.bind (run row22827Orientation.signs 32 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986))).map Grid.toRows)
private def box22827_9_gram16_run32 : Option (Grid 12) := box22827_9_gram16_run32Rows.map Grid.ofRows
private theorem box22827_9_gram16_run32_eq : (box22827_9_gram16_run0.bind (run row22827Orientation.signs 32 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986)) = box22827_9_gram16_run32 := by decide +kernel

private def box22827_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram16_run32.bind (run row22827Orientation.signs 22 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386))).map Grid.toRows)
private def box22827_9_gram16_run64 : Option (Grid 12) := box22827_9_gram16_run64Rows.map Grid.ofRows
private theorem box22827_9_gram16_run64_eq : (box22827_9_gram16_run32.bind (run row22827Orientation.signs 22 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386)) = box22827_9_gram16_run64 := by decide +kernel

private theorem box22827_9_gram16_run : box22827_9_gram15_left.bind (run row22827Orientation.signs 86 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986b386b375b175719481938032657173b963b991b798a6b986b386b186b175719491846184a9749864976487648264806484ba63a998a6b4a6b486427676a4a964) = box22827_9_gram16_run64 :=
  run_from_eq row22827Orientation.signs 32 54 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986b386b375b175719481938032657173b963b991b798a6b986b386b186b175719491846184a9749864976487648264806484ba63a998a6b4a6b486427676a4a964 box22827_9_gram16_run0_eq (run_from_eq row22827Orientation.signs 32 22 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986 box22827_9_gram16_run32_eq (box22827_9_gram16_run64_eq))

def box22827_9_gram16 : Tree 12 := .close 86 0xb283b2538253538285323210b3862185b375b8938193b2732153538285327532321073b963b985b791b7b386b18673b52185b375b1757194b89381932153538285327532321073b963b991b7b38673b52185b375b1757194215353828532851073b963b985b791b785b6b986b386b375b175719481938032657173b963b991b798a6b986b386b186b175719491846184a9749864976487648264806484ba63a998a6b4a6b486427676a4a964
private theorem box22827_9_gram16_checked : box22827_9_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box22827_9_gram16_run (by decide +kernel)

private def box22827_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram15_right.bind (run row22827Orientation.signs 22 0xb185b87581535382853275323285825353828532851085b7b18785b6876482648064657184a6427676a46184))).map Grid.toRows)
private def box22827_9_gram17_run0 : Option (Grid 12) := box22827_9_gram17_run0Rows.map Grid.ofRows
private theorem box22827_9_gram17_run0_eq : (box22827_9_gram15_right.bind (run row22827Orientation.signs 22 0xb185b87581535382853275323285825353828532851085b7b18785b6876482648064657184a6427676a46184)) = box22827_9_gram17_run0 := by decide +kernel

private theorem box22827_9_gram17_run : box22827_9_gram15_right.bind (run row22827Orientation.signs 22 0xb185b87581535382853275323285825353828532851085b7b18785b6876482648064657184a6427676a46184) = box22827_9_gram17_run0 :=
  box22827_9_gram17_run0_eq

def box22827_9_gram17 : Tree 12 := .close 22 0xb185b87581535382853275323285825353828532851085b7b18785b6876482648064657184a6427676a46184
private theorem box22827_9_gram17_checked : box22827_9_gram17.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box22827_9_gram17_run (by decide +kernel)

def box22827_9_gram15 : Tree 12 := .split 3 0x98ba63a8b8a6 4 6 (-41009244236489) box22827_9_gram16 box22827_9_gram17
private theorem box22827_9_gram15_checked : box22827_9_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box22827_9_gram15_run box22827_9_gram15_left_eq box22827_9_gram15_right_eq box22827_9_gram16_checked box22827_9_gram17_checked

def box22827_9_gram11 : Tree 12 := .split 1 0x6194 6 10 (79028999547590) box22827_9_gram12 box22827_9_gram15
private theorem box22827_9_gram11_checked : box22827_9_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_9_gram11_run box22827_9_gram11_left_eq box22827_9_gram11_right_eq box22827_9_gram12_checked box22827_9_gram15_checked

def box22827_9_gram3 : Tree 12 := .split 0 0x0 4 6 (-56522518067879) box22827_9_gram4 box22827_9_gram11
private theorem box22827_9_gram3_checked : box22827_9_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_9_gram3_run box22827_9_gram3_left_eq box22827_9_gram3_right_eq box22827_9_gram4_checked box22827_9_gram11_checked

def box22827_9_gram1 : Tree 12 := .split 17 0x50213210215380322130321021532130321021532130321021532130321021532130 6 10 (61184656500093) box22827_9_gram2 box22827_9_gram3
private theorem box22827_9_gram1_checked : box22827_9_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_9_gram1_run box22827_9_gram1_left_eq box22827_9_gram1_right_eq box22827_9_gram2_checked box22827_9_gram3_checked

private def box22827_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_9_gram0_right.bind (run row22827Orientation.signs 29 0x10636143436043ba63a9b3a863a8a3b6a386b37563a963a8a3b673b5619363a963a8a3b6b38691849832b87187212130321063a963a821532130))).map Grid.toRows)
private def box22827_9_gram18_run0 : Option (Grid 12) := box22827_9_gram18_run0Rows.map Grid.ofRows
private theorem box22827_9_gram18_run0_eq : (box22827_9_gram0_right.bind (run row22827Orientation.signs 29 0x10636143436043ba63a9b3a863a8a3b6a386b37563a963a8a3b673b5619363a963a8a3b6b38691849832b87187212130321063a963a821532130)) = box22827_9_gram18_run0 := by decide +kernel

private theorem box22827_9_gram18_run : box22827_9_gram0_right.bind (run row22827Orientation.signs 29 0x10636143436043ba63a9b3a863a8a3b6a386b37563a963a8a3b673b5619363a963a8a3b6b38691849832b87187212130321063a963a821532130) = box22827_9_gram18_run0 :=
  box22827_9_gram18_run0_eq

def box22827_9_gram18 : Tree 12 := .close 29 0x10636143436043ba63a9b3a863a8a3b6a386b37563a963a8a3b673b5619363a963a8a3b6b38691849832b87187212130321063a963a821532130
private theorem box22827_9_gram18_checked : box22827_9_gram18.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_9_gram18_run (by decide +kernel)

def box22827_9_gram0 : Tree 12 := .split 12 0xb375a674649064b9b3a9b1756184a3827382735143903280 6 10 (96873342595088) box22827_9_gram1 box22827_9_gram18
private theorem box22827_9_gram0_checked : box22827_9_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_9_start = true :=
  Tree.checkToFrom_split_eq box22827_9_gram0_run box22827_9_gram0_left_eq box22827_9_gram0_right_eq box22827_9_gram1_checked box22827_9_gram18_checked

def box22827_9 : CoherenceTree 12 := .box box22827_9_gram0

theorem box22827_9_checked : box22827_9.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22827_9_gram0)
    box22827_9_start_eq box22827_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
