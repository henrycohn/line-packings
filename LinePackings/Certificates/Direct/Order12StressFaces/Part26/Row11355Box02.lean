module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11355_2_start : Option (Grid 12) := box11355_2_startRows.map Grid.ofRows
private theorem box11355_2_start_eq : (some (angleStart row11355Pattern row11355Cuts (204526754952379, 204896190859312))) = box11355_2_start := by decide +kernel

private def box11355_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_start.bind (run row11355Orientation.signs 5 0x97a1a3b797a676a1b361))).map Grid.toRows)
private def box11355_2_gram0_run0 : Option (Grid 12) := box11355_2_gram0_run0Rows.map Grid.ofRows
private theorem box11355_2_gram0_run0_eq : (box11355_2_start.bind (run row11355Orientation.signs 5 0x97a1a3b797a676a1b361)) = box11355_2_gram0_run0 := by decide +kernel

private theorem box11355_2_gram0_run : box11355_2_start.bind (run row11355Orientation.signs 5 0x97a1a3b797a676a1b361) = box11355_2_gram0_run0 :=
  box11355_2_gram0_run0_eq

private def box11355_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram0_run0 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11355_2_gram0_left : Option (Grid 12) := box11355_2_gram0_leftRows.map Grid.ofRows
private theorem box11355_2_gram0_left_eq : splitChild? row11355Orientation.signs box11355_2_gram0_run0 0 0 3 4 (99661251729819) false = box11355_2_gram0_left := by decide +kernel

private def box11355_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram0_run0 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11355_2_gram0_right : Option (Grid 12) := box11355_2_gram0_rightRows.map Grid.ofRows
private theorem box11355_2_gram0_right_eq : splitChild? row11355Orientation.signs box11355_2_gram0_run0 0 0 3 4 (99661251729819) true = box11355_2_gram0_right := by decide +kernel

private def box11355_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram0_left.bind (run row11355Orientation.signs 1 0x6341))).map Grid.toRows)
private def box11355_2_gram1_run0 : Option (Grid 12) := box11355_2_gram1_run0Rows.map Grid.ofRows
private theorem box11355_2_gram1_run0_eq : (box11355_2_gram0_left.bind (run row11355Orientation.signs 1 0x6341)) = box11355_2_gram1_run0 := by decide +kernel

private theorem box11355_2_gram1_run : box11355_2_gram0_left.bind (run row11355Orientation.signs 1 0x6341) = box11355_2_gram1_run0 :=
  box11355_2_gram1_run0_eq

private def box11355_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram1_run0 0 0 3 10 (-93833581701092) false).map Grid.toRows)
private def box11355_2_gram1_left : Option (Grid 12) := box11355_2_gram1_leftRows.map Grid.ofRows
private theorem box11355_2_gram1_left_eq : splitChild? row11355Orientation.signs box11355_2_gram1_run0 0 0 3 10 (-93833581701092) false = box11355_2_gram1_left := by decide +kernel

private def box11355_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram1_run0 0 0 3 10 (-93833581701092) true).map Grid.toRows)
private def box11355_2_gram1_right : Option (Grid 12) := box11355_2_gram1_rightRows.map Grid.ofRows
private theorem box11355_2_gram1_right_eq : splitChild? row11355Orientation.signs box11355_2_gram1_run0 0 0 3 10 (-93833581701092) true = box11355_2_gram1_right := by decide +kernel

private def box11355_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7))).map Grid.toRows)
private def box11355_2_gram2_run0 : Option (Grid 12) := box11355_2_gram2_run0Rows.map Grid.ofRows
private theorem box11355_2_gram2_run0_eq : (box11355_2_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7)) = box11355_2_gram2_run0 := by decide +kernel

private theorem box11355_2_gram2_run : box11355_2_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7) = box11355_2_gram2_run0 :=
  box11355_2_gram2_run0_eq

private def box11355_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram2_run0 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11355_2_gram2_left : Option (Grid 12) := box11355_2_gram2_leftRows.map Grid.ofRows
private theorem box11355_2_gram2_left_eq : splitChild? row11355Orientation.signs box11355_2_gram2_run0 0 0 3 4 (57707390826852) false = box11355_2_gram2_left := by decide +kernel

private def box11355_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram2_run0 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11355_2_gram2_right : Option (Grid 12) := box11355_2_gram2_rightRows.map Grid.ofRows
private theorem box11355_2_gram2_right_eq : splitChild? row11355Orientation.signs box11355_2_gram2_run0 0 0 3 4 (57707390826852) true = box11355_2_gram2_right := by decide +kernel

private def box11355_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram2_left.bind (run row11355Orientation.signs 1 0x8143))).map Grid.toRows)
private def box11355_2_gram3_run0 : Option (Grid 12) := box11355_2_gram3_run0Rows.map Grid.ofRows
private theorem box11355_2_gram3_run0_eq : (box11355_2_gram2_left.bind (run row11355Orientation.signs 1 0x8143)) = box11355_2_gram3_run0 := by decide +kernel

private theorem box11355_2_gram3_run : box11355_2_gram2_left.bind (run row11355Orientation.signs 1 0x8143) = box11355_2_gram3_run0 :=
  box11355_2_gram3_run0_eq

private def box11355_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram3_run0 0 0 3 10 (-132873607589695) false).map Grid.toRows)
private def box11355_2_gram3_left : Option (Grid 12) := box11355_2_gram3_leftRows.map Grid.ofRows
private theorem box11355_2_gram3_left_eq : splitChild? row11355Orientation.signs box11355_2_gram3_run0 0 0 3 10 (-132873607589695) false = box11355_2_gram3_left := by decide +kernel

private def box11355_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_2_gram3_run0 0 0 3 10 (-132873607589695) true).map Grid.toRows)
private def box11355_2_gram3_right : Option (Grid 12) := box11355_2_gram3_rightRows.map Grid.ofRows
private theorem box11355_2_gram3_right_eq : splitChild? row11355Orientation.signs box11355_2_gram3_run0 0 0 3 10 (-132873607589695) true = box11355_2_gram3_right := by decide +kernel

private def box11355_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram3_left.bind (run row11355Orientation.signs 26 0xa896869484b3a8738673847376a1a891b8a943b7b3a774a663b4a1b4b6a4a8b387b3ba7376a1b8a9b3a763a7a1b4a8b3ba73a873))).map Grid.toRows)
private def box11355_2_gram4_run0 : Option (Grid 12) := box11355_2_gram4_run0Rows.map Grid.ofRows
private theorem box11355_2_gram4_run0_eq : (box11355_2_gram3_left.bind (run row11355Orientation.signs 26 0xa896869484b3a8738673847376a1a891b8a943b7b3a774a663b4a1b4b6a4a8b387b3ba7376a1b8a9b3a763a7a1b4a8b3ba73a873)) = box11355_2_gram4_run0 := by decide +kernel

private theorem box11355_2_gram4_run : box11355_2_gram3_left.bind (run row11355Orientation.signs 26 0xa896869484b3a8738673847376a1a891b8a943b7b3a774a663b4a1b4b6a4a8b387b3ba7376a1b8a9b3a763a7a1b4a8b3ba73a873) = box11355_2_gram4_run0 :=
  box11355_2_gram4_run0_eq

def box11355_2_gram4 : Tree 12 := .close 26 0xa896869484b3a8738673847376a1a891b8a943b7b3a774a663b4a1b4b6a4a8b387b3ba7376a1b8a9b3a763a7a1b4a8b3ba73a873
private theorem box11355_2_gram4_checked : box11355_2_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_2_gram4_run (by decide +kernel)

private def box11355_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram3_right.bind (run row11355Orientation.signs 7 0x97a39783938193ba81a9a8b3a873))).map Grid.toRows)
private def box11355_2_gram5_run0 : Option (Grid 12) := box11355_2_gram5_run0Rows.map Grid.ofRows
private theorem box11355_2_gram5_run0_eq : (box11355_2_gram3_right.bind (run row11355Orientation.signs 7 0x97a39783938193ba81a9a8b3a873)) = box11355_2_gram5_run0 := by decide +kernel

private theorem box11355_2_gram5_run : box11355_2_gram3_right.bind (run row11355Orientation.signs 7 0x97a39783938193ba81a9a8b3a873) = box11355_2_gram5_run0 :=
  box11355_2_gram5_run0_eq

def box11355_2_gram5 : Tree 12 := .close 7 0x97a39783938193ba81a9a8b3a873
private theorem box11355_2_gram5_checked : box11355_2_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11355_2_gram5_run (by decide +kernel)

def box11355_2_gram3 : Tree 12 := .split 1 0x8143 3 10 (-132873607589695) box11355_2_gram4 box11355_2_gram5
private theorem box11355_2_gram3_checked : box11355_2_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_2_gram3_run box11355_2_gram3_left_eq box11355_2_gram3_right_eq box11355_2_gram4_checked box11355_2_gram5_checked

private def box11355_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram2_right.bind (run row11355Orientation.signs 28 0x703272a170818071a26170317230213081a971a961a9709891a7a19797838173214397a1934172319031324071a991a79783934190414031))).map Grid.toRows)
private def box11355_2_gram6_run0 : Option (Grid 12) := box11355_2_gram6_run0Rows.map Grid.ofRows
private theorem box11355_2_gram6_run0_eq : (box11355_2_gram2_right.bind (run row11355Orientation.signs 28 0x703272a170818071a26170317230213081a971a961a9709891a7a19797838173214397a1934172319031324071a991a79783934190414031)) = box11355_2_gram6_run0 := by decide +kernel

private theorem box11355_2_gram6_run : box11355_2_gram2_right.bind (run row11355Orientation.signs 28 0x703272a170818071a26170317230213081a971a961a9709891a7a19797838173214397a1934172319031324071a991a79783934190414031) = box11355_2_gram6_run0 :=
  box11355_2_gram6_run0_eq

def box11355_2_gram6 : Tree 12 := .close 28 0x703272a170818071a26170317230213081a971a961a9709891a7a19797838173214397a1934172319031324071a991a79783934190414031
private theorem box11355_2_gram6_checked : box11355_2_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_2_gram6_run (by decide +kernel)

def box11355_2_gram2 : Tree 12 := .split 3 0xa87387b3b3a7 3 4 (57707390826852) box11355_2_gram3 box11355_2_gram6
private theorem box11355_2_gram2_checked : box11355_2_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_2_gram2_run box11355_2_gram2_left_eq box11355_2_gram2_right_eq box11355_2_gram3_checked box11355_2_gram6_checked

private def box11355_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram1_right.bind (run row11355Orientation.signs 8 0xb9a3ba73a3b9b3a9b37693a193ba63a7))).map Grid.toRows)
private def box11355_2_gram7_run0 : Option (Grid 12) := box11355_2_gram7_run0Rows.map Grid.ofRows
private theorem box11355_2_gram7_run0_eq : (box11355_2_gram1_right.bind (run row11355Orientation.signs 8 0xb9a3ba73a3b9b3a9b37693a193ba63a7)) = box11355_2_gram7_run0 := by decide +kernel

private theorem box11355_2_gram7_run : box11355_2_gram1_right.bind (run row11355Orientation.signs 8 0xb9a3ba73a3b9b3a9b37693a193ba63a7) = box11355_2_gram7_run0 :=
  box11355_2_gram7_run0_eq

def box11355_2_gram7 : Tree 12 := .close 8 0xb9a3ba73a3b9b3a9b37693a193ba63a7
private theorem box11355_2_gram7_checked : box11355_2_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11355_2_gram7_run (by decide +kernel)

def box11355_2_gram1 : Tree 12 := .split 1 0x6341 3 10 (-93833581701092) box11355_2_gram2 box11355_2_gram7
private theorem box11355_2_gram1_checked : box11355_2_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_2_gram1_run box11355_2_gram1_left_eq box11355_2_gram1_right_eq box11355_2_gram2_checked box11355_2_gram7_checked

private def box11355_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_2_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_2_gram8_run0 : Option (Grid 12) := box11355_2_gram8_run0Rows.map Grid.ofRows
private theorem box11355_2_gram8_run0_eq : (box11355_2_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_2_gram8_run0 := by decide +kernel

private theorem box11355_2_gram8_run : box11355_2_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_2_gram8_run0 :=
  box11355_2_gram8_run0_eq

def box11355_2_gram8 : Tree 12 := .close 1 0x3041
private theorem box11355_2_gram8_checked : box11355_2_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_2_gram8_run (by decide +kernel)

def box11355_2_gram0 : Tree 12 := .split 5 0x97a1a3b797a676a1b361 3 4 (99661251729819) box11355_2_gram1 box11355_2_gram8
private theorem box11355_2_gram0_checked : box11355_2_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_2_start = true :=
  Tree.checkToFrom_split_eq box11355_2_gram0_run box11355_2_gram0_left_eq box11355_2_gram0_right_eq box11355_2_gram1_checked box11355_2_gram8_checked

def box11355_2 : CoherenceTree 12 := .box box11355_2_gram0

theorem box11355_2_checked : box11355_2.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11355_2_gram0)
    box11355_2_start_eq box11355_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
