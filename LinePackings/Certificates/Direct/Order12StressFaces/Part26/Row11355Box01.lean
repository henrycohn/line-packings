module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11355_1_start : Option (Grid 12) := box11355_1_startRows.map Grid.ofRows
private theorem box11355_1_start_eq : (some (angleStart row11355Pattern row11355Cuts (204157319045446, 204526754952379))) = box11355_1_start := by decide +kernel

private def box11355_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361))).map Grid.toRows)
private def box11355_1_gram0_run0 : Option (Grid 12) := box11355_1_gram0_run0Rows.map Grid.ofRows
private theorem box11355_1_gram0_run0_eq : (box11355_1_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361)) = box11355_1_gram0_run0 := by decide +kernel

private theorem box11355_1_gram0_run : box11355_1_start.bind (run row11355Orientation.signs 6 0x97a1a3b797a663b476a1b361) = box11355_1_gram0_run0 :=
  box11355_1_gram0_run0_eq

private def box11355_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram0_run0 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11355_1_gram0_left : Option (Grid 12) := box11355_1_gram0_leftRows.map Grid.ofRows
private theorem box11355_1_gram0_left_eq : splitChild? row11355Orientation.signs box11355_1_gram0_run0 0 0 3 4 (99146760894470) false = box11355_1_gram0_left := by decide +kernel

private def box11355_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram0_run0 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11355_1_gram0_right : Option (Grid 12) := box11355_1_gram0_rightRows.map Grid.ofRows
private theorem box11355_1_gram0_right_eq : splitChild? row11355Orientation.signs box11355_1_gram0_run0 0 0 3 4 (99146760894470) true = box11355_1_gram0_right := by decide +kernel

private def box11355_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram0_left.bind (run row11355Orientation.signs 3 0x321093b66341))).map Grid.toRows)
private def box11355_1_gram1_run0 : Option (Grid 12) := box11355_1_gram1_run0Rows.map Grid.ofRows
private theorem box11355_1_gram1_run0_eq : (box11355_1_gram0_left.bind (run row11355Orientation.signs 3 0x321093b66341)) = box11355_1_gram1_run0 := by decide +kernel

private theorem box11355_1_gram1_run : box11355_1_gram0_left.bind (run row11355Orientation.signs 3 0x321093b66341) = box11355_1_gram1_run0 :=
  box11355_1_gram1_run0_eq

private def box11355_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram1_run0 0 0 3 10 (-92943505962986) false).map Grid.toRows)
private def box11355_1_gram1_left : Option (Grid 12) := box11355_1_gram1_leftRows.map Grid.ofRows
private theorem box11355_1_gram1_left_eq : splitChild? row11355Orientation.signs box11355_1_gram1_run0 0 0 3 10 (-92943505962986) false = box11355_1_gram1_left := by decide +kernel

private def box11355_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram1_run0 0 0 3 10 (-92943505962986) true).map Grid.toRows)
private def box11355_1_gram1_right : Option (Grid 12) := box11355_1_gram1_rightRows.map Grid.ofRows
private theorem box11355_1_gram1_right_eq : splitChild? row11355Orientation.signs box11355_1_gram1_run0 0 0 3 10 (-92943505962986) true = box11355_1_gram1_right := by decide +kernel

private def box11355_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7))).map Grid.toRows)
private def box11355_1_gram2_run0 : Option (Grid 12) := box11355_1_gram2_run0Rows.map Grid.ofRows
private theorem box11355_1_gram2_run0_eq : (box11355_1_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7)) = box11355_1_gram2_run0 := by decide +kernel

private theorem box11355_1_gram2_run : box11355_1_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7) = box11355_1_gram2_run0 :=
  box11355_1_gram2_run0_eq

private def box11355_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram2_run0 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11355_1_gram2_left : Option (Grid 12) := box11355_1_gram2_leftRows.map Grid.ofRows
private theorem box11355_1_gram2_left_eq : splitChild? row11355Orientation.signs box11355_1_gram2_run0 0 0 3 4 (56913747562055) false = box11355_1_gram2_left := by decide +kernel

private def box11355_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram2_run0 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11355_1_gram2_right : Option (Grid 12) := box11355_1_gram2_rightRows.map Grid.ofRows
private theorem box11355_1_gram2_right_eq : splitChild? row11355Orientation.signs box11355_1_gram2_run0 0 0 3 4 (56913747562055) true = box11355_1_gram2_right := by decide +kernel

private def box11355_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram2_left.bind (run row11355Orientation.signs 5 0x32402140814363414031))).map Grid.toRows)
private def box11355_1_gram3_run0 : Option (Grid 12) := box11355_1_gram3_run0Rows.map Grid.ofRows
private theorem box11355_1_gram3_run0_eq : (box11355_1_gram2_left.bind (run row11355Orientation.signs 5 0x32402140814363414031)) = box11355_1_gram3_run0 := by decide +kernel

private theorem box11355_1_gram3_run : box11355_1_gram2_left.bind (run row11355Orientation.signs 5 0x32402140814363414031) = box11355_1_gram3_run0 :=
  box11355_1_gram3_run0_eq

private def box11355_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram3_run0 0 0 3 10 (-132193164379856) false).map Grid.toRows)
private def box11355_1_gram3_left : Option (Grid 12) := box11355_1_gram3_leftRows.map Grid.ofRows
private theorem box11355_1_gram3_left_eq : splitChild? row11355Orientation.signs box11355_1_gram3_run0 0 0 3 10 (-132193164379856) false = box11355_1_gram3_left := by decide +kernel

private def box11355_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_1_gram3_run0 0 0 3 10 (-132193164379856) true).map Grid.toRows)
private def box11355_1_gram3_right : Option (Grid 12) := box11355_1_gram3_rightRows.map Grid.ofRows
private theorem box11355_1_gram3_right_eq : splitChild? row11355Orientation.signs box11355_1_gram3_run0 0 0 3 10 (-132193164379856) true = box11355_1_gram3_right := by decide +kernel

private def box11355_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram3_left.bind (run row11355Orientation.signs 23 0xb38553623210b8a965b7217672b563b4b6a4a8b375b3ba7372636543b24376a1b8a953b7b3a7a1b4a8b3ba73a873))).map Grid.toRows)
private def box11355_1_gram4_run0 : Option (Grid 12) := box11355_1_gram4_run0Rows.map Grid.ofRows
private theorem box11355_1_gram4_run0_eq : (box11355_1_gram3_left.bind (run row11355Orientation.signs 23 0xb38553623210b8a965b7217672b563b4b6a4a8b375b3ba7372636543b24376a1b8a953b7b3a7a1b4a8b3ba73a873)) = box11355_1_gram4_run0 := by decide +kernel

private theorem box11355_1_gram4_run : box11355_1_gram3_left.bind (run row11355Orientation.signs 23 0xb38553623210b8a965b7217672b563b4b6a4a8b375b3ba7372636543b24376a1b8a953b7b3a7a1b4a8b3ba73a873) = box11355_1_gram4_run0 :=
  box11355_1_gram4_run0_eq

def box11355_1_gram4 : Tree 12 := .close 23 0xb38553623210b8a965b7217672b563b4b6a4a8b375b3ba7372636543b24376a1b8a953b7b3a7a1b4a8b3ba73a873
private theorem box11355_1_gram4_checked : box11355_1_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_1_gram4_run (by decide +kernel)

private def box11355_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram3_right.bind (run row11355Orientation.signs 6 0x9783938193ba81a9a8b3a873))).map Grid.toRows)
private def box11355_1_gram5_run0 : Option (Grid 12) := box11355_1_gram5_run0Rows.map Grid.ofRows
private theorem box11355_1_gram5_run0_eq : (box11355_1_gram3_right.bind (run row11355Orientation.signs 6 0x9783938193ba81a9a8b3a873)) = box11355_1_gram5_run0 := by decide +kernel

private theorem box11355_1_gram5_run : box11355_1_gram3_right.bind (run row11355Orientation.signs 6 0x9783938193ba81a9a8b3a873) = box11355_1_gram5_run0 :=
  box11355_1_gram5_run0_eq

def box11355_1_gram5 : Tree 12 := .close 6 0x9783938193ba81a9a8b3a873
private theorem box11355_1_gram5_checked : box11355_1_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11355_1_gram5_run (by decide +kernel)

def box11355_1_gram3 : Tree 12 := .split 5 0x32402140814363414031 3 10 (-132193164379856) box11355_1_gram4 box11355_1_gram5
private theorem box11355_1_gram3_checked : box11355_1_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_1_gram3_run box11355_1_gram3_left_eq box11355_1_gram3_right_eq box11355_1_gram4_checked box11355_1_gram5_checked

private def box11355_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram2_right.bind (run row11355Orientation.signs 27 0x76217230213076a971a9709887969783867372632143904397a176a190719341324063b971a9b3a791a7ba9763b49783934190414031))).map Grid.toRows)
private def box11355_1_gram6_run0 : Option (Grid 12) := box11355_1_gram6_run0Rows.map Grid.ofRows
private theorem box11355_1_gram6_run0_eq : (box11355_1_gram2_right.bind (run row11355Orientation.signs 27 0x76217230213076a971a9709887969783867372632143904397a176a190719341324063b971a9b3a791a7ba9763b49783934190414031)) = box11355_1_gram6_run0 := by decide +kernel

private theorem box11355_1_gram6_run : box11355_1_gram2_right.bind (run row11355Orientation.signs 27 0x76217230213076a971a9709887969783867372632143904397a176a190719341324063b971a9b3a791a7ba9763b49783934190414031) = box11355_1_gram6_run0 :=
  box11355_1_gram6_run0_eq

def box11355_1_gram6 : Tree 12 := .close 27 0x76217230213076a971a9709887969783867372632143904397a176a190719341324063b971a9b3a791a7ba9763b49783934190414031
private theorem box11355_1_gram6_checked : box11355_1_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_1_gram6_run (by decide +kernel)

def box11355_1_gram2 : Tree 12 := .split 2 0x87b3b3a7 3 4 (56913747562055) box11355_1_gram3 box11355_1_gram6
private theorem box11355_1_gram2_checked : box11355_1_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_1_gram2_run box11355_1_gram2_left_eq box11355_1_gram2_right_eq box11355_1_gram3_checked box11355_1_gram6_checked

private def box11355_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram1_right.bind (run row11355Orientation.signs 10 0x946393a1436163b9a3b763b7b37693bab3a963a7))).map Grid.toRows)
private def box11355_1_gram7_run0 : Option (Grid 12) := box11355_1_gram7_run0Rows.map Grid.ofRows
private theorem box11355_1_gram7_run0_eq : (box11355_1_gram1_right.bind (run row11355Orientation.signs 10 0x946393a1436163b9a3b763b7b37693bab3a963a7)) = box11355_1_gram7_run0 := by decide +kernel

private theorem box11355_1_gram7_run : box11355_1_gram1_right.bind (run row11355Orientation.signs 10 0x946393a1436163b9a3b763b7b37693bab3a963a7) = box11355_1_gram7_run0 :=
  box11355_1_gram7_run0_eq

def box11355_1_gram7 : Tree 12 := .close 10 0x946393a1436163b9a3b763b7b37693bab3a963a7
private theorem box11355_1_gram7_checked : box11355_1_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11355_1_gram7_run (by decide +kernel)

def box11355_1_gram1 : Tree 12 := .split 3 0x321093b66341 3 10 (-92943505962986) box11355_1_gram2 box11355_1_gram7
private theorem box11355_1_gram1_checked : box11355_1_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_1_gram1_run box11355_1_gram1_left_eq box11355_1_gram1_right_eq box11355_1_gram2_checked box11355_1_gram7_checked

private def box11355_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_1_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_1_gram8_run0 : Option (Grid 12) := box11355_1_gram8_run0Rows.map Grid.ofRows
private theorem box11355_1_gram8_run0_eq : (box11355_1_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_1_gram8_run0 := by decide +kernel

private theorem box11355_1_gram8_run : box11355_1_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_1_gram8_run0 :=
  box11355_1_gram8_run0_eq

def box11355_1_gram8 : Tree 12 := .close 1 0x3041
private theorem box11355_1_gram8_checked : box11355_1_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_1_gram8_run (by decide +kernel)

def box11355_1_gram0 : Tree 12 := .split 6 0x97a1a3b797a663b476a1b361 3 4 (99146760894470) box11355_1_gram1 box11355_1_gram8
private theorem box11355_1_gram0_checked : box11355_1_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_1_start = true :=
  Tree.checkToFrom_split_eq box11355_1_gram0_run box11355_1_gram0_left_eq box11355_1_gram0_right_eq box11355_1_gram1_checked box11355_1_gram8_checked

def box11355_1 : CoherenceTree 12 := .box box11355_1_gram0

theorem box11355_1_checked : box11355_1.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11355_1_gram0)
    box11355_1_start_eq box11355_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
