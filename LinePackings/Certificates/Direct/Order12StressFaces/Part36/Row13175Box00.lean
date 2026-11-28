module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13175_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13175_0_start : Option (Grid 12) := box13175_0_startRows.map Grid.ofRows
private theorem box13175_0_start_eq : (some (angleStart row13175Pattern row13175Cuts (203787883138514, 204157319045446))) = box13175_0_start := by decide +kernel

private def box13175_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270))).map Grid.toRows)
private def box13175_0_gram0_run0 : Option (Grid 12) := box13175_0_gram0_run0Rows.map Grid.ofRows
private theorem box13175_0_gram0_run0_eq : (box13175_0_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270)) = box13175_0_gram0_run0 := by decide +kernel

private theorem box13175_0_gram0_run : box13175_0_start.bind (run row13175Orientation.signs 8 0x9083213043b993b853b842a6a2763270) = box13175_0_gram0_run0 :=
  box13175_0_gram0_run0_eq

private def box13175_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram0_run0 0 0 4 7 (-115302162273000) false).map Grid.toRows)
private def box13175_0_gram0_left : Option (Grid 12) := box13175_0_gram0_leftRows.map Grid.ofRows
private theorem box13175_0_gram0_left_eq : splitChild? row13175Orientation.signs box13175_0_gram0_run0 0 0 4 7 (-115302162273000) false = box13175_0_gram0_left := by decide +kernel

private def box13175_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram0_run0 0 0 4 7 (-115302162273000) true).map Grid.toRows)
private def box13175_0_gram0_right : Option (Grid 12) := box13175_0_gram0_rightRows.map Grid.ofRows
private theorem box13175_0_gram0_right_eq : splitChild? row13175Orientation.signs box13175_0_gram0_run0 0 0 4 7 (-115302162273000) true = box13175_0_gram0_right := by decide +kernel

private def box13175_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7))).map Grid.toRows)
private def box13175_0_gram1_run0 : Option (Grid 12) := box13175_0_gram1_run0Rows.map Grid.ofRows
private theorem box13175_0_gram1_run0_eq : (box13175_0_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7)) = box13175_0_gram1_run0 := by decide +kernel

private theorem box13175_0_gram1_run : box13175_0_gram0_left.bind (run row13175Orientation.signs 4 0x75b454b774b554b7) = box13175_0_gram1_run0 :=
  box13175_0_gram1_run0_eq

def box13175_0_gram1 : Tree 12 := .close 4 0x75b454b774b554b7
private theorem box13175_0_gram1_checked : box13175_0_gram1.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box13175_0_gram1_run (by decide +kernel)

private def box13175_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554b774a5))).map Grid.toRows)
private def box13175_0_gram2_run0 : Option (Grid 12) := box13175_0_gram2_run0Rows.map Grid.ofRows
private theorem box13175_0_gram2_run0_eq : (box13175_0_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554b774a5)) = box13175_0_gram2_run0 := by decide +kernel

private theorem box13175_0_gram2_run : box13175_0_gram0_right.bind (run row13175Orientation.signs 6 0x74a5ba7454b774a554b774a5) = box13175_0_gram2_run0 :=
  box13175_0_gram2_run0_eq

private def box13175_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram2_run0 0 0 3 4 (82112917063724) false).map Grid.toRows)
private def box13175_0_gram2_left : Option (Grid 12) := box13175_0_gram2_leftRows.map Grid.ofRows
private theorem box13175_0_gram2_left_eq : splitChild? row13175Orientation.signs box13175_0_gram2_run0 0 0 3 4 (82112917063724) false = box13175_0_gram2_left := by decide +kernel

private def box13175_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram2_run0 0 0 3 4 (82112917063724) true).map Grid.toRows)
private def box13175_0_gram2_right : Option (Grid 12) := box13175_0_gram2_rightRows.map Grid.ofRows
private theorem box13175_0_gram2_right_eq : splitChild? row13175Orientation.signs box13175_0_gram2_run0 0 0 3 4 (82112917063724) true = box13175_0_gram2_right := by decide +kernel

private theorem box13175_0_gram3_run : box13175_0_gram2_left.bind (run row13175Orientation.signs 0 0x0) = box13175_0_gram2_left :=
  run_from_zero row13175Orientation.signs 0 box13175_0_gram2_left

private def box13175_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram2_left 0 0 4 7 (-76158743274069) false).map Grid.toRows)
private def box13175_0_gram3_left : Option (Grid 12) := box13175_0_gram3_leftRows.map Grid.ofRows
private theorem box13175_0_gram3_left_eq : splitChild? row13175Orientation.signs box13175_0_gram2_left 0 0 4 7 (-76158743274069) false = box13175_0_gram3_left := by decide +kernel

private def box13175_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram2_left 0 0 4 7 (-76158743274069) true).map Grid.toRows)
private def box13175_0_gram3_right : Option (Grid 12) := box13175_0_gram3_rightRows.map Grid.ofRows
private theorem box13175_0_gram3_right_eq : splitChild? row13175Orientation.signs box13175_0_gram2_left 0 0 4 7 (-76158743274069) true = box13175_0_gram3_right := by decide +kernel

private def box13175_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram3_left.bind (run row13175Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box13175_0_gram4_run0 : Option (Grid 12) := box13175_0_gram4_run0Rows.map Grid.ofRows
private theorem box13175_0_gram4_run0_eq : (box13175_0_gram3_left.bind (run row13175Orientation.signs 1 0x54b7)) = box13175_0_gram4_run0 := by decide +kernel

private theorem box13175_0_gram4_run : box13175_0_gram3_left.bind (run row13175Orientation.signs 1 0x54b7) = box13175_0_gram4_run0 :=
  box13175_0_gram4_run0_eq

private def box13175_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram4_run0 0 0 3 4 (47861397568817) false).map Grid.toRows)
private def box13175_0_gram4_left : Option (Grid 12) := box13175_0_gram4_leftRows.map Grid.ofRows
private theorem box13175_0_gram4_left_eq : splitChild? row13175Orientation.signs box13175_0_gram4_run0 0 0 3 4 (47861397568817) false = box13175_0_gram4_left := by decide +kernel

private def box13175_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_0_gram4_run0 0 0 3 4 (47861397568817) true).map Grid.toRows)
private def box13175_0_gram4_right : Option (Grid 12) := box13175_0_gram4_rightRows.map Grid.ofRows
private theorem box13175_0_gram4_right_eq : splitChild? row13175Orientation.signs box13175_0_gram4_run0 0 0 3 4 (47861397568817) true = box13175_0_gram4_right := by decide +kernel

private def box13175_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram4_left.bind (run row13175Orientation.signs 22 0x31203297219792a6a97397439143a271217093b89785b9439543704393b8a35470548753b943504353744031))).map Grid.toRows)
private def box13175_0_gram5_run0 : Option (Grid 12) := box13175_0_gram5_run0Rows.map Grid.ofRows
private theorem box13175_0_gram5_run0_eq : (box13175_0_gram4_left.bind (run row13175Orientation.signs 22 0x31203297219792a6a97397439143a271217093b89785b9439543704393b8a35470548753b943504353744031)) = box13175_0_gram5_run0 := by decide +kernel

private theorem box13175_0_gram5_run : box13175_0_gram4_left.bind (run row13175Orientation.signs 22 0x31203297219792a6a97397439143a271217093b89785b9439543704393b8a35470548753b943504353744031) = box13175_0_gram5_run0 :=
  box13175_0_gram5_run0_eq

def box13175_0_gram5 : Tree 12 := .close 22 0x31203297219792a6a97397439143a271217093b89785b9439543704393b8a35470548753b943504353744031
private theorem box13175_0_gram5_checked : box13175_0_gram5.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box13175_0_gram5_run (by decide +kernel)

private def box13175_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram4_right.bind (run row13175Orientation.signs 28 0xa254a293a372a962a271927142312130321042a721a792a6a296a971a2719271213097a4a94032404210a0549743914390435043a0414031))).map Grid.toRows)
private def box13175_0_gram6_run0 : Option (Grid 12) := box13175_0_gram6_run0Rows.map Grid.ofRows
private theorem box13175_0_gram6_run0_eq : (box13175_0_gram4_right.bind (run row13175Orientation.signs 28 0xa254a293a372a962a271927142312130321042a721a792a6a296a971a2719271213097a4a94032404210a0549743914390435043a0414031)) = box13175_0_gram6_run0 := by decide +kernel

private theorem box13175_0_gram6_run : box13175_0_gram4_right.bind (run row13175Orientation.signs 28 0xa254a293a372a962a271927142312130321042a721a792a6a296a971a2719271213097a4a94032404210a0549743914390435043a0414031) = box13175_0_gram6_run0 :=
  box13175_0_gram6_run0_eq

def box13175_0_gram6 : Tree 12 := .close 28 0xa254a293a372a962a271927142312130321042a721a792a6a296a971a2719271213097a4a94032404210a0549743914390435043a0414031
private theorem box13175_0_gram6_checked : box13175_0_gram6.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box13175_0_gram6_run (by decide +kernel)

def box13175_0_gram4 : Tree 12 := .split 1 0x54b7 3 4 (47861397568817) box13175_0_gram5 box13175_0_gram6
private theorem box13175_0_gram4_checked : box13175_0_gram4.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box13175_0_gram4_run box13175_0_gram4_left_eq box13175_0_gram4_right_eq box13175_0_gram5_checked box13175_0_gram6_checked

private def box13175_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram3_right.bind (run row13175Orientation.signs 32 0x97429271427142519721213032103297219792a6a9859785a875917495b3a87387539743a25193b853b8a5b7b3a79785b8754375ba7453745174a35495b3875351a774a5b375a37551b45374a5b754a7b1a7ba74))).map Grid.toRows)
private def box13175_0_gram7_run0 : Option (Grid 12) := box13175_0_gram7_run0Rows.map Grid.ofRows
private theorem box13175_0_gram7_run0_eq : (box13175_0_gram3_right.bind (run row13175Orientation.signs 32 0x97429271427142519721213032103297219792a6a9859785a875917495b3a87387539743a25193b853b8a5b7b3a79785b8754375ba7453745174a35495b3875351a774a5b375a37551b45374a5b754a7b1a7ba74)) = box13175_0_gram7_run0 := by decide +kernel

private def box13175_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram7_run0.bind (run row13175Orientation.signs 10 0x97429271427142519721213032103297219792a6))).map Grid.toRows)
private def box13175_0_gram7_run32 : Option (Grid 12) := box13175_0_gram7_run32Rows.map Grid.ofRows
private theorem box13175_0_gram7_run32_eq : (box13175_0_gram7_run0.bind (run row13175Orientation.signs 10 0x97429271427142519721213032103297219792a6)) = box13175_0_gram7_run32 := by decide +kernel

private theorem box13175_0_gram7_run : box13175_0_gram3_right.bind (run row13175Orientation.signs 42 0x97429271427142519721213032103297219792a6a9859785a875917495b3a87387539743a25193b853b8a5b7b3a79785b8754375ba7453745174a35495b3875351a774a5b375a37551b45374a5b754a7b1a7ba74) = box13175_0_gram7_run32 :=
  run_from_eq row13175Orientation.signs 32 10 0x97429271427142519721213032103297219792a6a9859785a875917495b3a87387539743a25193b853b8a5b7b3a79785b8754375ba7453745174a35495b3875351a774a5b375a37551b45374a5b754a7b1a7ba74 box13175_0_gram7_run0_eq (box13175_0_gram7_run32_eq)

def box13175_0_gram7 : Tree 12 := .close 42 0x97429271427142519721213032103297219792a6a9859785a875917495b3a87387539743a25193b853b8a5b7b3a79785b8754375ba7453745174a35495b3875351a774a5b375a37551b45374a5b754a7b1a7ba74
private theorem box13175_0_gram7_checked : box13175_0_gram7.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box13175_0_gram7_run (by decide +kernel)

def box13175_0_gram3 : Tree 12 := .split 0 0x0 4 7 (-76158743274069) box13175_0_gram4 box13175_0_gram7
private theorem box13175_0_gram3_checked : box13175_0_gram3.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box13175_0_gram3_run box13175_0_gram3_left_eq box13175_0_gram3_right_eq box13175_0_gram4_checked box13175_0_gram7_checked

private def box13175_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram2_right.bind (run row13175Orientation.signs 32 0xa97397a293a2a392a372a962973297a1a2719231a9402130321021a7a296a0b49143b043904392714031a9404310a0b497a4a9b397439143b0439043b04140314310a394b19391434031))).map Grid.toRows)
private def box13175_0_gram8_run0 : Option (Grid 12) := box13175_0_gram8_run0Rows.map Grid.ofRows
private theorem box13175_0_gram8_run0_eq : (box13175_0_gram2_right.bind (run row13175Orientation.signs 32 0xa97397a293a2a392a372a962973297a1a2719231a9402130321021a7a296a0b49143b043904392714031a9404310a0b497a4a9b397439143b0439043b04140314310a394b19391434031)) = box13175_0_gram8_run0 := by decide +kernel

private def box13175_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_0_gram8_run0.bind (run row13175Orientation.signs 5 0xa97397a293a2a392a372))).map Grid.toRows)
private def box13175_0_gram8_run32 : Option (Grid 12) := box13175_0_gram8_run32Rows.map Grid.ofRows
private theorem box13175_0_gram8_run32_eq : (box13175_0_gram8_run0.bind (run row13175Orientation.signs 5 0xa97397a293a2a392a372)) = box13175_0_gram8_run32 := by decide +kernel

private theorem box13175_0_gram8_run : box13175_0_gram2_right.bind (run row13175Orientation.signs 37 0xa97397a293a2a392a372a962973297a1a2719231a9402130321021a7a296a0b49143b043904392714031a9404310a0b497a4a9b397439143b0439043b04140314310a394b19391434031) = box13175_0_gram8_run32 :=
  run_from_eq row13175Orientation.signs 32 5 0xa97397a293a2a392a372a962973297a1a2719231a9402130321021a7a296a0b49143b043904392714031a9404310a0b497a4a9b397439143b0439043b04140314310a394b19391434031 box13175_0_gram8_run0_eq (box13175_0_gram8_run32_eq)

def box13175_0_gram8 : Tree 12 := .close 37 0xa97397a293a2a392a372a962973297a1a2719231a9402130321021a7a296a0b49143b043904392714031a9404310a0b497a4a9b397439143b0439043b04140314310a394b19391434031
private theorem box13175_0_gram8_checked : box13175_0_gram8.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_0_gram8_run (by decide +kernel)

def box13175_0_gram2 : Tree 12 := .split 6 0x74a5ba7454b774a554b774a5 3 4 (82112917063724) box13175_0_gram3 box13175_0_gram8
private theorem box13175_0_gram2_checked : box13175_0_gram2.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13175_0_gram2_run box13175_0_gram2_left_eq box13175_0_gram2_right_eq box13175_0_gram3_checked box13175_0_gram8_checked

def box13175_0_gram0 : Tree 12 := .split 8 0x9083213043b993b853b842a6a2763270 4 7 (-115302162273000) box13175_0_gram1 box13175_0_gram2
private theorem box13175_0_gram0_checked : box13175_0_gram0.checkToFrom row13175Orientation.signs (fun _ => false) box13175_0_start = true :=
  Tree.checkToFrom_split_eq box13175_0_gram0_run box13175_0_gram0_left_eq box13175_0_gram0_right_eq box13175_0_gram1_checked box13175_0_gram2_checked

def box13175_0 : CoherenceTree 12 := .box box13175_0_gram0

theorem box13175_0_checked : box13175_0.withAngles row13175Pattern row13175Orientation.signs row13175Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13175Pattern) (s := row13175Orientation.signs) (cuts := row13175Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13175_0_gram0)
    box13175_0_start_eq box13175_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
