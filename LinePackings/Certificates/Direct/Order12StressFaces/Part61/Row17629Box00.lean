module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box17629_0_start : Option (Grid 12) := box17629_0_startRows.map Grid.ofRows
private theorem box17629_0_start_eq : (some (angleStart row17629Pattern row17629Cuts (203787883138514, 204526754952379))) = box17629_0_start := by decide +kernel

private def box17629_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_0_start.bind (run row17629Orientation.signs 24 0x82b4846176b286b182b192b0b96094602164406274526142b042a185426521646154514242b698a597a5a87561b4b062))).map Grid.toRows)
private def box17629_0_gram0_run0 : Option (Grid 12) := box17629_0_gram0_run0Rows.map Grid.ofRows
private theorem box17629_0_gram0_run0_eq : (box17629_0_start.bind (run row17629Orientation.signs 24 0x82b4846176b286b182b192b0b96094602164406274526142b042a185426521646154514242b698a597a5a87561b4b062)) = box17629_0_gram0_run0 := by decide +kernel

private theorem box17629_0_gram0_run : box17629_0_start.bind (run row17629Orientation.signs 24 0x82b4846176b286b182b192b0b96094602164406274526142b042a185426521646154514242b698a597a5a87561b4b062) = box17629_0_gram0_run0 :=
  box17629_0_gram0_run0_eq

private def box17629_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_0_gram0_run0 0 0 4 7 (-131970252422921) false).map Grid.toRows)
private def box17629_0_gram0_left : Option (Grid 12) := box17629_0_gram0_leftRows.map Grid.ofRows
private theorem box17629_0_gram0_left_eq : splitChild? row17629Orientation.signs box17629_0_gram0_run0 0 0 4 7 (-131970252422921) false = box17629_0_gram0_left := by decide +kernel

private def box17629_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_0_gram0_run0 0 0 4 7 (-131970252422921) true).map Grid.toRows)
private def box17629_0_gram0_right : Option (Grid 12) := box17629_0_gram0_rightRows.map Grid.ofRows
private theorem box17629_0_gram0_right_eq : splitChild? row17629Orientation.signs box17629_0_gram0_run0 0 0 4 7 (-131970252422921) true = box17629_0_gram0_right := by decide +kernel

private def box17629_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_0_gram0_left.bind (run row17629Orientation.signs 4 0xb7817185b76571a4))).map Grid.toRows)
private def box17629_0_gram1_run0 : Option (Grid 12) := box17629_0_gram1_run0Rows.map Grid.ofRows
private theorem box17629_0_gram1_run0_eq : (box17629_0_gram0_left.bind (run row17629Orientation.signs 4 0xb7817185b76571a4)) = box17629_0_gram1_run0 := by decide +kernel

private theorem box17629_0_gram1_run : box17629_0_gram0_left.bind (run row17629Orientation.signs 4 0xb7817185b76571a4) = box17629_0_gram1_run0 :=
  box17629_0_gram1_run0_eq

private def box17629_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_0_gram1_run0 0 0 4 7 (-168248503687650) false).map Grid.toRows)
private def box17629_0_gram1_left : Option (Grid 12) := box17629_0_gram1_leftRows.map Grid.ofRows
private theorem box17629_0_gram1_left_eq : splitChild? row17629Orientation.signs box17629_0_gram1_run0 0 0 4 7 (-168248503687650) false = box17629_0_gram1_left := by decide +kernel

private def box17629_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_0_gram1_run0 0 0 4 7 (-168248503687650) true).map Grid.toRows)
private def box17629_0_gram1_right : Option (Grid 12) := box17629_0_gram1_rightRows.map Grid.ofRows
private theorem box17629_0_gram1_right_eq : splitChild? row17629Orientation.signs box17629_0_gram1_run0 0 0 4 7 (-168248503687650) true = box17629_0_gram1_right := by decide +kernel

private def box17629_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_0_gram1_left.bind (run row17629Orientation.signs 16 0xa97497b29462b78192b0b96074a994a7b09792b697a5b97571a4974275427042))).map Grid.toRows)
private def box17629_0_gram2_run0 : Option (Grid 12) := box17629_0_gram2_run0Rows.map Grid.ofRows
private theorem box17629_0_gram2_run0_eq : (box17629_0_gram1_left.bind (run row17629Orientation.signs 16 0xa97497b29462b78192b0b96074a994a7b09792b697a5b97571a4974275427042)) = box17629_0_gram2_run0 := by decide +kernel

private theorem box17629_0_gram2_run : box17629_0_gram1_left.bind (run row17629Orientation.signs 16 0xa97497b29462b78192b0b96074a994a7b09792b697a5b97571a4974275427042) = box17629_0_gram2_run0 :=
  box17629_0_gram2_run0_eq

def box17629_0_gram2 : Tree 12 := .close 16 0xa97497b29462b78192b0b96074a994a7b09792b697a5b97571a4974275427042
private theorem box17629_0_gram2_checked : box17629_0_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_0_gram2_run (by decide +kernel)

private def box17629_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_0_gram1_right.bind (run row17629Orientation.signs 19 0xb954b98395739473975373b253b273829462b342534282b1b7818271432121303210218771a4))).map Grid.toRows)
private def box17629_0_gram3_run0 : Option (Grid 12) := box17629_0_gram3_run0Rows.map Grid.ofRows
private theorem box17629_0_gram3_run0_eq : (box17629_0_gram1_right.bind (run row17629Orientation.signs 19 0xb954b98395739473975373b253b273829462b342534282b1b7818271432121303210218771a4)) = box17629_0_gram3_run0 := by decide +kernel

private theorem box17629_0_gram3_run : box17629_0_gram1_right.bind (run row17629Orientation.signs 19 0xb954b98395739473975373b253b273829462b342534282b1b7818271432121303210218771a4) = box17629_0_gram3_run0 :=
  box17629_0_gram3_run0_eq

def box17629_0_gram3 : Tree 12 := .close 19 0xb954b98395739473975373b253b273829462b342534282b1b7818271432121303210218771a4
private theorem box17629_0_gram3_checked : box17629_0_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17629_0_gram3_run (by decide +kernel)

def box17629_0_gram1 : Tree 12 := .split 4 0xb7817185b76571a4 4 7 (-168248503687650) box17629_0_gram2 box17629_0_gram3
private theorem box17629_0_gram1_checked : box17629_0_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_0_gram1_run box17629_0_gram1_left_eq box17629_0_gram1_right_eq box17629_0_gram2_checked box17629_0_gram3_checked

private def box17629_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_0_gram0_right.bind (run row17629Orientation.signs 4 0x857686b484727642))).map Grid.toRows)
private def box17629_0_gram4_run0 : Option (Grid 12) := box17629_0_gram4_run0Rows.map Grid.ofRows
private theorem box17629_0_gram4_run0_eq : (box17629_0_gram0_right.bind (run row17629Orientation.signs 4 0x857686b484727642)) = box17629_0_gram4_run0 := by decide +kernel

private theorem box17629_0_gram4_run : box17629_0_gram0_right.bind (run row17629Orientation.signs 4 0x857686b484727642) = box17629_0_gram4_run0 :=
  box17629_0_gram4_run0_eq

def box17629_0_gram4 : Tree 12 := .close 4 0x857686b484727642
private theorem box17629_0_gram4_checked : box17629_0_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_0_gram4_run (by decide +kernel)

def box17629_0_gram0 : Tree 12 := .split 24 0x82b4846176b286b182b192b0b96094602164406274526142b042a185426521646154514242b698a597a5a87561b4b062 4 7 (-131970252422921) box17629_0_gram1 box17629_0_gram4
private theorem box17629_0_gram0_checked : box17629_0_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_0_start = true :=
  Tree.checkToFrom_split_eq box17629_0_gram0_run box17629_0_gram0_left_eq box17629_0_gram0_right_eq box17629_0_gram1_checked box17629_0_gram4_checked

def box17629_0 : CoherenceTree 12 := .box box17629_0_gram0

theorem box17629_0_checked : box17629_0.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box17629_0_gram0)
    box17629_0_start_eq box17629_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
