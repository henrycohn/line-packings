module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30655 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30655_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30655Pattern row30655Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box30655_1_start : Option (Grid 12) := box30655_1_startRows.map Grid.ofRows
private theorem box30655_1_start_eq : (some (angleStart row30655Pattern row30655Cuts (205265626766245, 206743370393976))) = box30655_1_start := by decide +kernel

private def box30655_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_start.bind (run row30655Orientation.signs 17 0x63a95296a395639592a421a495ba63b964a953b8b4a742a795b692a6b1a571a476a2))).map Grid.toRows)
private def box30655_1_gram0_run0 : Option (Grid 12) := box30655_1_gram0_run0Rows.map Grid.ofRows
private theorem box30655_1_gram0_run0_eq : (box30655_1_start.bind (run row30655Orientation.signs 17 0x63a95296a395639592a421a495ba63b964a953b8b4a742a795b692a6b1a571a476a2)) = box30655_1_gram0_run0 := by decide +kernel

private theorem box30655_1_gram0_run : box30655_1_start.bind (run row30655Orientation.signs 17 0x63a95296a395639592a421a495ba63b964a953b8b4a742a795b692a6b1a571a476a2) = box30655_1_gram0_run0 :=
  box30655_1_gram0_run0_eq

private def box30655_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_1_gram0_run0 0 0 4 11 (-124930100096451) false).map Grid.toRows)
private def box30655_1_gram0_left : Option (Grid 12) := box30655_1_gram0_leftRows.map Grid.ofRows
private theorem box30655_1_gram0_left_eq : splitChild? row30655Orientation.signs box30655_1_gram0_run0 0 0 4 11 (-124930100096451) false = box30655_1_gram0_left := by decide +kernel

private def box30655_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_1_gram0_run0 0 0 4 11 (-124930100096451) true).map Grid.toRows)
private def box30655_1_gram0_right : Option (Grid 12) := box30655_1_gram0_rightRows.map Grid.ofRows
private theorem box30655_1_gram0_right_eq : splitChild? row30655Orientation.signs box30655_1_gram0_run0 0 0 4 11 (-124930100096451) true = box30655_1_gram0_right := by decide +kernel

private def box30655_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_gram0_left.bind (run row30655Orientation.signs 3 0x5296926464b9))).map Grid.toRows)
private def box30655_1_gram1_run0 : Option (Grid 12) := box30655_1_gram1_run0Rows.map Grid.ofRows
private theorem box30655_1_gram1_run0_eq : (box30655_1_gram0_left.bind (run row30655Orientation.signs 3 0x5296926464b9)) = box30655_1_gram1_run0 := by decide +kernel

private theorem box30655_1_gram1_run : box30655_1_gram0_left.bind (run row30655Orientation.signs 3 0x5296926464b9) = box30655_1_gram1_run0 :=
  box30655_1_gram1_run0_eq

private def box30655_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_1_gram1_run0 0 0 4 11 (-165836735245214) false).map Grid.toRows)
private def box30655_1_gram1_left : Option (Grid 12) := box30655_1_gram1_leftRows.map Grid.ofRows
private theorem box30655_1_gram1_left_eq : splitChild? row30655Orientation.signs box30655_1_gram1_run0 0 0 4 11 (-165836735245214) false = box30655_1_gram1_left := by decide +kernel

private def box30655_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_1_gram1_run0 0 0 4 11 (-165836735245214) true).map Grid.toRows)
private def box30655_1_gram1_right : Option (Grid 12) := box30655_1_gram1_rightRows.map Grid.ofRows
private theorem box30655_1_gram1_right_eq : splitChild? row30655Orientation.signs box30655_1_gram1_run0 0 0 4 11 (-165836735245214) true = box30655_1_gram1_right := by decide +kernel

private def box30655_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_gram1_left.bind (run row30655Orientation.signs 32 0x43515421432121303120321031b5b3953264b153b14343a15341213031203210439631b5b39563953264b143534131204396639532955341312043965296329521a4b1949264a4b964b954b9))).map Grid.toRows)
private def box30655_1_gram2_run0 : Option (Grid 12) := box30655_1_gram2_run0Rows.map Grid.ofRows
private theorem box30655_1_gram2_run0_eq : (box30655_1_gram1_left.bind (run row30655Orientation.signs 32 0x43515421432121303120321031b5b3953264b153b14343a15341213031203210439631b5b39563953264b143534131204396639532955341312043965296329521a4b1949264a4b964b954b9)) = box30655_1_gram2_run0 := by decide +kernel

private def box30655_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_gram2_run0.bind (run row30655Orientation.signs 6 0x435154214321213031203210))).map Grid.toRows)
private def box30655_1_gram2_run32 : Option (Grid 12) := box30655_1_gram2_run32Rows.map Grid.ofRows
private theorem box30655_1_gram2_run32_eq : (box30655_1_gram2_run0.bind (run row30655Orientation.signs 6 0x435154214321213031203210)) = box30655_1_gram2_run32 := by decide +kernel

private theorem box30655_1_gram2_run : box30655_1_gram1_left.bind (run row30655Orientation.signs 38 0x43515421432121303120321031b5b3953264b153b14343a15341213031203210439631b5b39563953264b143534131204396639532955341312043965296329521a4b1949264a4b964b954b9) = box30655_1_gram2_run32 :=
  run_from_eq row30655Orientation.signs 32 6 0x43515421432121303120321031b5b3953264b153b14343a15341213031203210439631b5b39563953264b143534131204396639532955341312043965296329521a4b1949264a4b964b954b9 box30655_1_gram2_run0_eq (box30655_1_gram2_run32_eq)

def box30655_1_gram2 : Tree 12 := .close 38 0x43515421432121303120321031b5b3953264b153b14343a15341213031203210439631b5b39563953264b143534131204396639532955341312043965296329521a4b1949264a4b964b954b9
private theorem box30655_1_gram2_checked : box30655_1_gram2.checkToFrom row30655Orientation.signs (fun _ => false) box30655_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30655_1_gram2_run (by decide +kernel)

private def box30655_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_gram1_right.bind (run row30655Orientation.signs 31 0xb18781b5b89581b39863b1436392439263724372734273b13120321076b942a731b53295b1a471a421a47694a2649264a4b964b942b792b697b4b2a4b174))).map Grid.toRows)
private def box30655_1_gram3_run0 : Option (Grid 12) := box30655_1_gram3_run0Rows.map Grid.ofRows
private theorem box30655_1_gram3_run0_eq : (box30655_1_gram1_right.bind (run row30655Orientation.signs 31 0xb18781b5b89581b39863b1436392439263724372734273b13120321076b942a731b53295b1a471a421a47694a2649264a4b964b942b792b697b4b2a4b174)) = box30655_1_gram3_run0 := by decide +kernel

private theorem box30655_1_gram3_run : box30655_1_gram1_right.bind (run row30655Orientation.signs 31 0xb18781b5b89581b39863b1436392439263724372734273b13120321076b942a731b53295b1a471a421a47694a2649264a4b964b942b792b697b4b2a4b174) = box30655_1_gram3_run0 :=
  box30655_1_gram3_run0_eq

def box30655_1_gram3 : Tree 12 := .close 31 0xb18781b5b89581b39863b1436392439263724372734273b13120321076b942a731b53295b1a471a421a47694a2649264a4b964b942b792b697b4b2a4b174
private theorem box30655_1_gram3_checked : box30655_1_gram3.checkToFrom row30655Orientation.signs (fun _ => false) box30655_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30655_1_gram3_run (by decide +kernel)

def box30655_1_gram1 : Tree 12 := .split 3 0x5296926464b9 4 11 (-165836735245214) box30655_1_gram2 box30655_1_gram3
private theorem box30655_1_gram1_checked : box30655_1_gram1.checkToFrom row30655Orientation.signs (fun _ => false) box30655_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30655_1_gram1_run box30655_1_gram1_left_eq box30655_1_gram1_right_eq box30655_1_gram2_checked box30655_1_gram3_checked

private def box30655_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_1_gram0_right.bind (run row30655Orientation.signs 16 0x7043439273b143b1b3413120321043b943b792b792b632b531b597b4b2a4b174))).map Grid.toRows)
private def box30655_1_gram4_run0 : Option (Grid 12) := box30655_1_gram4_run0Rows.map Grid.ofRows
private theorem box30655_1_gram4_run0_eq : (box30655_1_gram0_right.bind (run row30655Orientation.signs 16 0x7043439273b143b1b3413120321043b943b792b792b632b531b597b4b2a4b174)) = box30655_1_gram4_run0 := by decide +kernel

private theorem box30655_1_gram4_run : box30655_1_gram0_right.bind (run row30655Orientation.signs 16 0x7043439273b143b1b3413120321043b943b792b792b632b531b597b4b2a4b174) = box30655_1_gram4_run0 :=
  box30655_1_gram4_run0_eq

def box30655_1_gram4 : Tree 12 := .close 16 0x7043439273b143b1b3413120321043b943b792b792b632b531b597b4b2a4b174
private theorem box30655_1_gram4_checked : box30655_1_gram4.checkToFrom row30655Orientation.signs (fun _ => false) box30655_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box30655_1_gram4_run (by decide +kernel)

def box30655_1_gram0 : Tree 12 := .split 17 0x63a95296a395639592a421a495ba63b964a953b8b4a742a795b692a6b1a571a476a2 4 11 (-124930100096451) box30655_1_gram1 box30655_1_gram4
private theorem box30655_1_gram0_checked : box30655_1_gram0.checkToFrom row30655Orientation.signs (fun _ => false) box30655_1_start = true :=
  Tree.checkToFrom_split_eq box30655_1_gram0_run box30655_1_gram0_left_eq box30655_1_gram0_right_eq box30655_1_gram1_checked box30655_1_gram4_checked

def box30655_1 : CoherenceTree 12 := .box box30655_1_gram0

theorem box30655_1_checked : box30655_1.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30655Pattern) (s := row30655Orientation.signs) (cuts := row30655Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box30655_1_gram0)
    box30655_1_start_eq box30655_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
