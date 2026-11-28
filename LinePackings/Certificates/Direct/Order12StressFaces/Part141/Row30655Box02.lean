module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30655Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30655 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30655_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30655Pattern row30655Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box30655_2_start : Option (Grid 12) := box30655_2_startRows.map Grid.ofRows
private theorem box30655_2_start_eq : (some (angleStart row30655Pattern row30655Cuts (206743370393976, 207482242207841))) = box30655_2_start := by decide +kernel

private def box30655_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_start.bind (run row30655Orientation.signs 17 0x63a95296a39563959264649295ba63b964a953b842a795b692a686b5b1a592a471a4))).map Grid.toRows)
private def box30655_2_gram0_run0 : Option (Grid 12) := box30655_2_gram0_run0Rows.map Grid.ofRows
private theorem box30655_2_gram0_run0_eq : (box30655_2_start.bind (run row30655Orientation.signs 17 0x63a95296a39563959264649295ba63b964a953b842a795b692a686b5b1a592a471a4)) = box30655_2_gram0_run0 := by decide +kernel

private theorem box30655_2_gram0_run : box30655_2_start.bind (run row30655Orientation.signs 17 0x63a95296a39563959264649295ba63b964a953b842a795b692a686b5b1a592a471a4) = box30655_2_gram0_run0 :=
  box30655_2_gram0_run0_eq

private def box30655_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_2_gram0_run0 0 0 4 11 (-133161535297378) false).map Grid.toRows)
private def box30655_2_gram0_left : Option (Grid 12) := box30655_2_gram0_leftRows.map Grid.ofRows
private theorem box30655_2_gram0_left_eq : splitChild? row30655Orientation.signs box30655_2_gram0_run0 0 0 4 11 (-133161535297378) false = box30655_2_gram0_left := by decide +kernel

private def box30655_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_2_gram0_run0 0 0 4 11 (-133161535297378) true).map Grid.toRows)
private def box30655_2_gram0_right : Option (Grid 12) := box30655_2_gram0_rightRows.map Grid.ofRows
private theorem box30655_2_gram0_right_eq : splitChild? row30655Orientation.signs box30655_2_gram0_run0 0 0 4 11 (-133161535297378) true = box30655_2_gram0_right := by decide +kernel

private def box30655_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram0_left.bind (run row30655Orientation.signs 13 0x312032959165615221a792b64396b2965296b29521a4926464b9))).map Grid.toRows)
private def box30655_2_gram1_run0 : Option (Grid 12) := box30655_2_gram1_run0Rows.map Grid.ofRows
private theorem box30655_2_gram1_run0_eq : (box30655_2_gram0_left.bind (run row30655Orientation.signs 13 0x312032959165615221a792b64396b2965296b29521a4926464b9)) = box30655_2_gram1_run0 := by decide +kernel

private theorem box30655_2_gram1_run : box30655_2_gram0_left.bind (run row30655Orientation.signs 13 0x312032959165615221a792b64396b2965296b29521a4926464b9) = box30655_2_gram1_run0 :=
  box30655_2_gram1_run0_eq

private def box30655_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_2_gram1_run0 0 0 4 11 (-170321888752610) false).map Grid.toRows)
private def box30655_2_gram1_left : Option (Grid 12) := box30655_2_gram1_leftRows.map Grid.ofRows
private theorem box30655_2_gram1_left_eq : splitChild? row30655Orientation.signs box30655_2_gram1_run0 0 0 4 11 (-170321888752610) false = box30655_2_gram1_left := by decide +kernel

private def box30655_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30655Orientation.signs box30655_2_gram1_run0 0 0 4 11 (-170321888752610) true).map Grid.toRows)
private def box30655_2_gram1_right : Option (Grid 12) := box30655_2_gram1_rightRows.map Grid.ofRows
private theorem box30655_2_gram1_right_eq : splitChild? row30655Orientation.signs box30655_2_gram1_run0 0 0 4 11 (-170321888752610) true = box30655_2_gram1_right := by decide +kernel

private def box30655_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram1_left.bind (run row30655Orientation.signs 32 0xb287b29682a5b8958295926498635296a8b5a8958695639598535341312042a7a2b64396b296639521a4926432645341312042a721a7a2b64396b296329571a49264a4b964b954b9))).map Grid.toRows)
private def box30655_2_gram2_run0 : Option (Grid 12) := box30655_2_gram2_run0Rows.map Grid.ofRows
private theorem box30655_2_gram2_run0_eq : (box30655_2_gram1_left.bind (run row30655Orientation.signs 32 0xb287b29682a5b8958295926498635296a8b5a8958695639598535341312042a7a2b64396b296639521a4926432645341312042a721a7a2b64396b296329571a49264a4b964b954b9)) = box30655_2_gram2_run0 := by decide +kernel

private def box30655_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram2_run0.bind (run row30655Orientation.signs 4 0xb287b29682a5b895))).map Grid.toRows)
private def box30655_2_gram2_run32 : Option (Grid 12) := box30655_2_gram2_run32Rows.map Grid.ofRows
private theorem box30655_2_gram2_run32_eq : (box30655_2_gram2_run0.bind (run row30655Orientation.signs 4 0xb287b29682a5b895)) = box30655_2_gram2_run32 := by decide +kernel

private theorem box30655_2_gram2_run : box30655_2_gram1_left.bind (run row30655Orientation.signs 36 0xb287b29682a5b8958295926498635296a8b5a8958695639598535341312042a7a2b64396b296639521a4926432645341312042a721a7a2b64396b296329571a49264a4b964b954b9) = box30655_2_gram2_run32 :=
  run_from_eq row30655Orientation.signs 32 4 0xb287b29682a5b8958295926498635296a8b5a8958695639598535341312042a7a2b64396b296639521a4926432645341312042a721a7a2b64396b296329571a49264a4b964b954b9 box30655_2_gram2_run0_eq (box30655_2_gram2_run32_eq)

def box30655_2_gram2 : Tree 12 := .close 36 0xb287b29682a5b8958295926498635296a8b5a8958695639598535341312042a7a2b64396b296639521a4926432645341312042a721a7a2b64396b296329571a49264a4b964b954b9
private theorem box30655_2_gram2_checked : box30655_2_gram2.checkToFrom row30655Orientation.signs (fun _ => false) box30655_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30655_2_gram2_run (by decide +kernel)

private def box30655_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram1_right.bind (run row30655Orientation.signs 32 0x73868695768398636342763273b143a14391738164513120321032a942a7a1b581b561b531b5b165916576a473a471a421a4b1942194a2649264915461546143645161baa4b964b954b942b791b5b194))).map Grid.toRows)
private def box30655_2_gram3_run0 : Option (Grid 12) := box30655_2_gram3_run0Rows.map Grid.ofRows
private theorem box30655_2_gram3_run0_eq : (box30655_2_gram1_right.bind (run row30655Orientation.signs 32 0x73868695768398636342763273b143a14391738164513120321032a942a7a1b581b561b531b5b165916576a473a471a421a4b1942194a2649264915461546143645161baa4b964b954b942b791b5b194)) = box30655_2_gram3_run0 := by decide +kernel

private def box30655_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram3_run0.bind (run row30655Orientation.signs 8 0x73868695768398636342763273b143a1))).map Grid.toRows)
private def box30655_2_gram3_run32 : Option (Grid 12) := box30655_2_gram3_run32Rows.map Grid.ofRows
private theorem box30655_2_gram3_run32_eq : (box30655_2_gram3_run0.bind (run row30655Orientation.signs 8 0x73868695768398636342763273b143a1)) = box30655_2_gram3_run32 := by decide +kernel

private theorem box30655_2_gram3_run : box30655_2_gram1_right.bind (run row30655Orientation.signs 40 0x73868695768398636342763273b143a14391738164513120321032a942a7a1b581b561b531b5b165916576a473a471a421a4b1942194a2649264915461546143645161baa4b964b954b942b791b5b194) = box30655_2_gram3_run32 :=
  run_from_eq row30655Orientation.signs 32 8 0x73868695768398636342763273b143a14391738164513120321032a942a7a1b581b561b531b5b165916576a473a471a421a4b1942194a2649264915461546143645161baa4b964b954b942b791b5b194 box30655_2_gram3_run0_eq (box30655_2_gram3_run32_eq)

def box30655_2_gram3 : Tree 12 := .close 40 0x73868695768398636342763273b143a14391738164513120321032a942a7a1b581b561b531b5b165916576a473a471a421a4b1942194a2649264915461546143645161baa4b964b954b942b791b5b194
private theorem box30655_2_gram3_checked : box30655_2_gram3.checkToFrom row30655Orientation.signs (fun _ => false) box30655_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30655_2_gram3_run (by decide +kernel)

def box30655_2_gram1 : Tree 12 := .split 13 0x312032959165615221a792b64396b2965296b29521a4926464b9 4 11 (-170321888752610) box30655_2_gram2 box30655_2_gram3
private theorem box30655_2_gram1_checked : box30655_2_gram1.checkToFrom row30655Orientation.signs (fun _ => false) box30655_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30655_2_gram1_run box30655_2_gram1_left_eq box30655_2_gram1_right_eq box30655_2_gram2_checked box30655_2_gram3_checked

private def box30655_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30655_2_gram0_right.bind (run row30655Orientation.signs 10 0x804384b143b1312043b984b721a781b53295b174))).map Grid.toRows)
private def box30655_2_gram4_run0 : Option (Grid 12) := box30655_2_gram4_run0Rows.map Grid.ofRows
private theorem box30655_2_gram4_run0_eq : (box30655_2_gram0_right.bind (run row30655Orientation.signs 10 0x804384b143b1312043b984b721a781b53295b174)) = box30655_2_gram4_run0 := by decide +kernel

private theorem box30655_2_gram4_run : box30655_2_gram0_right.bind (run row30655Orientation.signs 10 0x804384b143b1312043b984b721a781b53295b174) = box30655_2_gram4_run0 :=
  box30655_2_gram4_run0_eq

def box30655_2_gram4 : Tree 12 := .close 10 0x804384b143b1312043b984b721a781b53295b174
private theorem box30655_2_gram4_checked : box30655_2_gram4.checkToFrom row30655Orientation.signs (fun _ => false) box30655_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box30655_2_gram4_run (by decide +kernel)

def box30655_2_gram0 : Tree 12 := .split 17 0x63a95296a39563959264649295ba63b964a953b842a795b692a686b5b1a592a471a4 4 11 (-133161535297378) box30655_2_gram1 box30655_2_gram4
private theorem box30655_2_gram0_checked : box30655_2_gram0.checkToFrom row30655Orientation.signs (fun _ => false) box30655_2_start = true :=
  Tree.checkToFrom_split_eq box30655_2_gram0_run box30655_2_gram0_left_eq box30655_2_gram0_right_eq box30655_2_gram1_checked box30655_2_gram4_checked

def box30655_2 : CoherenceTree 12 := .box box30655_2_gram0

theorem box30655_2_checked : box30655_2.withAngles row30655Pattern row30655Orientation.signs row30655Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30655Pattern) (s := row30655Orientation.signs) (cuts := row30655Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box30655_2_gram0)
    box30655_2_start_eq box30655_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
