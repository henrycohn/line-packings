module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10627_10_start : Option (Grid 12) := box10627_10_startRows.map Grid.ofRows
private theorem box10627_10_start_eq : (some (angleStart row10627Pattern row10627Cuts (208221114021707, 208590549928640))) = box10627_10_start := by decide +kernel

private def box10627_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_start.bind (run row10627Orientation.signs 10 0x6052321050626052506260522130a08350626052))).map Grid.toRows)
private def box10627_10_gram0_run0 : Option (Grid 12) := box10627_10_gram0_run0Rows.map Grid.ofRows
private theorem box10627_10_gram0_run0_eq : (box10627_10_start.bind (run row10627Orientation.signs 10 0x6052321050626052506260522130a08350626052)) = box10627_10_gram0_run0 := by decide +kernel

private theorem box10627_10_gram0_run : box10627_10_start.bind (run row10627Orientation.signs 10 0x6052321050626052506260522130a08350626052) = box10627_10_gram0_run0 :=
  box10627_10_gram0_run0_eq

private def box10627_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram0_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
private def box10627_10_gram0_left : Option (Grid 12) := box10627_10_gram0_leftRows.map Grid.ofRows
private theorem box10627_10_gram0_left_eq : splitChild? row10627Orientation.signs box10627_10_gram0_run0 0 0 4 6 (-117589355706549) false = box10627_10_gram0_left := by decide +kernel

private def box10627_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram0_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
private def box10627_10_gram0_right : Option (Grid 12) := box10627_10_gram0_rightRows.map Grid.ofRows
private theorem box10627_10_gram0_right_eq : splitChild? row10627Orientation.signs box10627_10_gram0_run0 0 0 4 6 (-117589355706549) true = box10627_10_gram0_right := by decide +kernel

private def box10627_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram0_left.bind (run row10627Orientation.signs 32 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062a052605240314380431060a885b686b5a2b5ba855062a05240314380431060a885b686b5a2b5ba85a0524031438085b686b5a2b5ba8585b686b585b654b686a4))).map Grid.toRows)
private def box10627_10_gram1_run0 : Option (Grid 12) := box10627_10_gram1_run0Rows.map Grid.ofRows
private theorem box10627_10_gram1_run0_eq : (box10627_10_gram0_left.bind (run row10627Orientation.signs 32 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062a052605240314380431060a885b686b5a2b5ba855062a05240314380431060a885b686b5a2b5ba85a0524031438085b686b5a2b5ba8585b686b585b654b686a4)) = box10627_10_gram1_run0 := by decide +kernel

private def box10627_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram1_run0.bind (run row10627Orientation.signs 32 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062))).map Grid.toRows)
private def box10627_10_gram1_run32 : Option (Grid 12) := box10627_10_gram1_run32Rows.map Grid.ofRows
private theorem box10627_10_gram1_run32_eq : (box10627_10_gram1_run0.bind (run row10627Orientation.signs 32 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062)) = box10627_10_gram1_run32 := by decide +kernel

private def box10627_10_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram1_run32.bind (run row10627Orientation.signs 16 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a0))).map Grid.toRows)
private def box10627_10_gram1_run64 : Option (Grid 12) := box10627_10_gram1_run64Rows.map Grid.ofRows
private theorem box10627_10_gram1_run64_eq : (box10627_10_gram1_run32.bind (run row10627Orientation.signs 16 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a0)) = box10627_10_gram1_run64 := by decide +kernel

private theorem box10627_10_gram1_run : box10627_10_gram0_left.bind (run row10627Orientation.signs 80 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062a052605240314380431060a885b686b5a2b5ba855062a05240314380431060a885b686b5a2b5ba85a0524031438085b686b5a2b5ba8585b686b585b654b686a4) = box10627_10_gram1_run64 :=
  run_from_eq row10627Orientation.signs 32 48 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062a052605240314380431060a885b686b5a2b5ba855062a05240314380431060a885b686b5a2b5ba85a0524031438085b686b5a2b5ba8585b686b585b654b686a4 box10627_10_gram1_run0_eq (run_from_eq row10627Orientation.signs 32 16 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062 box10627_10_gram1_run32_eq (box10627_10_gram1_run64_eq))

def box10627_10_gram1 : Tree 12 := .close 80 0x82508540824054b682b642b640a6a086508686b542a56085b4658265605264a054808560865060a885b6a08686b5a2b5ba8550626052403143808650431060a885b686b55062a0526052403143808650431060a885b686b5a2b582b5ba855062a052605240314380431060a885b686b5a2b5ba855062a05240314380431060a885b686b5a2b5ba85a0524031438085b686b5a2b5ba8585b686b585b654b686a4
private theorem box10627_10_gram1_checked : box10627_10_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box10627_10_gram1_run (by decide +kernel)

private def box10627_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram0_right.bind (run row10627Orientation.signs 31 0xa2b5ba8540314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10627_10_gram2_run0 : Option (Grid 12) := box10627_10_gram2_run0Rows.map Grid.ofRows
private theorem box10627_10_gram2_run0_eq : (box10627_10_gram0_right.bind (run row10627Orientation.signs 31 0xa2b5ba8540314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10627_10_gram2_run0 := by decide +kernel

private theorem box10627_10_gram2_run : box10627_10_gram0_right.bind (run row10627Orientation.signs 31 0xa2b5ba8540314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10627_10_gram2_run0 :=
  box10627_10_gram2_run0_eq

private def box10627_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram2_run0 0 0 4 5 (102363927392846) false).map Grid.toRows)
private def box10627_10_gram2_left : Option (Grid 12) := box10627_10_gram2_leftRows.map Grid.ofRows
private theorem box10627_10_gram2_left_eq : splitChild? row10627Orientation.signs box10627_10_gram2_run0 0 0 4 5 (102363927392846) false = box10627_10_gram2_left := by decide +kernel

private def box10627_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram2_run0 0 0 4 5 (102363927392846) true).map Grid.toRows)
private def box10627_10_gram2_right : Option (Grid 12) := box10627_10_gram2_rightRows.map Grid.ofRows
private theorem box10627_10_gram2_right_eq : splitChild? row10627Orientation.signs box10627_10_gram2_run0 0 0 4 5 (102363927392846) true = box10627_10_gram2_right := by decide +kernel

private def box10627_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram2_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b6403186a04310a052403143804310))).map Grid.toRows)
private def box10627_10_gram3_run0 : Option (Grid 12) := box10627_10_gram3_run0Rows.map Grid.ofRows
private theorem box10627_10_gram3_run0_eq : (box10627_10_gram2_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b6403186a04310a052403143804310)) = box10627_10_gram3_run0 := by decide +kernel

private theorem box10627_10_gram3_run : box10627_10_gram2_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b6403186a04310a052403143804310) = box10627_10_gram3_run0 :=
  box10627_10_gram3_run0_eq

private def box10627_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram3_run0 0 0 4 6 (-72088758595504) false).map Grid.toRows)
private def box10627_10_gram3_left : Option (Grid 12) := box10627_10_gram3_leftRows.map Grid.ofRows
private theorem box10627_10_gram3_left_eq : splitChild? row10627Orientation.signs box10627_10_gram3_run0 0 0 4 6 (-72088758595504) false = box10627_10_gram3_left := by decide +kernel

private def box10627_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram3_run0 0 0 4 6 (-72088758595504) true).map Grid.toRows)
private def box10627_10_gram3_right : Option (Grid 12) := box10627_10_gram3_rightRows.map Grid.ofRows
private theorem box10627_10_gram3_right_eq : splitChild? row10627Orientation.signs box10627_10_gram3_run0 0 0 4 6 (-72088758595504) true = box10627_10_gram3_right := by decide +kernel

private def box10627_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram3_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052))).map Grid.toRows)
private def box10627_10_gram4_run0 : Option (Grid 12) := box10627_10_gram4_run0Rows.map Grid.ofRows
private theorem box10627_10_gram4_run0_eq : (box10627_10_gram3_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052)) = box10627_10_gram4_run0 := by decide +kernel

private theorem box10627_10_gram4_run : box10627_10_gram3_left.bind (run row10627Orientation.signs 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052) = box10627_10_gram4_run0 :=
  box10627_10_gram4_run0_eq

private def box10627_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram4_run0 0 0 4 5 (64476044438652) false).map Grid.toRows)
private def box10627_10_gram4_left : Option (Grid 12) := box10627_10_gram4_leftRows.map Grid.ofRows
private theorem box10627_10_gram4_left_eq : splitChild? row10627Orientation.signs box10627_10_gram4_run0 0 0 4 5 (64476044438652) false = box10627_10_gram4_left := by decide +kernel

private def box10627_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_10_gram4_run0 0 0 4 5 (64476044438652) true).map Grid.toRows)
private def box10627_10_gram4_right : Option (Grid 12) := box10627_10_gram4_rightRows.map Grid.ofRows
private theorem box10627_10_gram4_right_eq : splitChild? row10627Orientation.signs box10627_10_gram4_run0 0 0 4 5 (64476044438652) true = box10627_10_gram4_right := by decide +kernel

private def box10627_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram4_left.bind (run row10627Orientation.signs 7 0x65b885b6864060a886b5a0548540))).map Grid.toRows)
private def box10627_10_gram5_run0 : Option (Grid 12) := box10627_10_gram5_run0Rows.map Grid.ofRows
private theorem box10627_10_gram5_run0_eq : (box10627_10_gram4_left.bind (run row10627Orientation.signs 7 0x65b885b6864060a886b5a0548540)) = box10627_10_gram5_run0 := by decide +kernel

private theorem box10627_10_gram5_run : box10627_10_gram4_left.bind (run row10627Orientation.signs 7 0x65b885b6864060a886b5a0548540) = box10627_10_gram5_run0 :=
  box10627_10_gram5_run0_eq

def box10627_10_gram5 : Tree 12 := .close 7 0x65b885b6864060a886b5a0548540
private theorem box10627_10_gram5_checked : box10627_10_gram5.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10627_10_gram5_run (by decide +kernel)

private def box10627_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram4_right.bind (run row10627Orientation.signs 32 0x5084805450626052504240314380432060a885b642b6b48686b5403143808640432085b660525042403143808640432042a5a0526052504240314320a2b542a5ba8542658594))).map Grid.toRows)
private def box10627_10_gram6_run0 : Option (Grid 12) := box10627_10_gram6_run0Rows.map Grid.ofRows
private theorem box10627_10_gram6_run0_eq : (box10627_10_gram4_right.bind (run row10627Orientation.signs 32 0x5084805450626052504240314380432060a885b642b6b48686b5403143808640432085b660525042403143808640432042a5a0526052504240314320a2b542a5ba8542658594)) = box10627_10_gram6_run0 := by decide +kernel

private def box10627_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram6_run0.bind (run row10627Orientation.signs 3 0x508480545062))).map Grid.toRows)
private def box10627_10_gram6_run32 : Option (Grid 12) := box10627_10_gram6_run32Rows.map Grid.ofRows
private theorem box10627_10_gram6_run32_eq : (box10627_10_gram6_run0.bind (run row10627Orientation.signs 3 0x508480545062)) = box10627_10_gram6_run32 := by decide +kernel

private theorem box10627_10_gram6_run : box10627_10_gram4_right.bind (run row10627Orientation.signs 35 0x5084805450626052504240314380432060a885b642b6b48686b5403143808640432085b660525042403143808640432042a5a0526052504240314320a2b542a5ba8542658594) = box10627_10_gram6_run32 :=
  run_from_eq row10627Orientation.signs 32 3 0x5084805450626052504240314380432060a885b642b6b48686b5403143808640432085b660525042403143808640432042a5a0526052504240314320a2b542a5ba8542658594 box10627_10_gram6_run0_eq (box10627_10_gram6_run32_eq)

def box10627_10_gram6 : Tree 12 := .close 35 0x5084805450626052504240314380432060a885b642b6b48686b5403143808640432085b660525042403143808640432042a5a0526052504240314320a2b542a5ba8542658594
private theorem box10627_10_gram6_checked : box10627_10_gram6.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box10627_10_gram6_run (by decide +kernel)

def box10627_10_gram4 : Tree 12 := .split 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b686a0a052 4 5 (64476044438652) box10627_10_gram5 box10627_10_gram6
private theorem box10627_10_gram4_checked : box10627_10_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10627_10_gram4_run box10627_10_gram4_left_eq box10627_10_gram4_right_eq box10627_10_gram5_checked box10627_10_gram6_checked

private def box10627_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram3_right.bind (run row10627Orientation.signs 13 0x8054506285b654b6b48686b56084864060a885b686b585b68640))).map Grid.toRows)
private def box10627_10_gram7_run0 : Option (Grid 12) := box10627_10_gram7_run0Rows.map Grid.ofRows
private theorem box10627_10_gram7_run0_eq : (box10627_10_gram3_right.bind (run row10627Orientation.signs 13 0x8054506285b654b6b48686b56084864060a885b686b585b68640)) = box10627_10_gram7_run0 := by decide +kernel

private theorem box10627_10_gram7_run : box10627_10_gram3_right.bind (run row10627Orientation.signs 13 0x8054506285b654b6b48686b56084864060a885b686b585b68640) = box10627_10_gram7_run0 :=
  box10627_10_gram7_run0_eq

def box10627_10_gram7 : Tree 12 := .close 13 0x8054506285b654b6b48686b56084864060a885b686b585b68640
private theorem box10627_10_gram7_checked : box10627_10_gram7.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box10627_10_gram7_run (by decide +kernel)

def box10627_10_gram3 : Tree 12 := .split 20 0xa2b5ba8585b686a0a052a2b5ba8585b686a0a052a2b5ba8585b6403186a04310a052403143804310 4 6 (-72088758595504) box10627_10_gram4 box10627_10_gram7
private theorem box10627_10_gram3_checked : box10627_10_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box10627_10_gram3_run box10627_10_gram3_left_eq box10627_10_gram3_right_eq box10627_10_gram4_checked box10627_10_gram7_checked

private def box10627_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_10_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5))).map Grid.toRows)
private def box10627_10_gram8_run0 : Option (Grid 12) := box10627_10_gram8_run0Rows.map Grid.ofRows
private theorem box10627_10_gram8_run0_eq : (box10627_10_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5)) = box10627_10_gram8_run0 := by decide +kernel

private theorem box10627_10_gram8_run : box10627_10_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5) = box10627_10_gram8_run0 :=
  box10627_10_gram8_run0_eq

def box10627_10_gram8 : Tree 12 := .close 6 0x4320321040832140432042a5
private theorem box10627_10_gram8_checked : box10627_10_gram8.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box10627_10_gram8_run (by decide +kernel)

def box10627_10_gram2 : Tree 12 := .split 31 0xa2b5ba8540314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 4 5 (102363927392846) box10627_10_gram3 box10627_10_gram8
private theorem box10627_10_gram2_checked : box10627_10_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10627_10_gram2_run box10627_10_gram2_left_eq box10627_10_gram2_right_eq box10627_10_gram3_checked box10627_10_gram8_checked

def box10627_10_gram0 : Tree 12 := .split 10 0x6052321050626052506260522130a08350626052 4 6 (-117589355706549) box10627_10_gram1 box10627_10_gram2
private theorem box10627_10_gram0_checked : box10627_10_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_10_start = true :=
  Tree.checkToFrom_split_eq box10627_10_gram0_run box10627_10_gram0_left_eq box10627_10_gram0_right_eq box10627_10_gram1_checked box10627_10_gram2_checked

def box10627_10 : CoherenceTree 12 := .box box10627_10_gram0

theorem box10627_10_checked : box10627_10.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10627_10_gram0)
    box10627_10_start_eq box10627_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
