module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box13174_2_start : Option (Grid 12) := box13174_2_startRows.map Grid.ofRows
private theorem box13174_2_start_eq : (some (angleStart row13174Pattern row13174Cuts (206004498580110, 206743370393976))) = box13174_2_start := by decide +kernel

private def box13174_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_start.bind (run row13174Orientation.signs 32 0x54baa321213032102197a296a5b4a97192712130321054baa5b4619491722130321054ba2197a5b4927121303210219754872130321084ba86b9a5b8b385917451736372))).map Grid.toRows)
private def box13174_2_gram0_run0 : Option (Grid 12) := box13174_2_gram0_run0Rows.map Grid.ofRows
private theorem box13174_2_gram0_run0_eq : (box13174_2_start.bind (run row13174Orientation.signs 32 0x54baa321213032102197a296a5b4a97192712130321054baa5b4619491722130321054ba2197a5b4927121303210219754872130321084ba86b9a5b8b385917451736372)) = box13174_2_gram0_run0 := by decide +kernel

private def box13174_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram0_run0.bind (run row13174Orientation.signs 2 0x54baa321))).map Grid.toRows)
private def box13174_2_gram0_run32 : Option (Grid 12) := box13174_2_gram0_run32Rows.map Grid.ofRows
private theorem box13174_2_gram0_run32_eq : (box13174_2_gram0_run0.bind (run row13174Orientation.signs 2 0x54baa321)) = box13174_2_gram0_run32 := by decide +kernel

private theorem box13174_2_gram0_run : box13174_2_start.bind (run row13174Orientation.signs 34 0x54baa321213032102197a296a5b4a97192712130321054baa5b4619491722130321054ba2197a5b4927121303210219754872130321084ba86b9a5b8b385917451736372) = box13174_2_gram0_run32 :=
  run_from_eq row13174Orientation.signs 32 2 0x54baa321213032102197a296a5b4a97192712130321054baa5b4619491722130321054ba2197a5b4927121303210219754872130321084ba86b9a5b8b385917451736372 box13174_2_gram0_run0_eq (box13174_2_gram0_run32_eq)

private def box13174_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_2_gram0_run32 0 0 5 10 (120725903725972) false).map Grid.toRows)
private def box13174_2_gram0_left : Option (Grid 12) := box13174_2_gram0_leftRows.map Grid.ofRows
private theorem box13174_2_gram0_left_eq : splitChild? row13174Orientation.signs box13174_2_gram0_run32 0 0 5 10 (120725903725972) false = box13174_2_gram0_left := by decide +kernel

private def box13174_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_2_gram0_run32 0 0 5 10 (120725903725972) true).map Grid.toRows)
private def box13174_2_gram0_right : Option (Grid 12) := box13174_2_gram0_rightRows.map Grid.ofRows
private theorem box13174_2_gram0_right_eq : splitChild? row13174Orientation.signs box13174_2_gram0_run32 0 0 5 10 (120725903725972) true = box13174_2_gram0_right := by decide +kernel

private def box13174_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram0_left.bind (run row13174Orientation.signs 2 0xa375a372))).map Grid.toRows)
private def box13174_2_gram1_run0 : Option (Grid 12) := box13174_2_gram1_run0Rows.map Grid.ofRows
private theorem box13174_2_gram1_run0_eq : (box13174_2_gram0_left.bind (run row13174Orientation.signs 2 0xa375a372)) = box13174_2_gram1_run0 := by decide +kernel

private theorem box13174_2_gram1_run : box13174_2_gram0_left.bind (run row13174Orientation.signs 2 0xa375a372) = box13174_2_gram1_run0 :=
  box13174_2_gram1_run0_eq

private def box13174_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_2_gram1_run0 0 0 5 10 (82192582190779) false).map Grid.toRows)
private def box13174_2_gram1_left : Option (Grid 12) := box13174_2_gram1_leftRows.map Grid.ofRows
private theorem box13174_2_gram1_left_eq : splitChild? row13174Orientation.signs box13174_2_gram1_run0 0 0 5 10 (82192582190779) false = box13174_2_gram1_left := by decide +kernel

private def box13174_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_2_gram1_run0 0 0 5 10 (82192582190779) true).map Grid.toRows)
private def box13174_2_gram1_right : Option (Grid 12) := box13174_2_gram1_rightRows.map Grid.ofRows
private theorem box13174_2_gram1_right_eq : splitChild? row13174Orientation.signs box13174_2_gram1_run0 0 0 5 10 (82192582190779) true = box13174_2_gram1_right := by decide +kernel

private def box13174_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram1_left.bind (run row13174Orientation.signs 6 0x3120219792a632a5a375a253))).map Grid.toRows)
private def box13174_2_gram2_run0 : Option (Grid 12) := box13174_2_gram2_run0Rows.map Grid.ofRows
private theorem box13174_2_gram2_run0_eq : (box13174_2_gram1_left.bind (run row13174Orientation.signs 6 0x3120219792a632a5a375a253)) = box13174_2_gram2_run0 := by decide +kernel

private theorem box13174_2_gram2_run : box13174_2_gram1_left.bind (run row13174Orientation.signs 6 0x3120219792a632a5a375a253) = box13174_2_gram2_run0 :=
  box13174_2_gram2_run0_eq

def box13174_2_gram2 : Tree 12 := .close 6 0x3120219792a632a5a375a253
private theorem box13174_2_gram2_checked : box13174_2_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_2_gram2_run (by decide +kernel)

private def box13174_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram1_right.bind (run row13174Orientation.signs 32 0x972121303210219792a6a2857285927482534253324082734031324021304310429772b5b25342534031324043104297b29642534271403143104031b375437554baa9b8b6a84297b7a5a875))).map Grid.toRows)
private def box13174_2_gram3_run0 : Option (Grid 12) := box13174_2_gram3_run0Rows.map Grid.ofRows
private theorem box13174_2_gram3_run0_eq : (box13174_2_gram1_right.bind (run row13174Orientation.signs 32 0x972121303210219792a6a2857285927482534253324082734031324021304310429772b5b25342534031324043104297b29642534271403143104031b375437554baa9b8b6a84297b7a5a875)) = box13174_2_gram3_run0 := by decide +kernel

private def box13174_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram3_run0.bind (run row13174Orientation.signs 6 0x972121303210219792a6a285))).map Grid.toRows)
private def box13174_2_gram3_run32 : Option (Grid 12) := box13174_2_gram3_run32Rows.map Grid.ofRows
private theorem box13174_2_gram3_run32_eq : (box13174_2_gram3_run0.bind (run row13174Orientation.signs 6 0x972121303210219792a6a285)) = box13174_2_gram3_run32 := by decide +kernel

private theorem box13174_2_gram3_run : box13174_2_gram1_right.bind (run row13174Orientation.signs 38 0x972121303210219792a6a2857285927482534253324082734031324021304310429772b5b25342534031324043104297b29642534271403143104031b375437554baa9b8b6a84297b7a5a875) = box13174_2_gram3_run32 :=
  run_from_eq row13174Orientation.signs 32 6 0x972121303210219792a6a2857285927482534253324082734031324021304310429772b5b25342534031324043104297b29642534271403143104031b375437554baa9b8b6a84297b7a5a875 box13174_2_gram3_run0_eq (box13174_2_gram3_run32_eq)

def box13174_2_gram3 : Tree 12 := .close 38 0x972121303210219792a6a2857285927482534253324082734031324021304310429772b5b25342534031324043104297b29642534271403143104031b375437554baa9b8b6a84297b7a5a875
private theorem box13174_2_gram3_checked : box13174_2_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box13174_2_gram3_run (by decide +kernel)

def box13174_2_gram1 : Tree 12 := .split 2 0xa375a372 5 10 (82192582190779) box13174_2_gram2 box13174_2_gram3
private theorem box13174_2_gram1_checked : box13174_2_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_2_gram1_run box13174_2_gram1_left_eq box13174_2_gram1_right_eq box13174_2_gram2_checked box13174_2_gram3_checked

private def box13174_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_2_gram0_right.bind (run row13174Orientation.signs 24 0xa362a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815332a154ba51a7a375a5b4a372))).map Grid.toRows)
private def box13174_2_gram4_run0 : Option (Grid 12) := box13174_2_gram4_run0Rows.map Grid.ofRows
private theorem box13174_2_gram4_run0_eq : (box13174_2_gram0_right.bind (run row13174Orientation.signs 24 0xa362a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815332a154ba51a7a375a5b4a372)) = box13174_2_gram4_run0 := by decide +kernel

private theorem box13174_2_gram4_run : box13174_2_gram0_right.bind (run row13174Orientation.signs 24 0xa362a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815332a154ba51a7a375a5b4a372) = box13174_2_gram4_run0 :=
  box13174_2_gram4_run0_eq

def box13174_2_gram4 : Tree 12 := .close 24 0xa362a231632121306120321063b860b8b6a8b3a861a8b8a5a875a375a5b481a321a3815332a154ba51a7a375a5b4a372
private theorem box13174_2_gram4_checked : box13174_2_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_2_gram4_run (by decide +kernel)

def box13174_2_gram0 : Tree 12 := .split 34 0x54baa321213032102197a296a5b4a97192712130321054baa5b4619491722130321054ba2197a5b4927121303210219754872130321084ba86b9a5b8b385917451736372 5 10 (120725903725972) box13174_2_gram1 box13174_2_gram4
private theorem box13174_2_gram0_checked : box13174_2_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_2_start = true :=
  Tree.checkToFrom_split_eq box13174_2_gram0_run box13174_2_gram0_left_eq box13174_2_gram0_right_eq box13174_2_gram1_checked box13174_2_gram4_checked

def box13174_2 : CoherenceTree 12 := .box box13174_2_gram0

theorem box13174_2_checked : box13174_2.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box13174_2_gram0)
    box13174_2_start_eq box13174_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
