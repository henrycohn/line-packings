module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13174_4_start : Option (Grid 12) := box13174_4_startRows.map Grid.ofRows
private theorem box13174_4_start_eq : (some (angleStart row13174Pattern row13174Cuts (207112806300908, 207482242207841))) = box13174_4_start := by decide +kernel

private def box13174_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_4_start.bind (run row13174Orientation.signs 15 0x54bab29642b592712130b296927132702130a5b842a7b385917470533270))).map Grid.toRows)
private def box13174_4_gram0_run0 : Option (Grid 12) := box13174_4_gram0_run0Rows.map Grid.ofRows
private theorem box13174_4_gram0_run0_eq : (box13174_4_start.bind (run row13174Orientation.signs 15 0x54bab29642b592712130b296927132702130a5b842a7b385917470533270)) = box13174_4_gram0_run0 := by decide +kernel

private theorem box13174_4_gram0_run : box13174_4_start.bind (run row13174Orientation.signs 15 0x54bab29642b592712130b296927132702130a5b842a7b385917470533270) = box13174_4_gram0_run0 :=
  box13174_4_gram0_run0_eq

private def box13174_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_4_gram0_run0 0 0 5 10 (119115821086715) false).map Grid.toRows)
private def box13174_4_gram0_left : Option (Grid 12) := box13174_4_gram0_leftRows.map Grid.ofRows
private theorem box13174_4_gram0_left_eq : splitChild? row13174Orientation.signs box13174_4_gram0_run0 0 0 5 10 (119115821086715) false = box13174_4_gram0_left := by decide +kernel

private def box13174_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_4_gram0_run0 0 0 5 10 (119115821086715) true).map Grid.toRows)
private def box13174_4_gram0_right : Option (Grid 12) := box13174_4_gram0_rightRows.map Grid.ofRows
private theorem box13174_4_gram0_right_eq : splitChild? row13174Orientation.signs box13174_4_gram0_run0 0 0 5 10 (119115821086715) true = box13174_4_gram0_right := by decide +kernel

private theorem box13174_4_gram1_run : box13174_4_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_4_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_4_gram0_left

private def box13174_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_4_gram0_left 0 0 5 10 (83326814753032) false).map Grid.toRows)
private def box13174_4_gram1_left : Option (Grid 12) := box13174_4_gram1_leftRows.map Grid.ofRows
private theorem box13174_4_gram1_left_eq : splitChild? row13174Orientation.signs box13174_4_gram0_left 0 0 5 10 (83326814753032) false = box13174_4_gram1_left := by decide +kernel

private def box13174_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_4_gram0_left 0 0 5 10 (83326814753032) true).map Grid.toRows)
private def box13174_4_gram1_right : Option (Grid 12) := box13174_4_gram1_rightRows.map Grid.ofRows
private theorem box13174_4_gram1_right_eq : splitChild? row13174Orientation.signs box13174_4_gram0_left 0 0 5 10 (83326814753032) true = box13174_4_gram1_right := by decide +kernel

private def box13174_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_4_gram1_left.bind (run row13174Orientation.signs 16 0x92a6a974a25492714271213074baa9b854a74297a8b532b5b8a5b7a5b3a5a375))).map Grid.toRows)
private def box13174_4_gram2_run0 : Option (Grid 12) := box13174_4_gram2_run0Rows.map Grid.ofRows
private theorem box13174_4_gram2_run0_eq : (box13174_4_gram1_left.bind (run row13174Orientation.signs 16 0x92a6a974a25492714271213074baa9b854a74297a8b532b5b8a5b7a5b3a5a375)) = box13174_4_gram2_run0 := by decide +kernel

private theorem box13174_4_gram2_run : box13174_4_gram1_left.bind (run row13174Orientation.signs 16 0x92a6a974a25492714271213074baa9b854a74297a8b532b5b8a5b7a5b3a5a375) = box13174_4_gram2_run0 :=
  box13174_4_gram2_run0_eq

def box13174_4_gram2 : Tree 12 := .close 16 0x92a6a974a25492714271213074baa9b854a74297a8b532b5b8a5b7a5b3a5a375
private theorem box13174_4_gram2_checked : box13174_4_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box13174_4_gram2_run (by decide +kernel)

private def box13174_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_4_gram1_right.bind (run row13174Orientation.signs 32 0x543232104297219792a6a28582533240827340313240429772b542539271324021304310b2969274b25342534031324043104297427140314310403143104031b375437574ba54baa9b8b7a5a875))).map Grid.toRows)
private def box13174_4_gram3_run0 : Option (Grid 12) := box13174_4_gram3_run0Rows.map Grid.ofRows
private theorem box13174_4_gram3_run0_eq : (box13174_4_gram1_right.bind (run row13174Orientation.signs 32 0x543232104297219792a6a28582533240827340313240429772b542539271324021304310b2969274b25342534031324043104297427140314310403143104031b375437574ba54baa9b8b7a5a875)) = box13174_4_gram3_run0 := by decide +kernel

private def box13174_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_4_gram3_run0.bind (run row13174Orientation.signs 7 0x543232104297219792a6a2858253))).map Grid.toRows)
private def box13174_4_gram3_run32 : Option (Grid 12) := box13174_4_gram3_run32Rows.map Grid.ofRows
private theorem box13174_4_gram3_run32_eq : (box13174_4_gram3_run0.bind (run row13174Orientation.signs 7 0x543232104297219792a6a2858253)) = box13174_4_gram3_run32 := by decide +kernel

private theorem box13174_4_gram3_run : box13174_4_gram1_right.bind (run row13174Orientation.signs 39 0x543232104297219792a6a28582533240827340313240429772b542539271324021304310b2969274b25342534031324043104297427140314310403143104031b375437574ba54baa9b8b7a5a875) = box13174_4_gram3_run32 :=
  run_from_eq row13174Orientation.signs 32 7 0x543232104297219792a6a28582533240827340313240429772b542539271324021304310b2969274b25342534031324043104297427140314310403143104031b375437574ba54baa9b8b7a5a875 box13174_4_gram3_run0_eq (box13174_4_gram3_run32_eq)

def box13174_4_gram3 : Tree 12 := .close 39 0x543232104297219792a6a28582533240827340313240429772b542539271324021304310b2969274b25342534031324043104297427140314310403143104031b375437574ba54baa9b8b7a5a875
private theorem box13174_4_gram3_checked : box13174_4_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box13174_4_gram3_run (by decide +kernel)

def box13174_4_gram1 : Tree 12 := .split 0 0x0 5 10 (83326814753032) box13174_4_gram2 box13174_4_gram3
private theorem box13174_4_gram1_checked : box13174_4_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_4_gram1_run box13174_4_gram1_left_eq box13174_4_gram1_right_eq box13174_4_gram2_checked box13174_4_gram3_checked

private def box13174_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_4_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4))).map Grid.toRows)
private def box13174_4_gram4_run0 : Option (Grid 12) := box13174_4_gram4_run0Rows.map Grid.ofRows
private theorem box13174_4_gram4_run0_eq : (box13174_4_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4)) = box13174_4_gram4_run0 := by decide +kernel

private theorem box13174_4_gram4_run : box13174_4_gram0_right.bind (run row13174Orientation.signs 5 0xa5b454baa5b454baa5b4) = box13174_4_gram4_run0 :=
  box13174_4_gram4_run0_eq

def box13174_4_gram4 : Tree 12 := .close 5 0xa5b454baa5b454baa5b4
private theorem box13174_4_gram4_checked : box13174_4_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_4_gram4_run (by decide +kernel)

def box13174_4_gram0 : Tree 12 := .split 15 0x54bab29642b592712130b296927132702130a5b842a7b385917470533270 5 10 (119115821086715) box13174_4_gram1 box13174_4_gram4
private theorem box13174_4_gram0_checked : box13174_4_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_4_start = true :=
  Tree.checkToFrom_split_eq box13174_4_gram0_run box13174_4_gram0_left_eq box13174_4_gram0_right_eq box13174_4_gram1_checked box13174_4_gram4_checked

def box13174_4 : CoherenceTree 12 := .box box13174_4_gram0

theorem box13174_4_checked : box13174_4.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13174_4_gram0)
    box13174_4_start_eq box13174_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
