module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box29689_0_start : Option (Grid 12) := box29689_0_startRows.map Grid.ofRows
private theorem box29689_0_start_eq : (some (angleStart row29689Pattern row29689Cuts (203787883138514, 204526754952379))) = box29689_0_start := by decide +kernel

private def box29689_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_0_start.bind (run row29689Orientation.signs 10 0x321021a4706242a060a2a470b2a760a7b6758194))).map Grid.toRows)
private def box29689_0_gram0_run0 : Option (Grid 12) := box29689_0_gram0_run0Rows.map Grid.ofRows
private theorem box29689_0_gram0_run0_eq : (box29689_0_start.bind (run row29689Orientation.signs 10 0x321021a4706242a060a2a470b2a760a7b6758194)) = box29689_0_gram0_run0 := by decide +kernel

private theorem box29689_0_gram0_run : box29689_0_start.bind (run row29689Orientation.signs 10 0x321021a4706242a060a2a470b2a760a7b6758194) = box29689_0_gram0_run0 :=
  box29689_0_gram0_run0_eq

private def box29689_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_0_gram0_run0 0 0 2 3 (80154763054666) false).map Grid.toRows)
private def box29689_0_gram0_left : Option (Grid 12) := box29689_0_gram0_leftRows.map Grid.ofRows
private theorem box29689_0_gram0_left_eq : splitChild? row29689Orientation.signs box29689_0_gram0_run0 0 0 2 3 (80154763054666) false = box29689_0_gram0_left := by decide +kernel

private def box29689_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_0_gram0_run0 0 0 2 3 (80154763054666) true).map Grid.toRows)
private def box29689_0_gram0_right : Option (Grid 12) := box29689_0_gram0_rightRows.map Grid.ofRows
private theorem box29689_0_gram0_right_eq : splitChild? row29689Orientation.signs box29689_0_gram0_run0 0 0 2 3 (80154763054666) true = box29689_0_gram0_right := by decide +kernel

private def box29689_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_0_gram0_left.bind (run row29689Orientation.signs 20 0x40a1a47095baa13240a121a0a47096ba92a140a1a921a470a13221a0a13221a0a153a53252632130))).map Grid.toRows)
private def box29689_0_gram1_run0 : Option (Grid 12) := box29689_0_gram1_run0Rows.map Grid.ofRows
private theorem box29689_0_gram1_run0_eq : (box29689_0_gram0_left.bind (run row29689Orientation.signs 20 0x40a1a47095baa13240a121a0a47096ba92a140a1a921a470a13221a0a13221a0a153a53252632130)) = box29689_0_gram1_run0 := by decide +kernel

private theorem box29689_0_gram1_run : box29689_0_gram0_left.bind (run row29689Orientation.signs 20 0x40a1a47095baa13240a121a0a47096ba92a140a1a921a470a13221a0a13221a0a153a53252632130) = box29689_0_gram1_run0 :=
  box29689_0_gram1_run0_eq

private def box29689_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_0_gram1_run0 0 0 2 3 (46882320564288) false).map Grid.toRows)
private def box29689_0_gram1_left : Option (Grid 12) := box29689_0_gram1_leftRows.map Grid.ofRows
private theorem box29689_0_gram1_left_eq : splitChild? row29689Orientation.signs box29689_0_gram1_run0 0 0 2 3 (46882320564288) false = box29689_0_gram1_left := by decide +kernel

private def box29689_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_0_gram1_run0 0 0 2 3 (46882320564288) true).map Grid.toRows)
private def box29689_0_gram1_right : Option (Grid 12) := box29689_0_gram1_rightRows.map Grid.ofRows
private theorem box29689_0_gram1_right_eq : splitChild? row29689Orientation.signs box29689_0_gram1_run0 0 0 2 3 (46882320564288) true = box29689_0_gram1_right := by decide +kernel

private def box29689_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_0_gram1_left.bind (run row29689Orientation.signs 26 0x219521a4928452639482a472a13242a19451532121a0429895b754a697a392a3526373a263a27362a532a13294a1a921a4709230))).map Grid.toRows)
private def box29689_0_gram2_run0 : Option (Grid 12) := box29689_0_gram2_run0Rows.map Grid.ofRows
private theorem box29689_0_gram2_run0_eq : (box29689_0_gram1_left.bind (run row29689Orientation.signs 26 0x219521a4928452639482a472a13242a19451532121a0429895b754a697a392a3526373a263a27362a532a13294a1a921a4709230)) = box29689_0_gram2_run0 := by decide +kernel

private theorem box29689_0_gram2_run : box29689_0_gram1_left.bind (run row29689Orientation.signs 26 0x219521a4928452639482a472a13242a19451532121a0429895b754a697a392a3526373a263a27362a532a13294a1a921a4709230) = box29689_0_gram2_run0 :=
  box29689_0_gram2_run0_eq

def box29689_0_gram2 : Tree 12 := .close 26 0x219521a4928452639482a472a13242a19451532121a0429895b754a697a392a3526373a263a27362a532a13294a1a921a4709230
private theorem box29689_0_gram2_checked : box29689_0_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_0_gram2_run (by decide +kernel)

private def box29689_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_0_gram1_right.bind (run row29689Orientation.signs 32 0xa431a4214321429843969486928496539482647294a192a142a1968196519621a470429895b7816497a373a263a261a27362a13294a192a140a1a921a4702130))).map Grid.toRows)
private def box29689_0_gram3_run0 : Option (Grid 12) := box29689_0_gram3_run0Rows.map Grid.ofRows
private theorem box29689_0_gram3_run0_eq : (box29689_0_gram1_right.bind (run row29689Orientation.signs 32 0xa431a4214321429843969486928496539482647294a192a142a1968196519621a470429895b7816497a373a263a261a27362a13294a192a140a1a921a4702130)) = box29689_0_gram3_run0 := by decide +kernel

private theorem box29689_0_gram3_run : box29689_0_gram1_right.bind (run row29689Orientation.signs 32 0xa431a4214321429843969486928496539482647294a192a142a1968196519621a470429895b7816497a373a263a261a27362a13294a192a140a1a921a4702130) = box29689_0_gram3_run0 :=
  box29689_0_gram3_run0_eq

def box29689_0_gram3 : Tree 12 := .close 32 0xa431a4214321429843969486928496539482647294a192a142a1968196519621a470429895b7816497a373a263a261a27362a13294a192a140a1a921a4702130
private theorem box29689_0_gram3_checked : box29689_0_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box29689_0_gram3_run (by decide +kernel)

def box29689_0_gram1 : Tree 12 := .split 20 0x40a1a47095baa13240a121a0a47096ba92a140a1a921a470a13221a0a13221a0a153a53252632130 2 3 (46882320564288) box29689_0_gram2 box29689_0_gram3
private theorem box29689_0_gram1_checked : box29689_0_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_0_gram1_run box29689_0_gram1_left_eq box29689_0_gram1_right_eq box29689_0_gram2_checked box29689_0_gram3_checked

private def box29689_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_0_gram0_right.bind (run row29689Orientation.signs 26 0x92812130321092bab2758164b2937563526373a263a261a27362a1329281a921532121303210b375816473a261a2a162a1322130))).map Grid.toRows)
private def box29689_0_gram4_run0 : Option (Grid 12) := box29689_0_gram4_run0Rows.map Grid.ofRows
private theorem box29689_0_gram4_run0_eq : (box29689_0_gram0_right.bind (run row29689Orientation.signs 26 0x92812130321092bab2758164b2937563526373a263a261a27362a1329281a921532121303210b375816473a261a2a162a1322130)) = box29689_0_gram4_run0 := by decide +kernel

private theorem box29689_0_gram4_run : box29689_0_gram0_right.bind (run row29689Orientation.signs 26 0x92812130321092bab2758164b2937563526373a263a261a27362a1329281a921532121303210b375816473a261a2a162a1322130) = box29689_0_gram4_run0 :=
  box29689_0_gram4_run0_eq

def box29689_0_gram4 : Tree 12 := .close 26 0x92812130321092bab2758164b2937563526373a263a261a27362a1329281a921532121303210b375816473a261a2a162a1322130
private theorem box29689_0_gram4_checked : box29689_0_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_0_gram4_run (by decide +kernel)

def box29689_0_gram0 : Tree 12 := .split 10 0x321021a4706242a060a2a470b2a760a7b6758194 2 3 (80154763054666) box29689_0_gram1 box29689_0_gram4
private theorem box29689_0_gram0_checked : box29689_0_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_0_start = true :=
  Tree.checkToFrom_split_eq box29689_0_gram0_run box29689_0_gram0_left_eq box29689_0_gram0_right_eq box29689_0_gram1_checked box29689_0_gram4_checked

def box29689_0 : CoherenceTree 12 := .box box29689_0_gram0

theorem box29689_0_checked : box29689_0.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box29689_0_gram0)
    box29689_0_start_eq box29689_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
