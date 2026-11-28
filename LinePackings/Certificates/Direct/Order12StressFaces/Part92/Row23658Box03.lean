module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23658_3_start : Option (Grid 12) := box23658_3_startRows.map Grid.ofRows
private theorem box23658_3_start_eq : (some (angleStart row23658Pattern row23658Cuts (206373934487043, 206743370393976))) = box23658_3_start := by decide +kernel

private def box23658_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_3_start.bind (run row23658Orientation.signs 25 0x2130321053712160213032107385605253715031213032107385537150212130321073855371213032107385216021303210))).map Grid.toRows)
private def box23658_3_gram0_run0 : Option (Grid 12) := box23658_3_gram0_run0Rows.map Grid.ofRows
private theorem box23658_3_gram0_run0_eq : (box23658_3_start.bind (run row23658Orientation.signs 25 0x2130321053712160213032107385605253715031213032107385537150212130321073855371213032107385216021303210)) = box23658_3_gram0_run0 := by decide +kernel

private theorem box23658_3_gram0_run : box23658_3_start.bind (run row23658Orientation.signs 25 0x2130321053712160213032107385605253715031213032107385537150212130321073855371213032107385216021303210) = box23658_3_gram0_run0 :=
  box23658_3_gram0_run0_eq

private def box23658_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_3_gram0_run0 0 0 1 11 (130012719407721) false).map Grid.toRows)
private def box23658_3_gram0_left : Option (Grid 12) := box23658_3_gram0_leftRows.map Grid.ofRows
private theorem box23658_3_gram0_left_eq : splitChild? row23658Orientation.signs box23658_3_gram0_run0 0 0 1 11 (130012719407721) false = box23658_3_gram0_left := by decide +kernel

private def box23658_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_3_gram0_run0 0 0 1 11 (130012719407721) true).map Grid.toRows)
private def box23658_3_gram0_right : Option (Grid 12) := box23658_3_gram0_rightRows.map Grid.ofRows
private theorem box23658_3_gram0_right_eq : splitChild? row23658Orientation.signs box23658_3_gram0_run0 0 0 1 11 (130012719407721) true = box23658_3_gram0_right := by decide +kernel

private def box23658_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_3_gram0_left.bind (run row23658Orientation.signs 32 0xa175a584a174a5938573847395637153a3726352753254325371735143513251a5418531432121303210a28753968475a1b48253715321536352543254b1735143212130321053966352b1522130321021b5))).map Grid.toRows)
private def box23658_3_gram1_run0 : Option (Grid 12) := box23658_3_gram1_run0Rows.map Grid.ofRows
private theorem box23658_3_gram1_run0_eq : (box23658_3_gram0_left.bind (run row23658Orientation.signs 32 0xa175a584a174a5938573847395637153a3726352753254325371735143513251a5418531432121303210a28753968475a1b48253715321536352543254b1735143212130321053966352b1522130321021b5)) = box23658_3_gram1_run0 := by decide +kernel

private def box23658_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_3_gram1_run0.bind (run row23658Orientation.signs 9 0xa175a584a174a5938573847395637153a372))).map Grid.toRows)
private def box23658_3_gram1_run32 : Option (Grid 12) := box23658_3_gram1_run32Rows.map Grid.ofRows
private theorem box23658_3_gram1_run32_eq : (box23658_3_gram1_run0.bind (run row23658Orientation.signs 9 0xa175a584a174a5938573847395637153a372)) = box23658_3_gram1_run32 := by decide +kernel

private theorem box23658_3_gram1_run : box23658_3_gram0_left.bind (run row23658Orientation.signs 41 0xa175a584a174a5938573847395637153a3726352753254325371735143513251a5418531432121303210a28753968475a1b48253715321536352543254b1735143212130321053966352b1522130321021b5) = box23658_3_gram1_run32 :=
  run_from_eq row23658Orientation.signs 32 9 0xa175a584a174a5938573847395637153a3726352753254325371735143513251a5418531432121303210a28753968475a1b48253715321536352543254b1735143212130321053966352b1522130321021b5 box23658_3_gram1_run0_eq (box23658_3_gram1_run32_eq)

def box23658_3_gram1 : Tree 12 := .close 41 0xa175a584a174a5938573847395637153a3726352753254325371735143513251a5418531432121303210a28753968475a1b48253715321536352543254b1735143212130321053966352b1522130321021b5
private theorem box23658_3_gram1_checked : box23658_3_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_3_gram1_run (by decide +kernel)

private def box23658_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_3_gram0_right.bind (run row23658Orientation.signs 21 0x3251213032105396215363522130321053962153635232105396635221303210539663522130321021b4))).map Grid.toRows)
private def box23658_3_gram2_run0 : Option (Grid 12) := box23658_3_gram2_run0Rows.map Grid.ofRows
private theorem box23658_3_gram2_run0_eq : (box23658_3_gram0_right.bind (run row23658Orientation.signs 21 0x3251213032105396215363522130321053962153635232105396635221303210539663522130321021b4)) = box23658_3_gram2_run0 := by decide +kernel

private theorem box23658_3_gram2_run : box23658_3_gram0_right.bind (run row23658Orientation.signs 21 0x3251213032105396215363522130321053962153635232105396635221303210539663522130321021b4) = box23658_3_gram2_run0 :=
  box23658_3_gram2_run0_eq

def box23658_3_gram2 : Tree 12 := .close 21 0x3251213032105396215363522130321053962153635232105396635221303210539663522130321021b4
private theorem box23658_3_gram2_checked : box23658_3_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box23658_3_gram2_run (by decide +kernel)

def box23658_3_gram0 : Tree 12 := .split 25 0x2130321053712160213032107385605253715031213032107385537150212130321073855371213032107385216021303210 1 11 (130012719407721) box23658_3_gram1 box23658_3_gram2
private theorem box23658_3_gram0_checked : box23658_3_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_3_start = true :=
  Tree.checkToFrom_split_eq box23658_3_gram0_run box23658_3_gram0_left_eq box23658_3_gram0_right_eq box23658_3_gram1_checked box23658_3_gram2_checked

def box23658_3 : CoherenceTree 12 := .box box23658_3_gram0

theorem box23658_3_checked : box23658_3.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23658_3_gram0)
    box23658_3_start_eq box23658_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
