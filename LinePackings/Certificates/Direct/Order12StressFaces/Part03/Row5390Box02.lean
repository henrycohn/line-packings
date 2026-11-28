module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5390Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5390 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5390_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5390Pattern row5390Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5390_2_start : Option (Grid 12) := box5390_2_startRows.map Grid.ofRows
private theorem box5390_2_start_eq : (some (angleStart row5390Pattern row5390Cuts (206004498580110, 206373934487043))) = box5390_2_start := by decide +kernel

private def box5390_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_start.bind (run row5390Orientation.signs 8 0x657276206032321021303210326121303210326121303210516332612130))).map Grid.toRows)
private def box5390_2_gram0_run0 : Option (Grid 12) := box5390_2_gram0_run0Rows.map Grid.ofRows
private theorem box5390_2_gram0_run0_eq : (box5390_2_start.bind (run row5390Orientation.signs 8 0x657276206032321021303210326121303210326121303210516332612130)) = box5390_2_gram0_run0 := by decide +kernel

private def box5390_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram0_run0.bind (run row5390Orientation.signs 7 0x6572762060323210213032103261))).map Grid.toRows)
private def box5390_2_gram0_run8 : Option (Grid 12) := box5390_2_gram0_run8Rows.map Grid.ofRows
private theorem box5390_2_gram0_run8_eq : (box5390_2_gram0_run0.bind (run row5390Orientation.signs 7 0x6572762060323210213032103261)) = box5390_2_gram0_run8 := by decide +kernel

private theorem box5390_2_gram0_run : box5390_2_start.bind (run row5390Orientation.signs 15 0x657276206032321021303210326121303210326121303210516332612130) = box5390_2_gram0_run8 :=
  run_from_eq row5390Orientation.signs 8 7 0x657276206032321021303210326121303210326121303210516332612130 box5390_2_gram0_run0_eq (box5390_2_gram0_run8_eq)

private def box5390_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_2_gram0_run8 0 0 5 6 (110427759758076) false).map Grid.toRows)
private def box5390_2_gram0_left : Option (Grid 12) := box5390_2_gram0_leftRows.map Grid.ofRows
private theorem box5390_2_gram0_left_eq : splitChild? row5390Orientation.signs box5390_2_gram0_run8 0 0 5 6 (110427759758076) false = box5390_2_gram0_left := by decide +kernel

private def box5390_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5390Orientation.signs box5390_2_gram0_run8 0 0 5 6 (110427759758076) true).map Grid.toRows)
private def box5390_2_gram0_right : Option (Grid 12) := box5390_2_gram0_rightRows.map Grid.ofRows
private theorem box5390_2_gram0_right_eq : splitChild? row5390Orientation.signs box5390_2_gram0_run8 0 0 5 6 (110427759758076) true = box5390_2_gram0_right := by decide +kernel

private def box5390_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram0_left.bind (run row5390Orientation.signs 8 0x719297829162713298212130321082ba92b632b5b26565b29162b932213082b532b5b2533210213032b5a295b265))).map Grid.toRows)
private def box5390_2_gram1_run0 : Option (Grid 12) := box5390_2_gram1_run0Rows.map Grid.ofRows
private theorem box5390_2_gram1_run0_eq : (box5390_2_gram0_left.bind (run row5390Orientation.signs 8 0x719297829162713298212130321082ba92b632b5b26565b29162b932213082b532b5b2533210213032b5a295b265)) = box5390_2_gram1_run0 := by decide +kernel

private def box5390_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram1_run0.bind (run row5390Orientation.signs 8 0x719297829162713298212130321082ba92b632b5b26565b29162b9322130))).map Grid.toRows)
private def box5390_2_gram1_run8 : Option (Grid 12) := box5390_2_gram1_run8Rows.map Grid.ofRows
private theorem box5390_2_gram1_run8_eq : (box5390_2_gram1_run0.bind (run row5390Orientation.signs 8 0x719297829162713298212130321082ba92b632b5b26565b29162b9322130)) = box5390_2_gram1_run8 := by decide +kernel

private def box5390_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram1_run8.bind (run row5390Orientation.signs 7 0x7192978291627132982121303210))).map Grid.toRows)
private def box5390_2_gram1_run16 : Option (Grid 12) := box5390_2_gram1_run16Rows.map Grid.ofRows
private theorem box5390_2_gram1_run16_eq : (box5390_2_gram1_run8.bind (run row5390Orientation.signs 7 0x7192978291627132982121303210)) = box5390_2_gram1_run16 := by decide +kernel

private theorem box5390_2_gram1_run : box5390_2_gram0_left.bind (run row5390Orientation.signs 23 0x719297829162713298212130321082ba92b632b5b26565b29162b932213082b532b5b2533210213032b5a295b265) = box5390_2_gram1_run16 :=
  run_from_eq row5390Orientation.signs 8 15 0x719297829162713298212130321082ba92b632b5b26565b29162b932213082b532b5b2533210213032b5a295b265 box5390_2_gram1_run0_eq (run_from_eq row5390Orientation.signs 8 7 0x719297829162713298212130321082ba92b632b5b26565b29162b9322130 box5390_2_gram1_run8_eq (box5390_2_gram1_run16_eq))

def box5390_2_gram1 : Tree 12 := .close 23 0x719297829162713298212130321082ba92b632b5b26565b29162b932213082b532b5b2533210213032b5a295b265
private theorem box5390_2_gram1_checked : box5390_2_gram1.checkToFrom row5390Orientation.signs (fun _ => false) box5390_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box5390_2_gram1_run (by decide +kernel)

private def box5390_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram0_right.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a05295615130762065a797a5a295936595637653516250626052))).map Grid.toRows)
private def box5390_2_gram2_run0 : Option (Grid 12) := box5390_2_gram2_run0Rows.map Grid.ofRows
private theorem box5390_2_gram2_run0_eq : (box5390_2_gram0_right.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a05295615130762065a797a5a295936595637653516250626052)) = box5390_2_gram2_run0 := by decide +kernel

private def box5390_2_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram2_run0.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a05295615130762065a7))).map Grid.toRows)
private def box5390_2_gram2_run8 : Option (Grid 12) := box5390_2_gram2_run8Rows.map Grid.ofRows
private theorem box5390_2_gram2_run8_eq : (box5390_2_gram2_run0.bind (run row5390Orientation.signs 8 0xa095a0759075976590635062a05295615130762065a7)) = box5390_2_gram2_run8 := by decide +kernel

private def box5390_2_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5390_2_gram2_run8.bind (run row5390Orientation.signs 3 0xa095a0759075))).map Grid.toRows)
private def box5390_2_gram2_run16 : Option (Grid 12) := box5390_2_gram2_run16Rows.map Grid.ofRows
private theorem box5390_2_gram2_run16_eq : (box5390_2_gram2_run8.bind (run row5390Orientation.signs 3 0xa095a0759075)) = box5390_2_gram2_run16 := by decide +kernel

private theorem box5390_2_gram2_run : box5390_2_gram0_right.bind (run row5390Orientation.signs 19 0xa095a0759075976590635062a05295615130762065a797a5a295936595637653516250626052) = box5390_2_gram2_run16 :=
  run_from_eq row5390Orientation.signs 8 11 0xa095a0759075976590635062a05295615130762065a797a5a295936595637653516250626052 box5390_2_gram2_run0_eq (run_from_eq row5390Orientation.signs 8 3 0xa095a0759075976590635062a05295615130762065a7 box5390_2_gram2_run8_eq (box5390_2_gram2_run16_eq))

def box5390_2_gram2 : Tree 12 := .close 19 0xa095a0759075976590635062a05295615130762065a797a5a295936595637653516250626052
private theorem box5390_2_gram2_checked : box5390_2_gram2.checkToFrom row5390Orientation.signs (fun _ => false) box5390_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box5390_2_gram2_run (by decide +kernel)

def box5390_2_gram0 : Tree 12 := .split 15 0x657276206032321021303210326121303210326121303210516332612130 5 6 (110427759758076) box5390_2_gram1 box5390_2_gram2
private theorem box5390_2_gram0_checked : box5390_2_gram0.checkToFrom row5390Orientation.signs (fun _ => false) box5390_2_start = true :=
  Tree.checkToFrom_split_eq box5390_2_gram0_run box5390_2_gram0_left_eq box5390_2_gram0_right_eq box5390_2_gram1_checked box5390_2_gram2_checked

def box5390_2 : CoherenceTree 12 := .box box5390_2_gram0

theorem box5390_2_checked : box5390_2.withAngles row5390Pattern row5390Orientation.signs row5390Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5390Pattern) (s := row5390Orientation.signs) (cuts := row5390Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5390_2_gram0)
    box5390_2_start_eq box5390_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
