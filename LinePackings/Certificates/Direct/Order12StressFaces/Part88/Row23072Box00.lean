module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box23072_0_start : Option (Grid 12) := box23072_0_startRows.map Grid.ofRows
private theorem box23072_0_start_eq : (some (angleStart row23072Pattern row23072Cuts (203787883138514, 204157319045446))) = box23072_0_start := by decide +kernel

private def box23072_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_start.bind (run row23072Orientation.signs 21 0x657275322130321021533210738542602130712032106194a0647064215376a2a0623251649021303210))).map Grid.toRows)
private def box23072_0_gram0_run0 : Option (Grid 12) := box23072_0_gram0_run0Rows.map Grid.ofRows
private theorem box23072_0_gram0_run0_eq : (box23072_0_start.bind (run row23072Orientation.signs 21 0x657275322130321021533210738542602130712032106194a0647064215376a2a0623251649021303210)) = box23072_0_gram0_run0 := by decide +kernel

private theorem box23072_0_gram0_run : box23072_0_start.bind (run row23072Orientation.signs 21 0x657275322130321021533210738542602130712032106194a0647064215376a2a0623251649021303210) = box23072_0_gram0_run0 :=
  box23072_0_gram0_run0_eq

private def box23072_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram0_run0 0 0 1 11 (108883598559678) false).map Grid.toRows)
private def box23072_0_gram0_left : Option (Grid 12) := box23072_0_gram0_leftRows.map Grid.ofRows
private theorem box23072_0_gram0_left_eq : splitChild? row23072Orientation.signs box23072_0_gram0_run0 0 0 1 11 (108883598559678) false = box23072_0_gram0_left := by decide +kernel

private def box23072_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram0_run0 0 0 1 11 (108883598559678) true).map Grid.toRows)
private def box23072_0_gram0_right : Option (Grid 12) := box23072_0_gram0_rightRows.map Grid.ofRows
private theorem box23072_0_gram0_right_eq : splitChild? row23072Orientation.signs box23072_0_gram0_run0 0 0 1 11 (108883598559678) true = box23072_0_gram0_right := by decide +kernel

private def box23072_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram0_left.bind (run row23072Orientation.signs 11 0x71857153615275322130321073852153753221303210))).map Grid.toRows)
private def box23072_0_gram1_run0 : Option (Grid 12) := box23072_0_gram1_run0Rows.map Grid.ofRows
private theorem box23072_0_gram1_run0_eq : (box23072_0_gram0_left.bind (run row23072Orientation.signs 11 0x71857153615275322130321073852153753221303210)) = box23072_0_gram1_run0 := by decide +kernel

private theorem box23072_0_gram1_run : box23072_0_gram0_left.bind (run row23072Orientation.signs 11 0x71857153615275322130321073852153753221303210) = box23072_0_gram1_run0 :=
  box23072_0_gram1_run0_eq

private def box23072_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram1_run0 0 0 1 11 (61246738316794) false).map Grid.toRows)
private def box23072_0_gram1_left : Option (Grid 12) := box23072_0_gram1_leftRows.map Grid.ofRows
private theorem box23072_0_gram1_left_eq : splitChild? row23072Orientation.signs box23072_0_gram1_run0 0 0 1 11 (61246738316794) false = box23072_0_gram1_left := by decide +kernel

private def box23072_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram1_run0 0 0 1 11 (61246738316794) true).map Grid.toRows)
private def box23072_0_gram1_right : Option (Grid 12) := box23072_0_gram1_rightRows.map Grid.ofRows
private theorem box23072_0_gram1_right_eq : splitChild? row23072Orientation.signs box23072_0_gram1_run0 0 0 1 11 (61246738316794) true = box23072_0_gram1_right := by decide +kernel

private def box23072_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram1_left.bind (run row23072Orientation.signs 7 0x21b661a4a1b8a8b7b781b751b251))).map Grid.toRows)
private def box23072_0_gram2_run0 : Option (Grid 12) := box23072_0_gram2_run0Rows.map Grid.ofRows
private theorem box23072_0_gram2_run0_eq : (box23072_0_gram1_left.bind (run row23072Orientation.signs 7 0x21b661a4a1b8a8b7b781b751b251)) = box23072_0_gram2_run0 := by decide +kernel

private theorem box23072_0_gram2_run : box23072_0_gram1_left.bind (run row23072Orientation.signs 7 0x21b661a4a1b8a8b7b781b751b251) = box23072_0_gram2_run0 :=
  box23072_0_gram2_run0_eq

def box23072_0_gram2 : Tree 12 := .close 7 0x21b661a4a1b8a8b7b781b751b251
private theorem box23072_0_gram2_checked : box23072_0_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23072_0_gram2_run (by decide +kernel)

private def box23072_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram1_right.bind (run row23072Orientation.signs 14 0xa58181baa1b8a587a8b1a851a587a851a587a5b1a861a164a16061b5))).map Grid.toRows)
private def box23072_0_gram3_run0 : Option (Grid 12) := box23072_0_gram3_run0Rows.map Grid.ofRows
private theorem box23072_0_gram3_run0_eq : (box23072_0_gram1_right.bind (run row23072Orientation.signs 14 0xa58181baa1b8a587a8b1a851a587a851a587a5b1a861a164a16061b5)) = box23072_0_gram3_run0 := by decide +kernel

private theorem box23072_0_gram3_run : box23072_0_gram1_right.bind (run row23072Orientation.signs 14 0xa58181baa1b8a587a8b1a851a587a851a587a5b1a861a164a16061b5) = box23072_0_gram3_run0 :=
  box23072_0_gram3_run0_eq

def box23072_0_gram3 : Tree 12 := .close 14 0xa58181baa1b8a587a8b1a851a587a851a587a5b1a861a164a16061b5
private theorem box23072_0_gram3_checked : box23072_0_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box23072_0_gram3_run (by decide +kernel)

def box23072_0_gram1 : Tree 12 := .split 11 0x71857153615275322130321073852153753221303210 1 11 (61246738316794) box23072_0_gram2 box23072_0_gram3
private theorem box23072_0_gram1_checked : box23072_0_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_0_gram1_run box23072_0_gram1_left_eq box23072_0_gram1_right_eq box23072_0_gram2_checked box23072_0_gram3_checked

private def box23072_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram0_right.bind (run row23072Orientation.signs 22 0xa16461522153657275322130321073852153753261b0a160213032107385215361527532b051502121303210))).map Grid.toRows)
private def box23072_0_gram4_run0 : Option (Grid 12) := box23072_0_gram4_run0Rows.map Grid.ofRows
private theorem box23072_0_gram4_run0_eq : (box23072_0_gram0_right.bind (run row23072Orientation.signs 22 0xa16461522153657275322130321073852153753261b0a160213032107385215361527532b051502121303210)) = box23072_0_gram4_run0 := by decide +kernel

private theorem box23072_0_gram4_run : box23072_0_gram0_right.bind (run row23072Orientation.signs 22 0xa16461522153657275322130321073852153753261b0a160213032107385215361527532b051502121303210) = box23072_0_gram4_run0 :=
  box23072_0_gram4_run0_eq

private def box23072_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram4_run0 0 0 1 11 (156520458802562) false).map Grid.toRows)
private def box23072_0_gram4_left : Option (Grid 12) := box23072_0_gram4_leftRows.map Grid.ofRows
private theorem box23072_0_gram4_left_eq : splitChild? row23072Orientation.signs box23072_0_gram4_run0 0 0 1 11 (156520458802562) false = box23072_0_gram4_left := by decide +kernel

private def box23072_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_0_gram4_run0 0 0 1 11 (156520458802562) true).map Grid.toRows)
private def box23072_0_gram4_right : Option (Grid 12) := box23072_0_gram4_rightRows.map Grid.ofRows
private theorem box23072_0_gram4_right_eq : splitChild? row23072Orientation.signs box23072_0_gram4_run0 0 0 1 11 (156520458802562) true = box23072_0_gram4_right := by decide +kernel

private def box23072_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram4_left.bind (run row23072Orientation.signs 14 0xa875a5b1a851a587a1b5a5b1a851a587a164a86161b061b5a5b1b051))).map Grid.toRows)
private def box23072_0_gram5_run0 : Option (Grid 12) := box23072_0_gram5_run0Rows.map Grid.ofRows
private theorem box23072_0_gram5_run0_eq : (box23072_0_gram4_left.bind (run row23072Orientation.signs 14 0xa875a5b1a851a587a1b5a5b1a851a587a164a86161b061b5a5b1b051)) = box23072_0_gram5_run0 := by decide +kernel

private theorem box23072_0_gram5_run : box23072_0_gram4_left.bind (run row23072Orientation.signs 14 0xa875a5b1a851a587a1b5a5b1a851a587a164a86161b061b5a5b1b051) = box23072_0_gram5_run0 :=
  box23072_0_gram5_run0_eq

def box23072_0_gram5 : Tree 12 := .close 14 0xa875a5b1a851a587a1b5a5b1a851a587a164a86161b061b5a5b1b051
private theorem box23072_0_gram5_checked : box23072_0_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_0_gram5_run (by decide +kernel)

private def box23072_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_0_gram4_right.bind (run row23072Orientation.signs 12 0x647242b1425164707460764074bab753b25354b1b451b351))).map Grid.toRows)
private def box23072_0_gram6_run0 : Option (Grid 12) := box23072_0_gram6_run0Rows.map Grid.ofRows
private theorem box23072_0_gram6_run0_eq : (box23072_0_gram4_right.bind (run row23072Orientation.signs 12 0x647242b1425164707460764074bab753b25354b1b451b351)) = box23072_0_gram6_run0 := by decide +kernel

private theorem box23072_0_gram6_run : box23072_0_gram4_right.bind (run row23072Orientation.signs 12 0x647242b1425164707460764074bab753b25354b1b451b351) = box23072_0_gram6_run0 :=
  box23072_0_gram6_run0_eq

def box23072_0_gram6 : Tree 12 := .close 12 0x647242b1425164707460764074bab753b25354b1b451b351
private theorem box23072_0_gram6_checked : box23072_0_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box23072_0_gram6_run (by decide +kernel)

def box23072_0_gram4 : Tree 12 := .split 22 0xa16461522153657275322130321073852153753261b0a160213032107385215361527532b051502121303210 1 11 (156520458802562) box23072_0_gram5 box23072_0_gram6
private theorem box23072_0_gram4_checked : box23072_0_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_0_gram4_run box23072_0_gram4_left_eq box23072_0_gram4_right_eq box23072_0_gram5_checked box23072_0_gram6_checked

def box23072_0_gram0 : Tree 12 := .split 21 0x657275322130321021533210738542602130712032106194a0647064215376a2a0623251649021303210 1 11 (108883598559678) box23072_0_gram1 box23072_0_gram4
private theorem box23072_0_gram0_checked : box23072_0_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_0_start = true :=
  Tree.checkToFrom_split_eq box23072_0_gram0_run box23072_0_gram0_left_eq box23072_0_gram0_right_eq box23072_0_gram1_checked box23072_0_gram4_checked

def box23072_0 : CoherenceTree 12 := .box box23072_0_gram0

theorem box23072_0_checked : box23072_0.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box23072_0_gram0)
    box23072_0_start_eq box23072_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
