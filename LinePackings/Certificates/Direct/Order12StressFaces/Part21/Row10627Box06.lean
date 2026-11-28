module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box10627_6_start : Option (Grid 12) := box10627_6_startRows.map Grid.ofRows
private theorem box10627_6_start_eq : (some (angleStart row10627Pattern row10627Cuts (206743370393976, 207112806300908))) = box10627_6_start := by decide +kernel

private def box10627_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_start.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a043802130321085b6a2b5ba85a0526052403186a085b6a2b5ba855062a05286a085b6a2b5ba85605286a085b65062605286a043805062a05260524031a2b5ba85a08350626052))).map Grid.toRows)
private def box10627_6_gram0_run0 : Option (Grid 12) := box10627_6_gram0_run0Rows.map Grid.ofRows
private theorem box10627_6_gram0_run0_eq : (box10627_6_start.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a043802130321085b6a2b5ba85a0526052403186a085b6a2b5ba855062a05286a085b6a2b5ba85605286a085b65062605286a043805062a05260524031a2b5ba85a08350626052)) = box10627_6_gram0_run0 := by decide +kernel

private def box10627_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram0_run0.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a0438021303210))).map Grid.toRows)
private def box10627_6_gram0_run32 : Option (Grid 12) := box10627_6_gram0_run32Rows.map Grid.ofRows
private theorem box10627_6_gram0_run32_eq : (box10627_6_gram0_run0.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a0438021303210)) = box10627_6_gram0_run32 := by decide +kernel

private def box10627_6_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram0_run32.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5))).map Grid.toRows)
private def box10627_6_gram0_run64 : Option (Grid 12) := box10627_6_gram0_run64Rows.map Grid.ofRows
private theorem box10627_6_gram0_run64_eq : (box10627_6_gram0_run32.bind (run row10627Orientation.signs 32 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5)) = box10627_6_gram0_run64 := by decide +kernel

private def box10627_6_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram0_run64.bind (run row10627Orientation.signs 4 0x85b686b5a2b5ba85))).map Grid.toRows)
private def box10627_6_gram0_run96 : Option (Grid 12) := box10627_6_gram0_run96Rows.map Grid.ofRows
private theorem box10627_6_gram0_run96_eq : (box10627_6_gram0_run64.bind (run row10627Orientation.signs 4 0x85b686b5a2b5ba85)) = box10627_6_gram0_run96 := by decide +kernel

private theorem box10627_6_gram0_run : box10627_6_start.bind (run row10627Orientation.signs 100 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a043802130321085b6a2b5ba85a0526052403186a085b6a2b5ba855062a05286a085b6a2b5ba85605286a085b65062605286a043805062a05260524031a2b5ba85a08350626052) = box10627_6_gram0_run96 :=
  run_from_eq row10627Orientation.signs 32 68 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a043802130321085b6a2b5ba85a0526052403186a085b6a2b5ba855062a05286a085b6a2b5ba85605286a085b65062605286a043805062a05260524031a2b5ba85a08350626052 box10627_6_gram0_run0_eq (run_from_eq row10627Orientation.signs 32 36 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a0438021303210 box10627_6_gram0_run32_eq (run_from_eq row10627Orientation.signs 32 4 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5 box10627_6_gram0_run64_eq (box10627_6_gram0_run96_eq)))

private def box10627_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_6_gram0_run96 0 0 4 5 (114671920349500) false).map Grid.toRows)
private def box10627_6_gram0_left : Option (Grid 12) := box10627_6_gram0_leftRows.map Grid.ofRows
private theorem box10627_6_gram0_left_eq : splitChild? row10627Orientation.signs box10627_6_gram0_run96 0 0 4 5 (114671920349500) false = box10627_6_gram0_left := by decide +kernel

private def box10627_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_6_gram0_run96 0 0 4 5 (114671920349500) true).map Grid.toRows)
private def box10627_6_gram0_right : Option (Grid 12) := box10627_6_gram0_rightRows.map Grid.ofRows
private theorem box10627_6_gram0_right_eq : splitChild? row10627Orientation.signs box10627_6_gram0_run96 0 0 4 5 (114671920349500) true = box10627_6_gram0_right := by decide +kernel

private def box10627_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram0_left.bind (run row10627Orientation.signs 32 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0))).map Grid.toRows)
private def box10627_6_gram1_run0 : Option (Grid 12) := box10627_6_gram1_run0Rows.map Grid.ofRows
private theorem box10627_6_gram1_run0_eq : (box10627_6_gram0_left.bind (run row10627Orientation.signs 32 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0)) = box10627_6_gram1_run0 := by decide +kernel

private def box10627_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram1_run0.bind (run row10627Orientation.signs 32 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a8))).map Grid.toRows)
private def box10627_6_gram1_run32 : Option (Grid 12) := box10627_6_gram1_run32Rows.map Grid.ofRows
private theorem box10627_6_gram1_run32_eq : (box10627_6_gram1_run0.bind (run row10627Orientation.signs 32 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a8)) = box10627_6_gram1_run32 := by decide +kernel

private def box10627_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram1_run32.bind (run row10627Orientation.signs 14 0x508686b5506260528650854085b686b550626052403186a043804310))).map Grid.toRows)
private def box10627_6_gram1_run64 : Option (Grid 12) := box10627_6_gram1_run64Rows.map Grid.ofRows
private theorem box10627_6_gram1_run64_eq : (box10627_6_gram1_run32.bind (run row10627Orientation.signs 14 0x508686b5506260528650854085b686b550626052403186a043804310)) = box10627_6_gram1_run64 := by decide +kernel

private theorem box10627_6_gram1_run : box10627_6_gram0_left.bind (run row10627Orientation.signs 78 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0) = box10627_6_gram1_run64 :=
  run_from_eq row10627Orientation.signs 32 46 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0 box10627_6_gram1_run0_eq (run_from_eq row10627Orientation.signs 32 14 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a8 box10627_6_gram1_run32_eq (box10627_6_gram1_run64_eq))

def box10627_6_gram1 : Tree 12 := .close 78 0x508686b5506260528650854085b686b550626052403186a04380431060a885b686b55062a0526052403186a04380431060a885b686b5a2b5ba855062a0526052403186a04380431060a885b686b5a2b5ba855062a052605286a060a885b686b5a2b5ba855062a05286a060a885b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a085b686b5a2b5ba85a05286a0
private theorem box10627_6_gram1_checked : box10627_6_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box10627_6_gram1_run (by decide +kernel)

private def box10627_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_6_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210))).map Grid.toRows)
private def box10627_6_gram2_run0 : Option (Grid 12) := box10627_6_gram2_run0Rows.map Grid.ofRows
private theorem box10627_6_gram2_run0_eq : (box10627_6_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210)) = box10627_6_gram2_run0 := by decide +kernel

private theorem box10627_6_gram2_run : box10627_6_gram0_right.bind (run row10627Orientation.signs 7 0x8143432042a54031438043104210) = box10627_6_gram2_run0 :=
  box10627_6_gram2_run0_eq

def box10627_6_gram2 : Tree 12 := .close 7 0x8143432042a54031438043104210
private theorem box10627_6_gram2_checked : box10627_6_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box10627_6_gram2_run (by decide +kernel)

def box10627_6_gram0 : Tree 12 := .split 100 0x85b686b5a2b5ba85a052403186a04380431085b686b5a2b5ba85a0526052403186a043804310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba85a052403186a0438021304310321085b686b5a2b5ba855062a0526052403186a0438021304310321085b686b5a2b5ba855062a052403186a043802130321085b6a2b5ba85a0526052403186a085b6a2b5ba855062a05286a085b6a2b5ba85605286a085b65062605286a043805062a05260524031a2b5ba85a08350626052 4 5 (114671920349500) box10627_6_gram1 box10627_6_gram2
private theorem box10627_6_gram0_checked : box10627_6_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_6_start = true :=
  Tree.checkToFrom_split_eq box10627_6_gram0_run box10627_6_gram0_left_eq box10627_6_gram0_right_eq box10627_6_gram1_checked box10627_6_gram2_checked

def box10627_6 : CoherenceTree 12 := .box box10627_6_gram0

theorem box10627_6_checked : box10627_6.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box10627_6_gram0)
    box10627_6_start_eq box10627_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
