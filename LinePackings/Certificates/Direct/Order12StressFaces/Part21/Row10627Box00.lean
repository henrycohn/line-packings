module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box10627_0_start : Option (Grid 12) := box10627_0_startRows.map Grid.ofRows
private theorem box10627_0_start_eq : (some (angleStart row10627Pattern row10627Cuts (203787883138514, 204526754952379))) = box10627_0_start := by decide +kernel

private def box10627_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_0_start.bind (run row10627Orientation.signs 32 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a02130321060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a0438085b6a2b5ba856052403186a085b65062605286a05062a0526052a2b5ba85a08350626052))).map Grid.toRows)
private def box10627_0_gram0_run0 : Option (Grid 12) := box10627_0_gram0_run0Rows.map Grid.ofRows
private theorem box10627_0_gram0_run0_eq : (box10627_0_start.bind (run row10627Orientation.signs 32 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a02130321060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a0438085b6a2b5ba856052403186a085b65062605286a05062a0526052a2b5ba85a08350626052)) = box10627_0_gram0_run0 := by decide +kernel

private def box10627_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_0_gram0_run0.bind (run row10627Orientation.signs 32 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a021303210))).map Grid.toRows)
private def box10627_0_gram0_run32 : Option (Grid 12) := box10627_0_gram0_run32Rows.map Grid.ofRows
private theorem box10627_0_gram0_run32_eq : (box10627_0_gram0_run0.bind (run row10627Orientation.signs 32 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a021303210)) = box10627_0_gram0_run32 := by decide +kernel

private def box10627_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_0_gram0_run32.bind (run row10627Orientation.signs 8 0x865282a121a085608650a2508150a120))).map Grid.toRows)
private def box10627_0_gram0_run64 : Option (Grid 12) := box10627_0_gram0_run64Rows.map Grid.ofRows
private theorem box10627_0_gram0_run64_eq : (box10627_0_gram0_run32.bind (run row10627Orientation.signs 8 0x865282a121a085608650a2508150a120)) = box10627_0_gram0_run64 := by decide +kernel

private theorem box10627_0_gram0_run : box10627_0_start.bind (run row10627Orientation.signs 72 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a02130321060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a0438085b6a2b5ba856052403186a085b65062605286a05062a0526052a2b5ba85a08350626052) = box10627_0_gram0_run64 :=
  run_from_eq row10627Orientation.signs 32 40 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a02130321060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a0438085b6a2b5ba856052403186a085b65062605286a05062a0526052a2b5ba85a08350626052 box10627_0_gram0_run0_eq (run_from_eq row10627Orientation.signs 32 8 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a021303210 box10627_0_gram0_run32_eq (box10627_0_gram0_run64_eq))

def box10627_0_gram0 : Tree 12 := .close 72 0x865282a121a085608650a2508150a1205120a21085b682b6a086508686b5a2b582b5ba8551946052548086502130321085b686b55062605286502130321060a885b686b550626052403186a02130321060a885b686b55062a05286a060a885b686b5a2b5ba85a05286a0438085b6a2b5ba856052403186a085b65062605286a05062a0526052a2b5ba85a08350626052
private theorem box10627_0_gram0_checked : box10627_0_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_0_start = true :=
  Tree.checkToFrom_close_eq box10627_0_gram0_run (by decide +kernel)

def box10627_0 : CoherenceTree 12 := .box box10627_0_gram0

theorem box10627_0_checked : box10627_0.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box10627_0_gram0)
    box10627_0_start_eq box10627_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
