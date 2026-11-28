module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box22840_2_start : Option (Grid 12) := box22840_2_startRows.map Grid.ofRows
private theorem box22840_2_start_eq : (some (angleStart row22840Pattern row22840Cuts (206743370393976, 207482242207841))) = box22840_2_start := by decide +kernel

private def box22840_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_2_start.bind (run row22840Orientation.signs 32 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371732121303210217391437132213032102173432121303210217321303210217321303210217321303210a184215332402130321043a921534390327021303210))).map Grid.toRows)
private def box22840_2_gram0_run0 : Option (Grid 12) := box22840_2_gram0_run0Rows.map Grid.ofRows
private theorem box22840_2_gram0_run0_eq : (box22840_2_start.bind (run row22840Orientation.signs 32 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371732121303210217391437132213032102173432121303210217321303210217321303210217321303210a184215332402130321043a921534390327021303210)) = box22840_2_gram0_run0 := by decide +kernel

private def box22840_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_2_gram0_run0.bind (run row22840Orientation.signs 32 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371))).map Grid.toRows)
private def box22840_2_gram0_run32 : Option (Grid 12) := box22840_2_gram0_run32Rows.map Grid.ofRows
private theorem box22840_2_gram0_run32_eq : (box22840_2_gram0_run0.bind (run row22840Orientation.signs 32 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371)) = box22840_2_gram0_run32 := by decide +kernel

private def box22840_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_2_gram0_run32.bind (run row22840Orientation.signs 1 0xb296))).map Grid.toRows)
private def box22840_2_gram0_run64 : Option (Grid 12) := box22840_2_gram0_run64Rows.map Grid.ofRows
private theorem box22840_2_gram0_run64_eq : (box22840_2_gram0_run32.bind (run row22840Orientation.signs 1 0xb296)) = box22840_2_gram0_run64 := by decide +kernel

private theorem box22840_2_gram0_run : box22840_2_start.bind (run row22840Orientation.signs 65 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371732121303210217391437132213032102173432121303210217321303210217321303210217321303210a184215332402130321043a921534390327021303210) = box22840_2_gram0_run64 :=
  run_from_eq row22840Orientation.signs 32 33 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371732121303210217391437132213032102173432121303210217321303210217321303210217321303210a184215332402130321043a921534390327021303210 box22840_2_gram0_run0_eq (run_from_eq row22840Orientation.signs 32 1 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371 box22840_2_gram0_run32_eq (box22840_2_gram0_run64_eq))

def box22840_2_gram0 : Tree 12 := .close 65 0xb296b27592a4b983b783b352753298a187a1b2a1ba815371a27121303210b185a17491748573a273817321737532713287a1732121303210a194917421737132a371732121303210217391437132213032102173432121303210217321303210217321303210217321303210a184215332402130321043a921534390327021303210
private theorem box22840_2_gram0_checked : box22840_2_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_2_start = true :=
  Tree.checkToFrom_close_eq box22840_2_gram0_run (by decide +kernel)

def box22840_2 : CoherenceTree 12 := .box box22840_2_gram0

theorem box22840_2_checked : box22840_2.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box22840_2_gram0)
    box22840_2_start_eq box22840_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
