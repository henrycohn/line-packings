module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box04.Bounds

/-! # Gram checks for row 29424 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_4_gram6_right.bind (run row29424Orientation.signs 27 0x312032403241423121404231214032102170714070626021217061746074706260212170714060747062607470626031617460747642))).map Grid.toRows)
private def box29424_4_gram34_run0 : Option (Grid 12) := box29424_4_gram34_run0Rows.map Grid.ofRows
private theorem box29424_4_gram34_run0_eq : (box29424_4_gram6_right.bind (run row29424Orientation.signs 27 0x312032403241423121404231214032102170714070626021217061746074706260212170714060747062607470626031617460747642)) = box29424_4_gram34_run0 := by decide +kernel

private theorem box29424_4_gram34_run : box29424_4_gram6_right.bind (run row29424Orientation.signs 27 0x312032403241423121404231214032102170714070626021217061746074706260212170714060747062607470626031617460747642) = box29424_4_gram34_run0 :=
  box29424_4_gram34_run0_eq

def box29424_4_gram34 : Tree 12 := .close 27 0x312032403241423121404231214032102170714070626021217061746074706260212170714060747062607470626031617460747642
theorem box29424_4_gram34_checked : box29424_4_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_4_gram34_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
