module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box03.Bounds

/-! # Gram checks for row 29424 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_3_gram6_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217070627140607470626031617460747642))).map Grid.toRows)
private def box29424_3_gram32_run0 : Option (Grid 12) := box29424_3_gram32_run0Rows.map Grid.ofRows
private theorem box29424_3_gram32_run0_eq : (box29424_3_gram6_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217070627140607470626031617460747642)) = box29424_3_gram32_run0 := by decide +kernel

private theorem box29424_3_gram32_run : box29424_3_gram6_right.bind (run row29424Orientation.signs 26 0x32103240214042303210324121404230321032414231214032102170714070626021217070627140607470626031617460747642) = box29424_3_gram32_run0 :=
  box29424_3_gram32_run0_eq

def box29424_3_gram32 : Tree 12 := .close 26 0x32103240214042303210324121404230321032414231214032102170714070626021217070627140607470626031617460747642
theorem box29424_3_gram32_checked : box29424_3_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_3_gram32_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
