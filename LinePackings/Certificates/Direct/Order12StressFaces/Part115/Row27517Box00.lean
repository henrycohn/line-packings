module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box27517_0_start : Option (Grid 12) := box27517_0_startRows.map Grid.ofRows
private theorem box27517_0_start_eq : (some (angleStart row27517Pattern row27517Cuts (203787883138514, 204526754952379))) = box27517_0_start := by decide +kernel

private def box27517_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_0_start.bind (run row27517Orientation.signs 32 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584985481938672869182714031602121608640764073a8a3878495438580946094968153419031403173a85498a3987198a9874395438591859184985498535481))).map Grid.toRows)
private def box27517_0_gram0_run0 : Option (Grid 12) := box27517_0_gram0_run0Rows.map Grid.ofRows
private theorem box27517_0_gram0_run0_eq : (box27517_0_start.bind (run row27517Orientation.signs 32 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584985481938672869182714031602121608640764073a8a3878495438580946094968153419031403173a85498a3987198a9874395438591859184985498535481)) = box27517_0_gram0_run0 := by decide +kernel

private def box27517_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_0_gram0_run0.bind (run row27517Orientation.signs 32 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584))).map Grid.toRows)
private def box27517_0_gram0_run32 : Option (Grid 12) := box27517_0_gram0_run32Rows.map Grid.ofRows
private theorem box27517_0_gram0_run32_eq : (box27517_0_gram0_run0.bind (run row27517Orientation.signs 32 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584)) = box27517_0_gram0_run32 := by decide +kernel

private def box27517_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_0_gram0_run32.bind (run row27517Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box27517_0_gram0_run64 : Option (Grid 12) := box27517_0_gram0_run64Rows.map Grid.ofRows
private theorem box27517_0_gram0_run64_eq : (box27517_0_gram0_run32.bind (run row27517Orientation.signs 1 0x21a6)) = box27517_0_gram0_run64 := by decide +kernel

private theorem box27517_0_gram0_run : box27517_0_start.bind (run row27517Orientation.signs 65 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584985481938672869182714031602121608640764073a8a3878495438580946094968153419031403173a85498a3987198a9874395438591859184985498535481) = box27517_0_gram0_run64 :=
  run_from_eq row27517Orientation.signs 32 33 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584985481938672869182714031602121608640764073a8a3878495438580946094968153419031403173a85498a3987198a9874395438591859184985498535481 box27517_0_gram0_run0_eq (run_from_eq row27517Orientation.signs 32 1 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584 box27517_0_gram0_run32_eq (box27517_0_gram0_run64_eq))

def box27517_0_gram0 : Tree 12 := .close 65 0x21a6a1b5b1a56194968491849853965363a28672a162826182302130321032a6a1b563947684867263728691968121603210a398a987a3879185b165609476846584985481938672869182714031602121608640764073a8a3878495438580946094968153419031403173a85498a3987198a9874395438591859184985498535481
private theorem box27517_0_gram0_checked : box27517_0_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_0_start = true :=
  Tree.checkToFrom_close_eq box27517_0_gram0_run (by decide +kernel)

def box27517_0 : CoherenceTree 12 := .box box27517_0_gram0

theorem box27517_0_checked : box27517_0.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box27517_0_gram0)
    box27517_0_start_eq box27517_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
