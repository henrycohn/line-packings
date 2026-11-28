module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram30_left.bind (run row27679Orientation.signs 32 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821a32173215321974021303210a387a17590737563a17276327132703173215321713021303210a397639797402130321021735263765382713271734170417531))).map Grid.toRows)
private def box27679_6_gram31_run0 : Option (Grid 12) := box27679_6_gram31_run0Rows.map Grid.ofRows
private theorem box27679_6_gram31_run0_eq : (box27679_6_gram30_left.bind (run row27679Orientation.signs 32 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821a32173215321974021303210a387a17590737563a17276327132703173215321713021303210a397639797402130321021735263765382713271734170417531)) = box27679_6_gram31_run0 := by decide +kernel

private def box27679_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram31_run0.bind (run row27679Orientation.signs 14 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821))).map Grid.toRows)
private def box27679_6_gram31_run32 : Option (Grid 12) := box27679_6_gram31_run32Rows.map Grid.ofRows
private theorem box27679_6_gram31_run32_eq : (box27679_6_gram31_run0.bind (run row27679Orientation.signs 14 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821)) = box27679_6_gram31_run32 := by decide +kernel

private theorem box27679_6_gram31_run : box27679_6_gram30_left.bind (run row27679Orientation.signs 46 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821a32173215321974021303210a387a17590737563a17276327132703173215321713021303210a397639797402130321021735263765382713271734170417531) = box27679_6_gram31_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821a32173215321974021303210a387a17590737563a17276327132703173215321713021303210a397639797402130321021735263765382713271734170417531 box27679_6_gram31_run0_eq (box27679_6_gram31_run32_eq)

def box27679_6_gram31 : Tree 12 := .close 46 0x73bab7a5a37575a3b793b583a3b885a7b3a7a387a37575a3b793a821a32173215321974021303210a387a17590737563a17276327132703173215321713021303210a397639797402130321021735263765382713271734170417531
theorem box27679_6_gram31_checked : box27679_6_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram31_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
