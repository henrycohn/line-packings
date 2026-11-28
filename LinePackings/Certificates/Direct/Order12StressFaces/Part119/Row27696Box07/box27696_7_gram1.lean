module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box07.Bounds

/-! # Gram checks for row 27696 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram0_left.bind (run row27696Orientation.signs 32 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75baa3b873b8a8b7b397a397b58797b6b796a6759753765375ba73b885a7b397b587b7969753765375ba73b885a7b58775ba85a7b365b59375bab397b796b57676b2))).map Grid.toRows)
private def box27696_7_gram1_run0 : Option (Grid 12) := box27696_7_gram1_run0Rows.map Grid.ofRows
private theorem box27696_7_gram1_run0_eq : (box27696_7_gram0_left.bind (run row27696Orientation.signs 32 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75baa3b873b8a8b7b397a397b58797b6b796a6759753765375ba73b885a7b397b587b7969753765375ba73b885a7b58775ba85a7b365b59375bab397b796b57676b2)) = box27696_7_gram1_run0 := by decide +kernel

private def box27696_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_7_gram1_run0.bind (run row27696Orientation.signs 19 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75ba))).map Grid.toRows)
private def box27696_7_gram1_run32 : Option (Grid 12) := box27696_7_gram1_run32Rows.map Grid.ofRows
private theorem box27696_7_gram1_run32_eq : (box27696_7_gram1_run0.bind (run row27696Orientation.signs 19 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75ba)) = box27696_7_gram1_run32 := by decide +kernel

private theorem box27696_7_gram1_run : box27696_7_gram0_left.bind (run row27696Orientation.signs 51 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75baa3b873b8a8b7b397a397b58797b6b796a6759753765375ba73b885a7b397b587b7969753765375ba73b885a7b58775ba85a7b365b59375bab397b796b57676b2) = box27696_7_gram1_run32 :=
  run_from_eq row27696Orientation.signs 32 19 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75baa3b873b8a8b7b397a397b58797b6b796a6759753765375ba73b885a7b397b587b7969753765375ba73b885a7b58775ba85a7b365b59375bab397b796b57676b2 box27696_7_gram1_run0_eq (box27696_7_gram1_run32_eq)

def box27696_7_gram1 : Tree 12 := .close 51 0xa86586a3a683a653865385a9a8b7b796a38698a5a895a395a36598539753a653765385ba75baa3b873b8a8b7b397a397b58797b6b796a6759753765375ba73b885a7b397b587b7969753765375ba73b885a7b58775ba85a7b365b59375bab397b796b57676b2
theorem box27696_7_gram1_checked : box27696_7_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27696_7_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
