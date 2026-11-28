module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box13.Bounds

/-! # Gram checks for row 27136 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram40_right.bind (run row27136Orientation.signs 32 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b98260729781927121906370609792766094a074814376926072849197819271a04121908130a1749174847380739043804397817340714074307130a374937484737043))).map Grid.toRows)
private def box27136_13_gram74_run0 : Option (Grid 12) := box27136_13_gram74_run0Rows.map Grid.ofRows
private theorem box27136_13_gram74_run0_eq : (box27136_13_gram40_right.bind (run row27136Orientation.signs 32 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b98260729781927121906370609792766094a074814376926072849197819271a04121908130a1749174847380739043804397817340714074307130a374937484737043)) = box27136_13_gram74_run0 := by decide +kernel

private def box27136_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram74_run0.bind (run row27136Orientation.signs 19 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b9826072))).map Grid.toRows)
private def box27136_13_gram74_run32 : Option (Grid 12) := box27136_13_gram74_run32Rows.map Grid.ofRows
private theorem box27136_13_gram74_run32_eq : (box27136_13_gram74_run0.bind (run row27136Orientation.signs 19 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b9826072)) = box27136_13_gram74_run32 := by decide +kernel

private theorem box27136_13_gram74_run : box27136_13_gram40_right.bind (run row27136Orientation.signs 51 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b98260729781927121906370609792766094a074814376926072849197819271a04121908130a1749174847380739043804397817340714074307130a374937484737043) = box27136_13_gram74_run32 :=
  run_from_eq row27136Orientation.signs 32 19 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b98260729781927121906370609792766094a074814376926072849197819271a04121908130a1749174847380739043804397817340714074307130a374937484737043 box27136_13_gram74_run0_eq (box27136_13_gram74_run32_eq)

def box27136_13_gram74 : Tree 12 := .close 51 0x60a4a694a6b3ba536072ba5164906370a14063a9b198a69764976097b1a5a9747692b98260729781927121906370609792766094a074814376926072849197819271a04121908130a1749174847380739043804397817340714074307130a374937484737043
theorem box27136_13_gram74_checked : box27136_13_gram74.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram74_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
