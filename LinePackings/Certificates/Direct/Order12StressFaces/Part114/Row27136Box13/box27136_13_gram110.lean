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
private def box27136_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram38_right.bind (run row27136Orientation.signs 32 0x409660926472607290629081927142802180764064976097927660948143804376926472907260729781927182712180814084309174847380739781827182704270734071407430713080737043))).map Grid.toRows)
private def box27136_13_gram110_run0 : Option (Grid 12) := box27136_13_gram110_run0Rows.map Grid.ofRows
private theorem box27136_13_gram110_run0_eq : (box27136_13_gram38_right.bind (run row27136Orientation.signs 32 0x409660926472607290629081927142802180764064976097927660948143804376926472907260729781927182712180814084309174847380739781827182704270734071407430713080737043)) = box27136_13_gram110_run0 := by decide +kernel

private def box27136_13_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_13_gram110_run0.bind (run row27136Orientation.signs 7 0x4096609264726072906290819271))).map Grid.toRows)
private def box27136_13_gram110_run32 : Option (Grid 12) := box27136_13_gram110_run32Rows.map Grid.ofRows
private theorem box27136_13_gram110_run32_eq : (box27136_13_gram110_run0.bind (run row27136Orientation.signs 7 0x4096609264726072906290819271)) = box27136_13_gram110_run32 := by decide +kernel

private theorem box27136_13_gram110_run : box27136_13_gram38_right.bind (run row27136Orientation.signs 39 0x409660926472607290629081927142802180764064976097927660948143804376926472907260729781927182712180814084309174847380739781827182704270734071407430713080737043) = box27136_13_gram110_run32 :=
  run_from_eq row27136Orientation.signs 32 7 0x409660926472607290629081927142802180764064976097927660948143804376926472907260729781927182712180814084309174847380739781827182704270734071407430713080737043 box27136_13_gram110_run0_eq (box27136_13_gram110_run32_eq)

def box27136_13_gram110 : Tree 12 := .close 39 0x409660926472607290629081927142802180764064976097927660948143804376926472907260729781927182712180814084309174847380739781827182704270734071407430713080737043
theorem box27136_13_gram110_checked : box27136_13_gram110.checkToFrom row27136Orientation.signs (fun _ => false) box27136_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27136_13_gram110_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
