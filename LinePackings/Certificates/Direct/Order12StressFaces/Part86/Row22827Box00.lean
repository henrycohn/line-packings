module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box22827_0_start : Option (Grid 12) := box22827_0_startRows.map Grid.ofRows
private theorem box22827_0_start_eq : (some (angleStart row22827Pattern row22827Cuts (203787883138514, 204526754952379))) = box22827_0_start := by decide +kernel

private def box22827_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_0_start.bind (run row22827Orientation.signs 32 0x73a887b573b5a3b985b6b386658285328510321063b9b3752153b3528032b281b2715021213032102153738287b1b871b35121303210b17580642153735185316490328021303210))).map Grid.toRows)
private def box22827_0_gram0_run0 : Option (Grid 12) := box22827_0_gram0_run0Rows.map Grid.ofRows
private theorem box22827_0_gram0_run0_eq : (box22827_0_start.bind (run row22827Orientation.signs 32 0x73a887b573b5a3b985b6b386658285328510321063b9b3752153b3528032b281b2715021213032102153738287b1b871b35121303210b17580642153735185316490328021303210)) = box22827_0_gram0_run0 := by decide +kernel

private def box22827_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_0_gram0_run0.bind (run row22827Orientation.signs 4 0x73a887b573b5a3b9))).map Grid.toRows)
private def box22827_0_gram0_run32 : Option (Grid 12) := box22827_0_gram0_run32Rows.map Grid.ofRows
private theorem box22827_0_gram0_run32_eq : (box22827_0_gram0_run0.bind (run row22827Orientation.signs 4 0x73a887b573b5a3b9)) = box22827_0_gram0_run32 := by decide +kernel

private theorem box22827_0_gram0_run : box22827_0_start.bind (run row22827Orientation.signs 36 0x73a887b573b5a3b985b6b386658285328510321063b9b3752153b3528032b281b2715021213032102153738287b1b871b35121303210b17580642153735185316490328021303210) = box22827_0_gram0_run32 :=
  run_from_eq row22827Orientation.signs 32 4 0x73a887b573b5a3b985b6b386658285328510321063b9b3752153b3528032b281b2715021213032102153738287b1b871b35121303210b17580642153735185316490328021303210 box22827_0_gram0_run0_eq (box22827_0_gram0_run32_eq)

def box22827_0_gram0 : Tree 12 := .close 36 0x73a887b573b5a3b985b6b386658285328510321063b9b3752153b3528032b281b2715021213032102153738287b1b871b35121303210b17580642153735185316490328021303210
private theorem box22827_0_gram0_checked : box22827_0_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_0_start = true :=
  Tree.checkToFrom_close_eq box22827_0_gram0_run (by decide +kernel)

def box22827_0 : CoherenceTree 12 := .box box22827_0_gram0

theorem box22827_0_checked : box22827_0.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box22827_0_gram0)
    box22827_0_start_eq box22827_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
