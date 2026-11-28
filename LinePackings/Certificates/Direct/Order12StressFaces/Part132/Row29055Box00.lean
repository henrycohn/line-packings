module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29055Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29055 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29055_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29055Pattern row29055Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box29055_0_start : Option (Grid 12) := box29055_0_startRows.map Grid.ofRows
private theorem box29055_0_start_eq : (some (angleStart row29055Pattern row29055Cuts (203787883138514, 205265626766245))) = box29055_0_start := by decide +kernel

private def box29055_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_0_start.bind (run row29055Orientation.signs 32 0x75bab5a7b7a5b584849398b15481b790b4908540754075bab1a5a17585b480b4b5845074b0915481754075bab1a5a17585b4b5845481719075ba85b4b5845481b790b184b0845491b194b09395738563904385319740))).map Grid.toRows)
private def box29055_0_gram0_run0 : Option (Grid 12) := box29055_0_gram0_run0Rows.map Grid.ofRows
private theorem box29055_0_gram0_run0_eq : (box29055_0_start.bind (run row29055Orientation.signs 32 0x75bab5a7b7a5b584849398b15481b790b4908540754075bab1a5a17585b480b4b5845074b0915481754075bab1a5a17585b4b5845481719075ba85b4b5845481b790b184b0845491b194b09395738563904385319740)) = box29055_0_gram0_run0 := by decide +kernel

private def box29055_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29055_0_gram0_run0.bind (run row29055Orientation.signs 11 0x75bab5a7b7a5b584849398b15481b790b49085407540))).map Grid.toRows)
private def box29055_0_gram0_run32 : Option (Grid 12) := box29055_0_gram0_run32Rows.map Grid.ofRows
private theorem box29055_0_gram0_run32_eq : (box29055_0_gram0_run0.bind (run row29055Orientation.signs 11 0x75bab5a7b7a5b584849398b15481b790b49085407540)) = box29055_0_gram0_run32 := by decide +kernel

private theorem box29055_0_gram0_run : box29055_0_start.bind (run row29055Orientation.signs 43 0x75bab5a7b7a5b584849398b15481b790b4908540754075bab1a5a17585b480b4b5845074b0915481754075bab1a5a17585b4b5845481719075ba85b4b5845481b790b184b0845491b194b09395738563904385319740) = box29055_0_gram0_run32 :=
  run_from_eq row29055Orientation.signs 32 11 0x75bab5a7b7a5b584849398b15481b790b4908540754075bab1a5a17585b480b4b5845074b0915481754075bab1a5a17585b4b5845481719075ba85b4b5845481b790b184b0845491b194b09395738563904385319740 box29055_0_gram0_run0_eq (box29055_0_gram0_run32_eq)

def box29055_0_gram0 : Tree 12 := .close 43 0x75bab5a7b7a5b584849398b15481b790b4908540754075bab1a5a17585b480b4b5845074b0915481754075bab1a5a17585b4b5845481719075ba85b4b5845481b790b184b0845491b194b09395738563904385319740
private theorem box29055_0_gram0_checked : box29055_0_gram0.checkToFrom row29055Orientation.signs (fun _ => false) box29055_0_start = true :=
  Tree.checkToFrom_close_eq box29055_0_gram0_run (by decide +kernel)

def box29055_0 : CoherenceTree 12 := .box box29055_0_gram0

theorem box29055_0_checked : box29055_0.withAngles row29055Pattern row29055Orientation.signs row29055Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29055Pattern) (s := row29055Orientation.signs) (cuts := row29055Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box29055_0_gram0)
    box29055_0_start_eq box29055_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
