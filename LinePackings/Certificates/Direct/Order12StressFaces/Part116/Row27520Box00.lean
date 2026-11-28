module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27520 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27520_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27520Pattern row27520Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27520_0_start : Option (Grid 12) := box27520_0_startRows.map Grid.ofRows
private theorem box27520_0_start_eq : (some (angleStart row27520Pattern row27520Cuts (203787883138514, 204157319045446))) = box27520_0_start := by decide +kernel

private def box27520_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_0_start.bind (run row27520Orientation.signs 32 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b2812160321073a8a784718465b3637282b184a1a761602121607640321073a8b1a560a4a093a183a761216063bab3a9a395a18565a460a47184a09384a7b4a6a3b5a0417531))).map Grid.toRows)
private def box27520_0_gram0_run0 : Option (Grid 12) := box27520_0_gram0_run0Rows.map Grid.ofRows
private theorem box27520_0_gram0_run0_eq : (box27520_0_start.bind (run row27520Orientation.signs 32 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b2812160321073a8a784718465b3637282b184a1a761602121607640321073a8b1a560a4a093a183a761216063bab3a9a395a18565a460a47184a09384a7b4a6a3b5a0417531)) = box27520_0_gram0_run0 := by decide +kernel

private def box27520_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_0_gram0_run0.bind (run row27520Orientation.signs 32 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b28121603210))).map Grid.toRows)
private def box27520_0_gram0_run32 : Option (Grid 12) := box27520_0_gram0_run32Rows.map Grid.ofRows
private theorem box27520_0_gram0_run32_eq : (box27520_0_gram0_run0.bind (run row27520Orientation.signs 32 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b28121603210)) = box27520_0_gram0_run32 := by decide +kernel

private def box27520_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_0_gram0_run32.bind (run row27520Orientation.signs 10 0x82a1a2818271a2617130213073a8a28732b66395))).map Grid.toRows)
private def box27520_0_gram0_run64 : Option (Grid 12) := box27520_0_gram0_run64Rows.map Grid.ofRows
private theorem box27520_0_gram0_run64_eq : (box27520_0_gram0_run32.bind (run row27520Orientation.signs 10 0x82a1a2818271a2617130213073a8a28732b66395)) = box27520_0_gram0_run64 := by decide +kernel

private theorem box27520_0_gram0_run : box27520_0_start.bind (run row27520Orientation.signs 74 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b2812160321073a8a784718465b3637282b184a1a761602121607640321073a8b1a560a4a093a183a761216063bab3a9a395a18565a460a47184a09384a7b4a6a3b5a0417531) = box27520_0_gram0_run64 :=
  run_from_eq row27520Orientation.signs 32 42 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b2812160321073a8a784718465b3637282b184a1a761602121607640321073a8b1a560a4a093a183a761216063bab3a9a395a18565a460a47184a09384a7b4a6a3b5a0417531 box27520_0_gram0_run0_eq (run_from_eq row27520Orientation.signs 32 10 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b28121603210 box27520_0_gram0_run32_eq (box27520_0_gram0_run64_eq))

def box27520_0_gram0 : Tree 12 := .close 74 0x82a1a2818271a2617130213073a8a28732b66395a165a274a76476b365b3b763b75396536372706276a1b28182717130321073a842b6b1a5b7956395a165a76465b3b793759396536372706276a1b2812160321073a8a784718465b3637282b184a1a761602121607640321073a8b1a560a4a093a183a761216063bab3a9a395a18565a460a47184a09384a7b4a6a3b5a0417531
private theorem box27520_0_gram0_checked : box27520_0_gram0.checkToFrom row27520Orientation.signs (fun _ => false) box27520_0_start = true :=
  Tree.checkToFrom_close_eq box27520_0_gram0_run (by decide +kernel)

def box27520_0 : CoherenceTree 12 := .box box27520_0_gram0

theorem box27520_0_checked : box27520_0.withAngles row27520Pattern row27520Orientation.signs row27520Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27520Pattern) (s := row27520Orientation.signs) (cuts := row27520Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27520_0_gram0)
    box27520_0_start_eq box27520_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
