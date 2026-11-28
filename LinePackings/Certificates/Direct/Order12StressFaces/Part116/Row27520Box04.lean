module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27520 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27520_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27520Pattern row27520Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27520_4_start : Option (Grid 12) := box27520_4_startRows.map Grid.ofRows
private theorem box27520_4_start_eq : (some (angleStart row27520Pattern row27520Cuts (205265626766245, 205635062673177))) = box27520_4_start := by decide +kernel

private def box27520_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_4_start.bind (run row27520Orientation.signs 32 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a7847184a76465b36372706276a184a12160321073a860a4a784a1847184a09384a1a7616021216063bab3a9a39565a46094a184718484a186baa3b5a18596a4a041))).map Grid.toRows)
private def box27520_4_gram0_run0 : Option (Grid 12) := box27520_4_gram0_run0Rows.map Grid.ofRows
private theorem box27520_4_gram0_run0_eq : (box27520_4_start.bind (run row27520Orientation.signs 32 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a7847184a76465b36372706276a184a12160321073a860a4a784a1847184a09384a1a7616021216063bab3a9a39565a46094a184718484a186baa3b5a18596a4a041)) = box27520_4_gram0_run0 := by decide +kernel

private def box27520_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_4_gram0_run0.bind (run row27520Orientation.signs 32 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a784))).map Grid.toRows)
private def box27520_4_gram0_run32 : Option (Grid 12) := box27520_4_gram0_run32Rows.map Grid.ofRows
private theorem box27520_4_gram0_run32_eq : (box27520_4_gram0_run0.bind (run row27520Orientation.signs 32 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a784)) = box27520_4_gram0_run32 := by decide +kernel

private def box27520_4_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_4_gram0_run32.bind (run row27520Orientation.signs 17 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a165))).map Grid.toRows)
private def box27520_4_gram0_run64 : Option (Grid 12) := box27520_4_gram0_run64Rows.map Grid.ofRows
private theorem box27520_4_gram0_run64_eq : (box27520_4_gram0_run32.bind (run row27520Orientation.signs 17 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a165)) = box27520_4_gram0_run64 := by decide +kernel

private theorem box27520_4_gram0_run : box27520_4_start.bind (run row27520Orientation.signs 81 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a7847184a76465b36372706276a184a12160321073a860a4a784a1847184a09384a1a7616021216063bab3a9a39565a46094a184718484a186baa3b5a18596a4a041) = box27520_4_gram0_run64 :=
  run_from_eq row27520Orientation.signs 32 49 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a7847184a76465b36372706276a184a12160321073a860a4a784a1847184a09384a1a7616021216063bab3a9a39565a46094a184718484a186baa3b5a18596a4a041 box27520_4_gram0_run0_eq (run_from_eq row27520Orientation.signs 32 17 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a784 box27520_4_gram0_run32_eq (box27520_4_gram0_run64_eq))

def box27520_4_gram0 : Tree 12 := .close 81 0x84b6b4a684a6b486a486b495867286a184a154a1826182702130321032b66395a16565b38073965386726372706286a176a1b28182712160713073a8b1a56395a1656094a7847184a76465b396536372706276a184a160217130321073a8a165a7847184a76465b36372706276a184a12160321073a860a4a784a1847184a09384a1a7616021216063bab3a9a39565a46094a184718484a186baa3b5a18596a4a041
private theorem box27520_4_gram0_checked : box27520_4_gram0.checkToFrom row27520Orientation.signs (fun _ => false) box27520_4_start = true :=
  Tree.checkToFrom_close_eq box27520_4_gram0_run (by decide +kernel)

def box27520_4 : CoherenceTree 12 := .box box27520_4_gram0

theorem box27520_4_checked : box27520_4.withAngles row27520Pattern row27520Orientation.signs row27520Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27520Pattern) (s := row27520Orientation.signs) (cuts := row27520Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27520_4_gram0)
    box27520_4_start_eq box27520_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
