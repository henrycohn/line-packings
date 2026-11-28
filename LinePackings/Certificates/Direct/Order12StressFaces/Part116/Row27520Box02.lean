module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27520 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27520_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27520Pattern row27520Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27520_2_start : Option (Grid 12) := box27520_2_startRows.map Grid.ofRows
private theorem box27520_2_start_eq : (some (angleStart row27520Pattern row27520Cuts (204526754952379, 204896190859312))) = box27520_2_start := by decide +kernel

private def box27520_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_2_start.bind (run row27520Orientation.signs 32 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4a784718465b3637276a184a1a76160212160321073a860a4a784a093a18384a1a7616021216063bab3a9a39565a460a4a1847184a09384a1a3b5a1858641a041))).map Grid.toRows)
private def box27520_2_gram0_run0 : Option (Grid 12) := box27520_2_gram0_run0Rows.map Grid.ofRows
private theorem box27520_2_gram0_run0_eq : (box27520_2_start.bind (run row27520Orientation.signs 32 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4a784718465b3637276a184a1a76160212160321073a860a4a784a093a18384a1a7616021216063bab3a9a39565a460a4a1847184a09384a1a3b5a1858641a041)) = box27520_2_gram0_run0 := by decide +kernel

private def box27520_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_2_gram0_run0.bind (run row27520Orientation.signs 32 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4))).map Grid.toRows)
private def box27520_2_gram0_run32 : Option (Grid 12) := box27520_2_gram0_run32Rows.map Grid.ofRows
private theorem box27520_2_gram0_run32_eq : (box27520_2_gram0_run0.bind (run row27520Orientation.signs 32 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4)) = box27520_2_gram0_run32 := by decide +kernel

private def box27520_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_2_gram0_run32.bind (run row27520Orientation.signs 8 0x321032b621868672637282b186a176a1))).map Grid.toRows)
private def box27520_2_gram0_run64 : Option (Grid 12) := box27520_2_gram0_run64Rows.map Grid.ofRows
private theorem box27520_2_gram0_run64_eq : (box27520_2_gram0_run32.bind (run row27520Orientation.signs 8 0x321032b621868672637282b186a176a1)) = box27520_2_gram0_run64 := by decide +kernel

private theorem box27520_2_gram0_run : box27520_2_start.bind (run row27520Orientation.signs 72 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4a784718465b3637276a184a1a76160212160321073a860a4a784a093a18384a1a7616021216063bab3a9a39565a460a4a1847184a09384a1a3b5a1858641a041) = box27520_2_gram0_run64 :=
  run_from_eq row27520Orientation.signs 32 40 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4a784718465b3637276a184a1a76160212160321073a860a4a784a093a18384a1a7616021216063bab3a9a39565a460a4a1847184a09384a1a3b5a1858641a041 box27520_2_gram0_run0_eq (run_from_eq row27520Orientation.signs 32 8 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4 box27520_2_gram0_run32_eq (box27520_2_gram0_run64_eq))

def box27520_2_gram0 : Tree 12 := .close 72 0x321032b621868672637282b186a176a1b281b261213032b6b1a56395a165a78465b39653637276a184a1b28182717130321073a8b1a56395a165a76465b396536372706276a12160321073a896b571a4a784718465b3637276a184a1a76160212160321073a860a4a784a093a18384a1a7616021216063bab3a9a39565a460a4a1847184a09384a1a3b5a1858641a041
private theorem box27520_2_gram0_checked : box27520_2_gram0.checkToFrom row27520Orientation.signs (fun _ => false) box27520_2_start = true :=
  Tree.checkToFrom_close_eq box27520_2_gram0_run (by decide +kernel)

def box27520_2 : CoherenceTree 12 := .box box27520_2_gram0

theorem box27520_2_checked : box27520_2.withAngles row27520Pattern row27520Orientation.signs row27520Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27520Pattern) (s := row27520Orientation.signs) (cuts := row27520Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27520_2_gram0)
    box27520_2_start_eq box27520_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
