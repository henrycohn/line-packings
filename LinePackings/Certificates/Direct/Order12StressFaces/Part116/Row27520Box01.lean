module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27520Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27520 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27520_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27520Pattern row27520Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27520_1_start : Option (Grid 12) := box27520_1_startRows.map Grid.ofRows
private theorem box27520_1_start_eq : (some (angleStart row27520Pattern row27520Cuts (204157319045446, 204526754952379))) = box27520_1_start := by decide +kernel

private def box27520_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_1_start.bind (run row27520Orientation.signs 32 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a76160212160321073a896b5a784718465b3637284a1a761602121607640321073a860a4a093a183a7616021216063bab3a9a395a18565a460a4a097a3b571848641a041))).map Grid.toRows)
private def box27520_1_gram0_run0 : Option (Grid 12) := box27520_1_gram0_run0Rows.map Grid.ofRows
private theorem box27520_1_gram0_run0_eq : (box27520_1_start.bind (run row27520Orientation.signs 32 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a76160212160321073a896b5a784718465b3637284a1a761602121607640321073a860a4a093a183a7616021216063bab3a9a395a18565a460a4a097a3b571848641a041)) = box27520_1_gram0_run0 := by decide +kernel

private def box27520_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_1_gram0_run0.bind (run row27520Orientation.signs 32 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a7616021))).map Grid.toRows)
private def box27520_1_gram0_run32 : Option (Grid 12) := box27520_1_gram0_run32Rows.map Grid.ofRows
private theorem box27520_1_gram0_run32_eq : (box27520_1_gram0_run0.bind (run row27520Orientation.signs 32 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a7616021)) = box27520_1_gram0_run32 := by decide +kernel

private def box27520_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27520_1_gram0_run32.bind (run row27520Orientation.signs 13 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1))).map Grid.toRows)
private def box27520_1_gram0_run64 : Option (Grid 12) := box27520_1_gram0_run64Rows.map Grid.ofRows
private theorem box27520_1_gram0_run64_eq : (box27520_1_gram0_run32.bind (run row27520Orientation.signs 13 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1)) = box27520_1_gram0_run64 := by decide +kernel

private theorem box27520_1_gram0_run : box27520_1_start.bind (run row27520Orientation.signs 77 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a76160212160321073a896b5a784718465b3637284a1a761602121607640321073a860a4a093a183a7616021216063bab3a9a395a18565a460a4a097a3b571848641a041) = box27520_1_gram0_run64 :=
  run_from_eq row27520Orientation.signs 32 45 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a76160212160321073a896b5a784718465b3637284a1a761602121607640321073a860a4a093a183a7616021216063bab3a9a395a18565a460a4a097a3b571848641a041 box27520_1_gram0_run0_eq (run_from_eq row27520Orientation.signs 32 13 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a7616021 box27520_1_gram0_run32_eq (box27520_1_gram0_run64_eq))

def box27520_1_gram0 : Tree 12 := .close 77 0xa186a1b5b1a5a16565b3b183618386726372816282b186a176a1b281b2612130321032b6b1a56395a165a784867465b39653637276a184a1b281827121607130321073a8b1a56395a165a76465b396536372706276a1a76160212160321073a896b5a784718465b3637284a1a761602121607640321073a860a4a093a183a7616021216063bab3a9a395a18565a460a4a097a3b571848641a041
private theorem box27520_1_gram0_checked : box27520_1_gram0.checkToFrom row27520Orientation.signs (fun _ => false) box27520_1_start = true :=
  Tree.checkToFrom_close_eq box27520_1_gram0_run (by decide +kernel)

def box27520_1 : CoherenceTree 12 := .box box27520_1_gram0

theorem box27520_1_checked : box27520_1.withAngles row27520Pattern row27520Orientation.signs row27520Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27520Pattern) (s := row27520Orientation.signs) (cuts := row27520Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27520_1_gram0)
    box27520_1_start_eq box27520_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
