module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram756_right.bind (run row27686Orientation.signs 8 0x21303210213032102130847132718731))).map Grid.toRows)
private def box27686_1_gram782_run0 : Option (Grid 12) := box27686_1_gram782_run0Rows.map Grid.ofRows
private theorem box27686_1_gram782_run0_eq : (box27686_1_gram756_right.bind (run row27686Orientation.signs 8 0x21303210213032102130847132718731)) = box27686_1_gram782_run0 := by decide +kernel

private theorem box27686_1_gram782_run : box27686_1_gram756_right.bind (run row27686Orientation.signs 8 0x21303210213032102130847132718731) = box27686_1_gram782_run0 :=
  box27686_1_gram782_run0_eq

private def box27686_1_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram782_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram782_left : Option (Grid 12) := box27686_1_gram782_leftRows.map Grid.ofRows
private theorem box27686_1_gram782_left_eq : splitChild? row27686Orientation.signs box27686_1_gram782_run0 0 0 1 10 (85399659460456) false = box27686_1_gram782_left := by decide +kernel

private def box27686_1_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram782_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram782_right : Option (Grid 12) := box27686_1_gram782_rightRows.map Grid.ofRows
private theorem box27686_1_gram782_right_eq : splitChild? row27686Orientation.signs box27686_1_gram782_run0 0 0 1 10 (85399659460456) true = box27686_1_gram782_right := by decide +kernel

private def box27686_1_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram782_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b083927381739043a07287a1b7817381a0817081a9714371a2718271a94197419831973187318031703198409174b78397837183847382738173807387a1))).map Grid.toRows)
private def box27686_1_gram783_run0 : Option (Grid 12) := box27686_1_gram783_run0Rows.map Grid.ofRows
private theorem box27686_1_gram783_run0_eq : (box27686_1_gram782_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b083927381739043a07287a1b7817381a0817081a9714371a2718271a94197419831973187318031703198409174b78397837183847382738173807387a1)) = box27686_1_gram783_run0 := by decide +kernel

private def box27686_1_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram783_run0.bind (run row27686Orientation.signs 14 0x907397b2b781b281827192a0a980b1802180b09882a7b197a0879183))).map Grid.toRows)
private def box27686_1_gram783_run32 : Option (Grid 12) := box27686_1_gram783_run32Rows.map Grid.ofRows
private theorem box27686_1_gram783_run32_eq : (box27686_1_gram783_run0.bind (run row27686Orientation.signs 14 0x907397b2b781b281827192a0a980b1802180b09882a7b197a0879183)) = box27686_1_gram783_run32 := by decide +kernel

private theorem box27686_1_gram783_run : box27686_1_gram782_left.bind (run row27686Orientation.signs 46 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b083927381739043a07287a1b7817381a0817081a9714371a2718271a94197419831973187318031703198409174b78397837183847382738173807387a1) = box27686_1_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b083927381739043a07287a1b7817381a0817081a9714371a2718271a94197419831973187318031703198409174b78397837183847382738173807387a1 box27686_1_gram783_run0_eq (box27686_1_gram783_run32_eq)

def box27686_1_gram783 : Tree 12 := .close 46 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b083927381739043a07287a1b7817381a0817081a9714371a2718271a94197419831973187318031703198409174b78397837183847382738173807387a1
private theorem box27686_1_gram783_checked : box27686_1_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram783_run (by decide +kernel)

private def box27686_1_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram782_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371))).map Grid.toRows)
private def box27686_1_gram784_run0 : Option (Grid 12) := box27686_1_gram784_run0Rows.map Grid.ofRows
private theorem box27686_1_gram784_run0_eq : (box27686_1_gram782_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371)) = box27686_1_gram784_run0 := by decide +kernel

private theorem box27686_1_gram784_run : box27686_1_gram782_right.bind (run row27686Orientation.signs 4 0x7083a27387a1a371) = box27686_1_gram784_run0 :=
  box27686_1_gram784_run0_eq

private def box27686_1_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram784_run0 0 0 1 7 (-33295872662927) false).map Grid.toRows)
private def box27686_1_gram784_left : Option (Grid 12) := box27686_1_gram784_leftRows.map Grid.ofRows
private theorem box27686_1_gram784_left_eq : splitChild? row27686Orientation.signs box27686_1_gram784_run0 0 0 1 7 (-33295872662927) false = box27686_1_gram784_left := by decide +kernel

private def box27686_1_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram784_run0 0 0 1 7 (-33295872662927) true).map Grid.toRows)
private def box27686_1_gram784_right : Option (Grid 12) := box27686_1_gram784_rightRows.map Grid.ofRows
private theorem box27686_1_gram784_right_eq : splitChild? row27686Orientation.signs box27686_1_gram784_run0 0 0 1 7 (-33295872662927) true = box27686_1_gram784_right := by decide +kernel

private def box27686_1_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram784_left.bind (run row27686Orientation.signs 14 0x2165618282715271218082a7718382738173807387a175a187317031))).map Grid.toRows)
private def box27686_1_gram785_run0 : Option (Grid 12) := box27686_1_gram785_run0Rows.map Grid.ofRows
private theorem box27686_1_gram785_run0_eq : (box27686_1_gram784_left.bind (run row27686Orientation.signs 14 0x2165618282715271218082a7718382738173807387a175a187317031)) = box27686_1_gram785_run0 := by decide +kernel

private theorem box27686_1_gram785_run : box27686_1_gram784_left.bind (run row27686Orientation.signs 14 0x2165618282715271218082a7718382738173807387a175a187317031) = box27686_1_gram785_run0 :=
  box27686_1_gram785_run0_eq

def box27686_1_gram785 : Tree 12 := .close 14 0x2165618282715271218082a7718382738173807387a175a187317031
private theorem box27686_1_gram785_checked : box27686_1_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram785_run (by decide +kernel)

private def box27686_1_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram784_right.bind (run row27686Orientation.signs 19 0x321032a7a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_1_gram786_run0 : Option (Grid 12) := box27686_1_gram786_run0Rows.map Grid.ofRows
private theorem box27686_1_gram786_run0_eq : (box27686_1_gram784_right.bind (run row27686Orientation.signs 19 0x321032a7a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_1_gram786_run0 := by decide +kernel

private theorem box27686_1_gram786_run : box27686_1_gram784_right.bind (run row27686Orientation.signs 19 0x321032a7a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_1_gram786_run0 :=
  box27686_1_gram786_run0_eq

def box27686_1_gram786 : Tree 12 := .close 19 0x321032a7a3212130321032a721a7a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_1_gram786_checked : box27686_1_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram786_run (by decide +kernel)

def box27686_1_gram784 : Tree 12 := .split 4 0x7083a27387a1a371 1 7 (-33295872662927) box27686_1_gram785 box27686_1_gram786
private theorem box27686_1_gram784_checked : box27686_1_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram784_run box27686_1_gram784_left_eq box27686_1_gram784_right_eq box27686_1_gram785_checked box27686_1_gram786_checked

def box27686_1_gram782 : Tree 12 := .split 8 0x21303210213032102130847132718731 1 10 (85399659460456) box27686_1_gram783 box27686_1_gram784
theorem box27686_1_gram782_checked : box27686_1_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram756_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram782_run box27686_1_gram782_left_eq box27686_1_gram782_right_eq box27686_1_gram783_checked box27686_1_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
