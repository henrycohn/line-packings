module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram752_right.bind (run row27686Orientation.signs 6 0x321021308471327187317031))).map Grid.toRows)
private def box27686_0_gram776_run0 : Option (Grid 12) := box27686_0_gram776_run0Rows.map Grid.ofRows
private theorem box27686_0_gram776_run0_eq : (box27686_0_gram752_right.bind (run row27686Orientation.signs 6 0x321021308471327187317031)) = box27686_0_gram776_run0 := by decide +kernel

private theorem box27686_0_gram776_run : box27686_0_gram752_right.bind (run row27686Orientation.signs 6 0x321021308471327187317031) = box27686_0_gram776_run0 :=
  box27686_0_gram776_run0_eq

private def box27686_0_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram776_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram776_left : Option (Grid 12) := box27686_0_gram776_leftRows.map Grid.ofRows
private theorem box27686_0_gram776_left_eq : splitChild? row27686Orientation.signs box27686_0_gram776_run0 0 0 1 10 (84995899205686) false = box27686_0_gram776_left := by decide +kernel

private def box27686_0_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram776_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram776_right : Option (Grid 12) := box27686_0_gram776_rightRows.map Grid.ofRows
private theorem box27686_0_gram776_right_eq : splitChild? row27686Orientation.signs box27686_0_gram776_run0 0 0 1 10 (84995899205686) true = box27686_0_gram776_right := by decide +kernel

private def box27686_0_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram776_left.bind (run row27686Orientation.signs 32 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b783978391837183b08381739043a07287a1b7817381a0817081a9714371a2718271a941983197318731803170319840b3a8a387a287917497837183847382738173807387a1))).map Grid.toRows)
private def box27686_0_gram777_run0 : Option (Grid 12) := box27686_0_gram777_run0Rows.map Grid.ofRows
private theorem box27686_0_gram777_run0_eq : (box27686_0_gram776_left.bind (run row27686Orientation.signs 32 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b783978391837183b08381739043a07287a1b7817381a0817081a9714371a2718271a941983197318731803170319840b3a8a387a287917497837183847382738173807387a1)) = box27686_0_gram777_run0 := by decide +kernel

private def box27686_0_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram777_run0.bind (run row27686Orientation.signs 20 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b78397839183))).map Grid.toRows)
private def box27686_0_gram777_run32 : Option (Grid 12) := box27686_0_gram777_run32Rows.map Grid.ofRows
private theorem box27686_0_gram777_run32_eq : (box27686_0_gram777_run0.bind (run row27686Orientation.signs 20 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b78397839183)) = box27686_0_gram777_run32 := by decide +kernel

private theorem box27686_0_gram777_run : box27686_0_gram776_left.bind (run row27686Orientation.signs 52 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b783978391837183b08381739043a07287a1b7817381a0817081a9714371a2718271a941983197318731803170319840b3a8a387a287917497837183847382738173807387a1) = box27686_0_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b783978391837183b08381739043a07287a1b7817381a0817081a9714371a2718271a941983197318731803170319840b3a8a387a287917497837183847382738173807387a1 box27686_0_gram777_run0_eq (box27686_0_gram777_run32_eq)

def box27686_0_gram777 : Tree 12 := .close 52 0x907397b2b781b2818271923192a0a980b1802180b09882a732a7b197a3879287a087b783978391837183b08381739043a07287a1b7817381a0817081a9714371a2718271a941983197318731803170319840b3a8a387a287917497837183847382738173807387a1
private theorem box27686_0_gram777_checked : box27686_0_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram777_run (by decide +kernel)

private def box27686_0_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram776_right.bind (run row27686Orientation.signs 16 0x849081738073403143909840403184a743a7a3877083a273807387a1a471a371))).map Grid.toRows)
private def box27686_0_gram778_run0 : Option (Grid 12) := box27686_0_gram778_run0Rows.map Grid.ofRows
private theorem box27686_0_gram778_run0_eq : (box27686_0_gram776_right.bind (run row27686Orientation.signs 16 0x849081738073403143909840403184a743a7a3877083a273807387a1a471a371)) = box27686_0_gram778_run0 := by decide +kernel

private theorem box27686_0_gram778_run : box27686_0_gram776_right.bind (run row27686Orientation.signs 16 0x849081738073403143909840403184a743a7a3877083a273807387a1a471a371) = box27686_0_gram778_run0 :=
  box27686_0_gram778_run0_eq

private def box27686_0_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram778_run0 0 0 1 7 (-32980851480554) false).map Grid.toRows)
private def box27686_0_gram778_left : Option (Grid 12) := box27686_0_gram778_leftRows.map Grid.ofRows
private theorem box27686_0_gram778_left_eq : splitChild? row27686Orientation.signs box27686_0_gram778_run0 0 0 1 7 (-32980851480554) false = box27686_0_gram778_left := by decide +kernel

private def box27686_0_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram778_run0 0 0 1 7 (-32980851480554) true).map Grid.toRows)
private def box27686_0_gram778_right : Option (Grid 12) := box27686_0_gram778_rightRows.map Grid.ofRows
private theorem box27686_0_gram778_right_eq : splitChild? row27686Orientation.signs box27686_0_gram778_run0 0 0 1 7 (-32980851480554) true = box27686_0_gram778_right := by decide +kernel

private def box27686_0_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram778_left.bind (run row27686Orientation.signs 30 0x708380a270a2a082a072704287a173814081a2714271803142802180827084a782a742a781a7a487a1877183708382738173807387a1a47187317031))).map Grid.toRows)
private def box27686_0_gram779_run0 : Option (Grid 12) := box27686_0_gram779_run0Rows.map Grid.ofRows
private theorem box27686_0_gram779_run0_eq : (box27686_0_gram778_left.bind (run row27686Orientation.signs 30 0x708380a270a2a082a072704287a173814081a2714271803142802180827084a782a742a781a7a487a1877183708382738173807387a1a47187317031)) = box27686_0_gram779_run0 := by decide +kernel

private theorem box27686_0_gram779_run : box27686_0_gram778_left.bind (run row27686Orientation.signs 30 0x708380a270a2a082a072704287a173814081a2714271803142802180827084a782a742a781a7a487a1877183708382738173807387a1a47187317031) = box27686_0_gram779_run0 :=
  box27686_0_gram779_run0_eq

def box27686_0_gram779 : Tree 12 := .close 30 0x708380a270a2a082a072704287a173814081a2714271803142802180827084a782a742a781a7a487a1877183708382738173807387a1a47187317031
private theorem box27686_0_gram779_checked : box27686_0_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram779_run (by decide +kernel)

private def box27686_0_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram778_right.bind (run row27686Orientation.signs 18 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_0_gram780_run0 : Option (Grid 12) := box27686_0_gram780_run0Rows.map Grid.ofRows
private theorem box27686_0_gram780_run0_eq : (box27686_0_gram778_right.bind (run row27686Orientation.signs 18 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_0_gram780_run0 := by decide +kernel

private theorem box27686_0_gram780_run : box27686_0_gram778_right.bind (run row27686Orientation.signs 18 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_0_gram780_run0 :=
  box27686_0_gram780_run0_eq

def box27686_0_gram780 : Tree 12 := .close 18 0x321032a721a7a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_0_gram780_checked : box27686_0_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram780_run (by decide +kernel)

def box27686_0_gram778 : Tree 12 := .split 16 0x849081738073403143909840403184a743a7a3877083a273807387a1a471a371 1 7 (-32980851480554) box27686_0_gram779 box27686_0_gram780
private theorem box27686_0_gram778_checked : box27686_0_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram778_run box27686_0_gram778_left_eq box27686_0_gram778_right_eq box27686_0_gram779_checked box27686_0_gram780_checked

def box27686_0_gram776 : Tree 12 := .split 6 0x321021308471327187317031 1 10 (84995899205686) box27686_0_gram777 box27686_0_gram778
theorem box27686_0_gram776_checked : box27686_0_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram752_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram776_run box27686_0_gram776_left_eq box27686_0_gram776_right_eq box27686_0_gram777_checked box27686_0_gram778_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
