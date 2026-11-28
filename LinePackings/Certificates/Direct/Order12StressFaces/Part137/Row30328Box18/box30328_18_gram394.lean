module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram393_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_18_gram394_run0 : Option (Grid 12) := box30328_18_gram394_run0Rows.map Grid.ofRows
private theorem box30328_18_gram394_run0_eq : (box30328_18_gram393_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram394_run0 := by decide +kernel

private theorem box30328_18_gram394_run : box30328_18_gram393_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram394_run0 :=
  box30328_18_gram394_run0_eq

private def box30328_18_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram394_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram394_left : Option (Grid 12) := box30328_18_gram394_leftRows.map Grid.ofRows
private theorem box30328_18_gram394_left_eq : splitChild? row30328Orientation.signs box30328_18_gram394_run0 0 0 0 7 (138304980232201) false = box30328_18_gram394_left := by decide +kernel

private def box30328_18_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram394_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram394_right : Option (Grid 12) := box30328_18_gram394_rightRows.map Grid.ofRows
private theorem box30328_18_gram394_right_eq : splitChild? row30328Orientation.signs box30328_18_gram394_run0 0 0 0 7 (138304980232201) true = box30328_18_gram394_right := by decide +kernel

private theorem box30328_18_gram395_run : box30328_18_gram394_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram394_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram394_left

private def box30328_18_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram394_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram395_left : Option (Grid 12) := box30328_18_gram395_leftRows.map Grid.ofRows
private theorem box30328_18_gram395_left_eq : splitChild? row30328Orientation.signs box30328_18_gram394_left 0 0 5 7 (-143175304169175) false = box30328_18_gram395_left := by decide +kernel

private def box30328_18_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram394_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram395_right : Option (Grid 12) := box30328_18_gram395_rightRows.map Grid.ofRows
private theorem box30328_18_gram395_right_eq : splitChild? row30328Orientation.signs box30328_18_gram394_left 0 0 5 7 (-143175304169175) true = box30328_18_gram395_right := by decide +kernel

private def box30328_18_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram395_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_18_gram396_run0 : Option (Grid 12) := box30328_18_gram396_run0Rows.map Grid.ofRows
private theorem box30328_18_gram396_run0_eq : (box30328_18_gram395_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_18_gram396_run0 := by decide +kernel

private theorem box30328_18_gram396_run : box30328_18_gram395_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_18_gram396_run0 :=
  box30328_18_gram396_run0_eq

private def box30328_18_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram396_run0 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram396_left : Option (Grid 12) := box30328_18_gram396_leftRows.map Grid.ofRows
private theorem box30328_18_gram396_left_eq : splitChild? row30328Orientation.signs box30328_18_gram396_run0 0 0 0 5 (126806222895172) false = box30328_18_gram396_left := by decide +kernel

private def box30328_18_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram396_run0 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram396_right : Option (Grid 12) := box30328_18_gram396_rightRows.map Grid.ofRows
private theorem box30328_18_gram396_right_eq : splitChild? row30328Orientation.signs box30328_18_gram396_run0 0 0 0 5 (126806222895172) true = box30328_18_gram396_right := by decide +kernel

private def box30328_18_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram396_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_18_gram397_run0 : Option (Grid 12) := box30328_18_gram397_run0Rows.map Grid.ofRows
private theorem box30328_18_gram397_run0_eq : (box30328_18_gram396_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_18_gram397_run0 := by decide +kernel

private theorem box30328_18_gram397_run : box30328_18_gram396_left.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_18_gram397_run0 :=
  box30328_18_gram397_run0_eq

private def box30328_18_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram397_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram397_left : Option (Grid 12) := box30328_18_gram397_leftRows.map Grid.ofRows
private theorem box30328_18_gram397_left_eq : splitChild? row30328Orientation.signs box30328_18_gram397_run0 0 0 0 7 (126806222895172) false = box30328_18_gram397_left := by decide +kernel

private def box30328_18_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram397_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram397_right : Option (Grid 12) := box30328_18_gram397_rightRows.map Grid.ofRows
private theorem box30328_18_gram397_right_eq : splitChild? row30328Orientation.signs box30328_18_gram397_run0 0 0 0 7 (126806222895172) true = box30328_18_gram397_right := by decide +kernel

private def box30328_18_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram397_left.bind (run row30328Orientation.signs 31 0x62b5b26565838653637265b05320b210321063b853b7b1a5a175b073317086507130b31031726072b052b271b07132707210b0a771a56572a17272a07120))).map Grid.toRows)
private def box30328_18_gram398_run0 : Option (Grid 12) := box30328_18_gram398_run0Rows.map Grid.ofRows
private theorem box30328_18_gram398_run0_eq : (box30328_18_gram397_left.bind (run row30328Orientation.signs 31 0x62b5b26565838653637265b05320b210321063b853b7b1a5a175b073317086507130b31031726072b052b271b07132707210b0a771a56572a17272a07120)) = box30328_18_gram398_run0 := by decide +kernel

private theorem box30328_18_gram398_run : box30328_18_gram397_left.bind (run row30328Orientation.signs 31 0x62b5b26565838653637265b05320b210321063b853b7b1a5a175b073317086507130b31031726072b052b271b07132707210b0a771a56572a17272a07120) = box30328_18_gram398_run0 :=
  box30328_18_gram398_run0_eq

def box30328_18_gram398 : Tree 12 := .close 31 0x62b5b26565838653637265b05320b210321063b853b7b1a5a175b073317086507130b31031726072b052b271b07132707210b0a771a56572a17272a07120
private theorem box30328_18_gram398_checked : box30328_18_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram397_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram398_run (by decide +kernel)

private def box30328_18_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram397_right.bind (run row30328Orientation.signs 32 0x7286827676b5876565838653825363728732653265b0873082305320321063b853b782b680b6b0733172b052b271b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a5a0738073a07232707230))).map Grid.toRows)
private def box30328_18_gram399_run0 : Option (Grid 12) := box30328_18_gram399_run0Rows.map Grid.ofRows
private theorem box30328_18_gram399_run0_eq : (box30328_18_gram397_right.bind (run row30328Orientation.signs 32 0x7286827676b5876565838653825363728732653265b0873082305320321063b853b782b680b6b0733172b052b271b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a5a0738073a07232707230)) = box30328_18_gram399_run0 := by decide +kernel

private def box30328_18_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram399_run0.bind (run row30328Orientation.signs 11 0x7286827676b5876565838653825363728732653265b0))).map Grid.toRows)
private def box30328_18_gram399_run32 : Option (Grid 12) := box30328_18_gram399_run32Rows.map Grid.ofRows
private theorem box30328_18_gram399_run32_eq : (box30328_18_gram399_run0.bind (run row30328Orientation.signs 11 0x7286827676b5876565838653825363728732653265b0)) = box30328_18_gram399_run32 := by decide +kernel

private theorem box30328_18_gram399_run : box30328_18_gram397_right.bind (run row30328Orientation.signs 43 0x7286827676b5876565838653825363728732653265b0873082305320321063b853b782b680b6b0733172b052b271b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a5a0738073a07232707230) = box30328_18_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x7286827676b5876565838653825363728732653265b0873082305320321063b853b782b680b6b0733172b052b271b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a5a0738073a07232707230 box30328_18_gram399_run0_eq (box30328_18_gram399_run32_eq)

def box30328_18_gram399 : Tree 12 := .close 43 0x7286827676b5876565838653825363728732653265b0873082305320321063b853b782b680b6b0733172b052b271b3a072a032a0865071a56572a372a172a0726072b052b27172a07120b0a5a0738073a07232707230
private theorem box30328_18_gram399_checked : box30328_18_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram397_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram399_run (by decide +kernel)

def box30328_18_gram397 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (126806222895172) box30328_18_gram398 box30328_18_gram399
private theorem box30328_18_gram397_checked : box30328_18_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram396_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram397_run box30328_18_gram397_left_eq box30328_18_gram397_right_eq box30328_18_gram398_checked box30328_18_gram399_checked

private def box30328_18_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram396_right.bind (run row30328Orientation.signs 7 0xa0b5b0523120b210b0a5b0522150))).map Grid.toRows)
private def box30328_18_gram400_run0 : Option (Grid 12) := box30328_18_gram400_run0Rows.map Grid.ofRows
private theorem box30328_18_gram400_run0_eq : (box30328_18_gram396_right.bind (run row30328Orientation.signs 7 0xa0b5b0523120b210b0a5b0522150)) = box30328_18_gram400_run0 := by decide +kernel

private theorem box30328_18_gram400_run : box30328_18_gram396_right.bind (run row30328Orientation.signs 7 0xa0b5b0523120b210b0a5b0522150) = box30328_18_gram400_run0 :=
  box30328_18_gram400_run0_eq

private def box30328_18_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram400_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram400_left : Option (Grid 12) := box30328_18_gram400_leftRows.map Grid.ofRows
private theorem box30328_18_gram400_left_eq : splitChild? row30328Orientation.signs box30328_18_gram400_run0 0 0 0 7 (126806222895172) false = box30328_18_gram400_left := by decide +kernel

private def box30328_18_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram400_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram400_right : Option (Grid 12) := box30328_18_gram400_rightRows.map Grid.ofRows
private theorem box30328_18_gram400_right_eq : splitChild? row30328Orientation.signs box30328_18_gram400_run0 0 0 0 7 (126806222895172) true = box30328_18_gram400_right := by decide +kernel

private def box30328_18_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram400_left.bind (run row30328Orientation.signs 32 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a25382536572a3726372a072607272a082305310b210321053b7b073a072b3a072a03170a3723172a072b052b271a05172a032a071a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_18_gram401_run0 : Option (Grid 12) := box30328_18_gram401_run0Rows.map Grid.ofRows
private theorem box30328_18_gram401_run0_eq : (box30328_18_gram400_left.bind (run row30328Orientation.signs 32 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a25382536572a3726372a072607272a082305310b210321053b7b073a072b3a072a03170a3723172a072b052b271a05172a032a071a5a372a172a07272a032707120)) = box30328_18_gram401_run0 := by decide +kernel

private def box30328_18_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram401_run0.bind (run row30328Orientation.signs 18 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a253))).map Grid.toRows)
private def box30328_18_gram401_run32 : Option (Grid 12) := box30328_18_gram401_run32Rows.map Grid.ofRows
private theorem box30328_18_gram401_run32_eq : (box30328_18_gram401_run0.bind (run row30328Orientation.signs 18 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a253)) = box30328_18_gram401_run32 := by decide +kernel

private theorem box30328_18_gram401_run : box30328_18_gram400_left.bind (run row30328Orientation.signs 50 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a25382536572a3726372a072607272a082305310b210321053b7b073a072b3a072a03170a3723172a072b052b271a05172a032a071a5a372a172a07272a032707120) = box30328_18_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a25382536572a3726372a072607272a082305310b210321053b7b073a072b3a072a03170a3723172a072b052b271a05172a032a071a5a372a172a07272a032707120 box30328_18_gram401_run0_eq (box30328_18_gram401_run32_eq)

def box30328_18_gram401 : Tree 12 := .close 50 0x8562652060b882b680b6658386738073876272a0865063b882b665a3867380738753a25382536572a3726372a072607272a082305310b210321053b7b073a072b3a072a03170a3723172a072b052b271a05172a032a071a5a372a172a07272a032707120
private theorem box30328_18_gram401_checked : box30328_18_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram400_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram401_run (by decide +kernel)

private def box30328_18_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram400_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b0a5a073807332707230))).map Grid.toRows)
private def box30328_18_gram402_run0 : Option (Grid 12) := box30328_18_gram402_run0Rows.map Grid.ofRows
private theorem box30328_18_gram402_run0_eq : (box30328_18_gram400_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031505310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b0a5a073807332707230)) = box30328_18_gram402_run0 := by decide +kernel

private def box30328_18_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram402_run0.bind (run row30328Orientation.signs 6 0x6532321063b8658386536372))).map Grid.toRows)
private def box30328_18_gram402_run32 : Option (Grid 12) := box30328_18_gram402_run32Rows.map Grid.ofRows
private theorem box30328_18_gram402_run32_eq : (box30328_18_gram402_run0.bind (run row30328Orientation.signs 6 0x6532321063b8658386536372)) = box30328_18_gram402_run32 := by decide +kernel

private theorem box30328_18_gram402_run : box30328_18_gram400_right.bind (run row30328Orientation.signs 38 0x6532321063b865838653637265b031505310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b0a5a073807332707230) = box30328_18_gram402_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6532321063b865838653637265b031505310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b0a5a073807332707230 box30328_18_gram402_run0_eq (box30328_18_gram402_run32_eq)

def box30328_18_gram402 : Tree 12 := .close 38 0x6532321063b865838653637265b031505310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a0726072b05272a0a1207120b210b0a5a073807332707230
private theorem box30328_18_gram402_checked : box30328_18_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram400_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram402_run (by decide +kernel)

def box30328_18_gram400 : Tree 12 := .split 7 0xa0b5b0523120b210b0a5b0522150 0 7 (126806222895172) box30328_18_gram401 box30328_18_gram402
private theorem box30328_18_gram400_checked : box30328_18_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram400_run box30328_18_gram400_left_eq box30328_18_gram400_right_eq box30328_18_gram401_checked box30328_18_gram402_checked

def box30328_18_gram396 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (126806222895172) box30328_18_gram397 box30328_18_gram400
private theorem box30328_18_gram396_checked : box30328_18_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram396_run box30328_18_gram396_left_eq box30328_18_gram396_right_eq box30328_18_gram397_checked box30328_18_gram400_checked

private def box30328_18_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram395_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75))).map Grid.toRows)
private def box30328_18_gram403_run0 : Option (Grid 12) := box30328_18_gram403_run0Rows.map Grid.ofRows
private theorem box30328_18_gram403_run0_eq : (box30328_18_gram395_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75)) = box30328_18_gram403_run0 := by decide +kernel

private theorem box30328_18_gram403_run : box30328_18_gram395_right.bind (run row30328Orientation.signs 5 0x65a7b3a7b0a787b5ba75) = box30328_18_gram403_run0 :=
  box30328_18_gram403_run0_eq

private def box30328_18_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram403_run0 0 0 0 5 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram403_left : Option (Grid 12) := box30328_18_gram403_leftRows.map Grid.ofRows
private theorem box30328_18_gram403_left_eq : splitChild? row30328Orientation.signs box30328_18_gram403_run0 0 0 0 5 (126806222895172) false = box30328_18_gram403_left := by decide +kernel

private def box30328_18_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram403_run0 0 0 0 5 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram403_right : Option (Grid 12) := box30328_18_gram403_rightRows.map Grid.ofRows
private theorem box30328_18_gram403_right_eq : splitChild? row30328Orientation.signs box30328_18_gram403_run0 0 0 0 5 (126806222895172) true = box30328_18_gram403_right := by decide +kernel

private def box30328_18_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram403_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a5b1a5531053a7a37231723270721071a5a1b7712031202150))).map Grid.toRows)
private def box30328_18_gram404_run0 : Option (Grid 12) := box30328_18_gram404_run0Rows.map Grid.ofRows
private theorem box30328_18_gram404_run0_eq : (box30328_18_gram403_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a5b1a5531053a7a37231723270721071a5a1b7712031202150)) = box30328_18_gram404_run0 := by decide +kernel

private theorem box30328_18_gram404_run : box30328_18_gram403_left.bind (run row30328Orientation.signs 18 0x70535370531053b731b7b3a5b1a5531053a7a37231723270721071a5a1b7712031202150) = box30328_18_gram404_run0 :=
  box30328_18_gram404_run0_eq

def box30328_18_gram404 : Tree 12 := .close 18 0x70535370531053b731b7b3a5b1a5531053a7a37231723270721071a5a1b7712031202150
private theorem box30328_18_gram404_checked : box30328_18_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram403_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram404_run (by decide +kernel)

private def box30328_18_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram403_right.bind (run row30328Orientation.signs 6 0x312072a0a0b5b052b2102150))).map Grid.toRows)
private def box30328_18_gram405_run0 : Option (Grid 12) := box30328_18_gram405_run0Rows.map Grid.ofRows
private theorem box30328_18_gram405_run0_eq : (box30328_18_gram403_right.bind (run row30328Orientation.signs 6 0x312072a0a0b5b052b2102150)) = box30328_18_gram405_run0 := by decide +kernel

private theorem box30328_18_gram405_run : box30328_18_gram403_right.bind (run row30328Orientation.signs 6 0x312072a0a0b5b052b2102150) = box30328_18_gram405_run0 :=
  box30328_18_gram405_run0_eq

private def box30328_18_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram405_run0 0 0 0 7 (126806222895172) false).map Grid.toRows)
private def box30328_18_gram405_left : Option (Grid 12) := box30328_18_gram405_leftRows.map Grid.ofRows
private theorem box30328_18_gram405_left_eq : splitChild? row30328Orientation.signs box30328_18_gram405_run0 0 0 0 7 (126806222895172) false = box30328_18_gram405_left := by decide +kernel

private def box30328_18_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram405_run0 0 0 0 7 (126806222895172) true).map Grid.toRows)
private def box30328_18_gram405_right : Option (Grid 12) := box30328_18_gram405_rightRows.map Grid.ofRows
private theorem box30328_18_gram405_right_eq : splitChild? row30328Orientation.signs box30328_18_gram405_run0 0 0 0 7 (126806222895172) true = box30328_18_gram405_right := by decide +kernel

private def box30328_18_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram405_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120))).map Grid.toRows)
private def box30328_18_gram406_run0 : Option (Grid 12) := box30328_18_gram406_run0Rows.map Grid.ofRows
private theorem box30328_18_gram406_run0_eq : (box30328_18_gram405_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120)) = box30328_18_gram406_run0 := by decide +kernel

private theorem box30328_18_gram406_run : box30328_18_gram405_left.bind (run row30328Orientation.signs 10 0x51707150713031723270721071a5a17272a07120) = box30328_18_gram406_run0 :=
  box30328_18_gram406_run0_eq

def box30328_18_gram406 : Tree 12 := .close 10 0x51707150713031723270721071a5a17272a07120
private theorem box30328_18_gram406_checked : box30328_18_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram405_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram406_run (by decide +kernel)

private def box30328_18_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram405_right.bind (run row30328Orientation.signs 32 0x852080b6827687656073876387538653825380536572637272a032a0531063b853b731b782b6a2b5b3a5b1a571a5a175a372a172a0726072b05272a0865082305320a1207120b21053a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_18_gram407_run0 : Option (Grid 12) := box30328_18_gram407_run0Rows.map Grid.ofRows
private theorem box30328_18_gram407_run0_eq : (box30328_18_gram405_right.bind (run row30328Orientation.signs 32 0x852080b6827687656073876387538653825380536572637272a032a0531063b853b731b782b6a2b5b3a5b1a571a5a175a372a172a0726072b05272a0865082305320a1207120b21053a7b0a7a07380736572a372a072607232707230)) = box30328_18_gram407_run0 := by decide +kernel

private def box30328_18_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram407_run0.bind (run row30328Orientation.signs 14 0x852080b6827687656073876387538653825380536572637272a032a0))).map Grid.toRows)
private def box30328_18_gram407_run32 : Option (Grid 12) := box30328_18_gram407_run32Rows.map Grid.ofRows
private theorem box30328_18_gram407_run32_eq : (box30328_18_gram407_run0.bind (run row30328Orientation.signs 14 0x852080b6827687656073876387538653825380536572637272a032a0)) = box30328_18_gram407_run32 := by decide +kernel

private theorem box30328_18_gram407_run : box30328_18_gram405_right.bind (run row30328Orientation.signs 46 0x852080b6827687656073876387538653825380536572637272a032a0531063b853b731b782b6a2b5b3a5b1a571a5a175a372a172a0726072b05272a0865082305320a1207120b21053a7b0a7a07380736572a372a072607232707230) = box30328_18_gram407_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x852080b6827687656073876387538653825380536572637272a032a0531063b853b731b782b6a2b5b3a5b1a571a5a175a372a172a0726072b05272a0865082305320a1207120b21053a7b0a7a07380736572a372a072607232707230 box30328_18_gram407_run0_eq (box30328_18_gram407_run32_eq)

def box30328_18_gram407 : Tree 12 := .close 46 0x852080b6827687656073876387538653825380536572637272a032a0531063b853b731b782b6a2b5b3a5b1a571a5a175a372a172a0726072b05272a0865082305320a1207120b21053a7b0a7a07380736572a372a072607232707230
private theorem box30328_18_gram407_checked : box30328_18_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram407_run (by decide +kernel)

def box30328_18_gram405 : Tree 12 := .split 6 0x312072a0a0b5b052b2102150 0 7 (126806222895172) box30328_18_gram406 box30328_18_gram407
private theorem box30328_18_gram405_checked : box30328_18_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram403_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram405_run box30328_18_gram405_left_eq box30328_18_gram405_right_eq box30328_18_gram406_checked box30328_18_gram407_checked

def box30328_18_gram403 : Tree 12 := .split 5 0x65a7b3a7b0a787b5ba75 0 5 (126806222895172) box30328_18_gram404 box30328_18_gram405
private theorem box30328_18_gram403_checked : box30328_18_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram403_run box30328_18_gram403_left_eq box30328_18_gram403_right_eq box30328_18_gram404_checked box30328_18_gram405_checked

def box30328_18_gram395 : Tree 12 := .split 0 0x0 5 7 (-143175304169175) box30328_18_gram396 box30328_18_gram403
private theorem box30328_18_gram395_checked : box30328_18_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram395_run box30328_18_gram395_left_eq box30328_18_gram395_right_eq box30328_18_gram396_checked box30328_18_gram403_checked

private def box30328_18_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram394_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230))).map Grid.toRows)
private def box30328_18_gram408_run0 : Option (Grid 12) := box30328_18_gram408_run0Rows.map Grid.ofRows
private theorem box30328_18_gram408_run0_eq : (box30328_18_gram394_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230)) = box30328_18_gram408_run0 := by decide +kernel

private theorem box30328_18_gram408_run : box30328_18_gram394_right.bind (run row30328Orientation.signs 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230) = box30328_18_gram408_run0 :=
  box30328_18_gram408_run0_eq

private def box30328_18_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram408_run0 0 0 5 7 (-143175304169175) false).map Grid.toRows)
private def box30328_18_gram408_left : Option (Grid 12) := box30328_18_gram408_leftRows.map Grid.ofRows
private theorem box30328_18_gram408_left_eq : splitChild? row30328Orientation.signs box30328_18_gram408_run0 0 0 5 7 (-143175304169175) false = box30328_18_gram408_left := by decide +kernel

private def box30328_18_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram408_run0 0 0 5 7 (-143175304169175) true).map Grid.toRows)
private def box30328_18_gram408_right : Option (Grid 12) := box30328_18_gram408_rightRows.map Grid.ofRows
private theorem box30328_18_gram408_right_eq : splitChild? row30328Orientation.signs box30328_18_gram408_run0 0 0 5 7 (-143175304169175) true = box30328_18_gram408_right := by decide +kernel

private def box30328_18_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram408_left.bind (run row30328Orientation.signs 32 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b560736572a372b052b3a0b2a072a0637063b8a0b5a372b0526052b3a0b2a032708650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_18_gram409_run0 : Option (Grid 12) := box30328_18_gram409_run0Rows.map Grid.ofRows
private theorem box30328_18_gram409_run0_eq : (box30328_18_gram408_left.bind (run row30328Orientation.signs 32 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b560736572a372b052b3a0b2a072a0637063b8a0b5a372b0526052b3a0b2a032708650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0)) = box30328_18_gram409_run0 := by decide +kernel

private def box30328_18_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram409_run0.bind (run row30328Orientation.signs 24 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b5))).map Grid.toRows)
private def box30328_18_gram409_run32 : Option (Grid 12) := box30328_18_gram409_run32Rows.map Grid.ofRows
private theorem box30328_18_gram409_run32_eq : (box30328_18_gram409_run0.bind (run row30328Orientation.signs 24 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b5)) = box30328_18_gram409_run32 := by decide +kernel

private theorem box30328_18_gram409_run : box30328_18_gram408_left.bind (run row30328Orientation.signs 56 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b560736572a372b052b3a0b2a072a0637063b8a0b5a372b0526052b3a0b2a032708650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0) = box30328_18_gram409_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b560736572a372b052b3a0b2a072a0637063b8a0b5a372b0526052b3a0b2a032708650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0 box30328_18_gram409_run0_eq (box30328_18_gram409_run32_eq)

def box30328_18_gram409 : Tree 12 := .close 56 0x65838563865365726372537232707260763065206320607363b853b786536052b3a0637086506520532063b853b7a0b560736572a372b052b3a0b2a072a0637063b8a0b5a372b0526052b3a0b2a032708650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0
private theorem box30328_18_gram409_checked : box30328_18_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram408_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram409_run (by decide +kernel)

private def box30328_18_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram408_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765873065206073805263b882b6b2a6b3a063708650825082308073a672a372b052605272a0327065a7b3a7b2a7b0a7b2a687b5ba75a6726572))).map Grid.toRows)
private def box30328_18_gram410_run0 : Option (Grid 12) := box30328_18_gram410_run0Rows.map Grid.ofRows
private theorem box30328_18_gram410_run0_eq : (box30328_18_gram408_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765873065206073805263b882b6b2a6b3a063708650825082308073a672a372b052605272a0327065a7b3a7b2a7b0a7b2a687b5ba75a6726572)) = box30328_18_gram410_run0 := by decide +kernel

private def box30328_18_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram410_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_18_gram410_run32 : Option (Grid 12) := box30328_18_gram410_run32Rows.map Grid.ofRows
private theorem box30328_18_gram410_run32_eq : (box30328_18_gram410_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_18_gram410_run32 := by decide +kernel

private theorem box30328_18_gram410_run : box30328_18_gram408_right.bind (run row30328Orientation.signs 33 0x763063b8b38786758765873065206073805263b882b6b2a6b3a063708650825082308073a672a372b052605272a0327065a7b3a7b2a7b0a7b2a687b5ba75a6726572) = box30328_18_gram410_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b8b38786758765873065206073805263b882b6b2a6b3a063708650825082308073a672a372b052605272a0327065a7b3a7b2a7b0a7b2a687b5ba75a6726572 box30328_18_gram410_run0_eq (box30328_18_gram410_run32_eq)

def box30328_18_gram410 : Tree 12 := .close 33 0x763063b8b38786758765873065206073805263b882b6b2a6b3a063708650825082308073a672a372b052605272a0327065a7b3a7b2a7b0a7b2a687b5ba75a6726572
private theorem box30328_18_gram410_checked : box30328_18_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram408_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram410_run (by decide +kernel)

def box30328_18_gram408 : Tree 12 := .split 18 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372a07232707230 5 7 (-143175304169175) box30328_18_gram409 box30328_18_gram410
private theorem box30328_18_gram408_checked : box30328_18_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram394_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram408_run box30328_18_gram408_left_eq box30328_18_gram408_right_eq box30328_18_gram409_checked box30328_18_gram410_checked

def box30328_18_gram394 : Tree 12 := .split 1 0x2150 0 7 (138304980232201) box30328_18_gram395 box30328_18_gram408
theorem box30328_18_gram394_checked : box30328_18_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram393_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram394_run box30328_18_gram394_left_eq box30328_18_gram394_right_eq box30328_18_gram395_checked box30328_18_gram408_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
