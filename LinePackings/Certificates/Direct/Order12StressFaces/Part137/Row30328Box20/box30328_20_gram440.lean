module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram439_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram440_run0 : Option (Grid 12) := box30328_20_gram440_run0Rows.map Grid.ofRows
private theorem box30328_20_gram440_run0_eq : (box30328_20_gram439_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram440_run0 := by decide +kernel

private theorem box30328_20_gram440_run : box30328_20_gram439_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram440_run0 :=
  box30328_20_gram440_run0_eq

private def box30328_20_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram440_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram440_left : Option (Grid 12) := box30328_20_gram440_leftRows.map Grid.ofRows
private theorem box30328_20_gram440_left_eq : splitChild? row30328Orientation.signs box30328_20_gram440_run0 0 0 0 7 (138943994674910) false = box30328_20_gram440_left := by decide +kernel

private def box30328_20_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram440_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram440_right : Option (Grid 12) := box30328_20_gram440_rightRows.map Grid.ofRows
private theorem box30328_20_gram440_right_eq : splitChild? row30328Orientation.signs box30328_20_gram440_run0 0 0 0 7 (138943994674910) true = box30328_20_gram440_right := by decide +kernel

private theorem box30328_20_gram441_run : box30328_20_gram440_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram440_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram440_left

private def box30328_20_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram440_left 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram441_left : Option (Grid 12) := box30328_20_gram441_leftRows.map Grid.ofRows
private theorem box30328_20_gram441_left_eq : splitChild? row30328Orientation.signs box30328_20_gram440_left 0 0 5 7 (-144259190227577) false = box30328_20_gram441_left := by decide +kernel

private def box30328_20_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram440_left 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram441_right : Option (Grid 12) := box30328_20_gram441_rightRows.map Grid.ofRows
private theorem box30328_20_gram441_right_eq : splitChild? row30328Orientation.signs box30328_20_gram440_left 0 0 5 7 (-144259190227577) true = box30328_20_gram441_right := by decide +kernel

private def box30328_20_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram441_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram442_run0 : Option (Grid 12) := box30328_20_gram442_run0Rows.map Grid.ofRows
private theorem box30328_20_gram442_run0_eq : (box30328_20_gram441_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75)) = box30328_20_gram442_run0 := by decide +kernel

private theorem box30328_20_gram442_run : box30328_20_gram441_left.bind (run row30328Orientation.signs 4 0x71a5a1b5b2a5ba75) = box30328_20_gram442_run0 :=
  box30328_20_gram442_run0_eq

private def box30328_20_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram442_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram442_left : Option (Grid 12) := box30328_20_gram442_leftRows.map Grid.ofRows
private theorem box30328_20_gram442_left_eq : splitChild? row30328Orientation.signs box30328_20_gram442_run0 0 0 0 5 (127490167093844) false = box30328_20_gram442_left := by decide +kernel

private def box30328_20_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram442_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram442_right : Option (Grid 12) := box30328_20_gram442_rightRows.map Grid.ofRows
private theorem box30328_20_gram442_right_eq : splitChild? row30328Orientation.signs box30328_20_gram442_run0 0 0 0 5 (127490167093844) true = box30328_20_gram442_right := by decide +kernel

private def box30328_20_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram442_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150))).map Grid.toRows)
private def box30328_20_gram443_run0 : Option (Grid 12) := box30328_20_gram443_run0Rows.map Grid.ofRows
private theorem box30328_20_gram443_run0_eq : (box30328_20_gram442_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150)) = box30328_20_gram443_run0 := by decide +kernel

private theorem box30328_20_gram443_run : box30328_20_gram442_left.bind (run row30328Orientation.signs 4 0x72a0a0b5b0522150) = box30328_20_gram443_run0 :=
  box30328_20_gram443_run0_eq

private def box30328_20_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram443_run0 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram443_left : Option (Grid 12) := box30328_20_gram443_leftRows.map Grid.ofRows
private theorem box30328_20_gram443_left_eq : splitChild? row30328Orientation.signs box30328_20_gram443_run0 0 0 0 7 (127490167093844) false = box30328_20_gram443_left := by decide +kernel

private def box30328_20_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram443_run0 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram443_right : Option (Grid 12) := box30328_20_gram443_rightRows.map Grid.ofRows
private theorem box30328_20_gram443_right_eq : splitChild? row30328Orientation.signs box30328_20_gram443_run0 0 0 0 7 (127490167093844) true = box30328_20_gram443_right := by decide +kernel

private def box30328_20_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram443_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b7b073b3a0317086506572a3723172a0726072b052b27131207210b0a771a5a17272a032707120))).map Grid.toRows)
private def box30328_20_gram444_run0 : Option (Grid 12) := box30328_20_gram444_run0Rows.map Grid.ofRows
private theorem box30328_20_gram444_run0_eq : (box30328_20_gram443_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b26565838653637265b05320b210321063b853b7b073b3a0317086506572a3723172a0726072b052b27131207210b0a771a5a17272a032707120)) = box30328_20_gram444_run0 := by decide +kernel

private def box30328_20_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram444_run0.bind (run row30328Orientation.signs 1 0x3276))).map Grid.toRows)
private def box30328_20_gram444_run32 : Option (Grid 12) := box30328_20_gram444_run32Rows.map Grid.ofRows
private theorem box30328_20_gram444_run32_eq : (box30328_20_gram444_run0.bind (run row30328Orientation.signs 1 0x3276)) = box30328_20_gram444_run32 := by decide +kernel

private theorem box30328_20_gram444_run : box30328_20_gram443_left.bind (run row30328Orientation.signs 33 0x327676b572b56385b26565838653637265b05320b210321063b853b7b073b3a0317086506572a3723172a0726072b052b27131207210b0a771a5a17272a032707120) = box30328_20_gram444_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x327676b572b56385b26565838653637265b05320b210321063b853b7b073b3a0317086506572a3723172a0726072b052b27131207210b0a771a5a17272a032707120 box30328_20_gram444_run0_eq (box30328_20_gram444_run32_eq)

def box30328_20_gram444 : Tree 12 := .close 33 0x327676b572b56385b26565838653637265b05320b210321063b853b7b073b3a0317086506572a3723172a0726072b052b27131207210b0a771a5a17272a032707120
private theorem box30328_20_gram444_checked : box30328_20_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram443_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram444_run (by decide +kernel)

private def box30328_20_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram443_right.bind (run row30328Orientation.signs 32 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320321063b853b782b680b6b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230))).map Grid.toRows)
private def box30328_20_gram445_run0 : Option (Grid 12) := box30328_20_gram445_run0Rows.map Grid.ofRows
private theorem box30328_20_gram445_run0_eq : (box30328_20_gram443_right.bind (run row30328Orientation.signs 32 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320321063b853b782b680b6b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230)) = box30328_20_gram445_run0 := by decide +kernel

private def box30328_20_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram445_run0.bind (run row30328Orientation.signs 17 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320))).map Grid.toRows)
private def box30328_20_gram445_run32 : Option (Grid 12) := box30328_20_gram445_run32Rows.map Grid.ofRows
private theorem box30328_20_gram445_run32_eq : (box30328_20_gram445_run0.bind (run row30328Orientation.signs 17 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320)) = box30328_20_gram445_run32 := by decide +kernel

private theorem box30328_20_gram445_run : box30328_20_gram443_right.bind (run row30328Orientation.signs 49 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320321063b853b782b680b6b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230) = box30328_20_gram445_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320321063b853b782b680b6b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230 box30328_20_gram445_run0_eq (box30328_20_gram445_run32_eq)

def box30328_20_gram445 : Tree 12 := .close 49 0x321032a77286827676b58765658386538253a3726372873265b03150873082305320321063b853b782b680b6b07331726072b052b271b3a072a032a0865071a56572a372a172a0726072b05272a071203120b210b2a7b0a5a0738073a07232707230
private theorem box30328_20_gram445_checked : box30328_20_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram443_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram445_run (by decide +kernel)

def box30328_20_gram443 : Tree 12 := .split 4 0x72a0a0b5b0522150 0 7 (127490167093844) box30328_20_gram444 box30328_20_gram445
private theorem box30328_20_gram443_checked : box30328_20_gram443.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram442_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram443_run box30328_20_gram443_left_eq box30328_20_gram443_right_eq box30328_20_gram444_checked box30328_20_gram445_checked

private def box30328_20_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram442_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150))).map Grid.toRows)
private def box30328_20_gram446_run0 : Option (Grid 12) := box30328_20_gram446_run0Rows.map Grid.ofRows
private theorem box30328_20_gram446_run0_eq : (box30328_20_gram442_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150)) = box30328_20_gram446_run0 := by decide +kernel

private theorem box30328_20_gram446_run : box30328_20_gram442_right.bind (run row30328Orientation.signs 5 0x72a03120a0b5b0522150) = box30328_20_gram446_run0 :=
  box30328_20_gram446_run0_eq

private def box30328_20_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram446_run0 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram446_left : Option (Grid 12) := box30328_20_gram446_leftRows.map Grid.ofRows
private theorem box30328_20_gram446_left_eq : splitChild? row30328Orientation.signs box30328_20_gram446_run0 0 0 0 7 (127490167093844) false = box30328_20_gram446_left := by decide +kernel

private def box30328_20_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram446_run0 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram446_right : Option (Grid 12) := box30328_20_gram446_rightRows.map Grid.ofRows
private theorem box30328_20_gram446_right_eq : splitChild? row30328Orientation.signs box30328_20_gram446_run0 0 0 0 7 (127490167093844) true = box30328_20_gram446_right := by decide +kernel

private def box30328_20_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram446_left.bind (run row30328Orientation.signs 32 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572a372637260725310321053b7a051b3a072a031708230321071a5b073a372a1723172a072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_20_gram447_run0 : Option (Grid 12) := box30328_20_gram447_run0Rows.map Grid.ofRows
private theorem box30328_20_gram447_run0_eq : (box30328_20_gram446_left.bind (run row30328Orientation.signs 32 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572a372637260725310321053b7a051b3a072a031708230321071a5b073a372a1723172a072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120)) = box30328_20_gram447_run0 := by decide +kernel

private def box30328_20_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram447_run0.bind (run row30328Orientation.signs 24 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572))).map Grid.toRows)
private def box30328_20_gram447_run32 : Option (Grid 12) := box30328_20_gram447_run32Rows.map Grid.ofRows
private theorem box30328_20_gram447_run32_eq : (box30328_20_gram447_run0.bind (run row30328Orientation.signs 24 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572)) = box30328_20_gram447_run32 := by decide +kernel

private theorem box30328_20_gram447_run : box30328_20_gram446_left.bind (run row30328Orientation.signs 56 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572a372637260725310321053b7a051b3a072a031708230321071a5b073a372a1723172a072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120) = box30328_20_gram447_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572a372637260725310321053b7a051b3a072a031708230321071a5b073a372a1723172a072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120 box30328_20_gram447_run0_eq (box30328_20_gram447_run32_eq)

def box30328_20_gram447 : Tree 12 := .close 56 0x7683867263728762873286a072a082b687a3b273a853a253a372a07272a0865063b8a8b7867380738753a25382536572a372637260725310321053b7a051b3a072a031708230321071a5b073a372a1723172a072b052b271a051b3a072a032a0b3a771a5a372a172a07272a032707120
private theorem box30328_20_gram447_checked : box30328_20_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram446_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram447_run (by decide +kernel)

private def box30328_20_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram446_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031705310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a07232707230))).map Grid.toRows)
private def box30328_20_gram448_run0 : Option (Grid 12) := box30328_20_gram448_run0Rows.map Grid.ofRows
private theorem box30328_20_gram448_run0_eq : (box30328_20_gram446_right.bind (run row30328Orientation.signs 32 0x6532321063b865838653637265b031705310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a07232707230)) = box30328_20_gram448_run0 := by decide +kernel

private def box30328_20_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram448_run0.bind (run row30328Orientation.signs 8 0x6532321063b865838653637265b03170))).map Grid.toRows)
private def box30328_20_gram448_run32 : Option (Grid 12) := box30328_20_gram448_run32Rows.map Grid.ofRows
private theorem box30328_20_gram448_run32_eq : (box30328_20_gram448_run0.bind (run row30328Orientation.signs 8 0x6532321063b865838653637265b03170)) = box30328_20_gram448_run32 := by decide +kernel

private theorem box30328_20_gram448_run : box30328_20_gram446_right.bind (run row30328Orientation.signs 40 0x6532321063b865838653637265b031705310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a07232707230) = box30328_20_gram448_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6532321063b865838653637265b031705310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a07232707230 box30328_20_gram448_run0_eq (box30328_20_gram448_run32_eq)

def box30328_20_gram448 : Tree 12 := .close 40 0x6532321063b865838653637265b031705310321063b853b7b0733172b052605265a0b3a0b2a072a032a0865071a56572a372a172a072b0526052b2a072a0a1207120b0a5a07380736572a07232707230
private theorem box30328_20_gram448_checked : box30328_20_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram446_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram448_run (by decide +kernel)

def box30328_20_gram446 : Tree 12 := .split 5 0x72a03120a0b5b0522150 0 7 (127490167093844) box30328_20_gram447 box30328_20_gram448
private theorem box30328_20_gram446_checked : box30328_20_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram442_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram446_run box30328_20_gram446_left_eq box30328_20_gram446_right_eq box30328_20_gram447_checked box30328_20_gram448_checked

def box30328_20_gram442 : Tree 12 := .split 4 0x71a5a1b5b2a5ba75 0 5 (127490167093844) box30328_20_gram443 box30328_20_gram446
private theorem box30328_20_gram442_checked : box30328_20_gram442.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram441_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram442_run box30328_20_gram442_left_eq box30328_20_gram442_right_eq box30328_20_gram443_checked box30328_20_gram446_checked

private def box30328_20_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram441_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75))).map Grid.toRows)
private def box30328_20_gram449_run0 : Option (Grid 12) := box30328_20_gram449_run0Rows.map Grid.ofRows
private theorem box30328_20_gram449_run0_eq : (box30328_20_gram441_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75)) = box30328_20_gram449_run0 := by decide +kernel

private theorem box30328_20_gram449_run : box30328_20_gram441_right.bind (run row30328Orientation.signs 5 0x807365a7b3a787b5ba75) = box30328_20_gram449_run0 :=
  box30328_20_gram449_run0_eq

private def box30328_20_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram449_run0 0 0 0 5 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram449_left : Option (Grid 12) := box30328_20_gram449_leftRows.map Grid.ofRows
private theorem box30328_20_gram449_left_eq : splitChild? row30328Orientation.signs box30328_20_gram449_run0 0 0 0 5 (127490167093844) false = box30328_20_gram449_left := by decide +kernel

private def box30328_20_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram449_run0 0 0 0 5 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram449_right : Option (Grid 12) := box30328_20_gram449_rightRows.map Grid.ofRows
private theorem box30328_20_gram449_right_eq : splitChild? row30328Orientation.signs box30328_20_gram449_run0 0 0 0 5 (127490167093844) true = box30328_20_gram449_right := by decide +kernel

private def box30328_20_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram449_left.bind (run row30328Orientation.signs 32 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5a175a37263728650713053107210321031b7b3a5b1a571a5a1756572a37253107210321053a771a5a3723172607232707210a1b7b1a571a5a1b7712031202150))).map Grid.toRows)
private def box30328_20_gram450_run0 : Option (Grid 12) := box30328_20_gram450_run0Rows.map Grid.ofRows
private theorem box30328_20_gram450_run0_eq : (box30328_20_gram449_left.bind (run row30328Orientation.signs 32 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5a175a37263728650713053107210321031b7b3a5b1a571a5a1756572a37253107210321053a771a5a3723172607232707210a1b7b1a571a5a1b7712031202150)) = box30328_20_gram450_run0 := by decide +kernel

private def box30328_20_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram450_run0.bind (run row30328Orientation.signs 14 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5))).map Grid.toRows)
private def box30328_20_gram450_run32 : Option (Grid 12) := box30328_20_gram450_run32Rows.map Grid.ofRows
private theorem box30328_20_gram450_run32_eq : (box30328_20_gram450_run0.bind (run row30328Orientation.signs 14 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5)) = box30328_20_gram450_run32 := by decide +kernel

private theorem box30328_20_gram450_run : box30328_20_gram449_left.bind (run row30328Orientation.signs 46 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5a175a37263728650713053107210321031b7b3a5b1a571a5a1756572a37253107210321053a771a5a3723172607232707210a1b7b1a571a5a1b7712031202150) = box30328_20_gram450_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5a175a37263728650713053107210321031b7b3a5b1a571a5a1756572a37253107210321053a771a5a3723172607232707210a1b7b1a571a5a1b7712031202150 box30328_20_gram450_run0_eq (box30328_20_gram450_run32_eq)

def box30328_20_gram450 : Tree 12 := .close 46 0x65838653637265327251715071305320321063b853b731b7b3a5b1a5a175a37263728650713053107210321031b7b3a5b1a571a5a1756572a37253107210321053a771a5a3723172607232707210a1b7b1a571a5a1b7712031202150
private theorem box30328_20_gram450_checked : box30328_20_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram449_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram450_run (by decide +kernel)

private def box30328_20_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram449_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150))).map Grid.toRows)
private def box30328_20_gram451_run0 : Option (Grid 12) := box30328_20_gram451_run0Rows.map Grid.ofRows
private theorem box30328_20_gram451_run0_eq : (box30328_20_gram449_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150)) = box30328_20_gram451_run0 := by decide +kernel

private theorem box30328_20_gram451_run : box30328_20_gram449_right.bind (run row30328Orientation.signs 8 0x71a5a1b772a071203120a0b5b0522150) = box30328_20_gram451_run0 :=
  box30328_20_gram451_run0_eq

private def box30328_20_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram451_run0 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram451_left : Option (Grid 12) := box30328_20_gram451_leftRows.map Grid.ofRows
private theorem box30328_20_gram451_left_eq : splitChild? row30328Orientation.signs box30328_20_gram451_run0 0 0 0 7 (127490167093844) false = box30328_20_gram451_left := by decide +kernel

private def box30328_20_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram451_run0 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram451_right : Option (Grid 12) := box30328_20_gram451_rightRows.map Grid.ofRows
private theorem box30328_20_gram451_right_eq : splitChild? row30328Orientation.signs box30328_20_gram451_run0 0 0 0 7 (127490167093844) true = box30328_20_gram451_right := by decide +kernel

private def box30328_20_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram451_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073807386536572637272a0b3105310321063b8a0b753a7a2b5867587656572a37231726072b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_20_gram452_run0 : Option (Grid 12) := box30328_20_gram452_run0Rows.map Grid.ofRows
private theorem box30328_20_gram452_run0_eq : (box30328_20_gram451_left.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073807386536572637272a0b3105310321063b8a0b753a7a2b5867587656572a37231726072b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120)) = box30328_20_gram452_run0 := by decide +kernel

private def box30328_20_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram452_run0.bind (run row30328Orientation.signs 10 0x763063b860b880b6b3a5b0738073865365726372))).map Grid.toRows)
private def box30328_20_gram452_run32 : Option (Grid 12) := box30328_20_gram452_run32Rows.map Grid.ofRows
private theorem box30328_20_gram452_run32_eq : (box30328_20_gram452_run0.bind (run row30328Orientation.signs 10 0x763063b860b880b6b3a5b0738073865365726372)) = box30328_20_gram452_run32 := by decide +kernel

private theorem box30328_20_gram452_run : box30328_20_gram451_left.bind (run row30328Orientation.signs 42 0x763063b860b880b6b3a5b073807386536572637272a0b3105310321063b8a0b753a7a2b5867587656572a37231726072b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120) = box30328_20_gram452_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x763063b860b880b6b3a5b073807386536572637272a0b3105310321063b8a0b753a7a2b5867587656572a37231726072b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120 box30328_20_gram452_run0_eq (box30328_20_gram452_run32_eq)

def box30328_20_gram452 : Tree 12 := .close 42 0x763063b860b880b6b3a5b073807386536572637272a0b3105310321063b8a0b753a7a2b5867587656572a37231726072b052a051b3a03270b2107210b0a7b1a571a5a175a372a172a072b052b27172a032707120
private theorem box30328_20_gram452_checked : box30328_20_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram451_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram452_run (by decide +kernel)

private def box30328_20_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram451_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7b3a5b1a571a5a1756572a372a172a072607272a086505320a1207120a0738073a072607232707230))).map Grid.toRows)
private def box30328_20_gram453_run0 : Option (Grid 12) := box30328_20_gram453_run0Rows.map Grid.ofRows
private theorem box30328_20_gram453_run0_eq : (box30328_20_gram451_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7b3a5b1a571a5a1756572a372a172a072607272a086505320a1207120a0738073a072607232707230)) = box30328_20_gram453_run0 := by decide +kernel

private def box30328_20_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram453_run0.bind (run row30328Orientation.signs 3 0x763063b8b3a5))).map Grid.toRows)
private def box30328_20_gram453_run32 : Option (Grid 12) := box30328_20_gram453_run32Rows.map Grid.ofRows
private theorem box30328_20_gram453_run32_eq : (box30328_20_gram453_run0.bind (run row30328Orientation.signs 3 0x763063b8b3a5)) = box30328_20_gram453_run32 := by decide +kernel

private theorem box30328_20_gram453_run : box30328_20_gram451_right.bind (run row30328Orientation.signs 35 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7b3a5b1a571a5a1756572a372a172a072607272a086505320a1207120a0738073a072607232707230) = box30328_20_gram453_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7b3a5b1a571a5a1756572a372a172a072607272a086505320a1207120a0738073a072607232707230 box30328_20_gram453_run0_eq (box30328_20_gram453_run32_eq)

def box30328_20_gram453 : Tree 12 := .close 35 0x763063b8b3a586536572a3726372607272a032a08650531063b831b753a7b3a5b1a571a5a1756572a372a172a072607272a086505320a1207120a0738073a072607232707230
private theorem box30328_20_gram453_checked : box30328_20_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram451_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram453_run (by decide +kernel)

def box30328_20_gram451 : Tree 12 := .split 8 0x71a5a1b772a071203120a0b5b0522150 0 7 (127490167093844) box30328_20_gram452 box30328_20_gram453
private theorem box30328_20_gram451_checked : box30328_20_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram449_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram451_run box30328_20_gram451_left_eq box30328_20_gram451_right_eq box30328_20_gram452_checked box30328_20_gram453_checked

def box30328_20_gram449 : Tree 12 := .split 5 0x807365a7b3a787b5ba75 0 5 (127490167093844) box30328_20_gram450 box30328_20_gram451
private theorem box30328_20_gram449_checked : box30328_20_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram441_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram449_run box30328_20_gram449_left_eq box30328_20_gram449_right_eq box30328_20_gram450_checked box30328_20_gram451_checked

def box30328_20_gram441 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram442 box30328_20_gram449
private theorem box30328_20_gram441_checked : box30328_20_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram440_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram441_run box30328_20_gram441_left_eq box30328_20_gram441_right_eq box30328_20_gram442_checked box30328_20_gram449_checked

private def box30328_20_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram440_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a03270a0738073a0727230))).map Grid.toRows)
private def box30328_20_gram454_run0 : Option (Grid 12) := box30328_20_gram454_run0Rows.map Grid.ofRows
private theorem box30328_20_gram454_run0_eq : (box30328_20_gram440_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a03270a0738073a0727230)) = box30328_20_gram454_run0 := by decide +kernel

private theorem box30328_20_gram454_run : box30328_20_gram440_right.bind (run row30328Orientation.signs 10 0xa07272a06372a07272a03270a0738073a0727230) = box30328_20_gram454_run0 :=
  box30328_20_gram454_run0_eq

private def box30328_20_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram454_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram454_left : Option (Grid 12) := box30328_20_gram454_leftRows.map Grid.ofRows
private theorem box30328_20_gram454_left_eq : splitChild? row30328Orientation.signs box30328_20_gram454_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram454_left := by decide +kernel

private def box30328_20_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram454_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram454_right : Option (Grid 12) := box30328_20_gram454_rightRows.map Grid.ofRows
private theorem box30328_20_gram454_right_eq : splitChild? row30328Orientation.signs box30328_20_gram454_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram454_right := by decide +kernel

private def box30328_20_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram454_left.bind (run row30328Orientation.signs 32 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a03270865063b8a0b56572a372b0526052b3a0b2a072a08650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0))).map Grid.toRows)
private def box30328_20_gram455_run0 : Option (Grid 12) := box30328_20_gram455_run0Rows.map Grid.ofRows
private theorem box30328_20_gram455_run0_eq : (box30328_20_gram454_left.bind (run row30328Orientation.signs 32 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a03270865063b8a0b56572a372b0526052b3a0b2a072a08650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0)) = box30328_20_gram455_run0 := by decide +kernel

private def box30328_20_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram455_run0.bind (run row30328Orientation.signs 23 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372))).map Grid.toRows)
private def box30328_20_gram455_run32 : Option (Grid 12) := box30328_20_gram455_run32Rows.map Grid.ofRows
private theorem box30328_20_gram455_run32_eq : (box30328_20_gram455_run0.bind (run row30328Orientation.signs 23 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372)) = box30328_20_gram455_run32 := by decide +kernel

private theorem box30328_20_gram455_run : box30328_20_gram454_left.bind (run row30328Orientation.signs 55 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a03270865063b8a0b56572a372b0526052b3a0b2a072a08650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0) = box30328_20_gram455_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a03270865063b8a0b56572a372b0526052b3a0b2a072a08650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0 box30328_20_gram455_run0_eq (box30328_20_gram455_run32_eq)

def box30328_20_gram455 : Tree 12 := .close 55 0x65206587876560738763637087307630652063b880b660738653b3a0637086506520532063b853b7a0b56073a372b0526052b3a0b2a072a03270865063b8a0b56572a372b0526052b3a0b2a072a08650a0b56572a372b052605272a03270b210b2a7b0a7b0a5ba756572a07272a0
private theorem box30328_20_gram455_checked : box30328_20_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram454_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram455_run (by decide +kernel)

private def box30328_20_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram454_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765873065206073805263b882b6b3a08650825082308073a072b052605272a065a7b3a7b2a7b0a7b2a687b5ba75a6726572a372a07272a03270))).map Grid.toRows)
private def box30328_20_gram456_run0 : Option (Grid 12) := box30328_20_gram456_run0Rows.map Grid.ofRows
private theorem box30328_20_gram456_run0_eq : (box30328_20_gram454_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765873065206073805263b882b6b3a08650825082308073a072b052605272a065a7b3a7b2a7b0a7b2a687b5ba75a6726572a372a07272a03270)) = box30328_20_gram456_run0 := by decide +kernel

private def box30328_20_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram456_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_20_gram456_run32 : Option (Grid 12) := box30328_20_gram456_run32Rows.map Grid.ofRows
private theorem box30328_20_gram456_run32_eq : (box30328_20_gram456_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_20_gram456_run32 := by decide +kernel

private theorem box30328_20_gram456_run : box30328_20_gram454_right.bind (run row30328Orientation.signs 33 0x763063b8b38786758765873065206073805263b882b6b3a08650825082308073a072b052605272a065a7b3a7b2a7b0a7b2a687b5ba75a6726572a372a07272a03270) = box30328_20_gram456_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b8b38786758765873065206073805263b882b6b3a08650825082308073a072b052605272a065a7b3a7b2a7b0a7b2a687b5ba75a6726572a372a07272a03270 box30328_20_gram456_run0_eq (box30328_20_gram456_run32_eq)

def box30328_20_gram456 : Tree 12 := .close 33 0x763063b8b38786758765873065206073805263b882b6b3a08650825082308073a072b052605272a065a7b3a7b2a7b0a7b2a687b5ba75a6726572a372a07272a03270
private theorem box30328_20_gram456_checked : box30328_20_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram456_run (by decide +kernel)

def box30328_20_gram454 : Tree 12 := .split 10 0xa07272a06372a07272a03270a0738073a0727230 5 7 (-144259190227577) box30328_20_gram455 box30328_20_gram456
private theorem box30328_20_gram454_checked : box30328_20_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram440_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram454_run box30328_20_gram454_left_eq box30328_20_gram454_right_eq box30328_20_gram455_checked box30328_20_gram456_checked

def box30328_20_gram440 : Tree 12 := .split 1 0x2150 0 7 (138943994674910) box30328_20_gram441 box30328_20_gram454
theorem box30328_20_gram440_checked : box30328_20_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram439_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram440_run box30328_20_gram440_left_eq box30328_20_gram440_right_eq box30328_20_gram441_checked box30328_20_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
