module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram55_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_13_gram56_run0 : Option (Grid 12) := box8141_13_gram56_run0Rows.map Grid.ofRows
private theorem box8141_13_gram56_run0_eq : (box8141_13_gram55_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_13_gram56_run0 := by decide +kernel

private theorem box8141_13_gram56_run : box8141_13_gram55_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_13_gram56_run0 :=
  box8141_13_gram56_run0_eq

private def box8141_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram56_run0 0 0 1 7 (39635725724662) false).map Grid.toRows)
private def box8141_13_gram56_left : Option (Grid 12) := box8141_13_gram56_leftRows.map Grid.ofRows
private theorem box8141_13_gram56_left_eq : splitChild? row8141Orientation.signs box8141_13_gram56_run0 0 0 1 7 (39635725724662) false = box8141_13_gram56_left := by decide +kernel

private def box8141_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram56_run0 0 0 1 7 (39635725724662) true).map Grid.toRows)
private def box8141_13_gram56_right : Option (Grid 12) := box8141_13_gram56_rightRows.map Grid.ofRows
private theorem box8141_13_gram56_right_eq : splitChild? row8141Orientation.signs box8141_13_gram56_run0 0 0 1 7 (39635725724662) true = box8141_13_gram56_right := by decide +kernel

private def box8141_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram56_left.bind (run row8141Orientation.signs 20 0x97b67691967176b996b76194967176b996b76194967176b996b77691967196b7617496b176b1b197))).map Grid.toRows)
private def box8141_13_gram57_run0 : Option (Grid 12) := box8141_13_gram57_run0Rows.map Grid.ofRows
private theorem box8141_13_gram57_run0_eq : (box8141_13_gram56_left.bind (run row8141Orientation.signs 20 0x97b67691967176b996b76194967176b996b76194967176b996b77691967196b7617496b176b1b197)) = box8141_13_gram57_run0 := by decide +kernel

private theorem box8141_13_gram57_run : box8141_13_gram56_left.bind (run row8141Orientation.signs 20 0x97b67691967176b996b76194967176b996b76194967176b996b77691967196b7617496b176b1b197) = box8141_13_gram57_run0 :=
  box8141_13_gram57_run0_eq

def box8141_13_gram57 : Tree 12 := .close 20 0x97b67691967176b996b76194967176b996b76194967176b996b77691967196b7617496b176b1b197
private theorem box8141_13_gram57_checked : box8141_13_gram57.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram57_run (by decide +kernel)

private def box8141_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram56_right.bind (run row8141Orientation.signs 6 0x6370607196b776b1b1977031))).map Grid.toRows)
private def box8141_13_gram58_run0 : Option (Grid 12) := box8141_13_gram58_run0Rows.map Grid.ofRows
private theorem box8141_13_gram58_run0_eq : (box8141_13_gram56_right.bind (run row8141Orientation.signs 6 0x6370607196b776b1b1977031)) = box8141_13_gram58_run0 := by decide +kernel

private theorem box8141_13_gram58_run : box8141_13_gram56_right.bind (run row8141Orientation.signs 6 0x6370607196b776b1b1977031) = box8141_13_gram58_run0 :=
  box8141_13_gram58_run0_eq

private def box8141_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram58_run0 0 0 1 9 (133442757744844) false).map Grid.toRows)
private def box8141_13_gram58_left : Option (Grid 12) := box8141_13_gram58_leftRows.map Grid.ofRows
private theorem box8141_13_gram58_left_eq : splitChild? row8141Orientation.signs box8141_13_gram58_run0 0 0 1 9 (133442757744844) false = box8141_13_gram58_left := by decide +kernel

private def box8141_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram58_run0 0 0 1 9 (133442757744844) true).map Grid.toRows)
private def box8141_13_gram58_right : Option (Grid 12) := box8141_13_gram58_rightRows.map Grid.ofRows
private theorem box8141_13_gram58_right_eq : splitChild? row8141Orientation.signs box8141_13_gram58_run0 0 0 1 9 (133442757744844) true = box8141_13_gram58_right := by decide +kernel

private def box8141_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram58_left.bind (run row8141Orientation.signs 32 0x72a5a29592636371724076b975b9a9b874a8b598759896b7a29772b6b896b2a592a5a285619498648764967176b9a9b896b7827661949864876496717240324076b996b7637476b196714371407176b9b19796747491))).map Grid.toRows)
private def box8141_13_gram59_run0 : Option (Grid 12) := box8141_13_gram59_run0Rows.map Grid.ofRows
private theorem box8141_13_gram59_run0_eq : (box8141_13_gram58_left.bind (run row8141Orientation.signs 32 0x72a5a29592636371724076b975b9a9b874a8b598759896b7a29772b6b896b2a592a5a285619498648764967176b9a9b896b7827661949864876496717240324076b996b7637476b196714371407176b9b19796747491)) = box8141_13_gram59_run0 := by decide +kernel

private def box8141_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram59_run0.bind (run row8141Orientation.signs 11 0x72a5a29592636371724076b975b9a9b874a8b5987598))).map Grid.toRows)
private def box8141_13_gram59_run32 : Option (Grid 12) := box8141_13_gram59_run32Rows.map Grid.ofRows
private theorem box8141_13_gram59_run32_eq : (box8141_13_gram59_run0.bind (run row8141Orientation.signs 11 0x72a5a29592636371724076b975b9a9b874a8b5987598)) = box8141_13_gram59_run32 := by decide +kernel

private theorem box8141_13_gram59_run : box8141_13_gram58_left.bind (run row8141Orientation.signs 43 0x72a5a29592636371724076b975b9a9b874a8b598759896b7a29772b6b896b2a592a5a285619498648764967176b9a9b896b7827661949864876496717240324076b996b7637476b196714371407176b9b19796747491) = box8141_13_gram59_run32 :=
  run_from_eq row8141Orientation.signs 32 11 0x72a5a29592636371724076b975b9a9b874a8b598759896b7a29772b6b896b2a592a5a285619498648764967176b9a9b896b7827661949864876496717240324076b996b7637476b196714371407176b9b19796747491 box8141_13_gram59_run0_eq (box8141_13_gram59_run32_eq)

def box8141_13_gram59 : Tree 12 := .close 43 0x72a5a29592636371724076b975b9a9b874a8b598759896b7a29772b6b896b2a592a5a285619498648764967176b9a9b896b7827661949864876496717240324076b996b7637476b196714371407176b9b19796747491
private theorem box8141_13_gram59_checked : box8141_13_gram59.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram59_run (by decide +kernel)

private def box8141_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram58_right.bind (run row8141Orientation.signs 26 0x96b796b176b151b9b197b194b471b194b49696b776b1b194b49696b776b1b194b496904196b776b14071b198b197967481747491))).map Grid.toRows)
private def box8141_13_gram60_run0 : Option (Grid 12) := box8141_13_gram60_run0Rows.map Grid.ofRows
private theorem box8141_13_gram60_run0_eq : (box8141_13_gram58_right.bind (run row8141Orientation.signs 26 0x96b796b176b151b9b197b194b471b194b49696b776b1b194b49696b776b1b194b496904196b776b14071b198b197967481747491)) = box8141_13_gram60_run0 := by decide +kernel

private theorem box8141_13_gram60_run : box8141_13_gram58_right.bind (run row8141Orientation.signs 26 0x96b796b176b151b9b197b194b471b194b49696b776b1b194b49696b776b1b194b496904196b776b14071b198b197967481747491) = box8141_13_gram60_run0 :=
  box8141_13_gram60_run0_eq

private def box8141_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram60_run0 0 0 1 7 (45612442535829) false).map Grid.toRows)
private def box8141_13_gram60_left : Option (Grid 12) := box8141_13_gram60_leftRows.map Grid.ofRows
private theorem box8141_13_gram60_left_eq : splitChild? row8141Orientation.signs box8141_13_gram60_run0 0 0 1 7 (45612442535829) false = box8141_13_gram60_left := by decide +kernel

private def box8141_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram60_run0 0 0 1 7 (45612442535829) true).map Grid.toRows)
private def box8141_13_gram60_right : Option (Grid 12) := box8141_13_gram60_rightRows.map Grid.ofRows
private theorem box8141_13_gram60_right_eq : splitChild? row8141Orientation.signs box8141_13_gram60_run0 0 0 1 7 (45612442535829) true = box8141_13_gram60_right := by decide +kernel

private def box8141_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram60_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba7196716371a27172403240213076b9a1b874a896b7a195a18461748764816476b140713240a9b85198b197819661946374986474919671437140717031))).map Grid.toRows)
private def box8141_13_gram61_run0 : Option (Grid 12) := box8141_13_gram61_run0Rows.map Grid.ofRows
private theorem box8141_13_gram61_run0_eq : (box8141_13_gram60_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959263ba7196716371a27172403240213076b9a1b874a896b7a195a18461748764816476b140713240a9b85198b197819661946374986474919671437140717031)) = box8141_13_gram61_run0 := by decide +kernel

private def box8141_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram61_run0.bind (run row8141Orientation.signs 3 0x72b6b2a5a295))).map Grid.toRows)
private def box8141_13_gram61_run32 : Option (Grid 12) := box8141_13_gram61_run32Rows.map Grid.ofRows
private theorem box8141_13_gram61_run32_eq : (box8141_13_gram61_run0.bind (run row8141Orientation.signs 3 0x72b6b2a5a295)) = box8141_13_gram61_run32 := by decide +kernel

private theorem box8141_13_gram61_run : box8141_13_gram60_left.bind (run row8141Orientation.signs 35 0x72b6b2a5a2959263ba7196716371a27172403240213076b9a1b874a896b7a195a18461748764816476b140713240a9b85198b197819661946374986474919671437140717031) = box8141_13_gram61_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x72b6b2a5a2959263ba7196716371a27172403240213076b9a1b874a896b7a195a18461748764816476b140713240a9b85198b197819661946374986474919671437140717031 box8141_13_gram61_run0_eq (box8141_13_gram61_run32_eq)

def box8141_13_gram61 : Tree 12 := .close 35 0x72b6b2a5a2959263ba7196716371a27172403240213076b9a1b874a896b7a195a18461748764816476b140713240a9b85198b197819661946374986474919671437140717031
private theorem box8141_13_gram61_checked : box8141_13_gram61.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram61_run (by decide +kernel)

private def box8141_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram60_right.bind (run row8141Orientation.signs 32 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a184986481648062506296718071607187b9519896b7819682b5b2a5a2856194617498648164a073806276b1967196b782b6b276617496b176b1907140717240b1976194a374617476b1749140717031))).map Grid.toRows)
private def box8141_13_gram62_run0 : Option (Grid 12) := box8141_13_gram62_run0Rows.map Grid.ofRows
private theorem box8141_13_gram62_run0_eq : (box8141_13_gram60_right.bind (run row8141Orientation.signs 32 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a184986481648062506296718071607187b9519896b7819682b5b2a5a2856194617498648164a073806276b1967196b782b6b276617496b176b1907140717240b1976194a374617476b1749140717031)) = box8141_13_gram62_run0 := by decide +kernel

private def box8141_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram62_run0.bind (run row8141Orientation.signs 31 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a1849864816480625062967180716071))).map Grid.toRows)
private def box8141_13_gram62_run32 : Option (Grid 12) := box8141_13_gram62_run32Rows.map Grid.ofRows
private theorem box8141_13_gram62_run32_eq : (box8141_13_gram62_run0.bind (run row8141Orientation.signs 31 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a1849864816480625062967180716071)) = box8141_13_gram62_run32 := by decide +kernel

private theorem box8141_13_gram62_run : box8141_13_gram60_right.bind (run row8141Orientation.signs 63 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a184986481648062506296718071607187b9519896b7819682b5b2a5a2856194617498648164a073806276b1967196b782b6b276617496b176b1907140717240b1976194a374617476b1749140717031) = box8141_13_gram62_run32 :=
  run_from_eq row8141Orientation.signs 32 31 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a184986481648062506296718071607187b9519896b7819682b5b2a5a2856194617498648164a073806276b1967196b782b6b276617496b176b1907140717240b1976194a374617476b1749140717031 box8141_13_gram62_run0_eq (box8141_13_gram62_run32_eq)

def box8141_13_gram62 : Tree 12 := .close 63 0xa184a174a480a4708170874074a880a7a052a271a071807140712170724087b9a1b874a8509872b6a1b5b2a5a285a184986481648062506296718071607187b9519896b7819682b5b2a5a2856194617498648164a073806276b1967196b782b6b276617496b176b1907140717240b1976194a374617476b1749140717031
private theorem box8141_13_gram62_checked : box8141_13_gram62.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram62_run (by decide +kernel)

def box8141_13_gram60 : Tree 12 := .split 26 0x96b796b176b151b9b197b194b471b194b49696b776b1b194b49696b776b1b194b496904196b776b14071b198b197967481747491 1 7 (45612442535829) box8141_13_gram61 box8141_13_gram62
private theorem box8141_13_gram60_checked : box8141_13_gram60.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram60_run box8141_13_gram60_left_eq box8141_13_gram60_right_eq box8141_13_gram61_checked box8141_13_gram62_checked

def box8141_13_gram58 : Tree 12 := .split 6 0x6370607196b776b1b1977031 1 9 (133442757744844) box8141_13_gram59 box8141_13_gram60
private theorem box8141_13_gram58_checked : box8141_13_gram58.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram58_run box8141_13_gram58_left_eq box8141_13_gram58_right_eq box8141_13_gram59_checked box8141_13_gram60_checked

def box8141_13_gram56 : Tree 12 := .split 1 0xb194 1 7 (39635725724662) box8141_13_gram57 box8141_13_gram58
theorem box8141_13_gram56_checked : box8141_13_gram56.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram56_run box8141_13_gram56_left_eq box8141_13_gram56_right_eq box8141_13_gram57_checked box8141_13_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
