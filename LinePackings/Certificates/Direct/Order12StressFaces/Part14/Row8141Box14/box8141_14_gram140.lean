module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box14.Bounds

/-! # Gram checks for row 8141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram104_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197))).map Grid.toRows)
private def box8141_14_gram140_run0 : Option (Grid 12) := box8141_14_gram140_run0Rows.map Grid.ofRows
private theorem box8141_14_gram140_run0_eq : (box8141_14_gram104_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197)) = box8141_14_gram140_run0 := by decide +kernel

private theorem box8141_14_gram140_run : box8141_14_gram104_right.bind (run row8141Orientation.signs 4 0xb062607176b1b197) = box8141_14_gram140_run0 :=
  box8141_14_gram140_run0_eq

private def box8141_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram140_run0 0 0 1 7 (63756637214737) false).map Grid.toRows)
private def box8141_14_gram140_left : Option (Grid 12) := box8141_14_gram140_leftRows.map Grid.ofRows
private theorem box8141_14_gram140_left_eq : splitChild? row8141Orientation.signs box8141_14_gram140_run0 0 0 1 7 (63756637214737) false = box8141_14_gram140_left := by decide +kernel

private def box8141_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram140_run0 0 0 1 7 (63756637214737) true).map Grid.toRows)
private def box8141_14_gram140_right : Option (Grid 12) := box8141_14_gram140_rightRows.map Grid.ofRows
private theorem box8141_14_gram140_right_eq : splitChild? row8141Orientation.signs box8141_14_gram140_run0 0 0 1 7 (63756637214737) true = box8141_14_gram140_right := by decide +kernel

private def box8141_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram140_left.bind (run row8141Orientation.signs 5 0xb470b197b07140717031))).map Grid.toRows)
private def box8141_14_gram141_run0 : Option (Grid 12) := box8141_14_gram141_run0Rows.map Grid.ofRows
private theorem box8141_14_gram141_run0_eq : (box8141_14_gram140_left.bind (run row8141Orientation.signs 5 0xb470b197b07140717031)) = box8141_14_gram141_run0 := by decide +kernel

private theorem box8141_14_gram141_run : box8141_14_gram140_left.bind (run row8141Orientation.signs 5 0xb470b197b07140717031) = box8141_14_gram141_run0 :=
  box8141_14_gram141_run0_eq

private def box8141_14_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram141_run0 0 0 1 9 (153360216550787) false).map Grid.toRows)
private def box8141_14_gram141_left : Option (Grid 12) := box8141_14_gram141_leftRows.map Grid.ofRows
private theorem box8141_14_gram141_left_eq : splitChild? row8141Orientation.signs box8141_14_gram141_run0 0 0 1 9 (153360216550787) false = box8141_14_gram141_left := by decide +kernel

private def box8141_14_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram141_run0 0 0 1 9 (153360216550787) true).map Grid.toRows)
private def box8141_14_gram141_right : Option (Grid 12) := box8141_14_gram141_rightRows.map Grid.ofRows
private theorem box8141_14_gram141_right_eq : splitChild? row8141Orientation.signs box8141_14_gram141_run0 0 0 1 9 (153360216550787) true = box8141_14_gram141_right := by decide +kernel

private def box8141_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram141_left.bind (run row8141Orientation.signs 5 0x619496b776b1b1947491))).map Grid.toRows)
private def box8141_14_gram142_run0 : Option (Grid 12) := box8141_14_gram142_run0Rows.map Grid.ofRows
private theorem box8141_14_gram142_run0_eq : (box8141_14_gram141_left.bind (run row8141Orientation.signs 5 0x619496b776b1b1947491)) = box8141_14_gram142_run0 := by decide +kernel

private theorem box8141_14_gram142_run : box8141_14_gram141_left.bind (run row8141Orientation.signs 5 0x619496b776b1b1947491) = box8141_14_gram142_run0 :=
  box8141_14_gram142_run0_eq

private def box8141_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram142_run0 0 0 1 7 (57926924722066) false).map Grid.toRows)
private def box8141_14_gram142_left : Option (Grid 12) := box8141_14_gram142_leftRows.map Grid.ofRows
private theorem box8141_14_gram142_left_eq : splitChild? row8141Orientation.signs box8141_14_gram142_run0 0 0 1 7 (57926924722066) false = box8141_14_gram142_left := by decide +kernel

private def box8141_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_14_gram142_run0 0 0 1 7 (57926924722066) true).map Grid.toRows)
private def box8141_14_gram142_right : Option (Grid 12) := box8141_14_gram142_rightRows.map Grid.ofRows
private theorem box8141_14_gram142_right_eq : splitChild? row8141Orientation.signs box8141_14_gram142_run0 0 0 1 7 (57926924722066) true = box8141_14_gram142_right := by decide +kernel

private def box8141_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram142_left.bind (run row8141Orientation.signs 32 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a2715190217072403240a9b874a8a1b5729598648764924376b15091437140715190924051b874a8759896b790b7b19796748764506276b174919371b0719071607140717031))).map Grid.toRows)
private def box8141_14_gram143_run0 : Option (Grid 12) := box8141_14_gram143_run0Rows.map Grid.ofRows
private theorem box8141_14_gram143_run0_eq : (box8141_14_gram142_left.bind (run row8141Orientation.signs 32 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a2715190217072403240a9b874a8a1b5729598648764924376b15091437140715190924051b874a8759896b790b7b19796748764506276b174919371b0719071607140717031)) = box8141_14_gram143_run0 := by decide +kernel

private def box8141_14_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram143_run0.bind (run row8141Orientation.signs 20 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a27151902170))).map Grid.toRows)
private def box8141_14_gram143_run32 : Option (Grid 12) := box8141_14_gram143_run32Rows.map Grid.ofRows
private theorem box8141_14_gram143_run32_eq : (box8141_14_gram143_run0.bind (run row8141Orientation.signs 20 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a27151902170)) = box8141_14_gram143_run32 := by decide +kernel

private theorem box8141_14_gram143_run : box8141_14_gram142_left.bind (run row8141Orientation.signs 52 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a2715190217072403240a9b874a8a1b5729598648764924376b15091437140715190924051b874a8759896b790b7b19796748764506276b174919371b0719071607140717031) = box8141_14_gram143_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a2715190217072403240a9b874a8a1b5729598648764924376b15091437140715190924051b874a8759896b790b7b19796748764506276b174919371b0719071607140717031 box8141_14_gram143_run0_eq (box8141_14_gram143_run32_eq)

def box8141_14_gram143 : Tree 12 := .close 52 0xba52ba71a271b26121707210a1b8819772b621b6a1b5b2a5a2956174876492434371a2715190217072403240a9b874a8a1b5729598648764924376b15091437140715190924051b874a8759896b790b7b19796748764506276b174919371b0719071607140717031
private theorem box8141_14_gram143_checked : box8141_14_gram143.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box8141_14_gram143_run (by decide +kernel)

private def box8141_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram142_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram144_run0 : Option (Grid 12) := box8141_14_gram144_run0Rows.map Grid.ofRows
private theorem box8141_14_gram144_run0_eq : (box8141_14_gram142_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram144_run0 := by decide +kernel

private theorem box8141_14_gram144_run : box8141_14_gram142_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram144_run0 :=
  box8141_14_gram144_run0_eq

def box8141_14_gram144 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram144_checked : box8141_14_gram144.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram144_run (by decide +kernel)

def box8141_14_gram142 : Tree 12 := .split 5 0x619496b776b1b1947491 1 7 (57926924722066) box8141_14_gram143 box8141_14_gram144
private theorem box8141_14_gram142_checked : box8141_14_gram142.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram141_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram142_run box8141_14_gram142_left_eq box8141_14_gram142_right_eq box8141_14_gram143_checked box8141_14_gram144_checked

private def box8141_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram141_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram145_run0 : Option (Grid 12) := box8141_14_gram145_run0Rows.map Grid.ofRows
private theorem box8141_14_gram145_run0_eq : (box8141_14_gram141_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram145_run0 := by decide +kernel

private theorem box8141_14_gram145_run : box8141_14_gram141_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram145_run0 :=
  box8141_14_gram145_run0_eq

def box8141_14_gram145 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram145_checked : box8141_14_gram145.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram141_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram145_run (by decide +kernel)

def box8141_14_gram141 : Tree 12 := .split 5 0xb470b197b07140717031 1 9 (153360216550787) box8141_14_gram142 box8141_14_gram145
private theorem box8141_14_gram141_checked : box8141_14_gram141.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram140_left = true :=
  Tree.checkToFrom_split_eq box8141_14_gram141_run box8141_14_gram141_left_eq box8141_14_gram141_right_eq box8141_14_gram142_checked box8141_14_gram145_checked

private def box8141_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_14_gram140_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_14_gram146_run0 : Option (Grid 12) := box8141_14_gram146_run0Rows.map Grid.ofRows
private theorem box8141_14_gram146_run0_eq : (box8141_14_gram140_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_14_gram146_run0 := by decide +kernel

private theorem box8141_14_gram146_run : box8141_14_gram140_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_14_gram146_run0 :=
  box8141_14_gram146_run0_eq

def box8141_14_gram146 : Tree 12 := .close 1 0x9071
private theorem box8141_14_gram146_checked : box8141_14_gram146.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram140_right = true :=
  Tree.checkToFrom_close_eq box8141_14_gram146_run (by decide +kernel)

def box8141_14_gram140 : Tree 12 := .split 4 0xb062607176b1b197 1 7 (63756637214737) box8141_14_gram141 box8141_14_gram146
theorem box8141_14_gram140_checked : box8141_14_gram140.checkToFrom row8141Orientation.signs (fun _ => false) box8141_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box8141_14_gram140_run box8141_14_gram140_left_eq box8141_14_gram140_right_eq box8141_14_gram141_checked box8141_14_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
