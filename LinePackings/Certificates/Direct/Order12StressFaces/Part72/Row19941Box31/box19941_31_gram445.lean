module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram429_right.bind (run row19941Orientation.signs 2 0xa2b5b253))).map Grid.toRows)
private def box19941_31_gram445_run0 : Option (Grid 12) := box19941_31_gram445_run0Rows.map Grid.ofRows
private theorem box19941_31_gram445_run0_eq : (box19941_31_gram429_right.bind (run row19941Orientation.signs 2 0xa2b5b253)) = box19941_31_gram445_run0 := by decide +kernel

private theorem box19941_31_gram445_run : box19941_31_gram429_right.bind (run row19941Orientation.signs 2 0xa2b5b253) = box19941_31_gram445_run0 :=
  box19941_31_gram445_run0_eq

private def box19941_31_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram445_run0 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram445_left : Option (Grid 12) := box19941_31_gram445_leftRows.map Grid.ofRows
private theorem box19941_31_gram445_left_eq : splitChild? row19941Orientation.signs box19941_31_gram445_run0 0 0 4 11 (97653386698533) false = box19941_31_gram445_left := by decide +kernel

private def box19941_31_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram445_run0 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram445_right : Option (Grid 12) := box19941_31_gram445_rightRows.map Grid.ofRows
private theorem box19941_31_gram445_right_eq : splitChild? row19941Orientation.signs box19941_31_gram445_run0 0 0 4 11 (97653386698533) true = box19941_31_gram445_right := by decide +kernel

private def box19941_31_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram445_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_31_gram446_run0 : Option (Grid 12) := box19941_31_gram446_run0Rows.map Grid.ofRows
private theorem box19941_31_gram446_run0_eq : (box19941_31_gram445_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_31_gram446_run0 := by decide +kernel

private theorem box19941_31_gram446_run : box19941_31_gram445_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_31_gram446_run0 :=
  box19941_31_gram446_run0_eq

private def box19941_31_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram446_run0 0 0 1 11 (108857933793623) false).map Grid.toRows)
private def box19941_31_gram446_left : Option (Grid 12) := box19941_31_gram446_leftRows.map Grid.ofRows
private theorem box19941_31_gram446_left_eq : splitChild? row19941Orientation.signs box19941_31_gram446_run0 0 0 1 11 (108857933793623) false = box19941_31_gram446_left := by decide +kernel

private def box19941_31_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram446_run0 0 0 1 11 (108857933793623) true).map Grid.toRows)
private def box19941_31_gram446_right : Option (Grid 12) := box19941_31_gram446_rightRows.map Grid.ofRows
private theorem box19941_31_gram446_right_eq : splitChild? row19941Orientation.signs box19941_31_gram446_run0 0 0 1 11 (108857933793623) true = box19941_31_gram446_right := by decide +kernel

private def box19941_31_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram446_left.bind (run row19941Orientation.signs 32 0xa362a632635161203210a276a354a5b3a2b372b3a653b253725321535362605265326032502121306320321021b5a354b253536243512130321021b5b253536265326571213063206120321021b5a5b454b1))).map Grid.toRows)
private def box19941_31_gram447_run0 : Option (Grid 12) := box19941_31_gram447_run0Rows.map Grid.ofRows
private theorem box19941_31_gram447_run0_eq : (box19941_31_gram446_left.bind (run row19941Orientation.signs 32 0xa362a632635161203210a276a354a5b3a2b372b3a653b253725321535362605265326032502121306320321021b5a354b253536243512130321021b5b253536265326571213063206120321021b5a5b454b1)) = box19941_31_gram447_run0 := by decide +kernel

private def box19941_31_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram447_run0.bind (run row19941Orientation.signs 9 0xa362a632635161203210a276a354a5b3a2b3))).map Grid.toRows)
private def box19941_31_gram447_run32 : Option (Grid 12) := box19941_31_gram447_run32Rows.map Grid.ofRows
private theorem box19941_31_gram447_run32_eq : (box19941_31_gram447_run0.bind (run row19941Orientation.signs 9 0xa362a632635161203210a276a354a5b3a2b3)) = box19941_31_gram447_run32 := by decide +kernel

private theorem box19941_31_gram447_run : box19941_31_gram446_left.bind (run row19941Orientation.signs 41 0xa362a632635161203210a276a354a5b3a2b372b3a653b253725321535362605265326032502121306320321021b5a354b253536243512130321021b5b253536265326571213063206120321021b5a5b454b1) = box19941_31_gram447_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xa362a632635161203210a276a354a5b3a2b372b3a653b253725321535362605265326032502121306320321021b5a354b253536243512130321021b5b253536265326571213063206120321021b5a5b454b1 box19941_31_gram447_run0_eq (box19941_31_gram447_run32_eq)

def box19941_31_gram447 : Tree 12 := .close 41 0xa362a632635161203210a276a354a5b3a2b372b3a653b253725321535362605265326032502121306320321021b5a354b253536243512130321021b5b253536265326571213063206120321021b5a5b454b1
private theorem box19941_31_gram447_checked : box19941_31_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram446_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram447_run (by decide +kernel)

private def box19941_31_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram446_right.bind (run row19941Orientation.signs 14 0x70b4612074ba60526571a341504140314351a5b4a1b454b1b051b731))).map Grid.toRows)
private def box19941_31_gram448_run0 : Option (Grid 12) := box19941_31_gram448_run0Rows.map Grid.ofRows
private theorem box19941_31_gram448_run0_eq : (box19941_31_gram446_right.bind (run row19941Orientation.signs 14 0x70b4612074ba60526571a341504140314351a5b4a1b454b1b051b731)) = box19941_31_gram448_run0 := by decide +kernel

private theorem box19941_31_gram448_run : box19941_31_gram446_right.bind (run row19941Orientation.signs 14 0x70b4612074ba60526571a341504140314351a5b4a1b454b1b051b731) = box19941_31_gram448_run0 :=
  box19941_31_gram448_run0_eq

private def box19941_31_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram448_run0 0 0 3 11 (-86448839603444) false).map Grid.toRows)
private def box19941_31_gram448_left : Option (Grid 12) := box19941_31_gram448_leftRows.map Grid.ofRows
private theorem box19941_31_gram448_left_eq : splitChild? row19941Orientation.signs box19941_31_gram448_run0 0 0 3 11 (-86448839603444) false = box19941_31_gram448_left := by decide +kernel

private def box19941_31_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram448_run0 0 0 3 11 (-86448839603444) true).map Grid.toRows)
private def box19941_31_gram448_right : Option (Grid 12) := box19941_31_gram448_rightRows.map Grid.ofRows
private theorem box19941_31_gram448_right_eq : splitChild? row19941Orientation.signs box19941_31_gram448_run0 0 0 3 11 (-86448839603444) true = box19941_31_gram448_right := by decide +kernel

private def box19941_31_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram448_left.bind (run row19941Orientation.signs 23 0x615265326381908190419174615265329781638191a4a974618380736152653274ba63b887b381b3b671b731b031))).map Grid.toRows)
private def box19941_31_gram449_run0 : Option (Grid 12) := box19941_31_gram449_run0Rows.map Grid.ofRows
private theorem box19941_31_gram449_run0_eq : (box19941_31_gram448_left.bind (run row19941Orientation.signs 23 0x615265326381908190419174615265329781638191a4a974618380736152653274ba63b887b381b3b671b731b031)) = box19941_31_gram449_run0 := by decide +kernel

private theorem box19941_31_gram449_run : box19941_31_gram448_left.bind (run row19941Orientation.signs 23 0x615265326381908190419174615265329781638191a4a974618380736152653274ba63b887b381b3b671b731b031) = box19941_31_gram449_run0 :=
  box19941_31_gram449_run0_eq

private def box19941_31_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram449_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram449_left : Option (Grid 12) := box19941_31_gram449_leftRows.map Grid.ofRows
private theorem box19941_31_gram449_left_eq : splitChild? row19941Orientation.signs box19941_31_gram449_run0 0 0 4 11 (86448839603442) false = box19941_31_gram449_left := by decide +kernel

private def box19941_31_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram449_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram449_right : Option (Grid 12) := box19941_31_gram449_rightRows.map Grid.ofRows
private theorem box19941_31_gram449_right_eq : splitChild? row19941Orientation.signs box19941_31_gram449_run0 0 0 4 11 (86448839603442) true = box19941_31_gram449_right := by decide +kernel

private def box19941_31_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram449_left.bind (run row19941Orientation.signs 32 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3b2536052b632b671b341a341b04150414031213063206120321043bab6a721b5a653b253605265324351b341a34153415041403143baa5b4a1b454b16381b341))).map Grid.toRows)
private def box19941_31_gram450_run0 : Option (Grid 12) := box19941_31_gram450_run0Rows.map Grid.ofRows
private theorem box19941_31_gram450_run0_eq : (box19941_31_gram449_left.bind (run row19941Orientation.signs 32 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3b2536052b632b671b341a341b04150414031213063206120321043bab6a721b5a653b253605265324351b341a34153415041403143baa5b4a1b454b16381b341)) = box19941_31_gram450_run0 := by decide +kernel

private def box19941_31_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram450_run0.bind (run row19941Orientation.signs 15 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3))).map Grid.toRows)
private def box19941_31_gram450_run32 : Option (Grid 12) := box19941_31_gram450_run32Rows.map Grid.ofRows
private theorem box19941_31_gram450_run32_eq : (box19941_31_gram450_run0.bind (run row19941Orientation.signs 15 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3)) = box19941_31_gram450_run32 := by decide +kernel

private theorem box19941_31_gram450_run : box19941_31_gram449_left.bind (run row19941Orientation.signs 47 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3b2536052b632b671b341a341b04150414031213063206120321043bab6a721b5a653b253605265324351b341a34153415041403143baa5b4a1b454b16381b341) = box19941_31_gram450_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3b2536052b632b671b341a341b04150414031213063206120321043bab6a721b5a653b253605265324351b341a34153415041403143baa5b4a1b454b16381b341 box19941_31_gram450_run0_eq (box19941_31_gram450_run32_eq)

def box19941_31_gram450 : Tree 12 := .close 47 0xb1a5a16561b4b6a3a563a65361526532534164b063b0b630321021b560b3b2536052b632b671b341a341b04150414031213063206120321043bab6a721b5a653b253605265324351b341a34153415041403143baa5b4a1b454b16381b341
private theorem box19941_31_gram450_checked : box19941_31_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram449_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram450_run (by decide +kernel)

private def box19941_31_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram449_right.bind (run row19941Orientation.signs 32 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b0213032106094907421539062603264b192b1978121303210b6a7b9749174a653b253215361526052653297816381b67153415041403174ba43ba71baa5b4a1b46152653254b16381))).map Grid.toRows)
private def box19941_31_gram451_run0 : Option (Grid 12) := box19941_31_gram451_run0Rows.map Grid.ofRows
private theorem box19941_31_gram451_run0_eq : (box19941_31_gram449_right.bind (run row19941Orientation.signs 32 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b0213032106094907421539062603264b192b1978121303210b6a7b9749174a653b253215361526052653297816381b67153415041403174ba43ba71baa5b4a1b46152653254b16381)) = box19941_31_gram451_run0 := by decide +kernel

private def box19941_31_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram451_run0.bind (run row19941Orientation.signs 20 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b02130321060949074))).map Grid.toRows)
private def box19941_31_gram451_run32 : Option (Grid 12) := box19941_31_gram451_run32Rows.map Grid.ofRows
private theorem box19941_31_gram451_run32_eq : (box19941_31_gram451_run0.bind (run row19941Orientation.signs 20 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b02130321060949074)) = box19941_31_gram451_run32 := by decide +kernel

private theorem box19941_31_gram451_run : box19941_31_gram449_right.bind (run row19941Orientation.signs 52 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b0213032106094907421539062603264b192b1978121303210b6a7b9749174a653b253215361526052653297816381b67153415041403174ba43ba71baa5b4a1b46152653254b16381) = box19941_31_gram451_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b0213032106094907421539062603264b192b1978121303210b6a7b9749174a653b253215361526052653297816381b67153415041403174ba43ba71baa5b4a1b46152653254b16381 box19941_31_gram451_run0_eq (box19941_31_gram451_run32_eq)

def box19941_31_gram451 : Tree 12 := .close 52 0xb031b3a7a365a653653263b063b8b6326381b6716120321060942153906292b0213032106094907421539062603264b192b1978121303210b6a7b9749174a653b253215361526052653297816381b67153415041403174ba43ba71baa5b4a1b46152653254b16381
private theorem box19941_31_gram451_checked : box19941_31_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram449_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram451_run (by decide +kernel)

def box19941_31_gram449 : Tree 12 := .split 23 0x615265326381908190419174615265329781638191a4a974618380736152653274ba63b887b381b3b671b731b031 4 11 (86448839603442) box19941_31_gram450 box19941_31_gram451
private theorem box19941_31_gram449_checked : box19941_31_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram448_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram449_run box19941_31_gram449_left_eq box19941_31_gram449_right_eq box19941_31_gram450_checked box19941_31_gram451_checked

private def box19941_31_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram448_right.bind (run row19941Orientation.signs 32 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3a653b25372535362b6326532b671b05175315031213063206120321021b5a5b3b2535362605265326032534150414031b73021306320321043ba21b5b073b253))).map Grid.toRows)
private def box19941_31_gram452_run0 : Option (Grid 12) := box19941_31_gram452_run0Rows.map Grid.ofRows
private theorem box19941_31_gram452_run0_eq : (box19941_31_gram448_right.bind (run row19941Orientation.signs 32 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3a653b25372535362b6326532b671b05175315031213063206120321021b5a5b3b2535362605265326032534150414031b73021306320321043ba21b5b073b253)) = box19941_31_gram452_run0 := by decide +kernel

private def box19941_31_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram452_run0.bind (run row19941Orientation.signs 10 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3))).map Grid.toRows)
private def box19941_31_gram452_run32 : Option (Grid 12) := box19941_31_gram452_run32Rows.map Grid.ofRows
private theorem box19941_31_gram452_run32_eq : (box19941_31_gram452_run0.bind (run row19941Orientation.signs 10 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3)) = box19941_31_gram452_run32 := by decide +kernel

private theorem box19941_31_gram452_run : box19941_31_gram448_right.bind (run row19941Orientation.signs 42 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3a653b25372535362b6326532b671b05175315031213063206120321021b5a5b3b2535362605265326032534150414031b73021306320321043ba21b5b073b253) = box19941_31_gram452_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3a653b25372535362b6326532b671b05175315031213063206120321021b5a5b3b2535362605265326032534150414031b73021306320321043ba21b5b073b253 box19941_31_gram452_run0_eq (box19941_31_gram452_run32_eq)

def box19941_31_gram452 : Tree 12 := .close 42 0xa632a35163b03210b6a7a27621b5a5b3a2b372b3a653b25372535362b6326532b671b05175315031213063206120321021b5a5b3b2535362605265326032534150414031b73021306320321043ba21b5b073b253
private theorem box19941_31_gram452_checked : box19941_31_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram448_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram452_run (by decide +kernel)

def box19941_31_gram448 : Tree 12 := .split 14 0x70b4612074ba60526571a341504140314351a5b4a1b454b1b051b731 3 11 (-86448839603444) box19941_31_gram449 box19941_31_gram452
private theorem box19941_31_gram448_checked : box19941_31_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram446_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram448_run box19941_31_gram448_left_eq box19941_31_gram448_right_eq box19941_31_gram449_checked box19941_31_gram452_checked

def box19941_31_gram446 : Tree 12 := .split 1 0x43ba 1 11 (108857933793623) box19941_31_gram447 box19941_31_gram448
private theorem box19941_31_gram446_checked : box19941_31_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram445_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram446_run box19941_31_gram446_left_eq box19941_31_gram446_right_eq box19941_31_gram447_checked box19941_31_gram448_checked

private def box19941_31_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram445_right.bind (run row19941Orientation.signs 2 0x43baa9b4))).map Grid.toRows)
private def box19941_31_gram453_run0 : Option (Grid 12) := box19941_31_gram453_run0Rows.map Grid.ofRows
private theorem box19941_31_gram453_run0_eq : (box19941_31_gram445_right.bind (run row19941Orientation.signs 2 0x43baa9b4)) = box19941_31_gram453_run0 := by decide +kernel

private theorem box19941_31_gram453_run : box19941_31_gram445_right.bind (run row19941Orientation.signs 2 0x43baa9b4) = box19941_31_gram453_run0 :=
  box19941_31_gram453_run0_eq

private def box19941_31_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram453_run0 0 0 1 11 (108857933793623) false).map Grid.toRows)
private def box19941_31_gram453_left : Option (Grid 12) := box19941_31_gram453_leftRows.map Grid.ofRows
private theorem box19941_31_gram453_left_eq : splitChild? row19941Orientation.signs box19941_31_gram453_run0 0 0 1 11 (108857933793623) false = box19941_31_gram453_left := by decide +kernel

private def box19941_31_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram453_run0 0 0 1 11 (108857933793623) true).map Grid.toRows)
private def box19941_31_gram453_right : Option (Grid 12) := box19941_31_gram453_rightRows.map Grid.ofRows
private theorem box19941_31_gram453_right_eq : splitChild? row19941Orientation.signs box19941_31_gram453_run0 0 0 1 11 (108857933793623) true = box19941_31_gram453_right := by decide +kernel

private def box19941_31_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram453_left.bind (run row19941Orientation.signs 32 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120321074ba71ba21b5a354b253536260524351b74150212130321074ba21b5b754b2535362653260326571213063206120321075ba74ba21b5a5b4a1b454b1b731))).map Grid.toRows)
private def box19941_31_gram454_run0 : Option (Grid 12) := box19941_31_gram454_run0Rows.map Grid.ofRows
private theorem box19941_31_gram454_run0_eq : (box19941_31_gram453_left.bind (run row19941Orientation.signs 32 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120321074ba71ba21b5a354b253536260524351b74150212130321074ba21b5b754b2535362653260326571213063206120321075ba74ba21b5a5b4a1b454b1b731)) = box19941_31_gram454_run0 := by decide +kernel

private def box19941_31_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram454_run0.bind (run row19941Orientation.signs 25 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120))).map Grid.toRows)
private def box19941_31_gram454_run32 : Option (Grid 12) := box19941_31_gram454_run32Rows.map Grid.ofRows
private theorem box19941_31_gram454_run32_eq : (box19941_31_gram454_run0.bind (run row19941Orientation.signs 25 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120)) = box19941_31_gram454_run32 := by decide +kernel

private theorem box19941_31_gram454_run : box19941_31_gram453_left.bind (run row19941Orientation.signs 57 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120321074ba71ba21b5a354b253536260524351b74150212130321074ba21b5b754b2535362653260326571213063206120321075ba74ba21b5a5b4a1b454b1b731) = box19941_31_gram454_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120321074ba71ba21b5a354b253536260524351b74150212130321074ba21b5b754b2535362653260326571213063206120321075ba74ba21b5a5b4a1b454b1b731 box19941_31_gram454_run0_eq (box19941_31_gram454_run32_eq)

def box19941_31_gram454 : Tree 12 := .close 57 0xa362a632a2b163b02130321063b8b6a7a37575b4a5b3a653b25321535362b6326532b671b251b051b7417531213063206120321074ba71ba21b5a354b253536260524351b74150212130321074ba21b5b754b2535362653260326571213063206120321075ba74ba21b5a5b4a1b454b1b731
private theorem box19941_31_gram454_checked : box19941_31_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram453_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram454_run (by decide +kernel)

private def box19941_31_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram453_right.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653615265329081b741904174ba63b8a3b79174b07365b29781b671b74174ba70b491a4a97487b3b741403174ba71ba4351b74174baa5b4a1b481b354b1b051b731))).map Grid.toRows)
private def box19941_31_gram455_run0 : Option (Grid 12) := box19941_31_gram455_run0Rows.map Grid.ofRows
private theorem box19941_31_gram455_run0_eq : (box19941_31_gram453_right.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653615265329081b741904174ba63b8a3b79174b07365b29781b671b74174ba70b491a4a97487b3b741403174ba71ba4351b74174baa5b4a1b481b354b1b051b731)) = box19941_31_gram455_run0 := by decide +kernel

private def box19941_31_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram455_run0.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653))).map Grid.toRows)
private def box19941_31_gram455_run32 : Option (Grid 12) := box19941_31_gram455_run32Rows.map Grid.ofRows
private theorem box19941_31_gram455_run32_eq : (box19941_31_gram455_run0.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653)) = box19941_31_gram455_run32 := by decide +kernel

private def box19941_31_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram455_run32.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371))).map Grid.toRows)
private def box19941_31_gram455_run64 : Option (Grid 12) := box19941_31_gram455_run64Rows.map Grid.ofRows
private theorem box19941_31_gram455_run64_eq : (box19941_31_gram455_run32.bind (run row19941Orientation.signs 32 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371)) = box19941_31_gram455_run64 := by decide +kernel

private def box19941_31_gram455_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram455_run64.bind (run row19941Orientation.signs 17 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196))).map Grid.toRows)
private def box19941_31_gram455_run96 : Option (Grid 12) := box19941_31_gram455_run96Rows.map Grid.ofRows
private theorem box19941_31_gram455_run96_eq : (box19941_31_gram455_run64.bind (run row19941Orientation.signs 17 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196)) = box19941_31_gram455_run96 := by decide +kernel

private theorem box19941_31_gram455_run : box19941_31_gram453_right.bind (run row19941Orientation.signs 113 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653615265329081b741904174ba63b8a3b79174b07365b29781b671b74174ba70b491a4a97487b3b741403174ba71ba4351b74174baa5b4a1b481b354b1b051b731) = box19941_31_gram455_run96 :=
  run_from_eq row19941Orientation.signs 32 81 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653615265329081b741904174ba63b8a3b79174b07365b29781b671b74174ba70b491a4a97487b3b741403174ba71ba4351b74174baa5b4a1b481b354b1b051b731 box19941_31_gram455_run0_eq (run_from_eq row19941Orientation.signs 32 49 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653 box19941_31_gram455_run32_eq (run_from_eq row19941Orientation.signs 32 17 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371 box19941_31_gram455_run64_eq (box19941_31_gram455_run96_eq)))

def box19941_31_gram455 : Tree 12 := .close 113 0x216561b465b3b653215353626152653264b1b6a163b021303210b6a76497a1962196a67575b461b4a9749174b653a65361526052653264b1b741502163b097402130321074ba63b8b6a76497219661b491749783b65390626152653264b192b19371b74174ba93b863b8b6a7649761b4b974a6749174907487b360b397836152b632653264b1b74174ba93b863b8b6a7b974a67487b364b1b671b74174bab6a7a653615265329081b741904174ba63b8a3b79174b07365b29781b671b74174ba70b491a4a97487b3b741403174ba71ba4351b74174baa5b4a1b481b354b1b051b731
private theorem box19941_31_gram455_checked : box19941_31_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram453_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram455_run (by decide +kernel)

def box19941_31_gram453 : Tree 12 := .split 2 0x43baa9b4 1 11 (108857933793623) box19941_31_gram454 box19941_31_gram455
private theorem box19941_31_gram453_checked : box19941_31_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram445_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram453_run box19941_31_gram453_left_eq box19941_31_gram453_right_eq box19941_31_gram454_checked box19941_31_gram455_checked

def box19941_31_gram445 : Tree 12 := .split 2 0xa2b5b253 4 11 (97653386698533) box19941_31_gram446 box19941_31_gram453
theorem box19941_31_gram445_checked : box19941_31_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram429_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram445_run box19941_31_gram445_left_eq box19941_31_gram445_right_eq box19941_31_gram446_checked box19941_31_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
