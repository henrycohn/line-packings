module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_16_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram0_right.bind (run row19941Orientation.signs 20 0x612032107253615321536052753260326571b25150212130632061203210215360526032b3515021))).map Grid.toRows)
private def box19941_16_gram260_run0 : Option (Grid 12) := box19941_16_gram260_run0Rows.map Grid.ofRows
private theorem box19941_16_gram260_run0_eq : (box19941_16_gram0_right.bind (run row19941Orientation.signs 20 0x612032107253615321536052753260326571b25150212130632061203210215360526032b3515021)) = box19941_16_gram260_run0 := by decide +kernel

private theorem box19941_16_gram260_run : box19941_16_gram0_right.bind (run row19941Orientation.signs 20 0x612032107253615321536052753260326571b25150212130632061203210215360526032b3515021) = box19941_16_gram260_run0 :=
  box19941_16_gram260_run0_eq

private def box19941_16_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_run0 0 0 4 11 (114579561372767) false).map Grid.toRows)
private def box19941_16_gram260_left : Option (Grid 12) := box19941_16_gram260_leftRows.map Grid.ofRows
private theorem box19941_16_gram260_left_eq : splitChild? row19941Orientation.signs box19941_16_gram260_run0 0 0 4 11 (114579561372767) false = box19941_16_gram260_left := by decide +kernel

private def box19941_16_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_run0 0 0 4 11 (114579561372767) true).map Grid.toRows)
private def box19941_16_gram260_right : Option (Grid 12) := box19941_16_gram260_rightRows.map Grid.ofRows
private theorem box19941_16_gram260_right_eq : splitChild? row19941Orientation.signs box19941_16_gram260_run0 0 0 4 11 (114579561372767) true = box19941_16_gram260_right := by decide +kernel

private theorem box19941_16_gram261_run : box19941_16_gram260_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram260_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram260_left

private def box19941_16_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_left 0 0 3 11 (-80714364996055) false).map Grid.toRows)
private def box19941_16_gram261_left : Option (Grid 12) := box19941_16_gram261_leftRows.map Grid.ofRows
private theorem box19941_16_gram261_left_eq : splitChild? row19941Orientation.signs box19941_16_gram260_left 0 0 3 11 (-80714364996055) false = box19941_16_gram261_left := by decide +kernel

private def box19941_16_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_left 0 0 3 11 (-80714364996055) true).map Grid.toRows)
private def box19941_16_gram261_right : Option (Grid 12) := box19941_16_gram261_rightRows.map Grid.ofRows
private theorem box19941_16_gram261_right_eq : splitChild? row19941Orientation.signs box19941_16_gram260_left 0 0 3 11 (-80714364996055) true = box19941_16_gram261_right := by decide +kernel

private theorem box19941_16_gram262_run : box19941_16_gram261_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram261_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram261_left

private def box19941_16_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram261_left 0 0 4 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram262_left : Option (Grid 12) := box19941_16_gram262_leftRows.map Grid.ofRows
private theorem box19941_16_gram262_left_eq : splitChild? row19941Orientation.signs box19941_16_gram261_left 0 0 4 11 (68405297885429) false = box19941_16_gram262_left := by decide +kernel

private def box19941_16_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram261_left 0 0 4 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram262_right : Option (Grid 12) := box19941_16_gram262_rightRows.map Grid.ofRows
private theorem box19941_16_gram262_right_eq : splitChild? row19941Orientation.signs box19941_16_gram261_left 0 0 4 11 (68405297885429) true = box19941_16_gram262_right := by decide +kernel

private def box19941_16_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram262_left.bind (run row19941Orientation.signs 1 0xb041))).map Grid.toRows)
private def box19941_16_gram263_run0 : Option (Grid 12) := box19941_16_gram263_run0Rows.map Grid.ofRows
private theorem box19941_16_gram263_run0_eq : (box19941_16_gram262_left.bind (run row19941Orientation.signs 1 0xb041)) = box19941_16_gram263_run0 := by decide +kernel

private theorem box19941_16_gram263_run : box19941_16_gram262_left.bind (run row19941Orientation.signs 1 0xb041) = box19941_16_gram263_run0 :=
  box19941_16_gram263_run0_eq

private def box19941_16_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram263_run0 0 0 1 11 (148245977747580) false).map Grid.toRows)
private def box19941_16_gram263_left : Option (Grid 12) := box19941_16_gram263_leftRows.map Grid.ofRows
private theorem box19941_16_gram263_left_eq : splitChild? row19941Orientation.signs box19941_16_gram263_run0 0 0 1 11 (148245977747580) false = box19941_16_gram263_left := by decide +kernel

private def box19941_16_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram263_run0 0 0 1 11 (148245977747580) true).map Grid.toRows)
private def box19941_16_gram263_right : Option (Grid 12) := box19941_16_gram263_rightRows.map Grid.ofRows
private theorem box19941_16_gram263_right_eq : splitChild? row19941Orientation.signs box19941_16_gram263_run0 0 0 1 11 (148245977747580) true = box19941_16_gram263_right := by decide +kernel

private def box19941_16_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram263_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_16_gram264_run0 : Option (Grid 12) := box19941_16_gram264_run0Rows.map Grid.ofRows
private theorem box19941_16_gram264_run0_eq : (box19941_16_gram263_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_16_gram264_run0 := by decide +kernel

private theorem box19941_16_gram264_run : box19941_16_gram263_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_16_gram264_run0 :=
  box19941_16_gram264_run0_eq

private def box19941_16_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram264_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram264_left : Option (Grid 12) := box19941_16_gram264_leftRows.map Grid.ofRows
private theorem box19941_16_gram264_left_eq : splitChild? row19941Orientation.signs box19941_16_gram264_run0 0 0 4 11 (45318166141760) false = box19941_16_gram264_left := by decide +kernel

private def box19941_16_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram264_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram264_right : Option (Grid 12) := box19941_16_gram264_rightRows.map Grid.ofRows
private theorem box19941_16_gram264_right_eq : splitChild? row19941Orientation.signs box19941_16_gram264_run0 0 0 4 11 (45318166141760) true = box19941_16_gram264_right := by decide +kernel

private def box19941_16_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram264_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4))).map Grid.toRows)
private def box19941_16_gram265_run0 : Option (Grid 12) := box19941_16_gram265_run0Rows.map Grid.ofRows
private theorem box19941_16_gram265_run0_eq : (box19941_16_gram264_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4)) = box19941_16_gram265_run0 := by decide +kernel

private theorem box19941_16_gram265_run : box19941_16_gram264_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4) = box19941_16_gram265_run0 :=
  box19941_16_gram265_run0_eq

def box19941_16_gram265 : Tree 12 := .close 4 0x10a7a1b5a531a1b4
private theorem box19941_16_gram265_checked : box19941_16_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram265_run (by decide +kernel)

private def box19941_16_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram264_right.bind (run row19941Orientation.signs 12 0x65326571a3416320612060524351a2b5a5b4a1b450b454b1))).map Grid.toRows)
private def box19941_16_gram266_run0 : Option (Grid 12) := box19941_16_gram266_run0Rows.map Grid.ofRows
private theorem box19941_16_gram266_run0_eq : (box19941_16_gram264_right.bind (run row19941Orientation.signs 12 0x65326571a3416320612060524351a2b5a5b4a1b450b454b1)) = box19941_16_gram266_run0 := by decide +kernel

private theorem box19941_16_gram266_run : box19941_16_gram264_right.bind (run row19941Orientation.signs 12 0x65326571a3416320612060524351a2b5a5b4a1b450b454b1) = box19941_16_gram266_run0 :=
  box19941_16_gram266_run0_eq

private def box19941_16_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram266_run0 0 0 3 11 (-98793561541679) false).map Grid.toRows)
private def box19941_16_gram266_left : Option (Grid 12) := box19941_16_gram266_leftRows.map Grid.ofRows
private theorem box19941_16_gram266_left_eq : splitChild? row19941Orientation.signs box19941_16_gram266_run0 0 0 3 11 (-98793561541679) false = box19941_16_gram266_left := by decide +kernel

private def box19941_16_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram266_run0 0 0 3 11 (-98793561541679) true).map Grid.toRows)
private def box19941_16_gram266_right : Option (Grid 12) := box19941_16_gram266_rightRows.map Grid.ofRows
private theorem box19941_16_gram266_right_eq : splitChild? row19941Orientation.signs box19941_16_gram266_run0 0 0 3 11 (-98793561541679) true = box19941_16_gram266_right := by decide +kernel

private def box19941_16_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram266_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram267_run0 : Option (Grid 12) := box19941_16_gram267_run0Rows.map Grid.ofRows
private theorem box19941_16_gram267_run0_eq : (box19941_16_gram266_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram267_run0 := by decide +kernel

private theorem box19941_16_gram267_run : box19941_16_gram266_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram267_run0 :=
  box19941_16_gram267_run0_eq

def box19941_16_gram267 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram267_checked : box19941_16_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram266_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram267_run (by decide +kernel)

private def box19941_16_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram266_right.bind (run row19941Orientation.signs 22 0xa36263b063b860b4b632b62060b4b6a7a6326320a276605250b4a653a253a351b041403143baa5b372b3b253))).map Grid.toRows)
private def box19941_16_gram268_run0 : Option (Grid 12) := box19941_16_gram268_run0Rows.map Grid.ofRows
private theorem box19941_16_gram268_run0_eq : (box19941_16_gram266_right.bind (run row19941Orientation.signs 22 0xa36263b063b860b4b632b62060b4b6a7a6326320a276605250b4a653a253a351b041403143baa5b372b3b253)) = box19941_16_gram268_run0 := by decide +kernel

private theorem box19941_16_gram268_run : box19941_16_gram266_right.bind (run row19941Orientation.signs 22 0xa36263b063b860b4b632b62060b4b6a7a6326320a276605250b4a653a253a351b041403143baa5b372b3b253) = box19941_16_gram268_run0 :=
  box19941_16_gram268_run0_eq

def box19941_16_gram268 : Tree 12 := .close 22 0xa36263b063b860b4b632b62060b4b6a7a6326320a276605250b4a653a253a351b041403143baa5b372b3b253
private theorem box19941_16_gram268_checked : box19941_16_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram266_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram268_run (by decide +kernel)

def box19941_16_gram266 : Tree 12 := .split 12 0x65326571a3416320612060524351a2b5a5b4a1b450b454b1 3 11 (-98793561541679) box19941_16_gram267 box19941_16_gram268
private theorem box19941_16_gram266_checked : box19941_16_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram264_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram266_run box19941_16_gram266_left_eq box19941_16_gram266_right_eq box19941_16_gram267_checked box19941_16_gram268_checked

def box19941_16_gram264 : Tree 12 := .split 2 0xb051b731 4 11 (45318166141760) box19941_16_gram265 box19941_16_gram266
private theorem box19941_16_gram264_checked : box19941_16_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram263_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram264_run box19941_16_gram264_left_eq box19941_16_gram264_right_eq box19941_16_gram265_checked box19941_16_gram266_checked

private def box19941_16_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram263_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram269_run0 : Option (Grid 12) := box19941_16_gram269_run0Rows.map Grid.ofRows
private theorem box19941_16_gram269_run0_eq : (box19941_16_gram263_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram269_run0 := by decide +kernel

private theorem box19941_16_gram269_run : box19941_16_gram263_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram269_run0 :=
  box19941_16_gram269_run0_eq

def box19941_16_gram269 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram269_checked : box19941_16_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram269_run (by decide +kernel)

def box19941_16_gram263 : Tree 12 := .split 1 0xb041 1 11 (148245977747580) box19941_16_gram264 box19941_16_gram269
private theorem box19941_16_gram263_checked : box19941_16_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram262_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram263_run box19941_16_gram263_left_eq box19941_16_gram263_right_eq box19941_16_gram264_checked box19941_16_gram269_checked

private theorem box19941_16_gram270_run : box19941_16_gram262_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram262_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram262_right

private def box19941_16_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram262_right 0 0 1 11 (146482772109958) false).map Grid.toRows)
private def box19941_16_gram270_left : Option (Grid 12) := box19941_16_gram270_leftRows.map Grid.ofRows
private theorem box19941_16_gram270_left_eq : splitChild? row19941Orientation.signs box19941_16_gram262_right 0 0 1 11 (146482772109958) false = box19941_16_gram270_left := by decide +kernel

private def box19941_16_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram262_right 0 0 1 11 (146482772109958) true).map Grid.toRows)
private def box19941_16_gram270_right : Option (Grid 12) := box19941_16_gram270_rightRows.map Grid.ofRows
private theorem box19941_16_gram270_right_eq : splitChild? row19941Orientation.signs box19941_16_gram262_right 0 0 1 11 (146482772109958) true = box19941_16_gram270_right := by decide +kernel

private def box19941_16_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram270_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_16_gram271_run0 : Option (Grid 12) := box19941_16_gram271_run0Rows.map Grid.ofRows
private theorem box19941_16_gram271_run0_eq : (box19941_16_gram270_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_16_gram271_run0 := by decide +kernel

private theorem box19941_16_gram271_run : box19941_16_gram270_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_16_gram271_run0 :=
  box19941_16_gram271_run0_eq

private def box19941_16_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram271_run0 0 0 4 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram271_left : Option (Grid 12) := box19941_16_gram271_leftRows.map Grid.ofRows
private theorem box19941_16_gram271_left_eq : splitChild? row19941Orientation.signs box19941_16_gram271_run0 0 0 4 11 (91492429629098) false = box19941_16_gram271_left := by decide +kernel

private def box19941_16_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram271_run0 0 0 4 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram271_right : Option (Grid 12) := box19941_16_gram271_rightRows.map Grid.ofRows
private theorem box19941_16_gram271_right_eq : splitChild? row19941Orientation.signs box19941_16_gram271_run0 0 0 4 11 (91492429629098) true = box19941_16_gram271_right := by decide +kernel

private def box19941_16_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram271_left.bind (run row19941Orientation.signs 1 0x70b4))).map Grid.toRows)
private def box19941_16_gram272_run0 : Option (Grid 12) := box19941_16_gram272_run0Rows.map Grid.ofRows
private theorem box19941_16_gram272_run0_eq : (box19941_16_gram271_left.bind (run row19941Orientation.signs 1 0x70b4)) = box19941_16_gram272_run0 := by decide +kernel

private theorem box19941_16_gram272_run : box19941_16_gram271_left.bind (run row19941Orientation.signs 1 0x70b4) = box19941_16_gram272_run0 :=
  box19941_16_gram272_run0_eq

private def box19941_16_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram272_run0 0 0 1 11 (130531166741362) false).map Grid.toRows)
private def box19941_16_gram272_left : Option (Grid 12) := box19941_16_gram272_leftRows.map Grid.ofRows
private theorem box19941_16_gram272_left_eq : splitChild? row19941Orientation.signs box19941_16_gram272_run0 0 0 1 11 (130531166741362) false = box19941_16_gram272_left := by decide +kernel

private def box19941_16_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram272_run0 0 0 1 11 (130531166741362) true).map Grid.toRows)
private def box19941_16_gram272_right : Option (Grid 12) := box19941_16_gram272_rightRows.map Grid.ofRows
private theorem box19941_16_gram272_right_eq : splitChild? row19941Orientation.signs box19941_16_gram272_run0 0 0 1 11 (130531166741362) true = box19941_16_gram272_right := by decide +kernel

private def box19941_16_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram272_left.bind (run row19941Orientation.signs 32 0xa6536532632074bab754a5b3605250b1b34174ba43ba75b4b754b073b34143ba6571b341a341612074ba43ba75b4b754605250b14351b34174ba43ba75b4a1b4b07354b1b341b731))).map Grid.toRows)
private def box19941_16_gram273_run0 : Option (Grid 12) := box19941_16_gram273_run0Rows.map Grid.ofRows
private theorem box19941_16_gram273_run0_eq : (box19941_16_gram272_left.bind (run row19941Orientation.signs 32 0xa6536532632074bab754a5b3605250b1b34174ba43ba75b4b754b073b34143ba6571b341a341612074ba43ba75b4b754605250b14351b34174ba43ba75b4a1b4b07354b1b341b731)) = box19941_16_gram273_run0 := by decide +kernel

private def box19941_16_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram273_run0.bind (run row19941Orientation.signs 4 0xa6536532632074ba))).map Grid.toRows)
private def box19941_16_gram273_run32 : Option (Grid 12) := box19941_16_gram273_run32Rows.map Grid.ofRows
private theorem box19941_16_gram273_run32_eq : (box19941_16_gram273_run0.bind (run row19941Orientation.signs 4 0xa6536532632074ba)) = box19941_16_gram273_run32 := by decide +kernel

private theorem box19941_16_gram273_run : box19941_16_gram272_left.bind (run row19941Orientation.signs 36 0xa6536532632074bab754a5b3605250b1b34174ba43ba75b4b754b073b34143ba6571b341a341612074ba43ba75b4b754605250b14351b34174ba43ba75b4a1b4b07354b1b341b731) = box19941_16_gram273_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa6536532632074bab754a5b3605250b1b34174ba43ba75b4b754b073b34143ba6571b341a341612074ba43ba75b4b754605250b14351b34174ba43ba75b4a1b4b07354b1b341b731 box19941_16_gram273_run0_eq (box19941_16_gram273_run32_eq)

private def box19941_16_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram273_run32 0 0 4 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram273_left : Option (Grid 12) := box19941_16_gram273_leftRows.map Grid.ofRows
private theorem box19941_16_gram273_left_eq : splitChild? row19941Orientation.signs box19941_16_gram273_run32 0 0 4 11 (79948863757263) false = box19941_16_gram273_left := by decide +kernel

private def box19941_16_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram273_run32 0 0 4 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram273_right : Option (Grid 12) := box19941_16_gram273_rightRows.map Grid.ofRows
private theorem box19941_16_gram273_right_eq : splitChild? row19941Orientation.signs box19941_16_gram273_run32 0 0 4 11 (79948863757263) true = box19941_16_gram273_right := by decide +kernel

private def box19941_16_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram273_left.bind (run row19941Orientation.signs 12 0x5362635265a7637575b4a653653274ba6375a5b475b4b754))).map Grid.toRows)
private def box19941_16_gram274_run0 : Option (Grid 12) := box19941_16_gram274_run0Rows.map Grid.ofRows
private theorem box19941_16_gram274_run0_eq : (box19941_16_gram273_left.bind (run row19941Orientation.signs 12 0x5362635265a7637575b4a653653274ba6375a5b475b4b754)) = box19941_16_gram274_run0 := by decide +kernel

private theorem box19941_16_gram274_run : box19941_16_gram273_left.bind (run row19941Orientation.signs 12 0x5362635265a7637575b4a653653274ba6375a5b475b4b754) = box19941_16_gram274_run0 :=
  box19941_16_gram274_run0_eq

def box19941_16_gram274 : Tree 12 := .close 12 0x5362635265a7637575b4a653653274ba6375a5b475b4b754
private theorem box19941_16_gram274_checked : box19941_16_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram273_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram274_run (by decide +kernel)

private def box19941_16_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram273_right.bind (run row19941Orientation.signs 20 0xa276a67575b4a5b3a2b3a653b253725353626532b34174ba43ba65a76375a5b475b4b75454b1b341))).map Grid.toRows)
private def box19941_16_gram275_run0 : Option (Grid 12) := box19941_16_gram275_run0Rows.map Grid.ofRows
private theorem box19941_16_gram275_run0_eq : (box19941_16_gram273_right.bind (run row19941Orientation.signs 20 0xa276a67575b4a5b3a2b3a653b253725353626532b34174ba43ba65a76375a5b475b4b75454b1b341)) = box19941_16_gram275_run0 := by decide +kernel

private theorem box19941_16_gram275_run : box19941_16_gram273_right.bind (run row19941Orientation.signs 20 0xa276a67575b4a5b3a2b3a653b253725353626532b34174ba43ba65a76375a5b475b4b75454b1b341) = box19941_16_gram275_run0 :=
  box19941_16_gram275_run0_eq

def box19941_16_gram275 : Tree 12 := .close 20 0xa276a67575b4a5b3a2b3a653b253725353626532b34174ba43ba65a76375a5b475b4b75454b1b341
private theorem box19941_16_gram275_checked : box19941_16_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram275_run (by decide +kernel)

def box19941_16_gram273 : Tree 12 := .split 36 0xa6536532632074bab754a5b3605250b1b34174ba43ba75b4b754b073b34143ba6571b341a341612074ba43ba75b4b754605250b14351b34174ba43ba75b4a1b4b07354b1b341b731 4 11 (79948863757263) box19941_16_gram274 box19941_16_gram275
private theorem box19941_16_gram273_checked : box19941_16_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram273_run box19941_16_gram273_left_eq box19941_16_gram273_right_eq box19941_16_gram274_checked box19941_16_gram275_checked

private def box19941_16_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram272_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram276_run0 : Option (Grid 12) := box19941_16_gram276_run0Rows.map Grid.ofRows
private theorem box19941_16_gram276_run0_eq : (box19941_16_gram272_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram276_run0 := by decide +kernel

private theorem box19941_16_gram276_run : box19941_16_gram272_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram276_run0 :=
  box19941_16_gram276_run0_eq

def box19941_16_gram276 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram276_checked : box19941_16_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram272_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram276_run (by decide +kernel)

def box19941_16_gram272 : Tree 12 := .split 1 0x70b4 1 11 (130531166741362) box19941_16_gram273 box19941_16_gram276
private theorem box19941_16_gram272_checked : box19941_16_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram272_run box19941_16_gram272_left_eq box19941_16_gram272_right_eq box19941_16_gram273_checked box19941_16_gram276_checked

private def box19941_16_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram271_right.bind (run row19941Orientation.signs 18 0x74bab6a7a67464b1b74174bab6a7a67464b1b741b6a7a67474bab671b74174bab74174ba))).map Grid.toRows)
private def box19941_16_gram277_run0 : Option (Grid 12) := box19941_16_gram277_run0Rows.map Grid.ofRows
private theorem box19941_16_gram277_run0_eq : (box19941_16_gram271_right.bind (run row19941Orientation.signs 18 0x74bab6a7a67464b1b74174bab6a7a67464b1b741b6a7a67474bab671b74174bab74174ba)) = box19941_16_gram277_run0 := by decide +kernel

private theorem box19941_16_gram277_run : box19941_16_gram271_right.bind (run row19941Orientation.signs 18 0x74bab6a7a67464b1b74174bab6a7a67464b1b741b6a7a67474bab671b74174bab74174ba) = box19941_16_gram277_run0 :=
  box19941_16_gram277_run0_eq

private def box19941_16_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram277_run0 0 0 1 11 (130531166741362) false).map Grid.toRows)
private def box19941_16_gram277_left : Option (Grid 12) := box19941_16_gram277_leftRows.map Grid.ofRows
private theorem box19941_16_gram277_left_eq : splitChild? row19941Orientation.signs box19941_16_gram277_run0 0 0 1 11 (130531166741362) false = box19941_16_gram277_left := by decide +kernel

private def box19941_16_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram277_run0 0 0 1 11 (130531166741362) true).map Grid.toRows)
private def box19941_16_gram277_right : Option (Grid 12) := box19941_16_gram277_rightRows.map Grid.ofRows
private theorem box19941_16_gram277_right_eq : splitChild? row19941Orientation.signs box19941_16_gram277_run0 0 0 1 11 (130531166741362) true = box19941_16_gram277_right := by decide +kernel

private def box19941_16_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram277_left.bind (run row19941Orientation.signs 20 0x536263526532632065a775b4a6746052a5b174ba65a7a5b475b4a1b4a67465b264b154b1b671b741))).map Grid.toRows)
private def box19941_16_gram278_run0 : Option (Grid 12) := box19941_16_gram278_run0Rows.map Grid.ofRows
private theorem box19941_16_gram278_run0_eq : (box19941_16_gram277_left.bind (run row19941Orientation.signs 20 0x536263526532632065a775b4a6746052a5b174ba65a7a5b475b4a1b4a67465b264b154b1b671b741)) = box19941_16_gram278_run0 := by decide +kernel

private theorem box19941_16_gram278_run : box19941_16_gram277_left.bind (run row19941Orientation.signs 20 0x536263526532632065a775b4a6746052a5b174ba65a7a5b475b4a1b4a67465b264b154b1b671b741) = box19941_16_gram278_run0 :=
  box19941_16_gram278_run0_eq

def box19941_16_gram278 : Tree 12 := .close 20 0x536263526532632065a775b4a6746052a5b174ba65a7a5b475b4a1b4a67465b264b154b1b671b741
private theorem box19941_16_gram278_checked : box19941_16_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram277_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram278_run (by decide +kernel)

private def box19941_16_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram277_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram279_run0 : Option (Grid 12) := box19941_16_gram279_run0Rows.map Grid.ofRows
private theorem box19941_16_gram279_run0_eq : (box19941_16_gram277_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram279_run0 := by decide +kernel

private theorem box19941_16_gram279_run : box19941_16_gram277_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram279_run0 :=
  box19941_16_gram279_run0_eq

def box19941_16_gram279 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram279_checked : box19941_16_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram277_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram279_run (by decide +kernel)

def box19941_16_gram277 : Tree 12 := .split 18 0x74bab6a7a67464b1b74174bab6a7a67464b1b741b6a7a67474bab671b74174bab74174ba 1 11 (130531166741362) box19941_16_gram278 box19941_16_gram279
private theorem box19941_16_gram277_checked : box19941_16_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram271_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram277_run box19941_16_gram277_left_eq box19941_16_gram277_right_eq box19941_16_gram278_checked box19941_16_gram279_checked

def box19941_16_gram271 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (91492429629098) box19941_16_gram272 box19941_16_gram277
private theorem box19941_16_gram271_checked : box19941_16_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram271_run box19941_16_gram271_left_eq box19941_16_gram271_right_eq box19941_16_gram272_checked box19941_16_gram277_checked

private def box19941_16_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram270_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram280_run0 : Option (Grid 12) := box19941_16_gram280_run0Rows.map Grid.ofRows
private theorem box19941_16_gram280_run0_eq : (box19941_16_gram270_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram280_run0 := by decide +kernel

private theorem box19941_16_gram280_run : box19941_16_gram270_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram280_run0 :=
  box19941_16_gram280_run0_eq

def box19941_16_gram280 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram280_checked : box19941_16_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram280_run (by decide +kernel)

def box19941_16_gram270 : Tree 12 := .split 0 0x0 1 11 (146482772109958) box19941_16_gram271 box19941_16_gram280
private theorem box19941_16_gram270_checked : box19941_16_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram262_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram270_run box19941_16_gram270_left_eq box19941_16_gram270_right_eq box19941_16_gram271_checked box19941_16_gram280_checked

def box19941_16_gram262 : Tree 12 := .split 0 0x0 4 11 (68405297885429) box19941_16_gram263 box19941_16_gram270
private theorem box19941_16_gram262_checked : box19941_16_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram261_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram262_run box19941_16_gram262_left_eq box19941_16_gram262_right_eq box19941_16_gram263_checked box19941_16_gram270_checked

private def box19941_16_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram261_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_16_gram281_run0 : Option (Grid 12) := box19941_16_gram281_run0Rows.map Grid.ofRows
private theorem box19941_16_gram281_run0_eq : (box19941_16_gram261_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_16_gram281_run0 := by decide +kernel

private theorem box19941_16_gram281_run : box19941_16_gram261_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_16_gram281_run0 :=
  box19941_16_gram281_run0_eq

private def box19941_16_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram281_run0 0 0 1 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram281_left : Option (Grid 12) := box19941_16_gram281_leftRows.map Grid.ofRows
private theorem box19941_16_gram281_left_eq : splitChild? row19941Orientation.signs box19941_16_gram281_run0 0 0 1 11 (160753824860104) false = box19941_16_gram281_left := by decide +kernel

private def box19941_16_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram281_run0 0 0 1 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram281_right : Option (Grid 12) := box19941_16_gram281_rightRows.map Grid.ofRows
private theorem box19941_16_gram281_right_eq : splitChild? row19941Orientation.signs box19941_16_gram281_run0 0 0 1 11 (160753824860104) true = box19941_16_gram281_right := by decide +kernel

private def box19941_16_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram281_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_16_gram282_run0 : Option (Grid 12) := box19941_16_gram282_run0Rows.map Grid.ofRows
private theorem box19941_16_gram282_run0_eq : (box19941_16_gram281_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_16_gram282_run0 := by decide +kernel

private theorem box19941_16_gram282_run : box19941_16_gram281_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_16_gram282_run0 :=
  box19941_16_gram282_run0_eq

private def box19941_16_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram282_run0 0 0 4 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram282_left : Option (Grid 12) := box19941_16_gram282_leftRows.map Grid.ofRows
private theorem box19941_16_gram282_left_eq : splitChild? row19941Orientation.signs box19941_16_gram282_run0 0 0 4 11 (68405297885429) false = box19941_16_gram282_left := by decide +kernel

private def box19941_16_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram282_run0 0 0 4 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram282_right : Option (Grid 12) := box19941_16_gram282_rightRows.map Grid.ofRows
private theorem box19941_16_gram282_right_eq : splitChild? row19941Orientation.signs box19941_16_gram282_run0 0 0 4 11 (68405297885429) true = box19941_16_gram282_right := by decide +kernel

private def box19941_16_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram282_left.bind (run row19941Orientation.signs 32 0x3062635260525341504154ba43ba65a7b4a5a5b3a6536532a351632075ba54baa5b3b7a36052a34143b5a5b450b4b754b35454b3b0417431403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_16_gram283_run0 : Option (Grid 12) := box19941_16_gram283_run0Rows.map Grid.ofRows
private theorem box19941_16_gram283_run0_eq : (box19941_16_gram282_left.bind (run row19941Orientation.signs 32 0x3062635260525341504154ba43ba65a7b4a5a5b3a6536532a351632075ba54baa5b3b7a36052a34143b5a5b450b4b754b35454b3b0417431403143ba43b5a1b454b1)) = box19941_16_gram283_run0 := by decide +kernel

private def box19941_16_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram283_run0.bind (run row19941Orientation.signs 1 0x3062))).map Grid.toRows)
private def box19941_16_gram283_run32 : Option (Grid 12) := box19941_16_gram283_run32Rows.map Grid.ofRows
private theorem box19941_16_gram283_run32_eq : (box19941_16_gram283_run0.bind (run row19941Orientation.signs 1 0x3062)) = box19941_16_gram283_run32 := by decide +kernel

private theorem box19941_16_gram283_run : box19941_16_gram282_left.bind (run row19941Orientation.signs 33 0x3062635260525341504154ba43ba65a7b4a5a5b3a6536532a351632075ba54baa5b3b7a36052a34143b5a5b450b4b754b35454b3b0417431403143ba43b5a1b454b1) = box19941_16_gram283_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x3062635260525341504154ba43ba65a7b4a5a5b3a6536532a351632075ba54baa5b3b7a36052a34143b5a5b450b4b754b35454b3b0417431403143ba43b5a1b454b1 box19941_16_gram283_run0_eq (box19941_16_gram283_run32_eq)

def box19941_16_gram283 : Tree 12 := .close 33 0x3062635260525341504154ba43ba65a7b4a5a5b3a6536532a351632075ba54baa5b3b7a36052a34143b5a5b450b4b754b35454b3b0417431403143ba43b5a1b454b1
private theorem box19941_16_gram283_checked : box19941_16_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram282_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram283_run (by decide +kernel)

private theorem box19941_16_gram284_run : box19941_16_gram282_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram282_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram282_right

private def box19941_16_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram282_right 0 0 3 11 (-51472699697074) false).map Grid.toRows)
private def box19941_16_gram284_left : Option (Grid 12) := box19941_16_gram284_leftRows.map Grid.ofRows
private theorem box19941_16_gram284_left_eq : splitChild? row19941Orientation.signs box19941_16_gram282_right 0 0 3 11 (-51472699697074) false = box19941_16_gram284_left := by decide +kernel

private def box19941_16_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram282_right 0 0 3 11 (-51472699697074) true).map Grid.toRows)
private def box19941_16_gram284_right : Option (Grid 12) := box19941_16_gram284_rightRows.map Grid.ofRows
private theorem box19941_16_gram284_right_eq : splitChild? row19941Orientation.signs box19941_16_gram282_right 0 0 3 11 (-51472699697074) true = box19941_16_gram284_right := by decide +kernel

private def box19941_16_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram284_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_16_gram285_run0 : Option (Grid 12) := box19941_16_gram285_run0Rows.map Grid.ofRows
private theorem box19941_16_gram285_run0_eq : (box19941_16_gram284_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_16_gram285_run0 := by decide +kernel

private theorem box19941_16_gram285_run : box19941_16_gram284_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_16_gram285_run0 :=
  box19941_16_gram285_run0_eq

private def box19941_16_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram285_run0 0 0 4 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram285_left : Option (Grid 12) := box19941_16_gram285_leftRows.map Grid.ofRows
private theorem box19941_16_gram285_left_eq : splitChild? row19941Orientation.signs box19941_16_gram285_run0 0 0 4 11 (91492429629098) false = box19941_16_gram285_left := by decide +kernel

private def box19941_16_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram285_run0 0 0 4 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram285_right : Option (Grid 12) := box19941_16_gram285_rightRows.map Grid.ofRows
private theorem box19941_16_gram285_right_eq : splitChild? row19941Orientation.signs box19941_16_gram285_run0 0 0 4 11 (91492429629098) true = box19941_16_gram285_right := by decide +kernel

private def box19941_16_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram285_left.bind (run row19941Orientation.signs 12 0xa5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram286_run0 : Option (Grid 12) := box19941_16_gram286_run0Rows.map Grid.ofRows
private theorem box19941_16_gram286_run0_eq : (box19941_16_gram285_left.bind (run row19941Orientation.signs 12 0xa5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1)) = box19941_16_gram286_run0 := by decide +kernel

private theorem box19941_16_gram286_run : box19941_16_gram285_left.bind (run row19941Orientation.signs 12 0xa5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1) = box19941_16_gram286_run0 :=
  box19941_16_gram286_run0_eq

private def box19941_16_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram286_run0 0 0 1 11 (137666693116435) false).map Grid.toRows)
private def box19941_16_gram286_left : Option (Grid 12) := box19941_16_gram286_leftRows.map Grid.ofRows
private theorem box19941_16_gram286_left_eq : splitChild? row19941Orientation.signs box19941_16_gram286_run0 0 0 1 11 (137666693116435) false = box19941_16_gram286_left := by decide +kernel

private def box19941_16_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram286_run0 0 0 1 11 (137666693116435) true).map Grid.toRows)
private def box19941_16_gram286_right : Option (Grid 12) := box19941_16_gram286_rightRows.map Grid.ofRows
private theorem box19941_16_gram286_right_eq : splitChild? row19941Orientation.signs box19941_16_gram286_run0 0 0 1 11 (137666693116435) true = box19941_16_gram286_right := by decide +kernel

private def box19941_16_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram286_left.bind (run row19941Orientation.signs 18 0x5362635265a775b4a653653265716320612074a575b4b75460525041403143b574a554b1))).map Grid.toRows)
private def box19941_16_gram287_run0 : Option (Grid 12) := box19941_16_gram287_run0Rows.map Grid.ofRows
private theorem box19941_16_gram287_run0_eq : (box19941_16_gram286_left.bind (run row19941Orientation.signs 18 0x5362635265a775b4a653653265716320612074a575b4b75460525041403143b574a554b1)) = box19941_16_gram287_run0 := by decide +kernel

private theorem box19941_16_gram287_run : box19941_16_gram286_left.bind (run row19941Orientation.signs 18 0x5362635265a775b4a653653265716320612074a575b4b75460525041403143b574a554b1) = box19941_16_gram287_run0 :=
  box19941_16_gram287_run0_eq

def box19941_16_gram287 : Tree 12 := .close 18 0x5362635265a775b4a653653265716320612074a575b4b75460525041403143b574a554b1
private theorem box19941_16_gram287_checked : box19941_16_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram286_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram287_run (by decide +kernel)

private def box19941_16_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram286_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351403143b0632074a5a5b4a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_16_gram288_run0 : Option (Grid 12) := box19941_16_gram288_run0Rows.map Grid.ofRows
private theorem box19941_16_gram288_run0_eq : (box19941_16_gram286_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351403143b0632074a5a5b4a1b4605254b150b1b051b041)) = box19941_16_gram288_run0 := by decide +kernel

private theorem box19941_16_gram288_run : box19941_16_gram286_right.bind (run row19941Orientation.signs 23 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351403143b0632074a5a5b4a1b4605254b150b1b051b041) = box19941_16_gram288_run0 :=
  box19941_16_gram288_run0_eq

def box19941_16_gram288 : Tree 12 := .close 23 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351403143b0632074a5a5b4a1b4605254b150b1b051b041
private theorem box19941_16_gram288_checked : box19941_16_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram288_run (by decide +kernel)

def box19941_16_gram286 : Tree 12 := .split 12 0xa5b3a351a5b37541a3414031743043ba43b5a5b4a1b454b1 1 11 (137666693116435) box19941_16_gram287 box19941_16_gram288
private theorem box19941_16_gram286_checked : box19941_16_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram286_run box19941_16_gram286_left_eq box19941_16_gram286_right_eq box19941_16_gram287_checked box19941_16_gram288_checked

private def box19941_16_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram285_right.bind (run row19941Orientation.signs 5 0x4031435143baa5b454b1))).map Grid.toRows)
private def box19941_16_gram289_run0 : Option (Grid 12) := box19941_16_gram289_run0Rows.map Grid.ofRows
private theorem box19941_16_gram289_run0_eq : (box19941_16_gram285_right.bind (run row19941Orientation.signs 5 0x4031435143baa5b454b1)) = box19941_16_gram289_run0 := by decide +kernel

private theorem box19941_16_gram289_run : box19941_16_gram285_right.bind (run row19941Orientation.signs 5 0x4031435143baa5b454b1) = box19941_16_gram289_run0 :=
  box19941_16_gram289_run0_eq

private def box19941_16_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram289_run0 0 0 1 11 (137666693116435) false).map Grid.toRows)
private def box19941_16_gram289_left : Option (Grid 12) := box19941_16_gram289_leftRows.map Grid.ofRows
private theorem box19941_16_gram289_left_eq : splitChild? row19941Orientation.signs box19941_16_gram289_run0 0 0 1 11 (137666693116435) false = box19941_16_gram289_left := by decide +kernel

private def box19941_16_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram289_run0 0 0 1 11 (137666693116435) true).map Grid.toRows)
private def box19941_16_gram289_right : Option (Grid 12) := box19941_16_gram289_rightRows.map Grid.ofRows
private theorem box19941_16_gram289_right_eq : splitChild? row19941Orientation.signs box19941_16_gram289_run0 0 0 1 11 (137666693116435) true = box19941_16_gram289_right := by decide +kernel

private def box19941_16_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram289_left.bind (run row19941Orientation.signs 32 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5a37575b4a5b3b2536052b74150212130321074ba6571b7302130612021b570b4b754a354a5b3b253603243517541403143b0321074ba21b5a35454b1b051b721))).map Grid.toRows)
private def box19941_16_gram290_run0 : Option (Grid 12) := box19941_16_gram290_run0Rows.map Grid.ofRows
private theorem box19941_16_gram290_run0_eq : (box19941_16_gram289_left.bind (run row19941Orientation.signs 32 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5a37575b4a5b3b2536052b74150212130321074ba6571b7302130612021b570b4b754a354a5b3b253603243517541403143b0321074ba21b5a35454b1b051b721)) = box19941_16_gram290_run0 := by decide +kernel

private def box19941_16_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram290_run0.bind (run row19941Orientation.signs 25 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5))).map Grid.toRows)
private def box19941_16_gram290_run32 : Option (Grid 12) := box19941_16_gram290_run32Rows.map Grid.ofRows
private theorem box19941_16_gram290_run32_eq : (box19941_16_gram290_run0.bind (run row19941Orientation.signs 25 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5)) = box19941_16_gram290_run32 := by decide +kernel

private theorem box19941_16_gram290_run : box19941_16_gram289_left.bind (run row19941Orientation.signs 57 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5a37575b4a5b3b2536052b74150212130321074ba6571b7302130612021b570b4b754a354a5b3b253603243517541403143b0321074ba21b5a35454b1b051b721) = box19941_16_gram290_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5a37575b4a5b3b2536052b74150212130321074ba6571b7302130612021b570b4b754a354a5b3b253603243517541403143b0321074ba21b5a35454b1b051b721 box19941_16_gram290_run0_eq (box19941_16_gram290_run32_eq)

def box19941_16_gram290 : Tree 12 := .close 57 0x653263b0b630b62063203210b6a765a7a5b3a653b25321535362605265a775b4a5b3a6536532b671b7416320321074ba21b5a37575b4a5b3b2536052b74150212130321074ba6571b7302130612021b570b4b754a354a5b3b253603243517541403143b0321074ba21b5a35454b1b051b721
private theorem box19941_16_gram290_checked : box19941_16_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram289_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram290_run (by decide +kernel)

private def box19941_16_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram289_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653265716320612074baa354a5b36052a35143515041403143b0b73043baa1b454b1b0817081b051b341b72181b0))).map Grid.toRows)
private def box19941_16_gram291_run0 : Option (Grid 12) := box19941_16_gram291_run0Rows.map Grid.ofRows
private theorem box19941_16_gram291_run0_eq : (box19941_16_gram289_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653265716320612074baa354a5b36052a35143515041403143b0b73043baa1b454b1b0817081b051b341b72181b0)) = box19941_16_gram291_run0 := by decide +kernel

private theorem box19941_16_gram291_run : box19941_16_gram289_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653265716320612074baa354a5b36052a35143515041403143b0b73043baa1b454b1b0817081b051b341b72181b0) = box19941_16_gram291_run0 :=
  box19941_16_gram291_run0_eq

def box19941_16_gram291 : Tree 12 := .close 29 0x5362635265a775b4a5b3a653653265716320612074baa354a5b36052a35143515041403143b0b73043baa1b454b1b0817081b051b341b72181b0
private theorem box19941_16_gram291_checked : box19941_16_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram289_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram291_run (by decide +kernel)

def box19941_16_gram289 : Tree 12 := .split 5 0x4031435143baa5b454b1 1 11 (137666693116435) box19941_16_gram290 box19941_16_gram291
private theorem box19941_16_gram289_checked : box19941_16_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram289_run box19941_16_gram289_left_eq box19941_16_gram289_right_eq box19941_16_gram290_checked box19941_16_gram291_checked

def box19941_16_gram285 : Tree 12 := .split 1 0xb253 4 11 (91492429629098) box19941_16_gram286 box19941_16_gram289
private theorem box19941_16_gram285_checked : box19941_16_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram285_run box19941_16_gram285_left_eq box19941_16_gram285_right_eq box19941_16_gram286_checked box19941_16_gram289_checked

private def box19941_16_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram284_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253))).map Grid.toRows)
private def box19941_16_gram292_run0 : Option (Grid 12) := box19941_16_gram292_run0Rows.map Grid.ofRows
private theorem box19941_16_gram292_run0_eq : (box19941_16_gram284_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253)) = box19941_16_gram292_run0 := by decide +kernel

private theorem box19941_16_gram292_run : box19941_16_gram284_right.bind (run row19941Orientation.signs 8 0x632063b260b2b671b730b683b083b253) = box19941_16_gram292_run0 :=
  box19941_16_gram292_run0_eq

def box19941_16_gram292 : Tree 12 := .close 8 0x632063b260b2b671b730b683b083b253
private theorem box19941_16_gram292_checked : box19941_16_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram292_run (by decide +kernel)

def box19941_16_gram284 : Tree 12 := .split 0 0x0 3 11 (-51472699697074) box19941_16_gram285 box19941_16_gram292
private theorem box19941_16_gram284_checked : box19941_16_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram282_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram284_run box19941_16_gram284_left_eq box19941_16_gram284_right_eq box19941_16_gram285_checked box19941_16_gram292_checked

def box19941_16_gram282 : Tree 12 := .split 3 0x708181b0b051 4 11 (68405297885429) box19941_16_gram283 box19941_16_gram284
private theorem box19941_16_gram282_checked : box19941_16_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram281_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram282_run box19941_16_gram282_left_eq box19941_16_gram282_right_eq box19941_16_gram283_checked box19941_16_gram284_checked

private def box19941_16_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram281_right.bind (run row19941Orientation.signs 21 0x653263206052a532b73050b4a2b3b0817081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051))).map Grid.toRows)
private def box19941_16_gram293_run0 : Option (Grid 12) := box19941_16_gram293_run0Rows.map Grid.ofRows
private theorem box19941_16_gram293_run0_eq : (box19941_16_gram281_right.bind (run row19941Orientation.signs 21 0x653263206052a532b73050b4a2b3b0817081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051)) = box19941_16_gram293_run0 := by decide +kernel

private theorem box19941_16_gram293_run : box19941_16_gram281_right.bind (run row19941Orientation.signs 21 0x653263206052a532b73050b4a2b3b0817081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051) = box19941_16_gram293_run0 :=
  box19941_16_gram293_run0_eq

private def box19941_16_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram293_run0 0 0 4 11 (87242052557606) false).map Grid.toRows)
private def box19941_16_gram293_left : Option (Grid 12) := box19941_16_gram293_leftRows.map Grid.ofRows
private theorem box19941_16_gram293_left_eq : splitChild? row19941Orientation.signs box19941_16_gram293_run0 0 0 4 11 (87242052557606) false = box19941_16_gram293_left := by decide +kernel

private def box19941_16_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram293_run0 0 0 4 11 (87242052557606) true).map Grid.toRows)
private def box19941_16_gram293_right : Option (Grid 12) := box19941_16_gram293_rightRows.map Grid.ofRows
private theorem box19941_16_gram293_right_eq : splitChild? row19941Orientation.signs box19941_16_gram293_run0 0 0 4 11 (87242052557606) true = box19941_16_gram293_right := by decide +kernel

private def box19941_16_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram293_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4))).map Grid.toRows)
private def box19941_16_gram294_run0 : Option (Grid 12) := box19941_16_gram294_run0Rows.map Grid.ofRows
private theorem box19941_16_gram294_run0_eq : (box19941_16_gram293_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4)) = box19941_16_gram294_run0 := by decide +kernel

private theorem box19941_16_gram294_run : box19941_16_gram293_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4) = box19941_16_gram294_run0 :=
  box19941_16_gram294_run0_eq

def box19941_16_gram294 : Tree 12 := .close 6 0xa5b3b341a341a53143baa1b4
private theorem box19941_16_gram294_checked : box19941_16_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram293_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram294_run (by decide +kernel)

private def box19941_16_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram293_right.bind (run row19941Orientation.signs 19 0x30626352605265a775b450b475a4a5b3b7a3a653a351b3414031b73074ba43baa1b4a5b3b341))).map Grid.toRows)
private def box19941_16_gram295_run0 : Option (Grid 12) := box19941_16_gram295_run0Rows.map Grid.ofRows
private theorem box19941_16_gram295_run0_eq : (box19941_16_gram293_right.bind (run row19941Orientation.signs 19 0x30626352605265a775b450b475a4a5b3b7a3a653a351b3414031b73074ba43baa1b4a5b3b341)) = box19941_16_gram295_run0 := by decide +kernel

private theorem box19941_16_gram295_run : box19941_16_gram293_right.bind (run row19941Orientation.signs 19 0x30626352605265a775b450b475a4a5b3b7a3a653a351b3414031b73074ba43baa1b4a5b3b341) = box19941_16_gram295_run0 :=
  box19941_16_gram295_run0_eq

def box19941_16_gram295 : Tree 12 := .close 19 0x30626352605265a775b450b475a4a5b3b7a3a653a351b3414031b73074ba43baa1b4a5b3b341
private theorem box19941_16_gram295_checked : box19941_16_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram293_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram295_run (by decide +kernel)

def box19941_16_gram293 : Tree 12 := .split 21 0x653263206052a532b73050b4a2b3b0817081a34143ba43b5a2b5a5b4a1b481b3b25354b1b451b351b051 4 11 (87242052557606) box19941_16_gram294 box19941_16_gram295
private theorem box19941_16_gram293_checked : box19941_16_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram281_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram293_run box19941_16_gram293_left_eq box19941_16_gram293_right_eq box19941_16_gram294_checked box19941_16_gram295_checked

def box19941_16_gram281 : Tree 12 := .split 1 0xb083 1 11 (160753824860104) box19941_16_gram282 box19941_16_gram293
private theorem box19941_16_gram281_checked : box19941_16_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram261_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram281_run box19941_16_gram281_left_eq box19941_16_gram281_right_eq box19941_16_gram282_checked box19941_16_gram293_checked

def box19941_16_gram261 : Tree 12 := .split 0 0x0 3 11 (-80714364996055) box19941_16_gram262 box19941_16_gram281
private theorem box19941_16_gram261_checked : box19941_16_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram261_run box19941_16_gram261_left_eq box19941_16_gram261_right_eq box19941_16_gram262_checked box19941_16_gram281_checked

private theorem box19941_16_gram296_run : box19941_16_gram260_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram260_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram260_right

private def box19941_16_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_right 0 0 3 11 (-80714364996055) false).map Grid.toRows)
private def box19941_16_gram296_left : Option (Grid 12) := box19941_16_gram296_leftRows.map Grid.ofRows
private theorem box19941_16_gram296_left_eq : splitChild? row19941Orientation.signs box19941_16_gram260_right 0 0 3 11 (-80714364996055) false = box19941_16_gram296_left := by decide +kernel

private def box19941_16_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram260_right 0 0 3 11 (-80714364996055) true).map Grid.toRows)
private def box19941_16_gram296_right : Option (Grid 12) := box19941_16_gram296_rightRows.map Grid.ofRows
private theorem box19941_16_gram296_right_eq : splitChild? row19941Orientation.signs box19941_16_gram260_right 0 0 3 11 (-80714364996055) true = box19941_16_gram296_right := by decide +kernel

private def box19941_16_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram296_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731))).map Grid.toRows)
private def box19941_16_gram297_run0 : Option (Grid 12) := box19941_16_gram297_run0Rows.map Grid.ofRows
private theorem box19941_16_gram297_run0_eq : (box19941_16_gram296_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731)) = box19941_16_gram297_run0 := by decide +kernel

private theorem box19941_16_gram297_run : box19941_16_gram296_left.bind (run row19941Orientation.signs 5 0xb05174ba81b3b153b731) = box19941_16_gram297_run0 :=
  box19941_16_gram297_run0_eq

private def box19941_16_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram297_run0 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram297_left : Option (Grid 12) := box19941_16_gram297_leftRows.map Grid.ofRows
private theorem box19941_16_gram297_left_eq : splitChild? row19941Orientation.signs box19941_16_gram297_run0 0 0 4 11 (160753824860104) false = box19941_16_gram297_left := by decide +kernel

private def box19941_16_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram297_run0 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram297_right : Option (Grid 12) := box19941_16_gram297_rightRows.map Grid.ofRows
private theorem box19941_16_gram297_right_eq : splitChild? row19941Orientation.signs box19941_16_gram297_run0 0 0 4 11 (160753824860104) true = box19941_16_gram297_right := by decide +kernel

private def box19941_16_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram297_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_16_gram298_run0 : Option (Grid 12) := box19941_16_gram298_run0Rows.map Grid.ofRows
private theorem box19941_16_gram298_run0_eq : (box19941_16_gram297_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_16_gram298_run0 := by decide +kernel

private theorem box19941_16_gram298_run : box19941_16_gram297_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_16_gram298_run0 :=
  box19941_16_gram298_run0_eq

private def box19941_16_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram298_run0 0 0 1 11 (148432521193240) false).map Grid.toRows)
private def box19941_16_gram298_left : Option (Grid 12) := box19941_16_gram298_leftRows.map Grid.ofRows
private theorem box19941_16_gram298_left_eq : splitChild? row19941Orientation.signs box19941_16_gram298_run0 0 0 1 11 (148432521193240) false = box19941_16_gram298_left := by decide +kernel

private def box19941_16_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram298_run0 0 0 1 11 (148432521193240) true).map Grid.toRows)
private def box19941_16_gram298_right : Option (Grid 12) := box19941_16_gram298_rightRows.map Grid.ofRows
private theorem box19941_16_gram298_right_eq : splitChild? row19941Orientation.signs box19941_16_gram298_run0 0 0 1 11 (148432521193240) true = box19941_16_gram298_right := by decide +kernel

private def box19941_16_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram298_left.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b186919081867184719371b7418741904174ba81b964a797b4b7a487946194b97491748471b741874174ba64a797b491a4a974a174b74184b074bab251b051b741))).map Grid.toRows)
private def box19941_16_gram299_run0 : Option (Grid 12) := box19941_16_gram299_run0Rows.map Grid.ofRows
private theorem box19941_16_gram299_run0_eq : (box19941_16_gram298_left.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b186919081867184719371b7418741904174ba81b964a797b4b7a487946194b97491748471b741874174ba64a797b491a4a974a174b74184b074bab251b051b741)) = box19941_16_gram299_run0 := by decide +kernel

private def box19941_16_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram299_run0.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b1))).map Grid.toRows)
private def box19941_16_gram299_run32 : Option (Grid 12) := box19941_16_gram299_run32Rows.map Grid.ofRows
private theorem box19941_16_gram299_run32_eq : (box19941_16_gram299_run0.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b1)) = box19941_16_gram299_run32 := by decide +kernel

private def box19941_16_gram299_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram299_run32.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a4))).map Grid.toRows)
private def box19941_16_gram299_run64 : Option (Grid 12) := box19941_16_gram299_run64Rows.map Grid.ofRows
private theorem box19941_16_gram299_run64_eq : (box19941_16_gram299_run32.bind (run row19941Orientation.signs 32 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a4)) = box19941_16_gram299_run64 := by decide +kernel

private def box19941_16_gram299_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram299_run64.bind (run row19941Orientation.signs 12 0x2196927661b56184917465328691849163917291648184b0))).map Grid.toRows)
private def box19941_16_gram299_run96 : Option (Grid 12) := box19941_16_gram299_run96Rows.map Grid.ofRows
private theorem box19941_16_gram299_run96_eq : (box19941_16_gram299_run64.bind (run row19941Orientation.signs 12 0x2196927661b56184917465328691849163917291648184b0)) = box19941_16_gram299_run96 := by decide +kernel

private theorem box19941_16_gram299_run : box19941_16_gram298_left.bind (run row19941Orientation.signs 108 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b186919081867184719371b7418741904174ba81b964a797b4b7a487946194b97491748471b741874174ba64a797b491a4a974a174b74184b074bab251b051b741) = box19941_16_gram299_run96 :=
  run_from_eq row19941Orientation.signs 32 76 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b186919081867184719371b7418741904174ba81b964a797b4b7a487946194b97491748471b741874174ba64a797b491a4a974a174b74184b074bab251b051b741 box19941_16_gram299_run0_eq (run_from_eq row19941Orientation.signs 32 44 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b1 box19941_16_gram299_run32_eq (run_from_eq row19941Orientation.signs 32 12 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a4 box19941_16_gram299_run64_eq (box19941_16_gram299_run96_eq)))

def box19941_16_gram299 : Tree 12 := .close 108 0x2196927661b56184917465328691849163917291648184b0819097402130612093109210321074ba2196b7a4709460946184917481749074b0738073906286919761b341923184b06480612074ba81b960b9b6a764a7b7a487946184b974a67491749074b0738073906286914391709184719371b74187419231648074ba81b993b864a797b4b7a4879461947094b97491749074906292b186919081867184719371b7418741904174ba81b964a797b4b7a487946194b97491748471b741874174ba64a797b491a4a974a174b74184b074bab251b051b741
private theorem box19941_16_gram299_checked : box19941_16_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram298_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram299_run (by decide +kernel)

private def box19941_16_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram298_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram300_run0 : Option (Grid 12) := box19941_16_gram300_run0Rows.map Grid.ofRows
private theorem box19941_16_gram300_run0_eq : (box19941_16_gram298_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram300_run0 := by decide +kernel

private theorem box19941_16_gram300_run : box19941_16_gram298_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram300_run0 :=
  box19941_16_gram300_run0_eq

def box19941_16_gram300 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram300_checked : box19941_16_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram298_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram300_run (by decide +kernel)

def box19941_16_gram298 : Tree 12 := .split 1 0x74ba 1 11 (148432521193240) box19941_16_gram299 box19941_16_gram300
private theorem box19941_16_gram298_checked : box19941_16_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram297_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram298_run box19941_16_gram298_left_eq box19941_16_gram298_right_eq box19941_16_gram299_checked box19941_16_gram300_checked

private def box19941_16_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram297_right.bind (run row19941Orientation.signs 13 0x819491749783874174ba84b974b993b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_16_gram301_run0 : Option (Grid 12) := box19941_16_gram301_run0Rows.map Grid.ofRows
private theorem box19941_16_gram301_run0_eq : (box19941_16_gram297_right.bind (run row19941Orientation.signs 13 0x819491749783874174ba84b974b993b8b7a4b974b783874184b0)) = box19941_16_gram301_run0 := by decide +kernel

private theorem box19941_16_gram301_run : box19941_16_gram297_right.bind (run row19941Orientation.signs 13 0x819491749783874174ba84b974b993b8b7a4b974b783874184b0) = box19941_16_gram301_run0 :=
  box19941_16_gram301_run0_eq

def box19941_16_gram301 : Tree 12 := .close 13 0x819491749783874174ba84b974b993b8b7a4b974b783874184b0
private theorem box19941_16_gram301_checked : box19941_16_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram297_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram301_run (by decide +kernel)

def box19941_16_gram297 : Tree 12 := .split 5 0xb05174ba81b3b153b731 4 11 (160753824860104) box19941_16_gram298 box19941_16_gram301
private theorem box19941_16_gram297_checked : box19941_16_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram296_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram297_run box19941_16_gram297_left_eq box19941_16_gram297_right_eq box19941_16_gram298_checked box19941_16_gram301_checked

private def box19941_16_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram296_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_16_gram302_run0 : Option (Grid 12) := box19941_16_gram302_run0Rows.map Grid.ofRows
private theorem box19941_16_gram302_run0_eq : (box19941_16_gram296_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_16_gram302_run0 := by decide +kernel

private theorem box19941_16_gram302_run : box19941_16_gram296_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_16_gram302_run0 :=
  box19941_16_gram302_run0_eq

private def box19941_16_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram302_run0 0 0 1 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram302_left : Option (Grid 12) := box19941_16_gram302_leftRows.map Grid.ofRows
private theorem box19941_16_gram302_left_eq : splitChild? row19941Orientation.signs box19941_16_gram302_run0 0 0 1 11 (160753824860104) false = box19941_16_gram302_left := by decide +kernel

private def box19941_16_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram302_run0 0 0 1 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram302_right : Option (Grid 12) := box19941_16_gram302_rightRows.map Grid.ofRows
private theorem box19941_16_gram302_right_eq : splitChild? row19941Orientation.signs box19941_16_gram302_run0 0 0 1 11 (160753824860104) true = box19941_16_gram302_right := by decide +kernel

private def box19941_16_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram302_left.bind (run row19941Orientation.signs 5 0x708181b0b671b051b721))).map Grid.toRows)
private def box19941_16_gram303_run0 : Option (Grid 12) := box19941_16_gram303_run0Rows.map Grid.ofRows
private theorem box19941_16_gram303_run0_eq : (box19941_16_gram302_left.bind (run row19941Orientation.signs 5 0x708181b0b671b051b721)) = box19941_16_gram303_run0 := by decide +kernel

private theorem box19941_16_gram303_run : box19941_16_gram302_left.bind (run row19941Orientation.signs 5 0x708181b0b671b051b721) = box19941_16_gram303_run0 :=
  box19941_16_gram303_run0_eq

private def box19941_16_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram303_run0 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram303_left : Option (Grid 12) := box19941_16_gram303_leftRows.map Grid.ofRows
private theorem box19941_16_gram303_left_eq : splitChild? row19941Orientation.signs box19941_16_gram303_run0 0 0 4 11 (160753824860104) false = box19941_16_gram303_left := by decide +kernel

private def box19941_16_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram303_run0 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram303_right : Option (Grid 12) := box19941_16_gram303_rightRows.map Grid.ofRows
private theorem box19941_16_gram303_right_eq : splitChild? row19941Orientation.signs box19941_16_gram303_run0 0 0 4 11 (160753824860104) true = box19941_16_gram303_right := by decide +kernel

private theorem box19941_16_gram304_run : box19941_16_gram303_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram303_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram303_left

private def box19941_16_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram303_left 0 0 3 11 (-51472699697074) false).map Grid.toRows)
private def box19941_16_gram304_left : Option (Grid 12) := box19941_16_gram304_leftRows.map Grid.ofRows
private theorem box19941_16_gram304_left_eq : splitChild? row19941Orientation.signs box19941_16_gram303_left 0 0 3 11 (-51472699697074) false = box19941_16_gram304_left := by decide +kernel

private def box19941_16_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram303_left 0 0 3 11 (-51472699697074) true).map Grid.toRows)
private def box19941_16_gram304_right : Option (Grid 12) := box19941_16_gram304_rightRows.map Grid.ofRows
private theorem box19941_16_gram304_right_eq : splitChild? row19941Orientation.signs box19941_16_gram303_left 0 0 3 11 (-51472699697074) true = box19941_16_gram304_right := by decide +kernel

private def box19941_16_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram304_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_16_gram305_run0 : Option (Grid 12) := box19941_16_gram305_run0Rows.map Grid.ofRows
private theorem box19941_16_gram305_run0_eq : (box19941_16_gram304_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_16_gram305_run0 := by decide +kernel

private theorem box19941_16_gram305_run : box19941_16_gram304_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_16_gram305_run0 :=
  box19941_16_gram305_run0_eq

private def box19941_16_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram305_run0 0 0 1 11 (137666693116435) false).map Grid.toRows)
private def box19941_16_gram305_left : Option (Grid 12) := box19941_16_gram305_leftRows.map Grid.ofRows
private theorem box19941_16_gram305_left_eq : splitChild? row19941Orientation.signs box19941_16_gram305_run0 0 0 1 11 (137666693116435) false = box19941_16_gram305_left := by decide +kernel

private def box19941_16_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram305_run0 0 0 1 11 (137666693116435) true).map Grid.toRows)
private def box19941_16_gram305_right : Option (Grid 12) := box19941_16_gram305_rightRows.map Grid.ofRows
private theorem box19941_16_gram305_right_eq : splitChild? row19941Orientation.signs box19941_16_gram305_run0 0 0 1 11 (137666693116435) true = box19941_16_gram305_right := by decide +kernel

private def box19941_16_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram305_left.bind (run row19941Orientation.signs 23 0xb362b6326391b2912130321021b993b8b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab721))).map Grid.toRows)
private def box19941_16_gram306_run0 : Option (Grid 12) := box19941_16_gram306_run0Rows.map Grid.ofRows
private theorem box19941_16_gram306_run0_eq : (box19941_16_gram305_left.bind (run row19941Orientation.signs 23 0xb362b6326391b2912130321021b993b8b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab721)) = box19941_16_gram306_run0 := by decide +kernel

private theorem box19941_16_gram306_run : box19941_16_gram305_left.bind (run row19941Orientation.signs 23 0xb362b6326391b2912130321021b993b8b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab721) = box19941_16_gram306_run0 :=
  box19941_16_gram306_run0_eq

def box19941_16_gram306 : Tree 12 := .close 23 0xb362b6326391b2912130321021b993b8b6a7b974a67491749783b74174ba93b8b97487b3b74174bab74174bab721
private theorem box19941_16_gram306_checked : box19941_16_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram305_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram306_run (by decide +kernel)

private def box19941_16_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram305_right.bind (run row19941Orientation.signs 32 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081b6719271b7419041973174ba93b8a3b7b97491749783b741874184b074ba93b891b595a4b974a974a5b3a5b1b0818471b74174baa3b7a1b481b354b1b051b731))).map Grid.toRows)
private def box19941_16_gram307_run0 : Option (Grid 12) := box19941_16_gram307_run0Rows.map Grid.ofRows
private theorem box19941_16_gram307_run0_eq : (box19941_16_gram305_right.bind (run row19941Orientation.signs 32 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081b6719271b7419041973174ba93b8a3b7b97491749783b741874184b074ba93b891b595a4b974a974a5b3a5b1b0818471b74174baa3b7a1b481b354b1b051b731)) = box19941_16_gram307_run0 := by decide +kernel

private def box19941_16_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram307_run0.bind (run row19941Orientation.signs 17 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081))).map Grid.toRows)
private def box19941_16_gram307_run32 : Option (Grid 12) := box19941_16_gram307_run32Rows.map Grid.ofRows
private theorem box19941_16_gram307_run32_eq : (box19941_16_gram307_run0.bind (run row19941Orientation.signs 17 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081)) = box19941_16_gram307_run32 := by decide +kernel

private theorem box19941_16_gram307_run : box19941_16_gram305_right.bind (run row19941Orientation.signs 49 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081b6719271b7419041973174ba93b8a3b7b97491749783b741874184b074ba93b891b595a4b974a974a5b3a5b1b0818471b74174baa3b7a1b481b354b1b051b731) = box19941_16_gram307_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081b6719271b7419041973174ba93b8a3b7b97491749783b741874184b074ba93b891b595a4b974a974a5b3a5b1b0818471b74174baa3b7a1b481b354b1b051b731 box19941_16_gram307_run0_eq (box19941_16_gram307_run32_eq)

def box19941_16_gram307 : Tree 12 := .close 49 0xb362b34163b0431063b8b6a740977094a65390b29062b632653263914391b9819081b6719271b7419041973174ba93b8a3b7b97491749783b741874184b074ba93b891b595a4b974a974a5b3a5b1b0818471b74174baa3b7a1b481b354b1b051b731
private theorem box19941_16_gram307_checked : box19941_16_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram305_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram307_run (by decide +kernel)

def box19941_16_gram305 : Tree 12 := .split 1 0xb253 1 11 (137666693116435) box19941_16_gram306 box19941_16_gram307
private theorem box19941_16_gram305_checked : box19941_16_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram304_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram305_run box19941_16_gram305_left_eq box19941_16_gram305_right_eq box19941_16_gram306_checked box19941_16_gram307_checked

private def box19941_16_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_16_gram308_run0 : Option (Grid 12) := box19941_16_gram308_run0Rows.map Grid.ofRows
private theorem box19941_16_gram308_run0_eq : (box19941_16_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_16_gram308_run0 := by decide +kernel

private theorem box19941_16_gram308_run : box19941_16_gram304_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_16_gram308_run0 :=
  box19941_16_gram308_run0_eq

def box19941_16_gram308 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_16_gram308_checked : box19941_16_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram304_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram308_run (by decide +kernel)

def box19941_16_gram304 : Tree 12 := .split 0 0x0 3 11 (-51472699697074) box19941_16_gram305 box19941_16_gram308
private theorem box19941_16_gram304_checked : box19941_16_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram303_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram304_run box19941_16_gram304_left_eq box19941_16_gram304_right_eq box19941_16_gram305_checked box19941_16_gram308_checked

private def box19941_16_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram303_right.bind (run row19941Orientation.signs 2 0xb9a484b0))).map Grid.toRows)
private def box19941_16_gram309_run0 : Option (Grid 12) := box19941_16_gram309_run0Rows.map Grid.ofRows
private theorem box19941_16_gram309_run0_eq : (box19941_16_gram303_right.bind (run row19941Orientation.signs 2 0xb9a484b0)) = box19941_16_gram309_run0 := by decide +kernel

private theorem box19941_16_gram309_run : box19941_16_gram303_right.bind (run row19941Orientation.signs 2 0xb9a484b0) = box19941_16_gram309_run0 :=
  box19941_16_gram309_run0_eq

private def box19941_16_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram309_run0 0 0 3 11 (-51472699697074) false).map Grid.toRows)
private def box19941_16_gram309_left : Option (Grid 12) := box19941_16_gram309_leftRows.map Grid.ofRows
private theorem box19941_16_gram309_left_eq : splitChild? row19941Orientation.signs box19941_16_gram309_run0 0 0 3 11 (-51472699697074) false = box19941_16_gram309_left := by decide +kernel

private def box19941_16_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram309_run0 0 0 3 11 (-51472699697074) true).map Grid.toRows)
private def box19941_16_gram309_right : Option (Grid 12) := box19941_16_gram309_rightRows.map Grid.ofRows
private theorem box19941_16_gram309_right_eq : splitChild? row19941Orientation.signs box19941_16_gram309_run0 0 0 3 11 (-51472699697074) true = box19941_16_gram309_right := by decide +kernel

private def box19941_16_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram309_left.bind (run row19941Orientation.signs 2 0x81b3b731))).map Grid.toRows)
private def box19941_16_gram310_run0 : Option (Grid 12) := box19941_16_gram310_run0Rows.map Grid.ofRows
private theorem box19941_16_gram310_run0_eq : (box19941_16_gram309_left.bind (run row19941Orientation.signs 2 0x81b3b731)) = box19941_16_gram310_run0 := by decide +kernel

private theorem box19941_16_gram310_run : box19941_16_gram309_left.bind (run row19941Orientation.signs 2 0x81b3b731) = box19941_16_gram310_run0 :=
  box19941_16_gram310_run0_eq

private def box19941_16_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram310_run0 0 0 4 11 (183840956603773) false).map Grid.toRows)
private def box19941_16_gram310_left : Option (Grid 12) := box19941_16_gram310_leftRows.map Grid.ofRows
private theorem box19941_16_gram310_left_eq : splitChild? row19941Orientation.signs box19941_16_gram310_run0 0 0 4 11 (183840956603773) false = box19941_16_gram310_left := by decide +kernel

private def box19941_16_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram310_run0 0 0 4 11 (183840956603773) true).map Grid.toRows)
private def box19941_16_gram310_right : Option (Grid 12) := box19941_16_gram310_rightRows.map Grid.ofRows
private theorem box19941_16_gram310_right_eq : splitChild? row19941Orientation.signs box19941_16_gram310_run0 0 0 4 11 (183840956603773) true = box19941_16_gram310_right := by decide +kernel

private def box19941_16_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram310_left.bind (run row19941Orientation.signs 11 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4))).map Grid.toRows)
private def box19941_16_gram311_run0 : Option (Grid 12) := box19941_16_gram311_run0Rows.map Grid.ofRows
private theorem box19941_16_gram311_run0_eq : (box19941_16_gram310_left.bind (run row19941Orientation.signs 11 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4)) = box19941_16_gram311_run0 := by decide +kernel

private theorem box19941_16_gram311_run : box19941_16_gram310_left.bind (run row19941Orientation.signs 11 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4) = box19941_16_gram311_run0 :=
  box19941_16_gram311_run0_eq

def box19941_16_gram311 : Tree 12 := .close 11 0x91a7a97491749783874174bab74174ba93b8a9b4a1b4
private theorem box19941_16_gram311_checked : box19941_16_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram310_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram311_run (by decide +kernel)

private def box19941_16_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram310_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_16_gram312_run0 : Option (Grid 12) := box19941_16_gram312_run0Rows.map Grid.ofRows
private theorem box19941_16_gram312_run0_eq : (box19941_16_gram310_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_16_gram312_run0 := by decide +kernel

private theorem box19941_16_gram312_run : box19941_16_gram310_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_16_gram312_run0 :=
  box19941_16_gram312_run0_eq

def box19941_16_gram312 : Tree 12 := .close 1 0xb084
private theorem box19941_16_gram312_checked : box19941_16_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram310_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram312_run (by decide +kernel)

def box19941_16_gram310 : Tree 12 := .split 2 0x81b3b731 4 11 (183840956603773) box19941_16_gram311 box19941_16_gram312
private theorem box19941_16_gram310_checked : box19941_16_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram309_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram310_run box19941_16_gram310_left_eq box19941_16_gram310_right_eq box19941_16_gram311_checked box19941_16_gram312_checked

private def box19941_16_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram309_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253))).map Grid.toRows)
private def box19941_16_gram313_run0 : Option (Grid 12) := box19941_16_gram313_run0Rows.map Grid.ofRows
private theorem box19941_16_gram313_run0_eq : (box19941_16_gram309_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253)) = box19941_16_gram313_run0 := by decide +kernel

private theorem box19941_16_gram313_run : box19941_16_gram309_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253) = box19941_16_gram313_run0 :=
  box19941_16_gram313_run0_eq

def box19941_16_gram313 : Tree 12 := .close 9 0xb362b652653232b063b993b8b683b083b253
private theorem box19941_16_gram313_checked : box19941_16_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram309_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram313_run (by decide +kernel)

def box19941_16_gram309 : Tree 12 := .split 2 0xb9a484b0 3 11 (-51472699697074) box19941_16_gram310 box19941_16_gram313
private theorem box19941_16_gram309_checked : box19941_16_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram303_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram309_run box19941_16_gram309_left_eq box19941_16_gram309_right_eq box19941_16_gram310_checked box19941_16_gram313_checked

def box19941_16_gram303 : Tree 12 := .split 5 0x708181b0b671b051b721 4 11 (160753824860104) box19941_16_gram304 box19941_16_gram309
private theorem box19941_16_gram303_checked : box19941_16_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram302_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram303_run box19941_16_gram303_left_eq box19941_16_gram303_right_eq box19941_16_gram304_checked box19941_16_gram309_checked

private theorem box19941_16_gram314_run : box19941_16_gram302_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram302_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram302_right

private def box19941_16_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram302_right 0 0 4 11 (160753824860104) false).map Grid.toRows)
private def box19941_16_gram314_left : Option (Grid 12) := box19941_16_gram314_leftRows.map Grid.ofRows
private theorem box19941_16_gram314_left_eq : splitChild? row19941Orientation.signs box19941_16_gram302_right 0 0 4 11 (160753824860104) false = box19941_16_gram314_left := by decide +kernel

private def box19941_16_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram302_right 0 0 4 11 (160753824860104) true).map Grid.toRows)
private def box19941_16_gram314_right : Option (Grid 12) := box19941_16_gram314_rightRows.map Grid.ofRows
private theorem box19941_16_gram314_right_eq : splitChild? row19941Orientation.signs box19941_16_gram302_right 0 0 4 11 (160753824860104) true = box19941_16_gram314_right := by decide +kernel

private def box19941_16_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram314_left.bind (run row19941Orientation.signs 31 0xb683615265326381615265326381615265326381615265326381615265326381615265326381615265326381615265326381618381b3b253b341435154b1))).map Grid.toRows)
private def box19941_16_gram315_run0 : Option (Grid 12) := box19941_16_gram315_run0Rows.map Grid.ofRows
private theorem box19941_16_gram315_run0_eq : (box19941_16_gram314_left.bind (run row19941Orientation.signs 31 0xb683615265326381615265326381615265326381615265326381615265326381615265326381615265326381615265326381618381b3b253b341435154b1)) = box19941_16_gram315_run0 := by decide +kernel

private theorem box19941_16_gram315_run : box19941_16_gram314_left.bind (run row19941Orientation.signs 31 0xb683615265326381615265326381615265326381615265326381615265326381615265326381615265326381615265326381618381b3b253b341435154b1) = box19941_16_gram315_run0 :=
  box19941_16_gram315_run0_eq

private def box19941_16_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram315_run0 0 0 1 11 (183840956603773) false).map Grid.toRows)
private def box19941_16_gram315_left : Option (Grid 12) := box19941_16_gram315_leftRows.map Grid.ofRows
private theorem box19941_16_gram315_left_eq : splitChild? row19941Orientation.signs box19941_16_gram315_run0 0 0 1 11 (183840956603773) false = box19941_16_gram315_left := by decide +kernel

private def box19941_16_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram315_run0 0 0 1 11 (183840956603773) true).map Grid.toRows)
private def box19941_16_gram315_right : Option (Grid 12) := box19941_16_gram315_rightRows.map Grid.ofRows
private theorem box19941_16_gram315_right_eq : splitChild? row19941Orientation.signs box19941_16_gram315_run0 0 0 1 11 (183840956603773) true = box19941_16_gram315_right := by decide +kernel

private def box19941_16_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram315_left.bind (run row19941Orientation.signs 17 0xb863b65363b2b362653263b032b0b6306320b68360b2b652605250b16381b081b051))).map Grid.toRows)
private def box19941_16_gram316_run0 : Option (Grid 12) := box19941_16_gram316_run0Rows.map Grid.ofRows
private theorem box19941_16_gram316_run0_eq : (box19941_16_gram315_left.bind (run row19941Orientation.signs 17 0xb863b65363b2b362653263b032b0b6306320b68360b2b652605250b16381b081b051)) = box19941_16_gram316_run0 := by decide +kernel

private theorem box19941_16_gram316_run : box19941_16_gram315_left.bind (run row19941Orientation.signs 17 0xb863b65363b2b362653263b032b0b6306320b68360b2b652605250b16381b081b051) = box19941_16_gram316_run0 :=
  box19941_16_gram316_run0_eq

def box19941_16_gram316 : Tree 12 := .close 17 0xb863b65363b2b362653263b032b0b6306320b68360b2b652605250b16381b081b051
private theorem box19941_16_gram316_checked : box19941_16_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram315_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram316_run (by decide +kernel)

private def box19941_16_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram315_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram317_run0 : Option (Grid 12) := box19941_16_gram317_run0Rows.map Grid.ofRows
private theorem box19941_16_gram317_run0_eq : (box19941_16_gram315_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram317_run0 := by decide +kernel

private theorem box19941_16_gram317_run : box19941_16_gram315_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram317_run0 :=
  box19941_16_gram317_run0_eq

def box19941_16_gram317 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram317_checked : box19941_16_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram315_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram317_run (by decide +kernel)

def box19941_16_gram315 : Tree 12 := .split 31 0xb683615265326381615265326381615265326381615265326381615265326381615265326381615265326381615265326381618381b3b253b341435154b1 1 11 (183840956603773) box19941_16_gram316 box19941_16_gram317
private theorem box19941_16_gram315_checked : box19941_16_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram314_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram315_run box19941_16_gram315_left_eq box19941_16_gram315_right_eq box19941_16_gram316_checked box19941_16_gram317_checked

private def box19941_16_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram314_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_16_gram318_run0 : Option (Grid 12) := box19941_16_gram318_run0Rows.map Grid.ofRows
private theorem box19941_16_gram318_run0_eq : (box19941_16_gram314_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_16_gram318_run0 := by decide +kernel

private theorem box19941_16_gram318_run : box19941_16_gram314_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_16_gram318_run0 :=
  box19941_16_gram318_run0_eq

def box19941_16_gram318 : Tree 12 := .close 1 0x41b8
private theorem box19941_16_gram318_checked : box19941_16_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram318_run (by decide +kernel)

def box19941_16_gram314 : Tree 12 := .split 0 0x0 4 11 (160753824860104) box19941_16_gram315 box19941_16_gram318
private theorem box19941_16_gram314_checked : box19941_16_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram302_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram314_run box19941_16_gram314_left_eq box19941_16_gram314_right_eq box19941_16_gram315_checked box19941_16_gram318_checked

def box19941_16_gram302 : Tree 12 := .split 1 0xb253 1 11 (160753824860104) box19941_16_gram303 box19941_16_gram314
private theorem box19941_16_gram302_checked : box19941_16_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram302_run box19941_16_gram302_left_eq box19941_16_gram302_right_eq box19941_16_gram303_checked box19941_16_gram314_checked

def box19941_16_gram296 : Tree 12 := .split 0 0x0 3 11 (-80714364996055) box19941_16_gram297 box19941_16_gram302
private theorem box19941_16_gram296_checked : box19941_16_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram260_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram296_run box19941_16_gram296_left_eq box19941_16_gram296_right_eq box19941_16_gram297_checked box19941_16_gram302_checked

def box19941_16_gram260 : Tree 12 := .split 20 0x612032107253615321536052753260326571b25150212130632061203210215360526032b3515021 4 11 (114579561372767) box19941_16_gram261 box19941_16_gram296
theorem box19941_16_gram260_checked : box19941_16_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram260_run box19941_16_gram260_left_eq box19941_16_gram260_right_eq box19941_16_gram261_checked box19941_16_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
