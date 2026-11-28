module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box8141_2_start : Option (Grid 12) := box8141_2_startRows.map Grid.ofRows
private theorem box8141_2_start_eq : (some (angleStart row8141Pattern row8141Cuts (204526754952379, 204896190859312))) = box8141_2_start := by decide +kernel

private def box8141_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_start.bind (run row8141Orientation.signs 24 0x72b6a486b2a592a5a685a28585ba65b8b598714343714021321085bab5987598b3988397214085ba87b9a9b896745142))).map Grid.toRows)
private def box8141_2_gram0_run0 : Option (Grid 12) := box8141_2_gram0_run0Rows.map Grid.ofRows
private theorem box8141_2_gram0_run0_eq : (box8141_2_start.bind (run row8141Orientation.signs 24 0x72b6a486b2a592a5a685a28585ba65b8b598714343714021321085bab5987598b3988397214085ba87b9a9b896745142)) = box8141_2_gram0_run0 := by decide +kernel

private theorem box8141_2_gram0_run : box8141_2_start.bind (run row8141Orientation.signs 24 0x72b6a486b2a592a5a685a28585ba65b8b598714343714021321085bab5987598b3988397214085ba87b9a9b896745142) = box8141_2_gram0_run0 :=
  box8141_2_gram0_run0_eq

private def box8141_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram0_run0 0 0 1 9 (113938310206462) false).map Grid.toRows)
private def box8141_2_gram0_left : Option (Grid 12) := box8141_2_gram0_leftRows.map Grid.ofRows
private theorem box8141_2_gram0_left_eq : splitChild? row8141Orientation.signs box8141_2_gram0_run0 0 0 1 9 (113938310206462) false = box8141_2_gram0_left := by decide +kernel

private def box8141_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram0_run0 0 0 1 9 (113938310206462) true).map Grid.toRows)
private def box8141_2_gram0_right : Option (Grid 12) := box8141_2_gram0_rightRows.map Grid.ofRows
private theorem box8141_2_gram0_right_eq : splitChild? row8141Orientation.signs box8141_2_gram0_run0 0 0 1 9 (113938310206462) true = box8141_2_gram0_right := by decide +kernel

private def box8141_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b7964176b996b776b996b776b996b776b9))).map Grid.toRows)
private def box8141_2_gram1_run0 : Option (Grid 12) := box8141_2_gram1_run0Rows.map Grid.ofRows
private theorem box8141_2_gram1_run0_eq : (box8141_2_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b7964176b996b776b996b776b996b776b9)) = box8141_2_gram1_run0 := by decide +kernel

private theorem box8141_2_gram1_run : box8141_2_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b7964176b996b776b996b776b996b776b9) = box8141_2_gram1_run0 :=
  box8141_2_gram1_run0_eq

private def box8141_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram1_run0 0 0 1 7 (77448641356741) false).map Grid.toRows)
private def box8141_2_gram1_left : Option (Grid 12) := box8141_2_gram1_leftRows.map Grid.ofRows
private theorem box8141_2_gram1_left_eq : splitChild? row8141Orientation.signs box8141_2_gram1_run0 0 0 1 7 (77448641356741) false = box8141_2_gram1_left := by decide +kernel

private def box8141_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram1_run0 0 0 1 7 (77448641356741) true).map Grid.toRows)
private def box8141_2_gram1_right : Option (Grid 12) := box8141_2_gram1_rightRows.map Grid.ofRows
private theorem box8141_2_gram1_right_eq : splitChild? row8141Orientation.signs box8141_2_gram1_run0 0 0 1 7 (77448641356741) true = box8141_2_gram1_right := by decide +kernel

private def box8141_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram1_left.bind (run row8141Orientation.signs 6 0x324032102140437140717031))).map Grid.toRows)
private def box8141_2_gram2_run0 : Option (Grid 12) := box8141_2_gram2_run0Rows.map Grid.ofRows
private theorem box8141_2_gram2_run0_eq : (box8141_2_gram1_left.bind (run row8141Orientation.signs 6 0x324032102140437140717031)) = box8141_2_gram2_run0 := by decide +kernel

private theorem box8141_2_gram2_run : box8141_2_gram1_left.bind (run row8141Orientation.signs 6 0x324032102140437140717031) = box8141_2_gram2_run0 :=
  box8141_2_gram2_run0_eq

private def box8141_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram2_run0 0 0 1 9 (69764283774087) false).map Grid.toRows)
private def box8141_2_gram2_left : Option (Grid 12) := box8141_2_gram2_leftRows.map Grid.ofRows
private theorem box8141_2_gram2_left_eq : splitChild? row8141Orientation.signs box8141_2_gram2_run0 0 0 1 9 (69764283774087) false = box8141_2_gram2_left := by decide +kernel

private def box8141_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram2_run0 0 0 1 9 (69764283774087) true).map Grid.toRows)
private def box8141_2_gram2_right : Option (Grid 12) := box8141_2_gram2_rightRows.map Grid.ofRows
private theorem box8141_2_gram2_right_eq : splitChild? row8141Orientation.signs box8141_2_gram2_run0 0 0 1 9 (69764283774087) true = box8141_2_gram2_right := by decide +kernel

private def box8141_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram2_left.bind (run row8141Orientation.signs 8 0x21767295729421937691329196719231))).map Grid.toRows)
private def box8141_2_gram3_run0 : Option (Grid 12) := box8141_2_gram3_run0Rows.map Grid.ofRows
private theorem box8141_2_gram3_run0_eq : (box8141_2_gram2_left.bind (run row8141Orientation.signs 8 0x21767295729421937691329196719231)) = box8141_2_gram3_run0 := by decide +kernel

private theorem box8141_2_gram3_run : box8141_2_gram2_left.bind (run row8141Orientation.signs 8 0x21767295729421937691329196719231) = box8141_2_gram3_run0 :=
  box8141_2_gram3_run0_eq

def box8141_2_gram3 : Tree 12 := .close 8 0x21767295729421937691329196719231
private theorem box8141_2_gram3_checked : box8141_2_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_2_gram3_run (by decide +kernel)

private def box8141_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641))).map Grid.toRows)
private def box8141_2_gram4_run0 : Option (Grid 12) := box8141_2_gram4_run0Rows.map Grid.ofRows
private theorem box8141_2_gram4_run0_eq : (box8141_2_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641)) = box8141_2_gram4_run0 := by decide +kernel

private theorem box8141_2_gram4_run : box8141_2_gram2_right.bind (run row8141Orientation.signs 7 0x96b776b996b776b9b198b1949641) = box8141_2_gram4_run0 :=
  box8141_2_gram4_run0_eq

private def box8141_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram4_run0 0 0 1 7 (46601085640313) false).map Grid.toRows)
private def box8141_2_gram4_left : Option (Grid 12) := box8141_2_gram4_leftRows.map Grid.ofRows
private theorem box8141_2_gram4_left_eq : splitChild? row8141Orientation.signs box8141_2_gram4_run0 0 0 1 7 (46601085640313) false = box8141_2_gram4_left := by decide +kernel

private def box8141_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram4_run0 0 0 1 7 (46601085640313) true).map Grid.toRows)
private def box8141_2_gram4_right : Option (Grid 12) := box8141_2_gram4_rightRows.map Grid.ofRows
private theorem box8141_2_gram4_right_eq : splitChild? row8141Orientation.signs box8141_2_gram4_run0 0 0 1 7 (46601085640313) true = box8141_2_gram4_right := by decide +kernel

private def box8141_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_2_gram5_run0 : Option (Grid 12) := box8141_2_gram5_run0Rows.map Grid.ofRows
private theorem box8141_2_gram5_run0_eq : (box8141_2_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_2_gram5_run0 := by decide +kernel

private theorem box8141_2_gram5_run : box8141_2_gram4_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_2_gram5_run0 :=
  box8141_2_gram5_run0_eq

def box8141_2_gram5 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_2_gram5_checked : box8141_2_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_2_gram5_run (by decide +kernel)

private def box8141_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031))).map Grid.toRows)
private def box8141_2_gram6_run0 : Option (Grid 12) := box8141_2_gram6_run0Rows.map Grid.ofRows
private theorem box8141_2_gram6_run0_eq : (box8141_2_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031)) = box8141_2_gram6_run0 := by decide +kernel

private theorem box8141_2_gram6_run : box8141_2_gram4_right.bind (run row8141Orientation.signs 11 0x907190419031703171b991b7b197b173907340717031) = box8141_2_gram6_run0 :=
  box8141_2_gram6_run0_eq

def box8141_2_gram6 : Tree 12 := .close 11 0x907190419031703171b991b7b197b173907340717031
private theorem box8141_2_gram6_checked : box8141_2_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram6_run (by decide +kernel)

def box8141_2_gram4 : Tree 12 := .split 7 0x96b776b996b776b9b198b1949641 1 7 (46601085640313) box8141_2_gram5 box8141_2_gram6
private theorem box8141_2_gram4_checked : box8141_2_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_2_gram4_run box8141_2_gram4_left_eq box8141_2_gram4_right_eq box8141_2_gram5_checked box8141_2_gram6_checked

def box8141_2_gram2 : Tree 12 := .split 6 0x324032102140437140717031 1 9 (69764283774087) box8141_2_gram3 box8141_2_gram4
private theorem box8141_2_gram2_checked : box8141_2_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_2_gram2_run box8141_2_gram2_left_eq box8141_2_gram2_right_eq box8141_2_gram3_checked box8141_2_gram4_checked

private def box8141_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram1_right.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031713081b991b851b8b198a1b5b194b473b17343717031713091b851b8b194b473b17343717031713081b9b194b17370317130916490737031713096b7a1747031))).map Grid.toRows)
private def box8141_2_gram7_run0 : Option (Grid 12) := box8141_2_gram7_run0Rows.map Grid.ofRows
private theorem box8141_2_gram7_run0_eq : (box8141_2_gram1_right.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031713081b991b851b8b198a1b5b194b473b17343717031713091b851b8b194b473b17343717031713081b9b194b17370317130916490737031713096b7a1747031)) = box8141_2_gram7_run0 := by decide +kernel

private def box8141_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram7_run0.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031))).map Grid.toRows)
private def box8141_2_gram7_run32 : Option (Grid 12) := box8141_2_gram7_run32Rows.map Grid.ofRows
private theorem box8141_2_gram7_run32_eq : (box8141_2_gram7_run0.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031)) = box8141_2_gram7_run32 := by decide +kernel

private def box8141_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram7_run32.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b1))).map Grid.toRows)
private def box8141_2_gram7_run64 : Option (Grid 12) := box8141_2_gram7_run64Rows.map Grid.ofRows
private theorem box8141_2_gram7_run64_eq : (box8141_2_gram7_run32.bind (run row8141Orientation.signs 32 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b1)) = box8141_2_gram7_run64 := by decide +kernel

private def box8141_2_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram7_run64.bind (run row8141Orientation.signs 2 0x321021b6))).map Grid.toRows)
private def box8141_2_gram7_run96 : Option (Grid 12) := box8141_2_gram7_run96Rows.map Grid.ofRows
private theorem box8141_2_gram7_run96_eq : (box8141_2_gram7_run64.bind (run row8141Orientation.signs 2 0x321021b6)) = box8141_2_gram7_run96 := by decide +kernel

private theorem box8141_2_gram7_run : box8141_2_gram1_right.bind (run row8141Orientation.signs 98 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031713081b991b851b8b198a1b5b194b473b17343717031713091b851b8b194b473b17343717031713081b9b194b17370317130916490737031713096b7a1747031) = box8141_2_gram7_run96 :=
  run_from_eq row8141Orientation.signs 32 66 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031713081b991b851b8b198a1b5b194b473b17343717031713091b851b8b194b473b17343717031713081b9b194b17370317130916490737031713096b7a1747031 box8141_2_gram7_run0_eq (run_from_eq row8141Orientation.signs 32 34 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031 box8141_2_gram7_run32_eq (run_from_eq row8141Orientation.signs 32 2 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b1 box8141_2_gram7_run64_eq (box8141_2_gram7_run96_eq)))

def box8141_2_gram7 : Tree 12 := .close 98 0x321021b6b2a5ba52a2b13291b261217072407230321072b621b6b2a592a5b173a243a371437170314031219032407130a1b890b7a486b394a684a18491648164b173a6b14371b071703140317130a1b8b198b496a4866194a684a1848164b173b062a6b196b1437160719641903170317130b198a486a1b56194b173a6b196b176b17031713081b991b851b8b198a1b5b194b473b17343717031713091b851b8b194b473b17343717031713081b9b194b17370317130916490737031713096b7a1747031
private theorem box8141_2_gram7_checked : box8141_2_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram7_run (by decide +kernel)

def box8141_2_gram1 : Tree 12 := .split 10 0x76b996b7964176b996b776b996b776b996b776b9 1 7 (77448641356741) box8141_2_gram2 box8141_2_gram7
private theorem box8141_2_gram1_checked : box8141_2_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_2_gram1_run box8141_2_gram1_left_eq box8141_2_gram1_right_eq box8141_2_gram2_checked box8141_2_gram7_checked

private def box8141_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9))).map Grid.toRows)
private def box8141_2_gram8_run0 : Option (Grid 12) := box8141_2_gram8_run0Rows.map Grid.ofRows
private theorem box8141_2_gram8_run0_eq : (box8141_2_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9)) = box8141_2_gram8_run0 := by decide +kernel

private theorem box8141_2_gram8_run : box8141_2_gram0_right.bind (run row8141Orientation.signs 3 0x76b996b776b9) = box8141_2_gram8_run0 :=
  box8141_2_gram8_run0_eq

private def box8141_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram8_run0 0 0 1 7 (76134475460982) false).map Grid.toRows)
private def box8141_2_gram8_left : Option (Grid 12) := box8141_2_gram8_leftRows.map Grid.ofRows
private theorem box8141_2_gram8_left_eq : splitChild? row8141Orientation.signs box8141_2_gram8_run0 0 0 1 7 (76134475460982) false = box8141_2_gram8_left := by decide +kernel

private def box8141_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram8_run0 0 0 1 7 (76134475460982) true).map Grid.toRows)
private def box8141_2_gram8_right : Option (Grid 12) := box8141_2_gram8_rightRows.map Grid.ofRows
private theorem box8141_2_gram8_right_eq : splitChild? row8141Orientation.signs box8141_2_gram8_run0 0 0 1 7 (76134475460982) true = box8141_2_gram8_right := by decide +kernel

private def box8141_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram8_left.bind (run row8141Orientation.signs 5 0x76b996b7214076b996b7))).map Grid.toRows)
private def box8141_2_gram9_run0 : Option (Grid 12) := box8141_2_gram9_run0Rows.map Grid.ofRows
private theorem box8141_2_gram9_run0_eq : (box8141_2_gram8_left.bind (run row8141Orientation.signs 5 0x76b996b7214076b996b7)) = box8141_2_gram9_run0 := by decide +kernel

private theorem box8141_2_gram9_run : box8141_2_gram8_left.bind (run row8141Orientation.signs 5 0x76b996b7214076b996b7) = box8141_2_gram9_run0 :=
  box8141_2_gram9_run0_eq

private def box8141_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_run0 0 0 1 9 (159417250532887) false).map Grid.toRows)
private def box8141_2_gram9_left : Option (Grid 12) := box8141_2_gram9_leftRows.map Grid.ofRows
private theorem box8141_2_gram9_left_eq : splitChild? row8141Orientation.signs box8141_2_gram9_run0 0 0 1 9 (159417250532887) false = box8141_2_gram9_left := by decide +kernel

private def box8141_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_run0 0 0 1 9 (159417250532887) true).map Grid.toRows)
private def box8141_2_gram9_right : Option (Grid 12) := box8141_2_gram9_rightRows.map Grid.ofRows
private theorem box8141_2_gram9_right_eq : splitChild? row8141Orientation.signs box8141_2_gram9_run0 0 0 1 9 (159417250532887) true = box8141_2_gram9_right := by decide +kernel

private theorem box8141_2_gram10_run : box8141_2_gram9_left.bind (run row8141Orientation.signs 0 0x0) = box8141_2_gram9_left :=
  run_from_zero row8141Orientation.signs 0 box8141_2_gram9_left

private def box8141_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_left 0 0 1 7 (45944002692434) false).map Grid.toRows)
private def box8141_2_gram10_left : Option (Grid 12) := box8141_2_gram10_leftRows.map Grid.ofRows
private theorem box8141_2_gram10_left_eq : splitChild? row8141Orientation.signs box8141_2_gram9_left 0 0 1 7 (45944002692434) false = box8141_2_gram10_left := by decide +kernel

private def box8141_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_left 0 0 1 7 (45944002692434) true).map Grid.toRows)
private def box8141_2_gram10_right : Option (Grid 12) := box8141_2_gram10_rightRows.map Grid.ofRows
private theorem box8141_2_gram10_right_eq : splitChild? row8141Orientation.signs box8141_2_gram9_left 0 0 1 7 (45944002692434) true = box8141_2_gram10_right := by decide +kernel

private def box8141_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram10_left.bind (run row8141Orientation.signs 32 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5217421303210a29772b6b2a592a5724121303210a29772412130321021742130321072b6b2a592a5a2852130321082b6b2767240213032102174407172417031))).map Grid.toRows)
private def box8141_2_gram11_run0 : Option (Grid 12) := box8141_2_gram11_run0Rows.map Grid.ofRows
private theorem box8141_2_gram11_run0_eq : (box8141_2_gram10_left.bind (run row8141Orientation.signs 32 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5217421303210a29772b6b2a592a5724121303210a29772412130321021742130321072b6b2a592a5a2852130321082b6b2767240213032102174407172417031)) = box8141_2_gram11_run0 := by decide +kernel

private def box8141_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram11_run0.bind (run row8141Orientation.signs 20 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5))).map Grid.toRows)
private def box8141_2_gram11_run32 : Option (Grid 12) := box8141_2_gram11_run32Rows.map Grid.ofRows
private theorem box8141_2_gram11_run32_eq : (box8141_2_gram11_run0.bind (run row8141Orientation.signs 20 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5)) = box8141_2_gram11_run32 := by decide +kernel

private theorem box8141_2_gram11_run : box8141_2_gram10_left.bind (run row8141Orientation.signs 52 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5217421303210a29772b6b2a592a5724121303210a29772412130321021742130321072b6b2a592a5a2852130321082b6b2767240213032102174407172417031) = box8141_2_gram11_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5217421303210a29772b6b2a592a5724121303210a29772412130321021742130321072b6b2a592a5a2852130321082b6b2767240213032102174407172417031 box8141_2_gram11_run0_eq (box8141_2_gram11_run32_eq)

def box8141_2_gram11 : Tree 12 := .close 52 0x107371427042427140312130321072b6b2a5a295217492434372432121303210a29772b6b2a592a5217421303210a29772b6b2a592a5724121303210a29772412130321021742130321072b6b2a592a5a2852130321082b6b2767240213032102174407172417031
private theorem box8141_2_gram11_checked : box8141_2_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box8141_2_gram11_run (by decide +kernel)

private def box8141_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram10_right.bind (run row8141Orientation.signs 26 0x985282ba92a7a29782b672b6b276b2a592a582a5a295a285924376b18241217072403240723081b5b194b473b173437140717031))).map Grid.toRows)
private def box8141_2_gram12_run0 : Option (Grid 12) := box8141_2_gram12_run0Rows.map Grid.ofRows
private theorem box8141_2_gram12_run0_eq : (box8141_2_gram10_right.bind (run row8141Orientation.signs 26 0x985282ba92a7a29782b672b6b276b2a592a582a5a295a285924376b18241217072403240723081b5b194b473b173437140717031)) = box8141_2_gram12_run0 := by decide +kernel

private theorem box8141_2_gram12_run : box8141_2_gram10_right.bind (run row8141Orientation.signs 26 0x985282ba92a7a29782b672b6b276b2a592a582a5a295a285924376b18241217072403240723081b5b194b473b173437140717031) = box8141_2_gram12_run0 :=
  box8141_2_gram12_run0_eq

def box8141_2_gram12 : Tree 12 := .close 26 0x985282ba92a7a29782b672b6b276b2a592a582a5a295a285924376b18241217072403240723081b5b194b473b173437140717031
private theorem box8141_2_gram12_checked : box8141_2_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram12_run (by decide +kernel)

def box8141_2_gram10 : Tree 12 := .split 0 0x0 1 7 (45944002692434) box8141_2_gram11 box8141_2_gram12
private theorem box8141_2_gram10_checked : box8141_2_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box8141_2_gram10_run box8141_2_gram10_left_eq box8141_2_gram10_right_eq box8141_2_gram11_checked box8141_2_gram12_checked

private theorem box8141_2_gram13_run : box8141_2_gram9_right.bind (run row8141Orientation.signs 0 0x0) = box8141_2_gram9_right :=
  run_from_zero row8141Orientation.signs 0 box8141_2_gram9_right

private def box8141_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_right 0 0 1 7 (45944002692434) false).map Grid.toRows)
private def box8141_2_gram13_left : Option (Grid 12) := box8141_2_gram13_leftRows.map Grid.ofRows
private theorem box8141_2_gram13_left_eq : splitChild? row8141Orientation.signs box8141_2_gram9_right 0 0 1 7 (45944002692434) false = box8141_2_gram13_left := by decide +kernel

private def box8141_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram9_right 0 0 1 7 (45944002692434) true).map Grid.toRows)
private def box8141_2_gram13_right : Option (Grid 12) := box8141_2_gram13_rightRows.map Grid.ofRows
private theorem box8141_2_gram13_right_eq : splitChild? row8141Orientation.signs box8141_2_gram9_right 0 0 1 7 (45944002692434) true = box8141_2_gram13_right := by decide +kernel

private def box8141_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram13_left.bind (run row8141Orientation.signs 32 0x32a772b6b2a5a295a27372434372a3429241724143212130321072b6b2a5a2959142924121303210217472b6b2a592a5a285213082b6b2767240324043104371407172417031))).map Grid.toRows)
private def box8141_2_gram14_run0 : Option (Grid 12) := box8141_2_gram14_run0Rows.map Grid.ofRows
private theorem box8141_2_gram14_run0_eq : (box8141_2_gram13_left.bind (run row8141Orientation.signs 32 0x32a772b6b2a5a295a27372434372a3429241724143212130321072b6b2a5a2959142924121303210217472b6b2a592a5a285213082b6b2767240324043104371407172417031)) = box8141_2_gram14_run0 := by decide +kernel

private def box8141_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram14_run0.bind (run row8141Orientation.signs 3 0x32a772b6b2a5))).map Grid.toRows)
private def box8141_2_gram14_run32 : Option (Grid 12) := box8141_2_gram14_run32Rows.map Grid.ofRows
private theorem box8141_2_gram14_run32_eq : (box8141_2_gram14_run0.bind (run row8141Orientation.signs 3 0x32a772b6b2a5)) = box8141_2_gram14_run32 := by decide +kernel

private theorem box8141_2_gram14_run : box8141_2_gram13_left.bind (run row8141Orientation.signs 35 0x32a772b6b2a5a295a27372434372a3429241724143212130321072b6b2a5a2959142924121303210217472b6b2a592a5a285213082b6b2767240324043104371407172417031) = box8141_2_gram14_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x32a772b6b2a5a295a27372434372a3429241724143212130321072b6b2a5a2959142924121303210217472b6b2a592a5a285213082b6b2767240324043104371407172417031 box8141_2_gram14_run0_eq (box8141_2_gram14_run32_eq)

def box8141_2_gram14 : Tree 12 := .close 35 0x32a772b6b2a5a295a27372434372a3429241724143212130321072b6b2a5a2959142924121303210217472b6b2a592a5a285213082b6b2767240324043104371407172417031
private theorem box8141_2_gram14_checked : box8141_2_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_2_gram14_run (by decide +kernel)

private def box8141_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram13_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_2_gram15_run0 : Option (Grid 12) := box8141_2_gram15_run0Rows.map Grid.ofRows
private theorem box8141_2_gram15_run0_eq : (box8141_2_gram13_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_2_gram15_run0 := by decide +kernel

private theorem box8141_2_gram15_run : box8141_2_gram13_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_2_gram15_run0 :=
  box8141_2_gram15_run0_eq

def box8141_2_gram15 : Tree 12 := .close 1 0x9071
private theorem box8141_2_gram15_checked : box8141_2_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram15_run (by decide +kernel)

def box8141_2_gram13 : Tree 12 := .split 0 0x0 1 7 (45944002692434) box8141_2_gram14 box8141_2_gram15
private theorem box8141_2_gram13_checked : box8141_2_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box8141_2_gram13_run box8141_2_gram13_left_eq box8141_2_gram13_right_eq box8141_2_gram14_checked box8141_2_gram15_checked

def box8141_2_gram9 : Tree 12 := .split 5 0x76b996b7214076b996b7 1 9 (159417250532887) box8141_2_gram10 box8141_2_gram13
private theorem box8141_2_gram9_checked : box8141_2_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box8141_2_gram9_run box8141_2_gram9_left_eq box8141_2_gram9_right_eq box8141_2_gram10_checked box8141_2_gram13_checked

private theorem box8141_2_gram16_run : box8141_2_gram8_right.bind (run row8141Orientation.signs 0 0x0) = box8141_2_gram8_right :=
  run_from_zero row8141Orientation.signs 0 box8141_2_gram8_right

private def box8141_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram8_right 0 0 1 9 (141336974246186) false).map Grid.toRows)
private def box8141_2_gram16_left : Option (Grid 12) := box8141_2_gram16_leftRows.map Grid.ofRows
private theorem box8141_2_gram16_left_eq : splitChild? row8141Orientation.signs box8141_2_gram8_right 0 0 1 9 (141336974246186) false = box8141_2_gram16_left := by decide +kernel

private def box8141_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram8_right 0 0 1 9 (141336974246186) true).map Grid.toRows)
private def box8141_2_gram16_right : Option (Grid 12) := box8141_2_gram16_rightRows.map Grid.ofRows
private theorem box8141_2_gram16_right_eq : splitChild? row8141Orientation.signs box8141_2_gram8_right 0 0 1 9 (141336974246186) true = box8141_2_gram16_right := by decide +kernel

private def box8141_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram16_left.bind (run row8141Orientation.signs 11 0x70314031437171307031713070317130703171307031))).map Grid.toRows)
private def box8141_2_gram17_run0 : Option (Grid 12) := box8141_2_gram17_run0Rows.map Grid.ofRows
private theorem box8141_2_gram17_run0_eq : (box8141_2_gram16_left.bind (run row8141Orientation.signs 11 0x70314031437171307031713070317130703171307031)) = box8141_2_gram17_run0 := by decide +kernel

private theorem box8141_2_gram17_run : box8141_2_gram16_left.bind (run row8141Orientation.signs 11 0x70314031437171307031713070317130703171307031) = box8141_2_gram17_run0 :=
  box8141_2_gram17_run0_eq

private def box8141_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram17_run0 0 0 1 7 (97624744929129) false).map Grid.toRows)
private def box8141_2_gram17_left : Option (Grid 12) := box8141_2_gram17_leftRows.map Grid.ofRows
private theorem box8141_2_gram17_left_eq : splitChild? row8141Orientation.signs box8141_2_gram17_run0 0 0 1 7 (97624744929129) false = box8141_2_gram17_left := by decide +kernel

private def box8141_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_2_gram17_run0 0 0 1 7 (97624744929129) true).map Grid.toRows)
private def box8141_2_gram17_right : Option (Grid 12) := box8141_2_gram17_rightRows.map Grid.ofRows
private theorem box8141_2_gram17_right_eq : splitChild? row8141Orientation.signs box8141_2_gram17_run0 0 0 1 7 (97624744929129) true = box8141_2_gram17_right := by decide +kernel

private def box8141_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram17_left.bind (run row8141Orientation.signs 16 0x219551b2b26192412170724051b8b194b473b173724343714071703132407230))).map Grid.toRows)
private def box8141_2_gram18_run0 : Option (Grid 12) := box8141_2_gram18_run0Rows.map Grid.ofRows
private theorem box8141_2_gram18_run0_eq : (box8141_2_gram17_left.bind (run row8141Orientation.signs 16 0x219551b2b26192412170724051b8b194b473b173724343714071703132407230)) = box8141_2_gram18_run0 := by decide +kernel

private theorem box8141_2_gram18_run : box8141_2_gram17_left.bind (run row8141Orientation.signs 16 0x219551b2b26192412170724051b8b194b473b173724343714071703132407230) = box8141_2_gram18_run0 :=
  box8141_2_gram18_run0_eq

def box8141_2_gram18 : Tree 12 := .close 16 0x219551b2b26192412170724051b8b194b473b173724343714071703132407230
private theorem box8141_2_gram18_checked : box8141_2_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_2_gram18_run (by decide +kernel)

private def box8141_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram17_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_2_gram19_run0 : Option (Grid 12) := box8141_2_gram19_run0Rows.map Grid.ofRows
private theorem box8141_2_gram19_run0_eq : (box8141_2_gram17_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_2_gram19_run0 := by decide +kernel

private theorem box8141_2_gram19_run : box8141_2_gram17_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_2_gram19_run0 :=
  box8141_2_gram19_run0_eq

def box8141_2_gram19 : Tree 12 := .close 1 0x9071
private theorem box8141_2_gram19_checked : box8141_2_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram19_run (by decide +kernel)

def box8141_2_gram17 : Tree 12 := .split 11 0x70314031437171307031713070317130703171307031 1 7 (97624744929129) box8141_2_gram18 box8141_2_gram19
private theorem box8141_2_gram17_checked : box8141_2_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box8141_2_gram17_run box8141_2_gram17_left_eq box8141_2_gram17_right_eq box8141_2_gram18_checked box8141_2_gram19_checked

private def box8141_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_2_gram16_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_2_gram20_run0 : Option (Grid 12) := box8141_2_gram20_run0Rows.map Grid.ofRows
private theorem box8141_2_gram20_run0_eq : (box8141_2_gram16_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_2_gram20_run0 := by decide +kernel

private theorem box8141_2_gram20_run : box8141_2_gram16_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_2_gram20_run0 :=
  box8141_2_gram20_run0_eq

def box8141_2_gram20 : Tree 12 := .close 1 0x9071
private theorem box8141_2_gram20_checked : box8141_2_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box8141_2_gram20_run (by decide +kernel)

def box8141_2_gram16 : Tree 12 := .split 0 0x0 1 9 (141336974246186) box8141_2_gram17 box8141_2_gram20
private theorem box8141_2_gram16_checked : box8141_2_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box8141_2_gram16_run box8141_2_gram16_left_eq box8141_2_gram16_right_eq box8141_2_gram17_checked box8141_2_gram20_checked

def box8141_2_gram8 : Tree 12 := .split 3 0x76b996b776b9 1 7 (76134475460982) box8141_2_gram9 box8141_2_gram16
private theorem box8141_2_gram8_checked : box8141_2_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_2_gram8_run box8141_2_gram8_left_eq box8141_2_gram8_right_eq box8141_2_gram9_checked box8141_2_gram16_checked

def box8141_2_gram0 : Tree 12 := .split 24 0x72b6a486b2a592a5a685a28585ba65b8b598714343714021321085bab5987598b3988397214085ba87b9a9b896745142 1 9 (113938310206462) box8141_2_gram1 box8141_2_gram8
private theorem box8141_2_gram0_checked : box8141_2_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_2_start = true :=
  Tree.checkToFrom_split_eq box8141_2_gram0_run box8141_2_gram0_left_eq box8141_2_gram0_right_eq box8141_2_gram1_checked box8141_2_gram8_checked

def box8141_2 : CoherenceTree 12 := .box box8141_2_gram0

theorem box8141_2_checked : box8141_2.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box8141_2_gram0)
    box8141_2_start_eq box8141_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
