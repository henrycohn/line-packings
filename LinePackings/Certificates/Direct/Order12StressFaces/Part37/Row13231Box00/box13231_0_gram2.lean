module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box00.Bounds

/-! # Gram checks for row 13231 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_0_gram2_run0 : Option (Grid 12) := box13231_0_gram2_run0Rows.map Grid.ofRows
private theorem box13231_0_gram2_run0_eq : (box13231_0_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_0_gram2_run0 := by decide +kernel

private theorem box13231_0_gram2_run : box13231_0_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_0_gram2_run0 :=
  box13231_0_gram2_run0_eq

private def box13231_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram2_run0 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box13231_0_gram2_left : Option (Grid 12) := box13231_0_gram2_leftRows.map Grid.ofRows
private theorem box13231_0_gram2_left_eq : splitChild? row13231Orientation.signs box13231_0_gram2_run0 0 0 3 4 (61246738316794) false = box13231_0_gram2_left := by decide +kernel

private def box13231_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram2_run0 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box13231_0_gram2_right : Option (Grid 12) := box13231_0_gram2_rightRows.map Grid.ofRows
private theorem box13231_0_gram2_right_eq : splitChild? row13231Orientation.signs box13231_0_gram2_run0 0 0 3 4 (61246738316794) true = box13231_0_gram2_right := by decide +kernel

private def box13231_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_0_gram3_run0 : Option (Grid 12) := box13231_0_gram3_run0Rows.map Grid.ofRows
private theorem box13231_0_gram3_run0_eq : (box13231_0_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_0_gram3_run0 := by decide +kernel

private theorem box13231_0_gram3_run : box13231_0_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_0_gram3_run0 :=
  box13231_0_gram3_run0_eq

private def box13231_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram3_run0 0 0 4 7 (-142287938624629) false).map Grid.toRows)
private def box13231_0_gram3_left : Option (Grid 12) := box13231_0_gram3_leftRows.map Grid.ofRows
private theorem box13231_0_gram3_left_eq : splitChild? row13231Orientation.signs box13231_0_gram3_run0 0 0 4 7 (-142287938624629) false = box13231_0_gram3_left := by decide +kernel

private def box13231_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram3_run0 0 0 4 7 (-142287938624629) true).map Grid.toRows)
private def box13231_0_gram3_right : Option (Grid 12) := box13231_0_gram3_rightRows.map Grid.ofRows
private theorem box13231_0_gram3_right_eq : splitChild? row13231Orientation.signs box13231_0_gram3_run0 0 0 4 7 (-142287938624629) true = box13231_0_gram3_right := by decide +kernel

private def box13231_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram3_left.bind (run row13231Orientation.signs 4 0x6497758493748174))).map Grid.toRows)
private def box13231_0_gram4_run0 : Option (Grid 12) := box13231_0_gram4_run0Rows.map Grid.ofRows
private theorem box13231_0_gram4_run0_eq : (box13231_0_gram3_left.bind (run row13231Orientation.signs 4 0x6497758493748174)) = box13231_0_gram4_run0 := by decide +kernel

private theorem box13231_0_gram4_run : box13231_0_gram3_left.bind (run row13231Orientation.signs 4 0x6497758493748174) = box13231_0_gram4_run0 :=
  box13231_0_gram4_run0_eq

private def box13231_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram4_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box13231_0_gram4_left : Option (Grid 12) := box13231_0_gram4_leftRows.map Grid.ofRows
private theorem box13231_0_gram4_left_eq : splitChild? row13231Orientation.signs box13231_0_gram4_run0 0 0 3 4 (37428308195352) false = box13231_0_gram4_left := by decide +kernel

private def box13231_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram4_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box13231_0_gram4_right : Option (Grid 12) := box13231_0_gram4_rightRows.map Grid.ofRows
private theorem box13231_0_gram4_right_eq : splitChild? row13231Orientation.signs box13231_0_gram4_run0 0 0 3 4 (37428308195352) true = box13231_0_gram4_right := by decide +kernel

private def box13231_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram4_left.bind (run row13231Orientation.signs 14 0x5143512054b3b84380435043a584a3849384538454b3748384734031))).map Grid.toRows)
private def box13231_0_gram5_run0 : Option (Grid 12) := box13231_0_gram5_run0Rows.map Grid.ofRows
private theorem box13231_0_gram5_run0_eq : (box13231_0_gram4_left.bind (run row13231Orientation.signs 14 0x5143512054b3b84380435043a584a3849384538454b3748384734031)) = box13231_0_gram5_run0 := by decide +kernel

private theorem box13231_0_gram5_run : box13231_0_gram4_left.bind (run row13231Orientation.signs 14 0x5143512054b3b84380435043a584a3849384538454b3748384734031) = box13231_0_gram5_run0 :=
  box13231_0_gram5_run0_eq

private def box13231_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram5_run0 0 0 4 7 (-157624281169680) false).map Grid.toRows)
private def box13231_0_gram5_left : Option (Grid 12) := box13231_0_gram5_leftRows.map Grid.ofRows
private theorem box13231_0_gram5_left_eq : splitChild? row13231Orientation.signs box13231_0_gram5_run0 0 0 4 7 (-157624281169680) false = box13231_0_gram5_left := by decide +kernel

private def box13231_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram5_run0 0 0 4 7 (-157624281169680) true).map Grid.toRows)
private def box13231_0_gram5_right : Option (Grid 12) := box13231_0_gram5_rightRows.map Grid.ofRows
private theorem box13231_0_gram5_right_eq : splitChild? row13231Orientation.signs box13231_0_gram5_run0 0 0 4 7 (-157624281169680) true = box13231_0_gram5_right := by decide +kernel

private def box13231_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram5_left.bind (run row13231Orientation.signs 14 0x90767084605276a165a190316197a5b476a471946194ba7493749174))).map Grid.toRows)
private def box13231_0_gram6_run0 : Option (Grid 12) := box13231_0_gram6_run0Rows.map Grid.ofRows
private theorem box13231_0_gram6_run0_eq : (box13231_0_gram5_left.bind (run row13231Orientation.signs 14 0x90767084605276a165a190316197a5b476a471946194ba7493749174)) = box13231_0_gram6_run0 := by decide +kernel

private theorem box13231_0_gram6_run : box13231_0_gram5_left.bind (run row13231Orientation.signs 14 0x90767084605276a165a190316197a5b476a471946194ba7493749174) = box13231_0_gram6_run0 :=
  box13231_0_gram6_run0_eq

def box13231_0_gram6 : Tree 12 := .close 14 0x90767084605276a165a190316197a5b476a471946194ba7493749174
private theorem box13231_0_gram6_checked : box13231_0_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram6_run (by decide +kernel)

private def box13231_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram5_right.bind (run row13231Orientation.signs 32 0x605265a160715071706170316170716061977063605276a165a16380864061305120a5b454b351435043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a46194ba74a3749174))).map Grid.toRows)
private def box13231_0_gram7_run0 : Option (Grid 12) := box13231_0_gram7_run0Rows.map Grid.ofRows
private theorem box13231_0_gram7_run0_eq : (box13231_0_gram5_right.bind (run row13231Orientation.signs 32 0x605265a160715071706170316170716061977063605276a165a16380864061305120a5b454b351435043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a46194ba74a3749174)) = box13231_0_gram7_run0 := by decide +kernel

private def box13231_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram7_run0.bind (run row13231Orientation.signs 8 0x605265a1607150717061703161707160))).map Grid.toRows)
private def box13231_0_gram7_run32 : Option (Grid 12) := box13231_0_gram7_run32Rows.map Grid.ofRows
private theorem box13231_0_gram7_run32_eq : (box13231_0_gram7_run0.bind (run row13231Orientation.signs 8 0x605265a1607150717061703161707160)) = box13231_0_gram7_run32 := by decide +kernel

private theorem box13231_0_gram7_run : box13231_0_gram5_right.bind (run row13231Orientation.signs 40 0x605265a160715071706170316170716061977063605276a165a16380864061305120a5b454b351435043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a46194ba74a3749174) = box13231_0_gram7_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x605265a160715071706170316170716061977063605276a165a16380864061305120a5b454b351435043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a46194ba74a3749174 box13231_0_gram7_run0_eq (box13231_0_gram7_run32_eq)

def box13231_0_gram7 : Tree 12 := .close 40 0x605265a160715071706170316170716061977063605276a165a16380864061305120a5b454b351435043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a46194ba74a3749174
private theorem box13231_0_gram7_checked : box13231_0_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram7_run (by decide +kernel)

def box13231_0_gram5 : Tree 12 := .split 14 0x5143512054b3b84380435043a584a3849384538454b3748384734031 4 7 (-157624281169680) box13231_0_gram6 box13231_0_gram7
private theorem box13231_0_gram5_checked : box13231_0_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram5_run box13231_0_gram5_left_eq box13231_0_gram5_right_eq box13231_0_gram6_checked box13231_0_gram7_checked

private def box13231_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram4_right.bind (run row13231Orientation.signs 32 0x761061976152605276a16071215060a7a184a0847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba749374917454b374838473a07370414031))).map Grid.toRows)
private def box13231_0_gram8_run0 : Option (Grid 12) := box13231_0_gram8_run0Rows.map Grid.ofRows
private theorem box13231_0_gram8_run0_eq : (box13231_0_gram4_right.bind (run row13231Orientation.signs 32 0x761061976152605276a16071215060a7a184a0847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba749374917454b374838473a07370414031)) = box13231_0_gram8_run0 := by decide +kernel

private def box13231_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram8_run0.bind (run row13231Orientation.signs 5 0x761061976152605276a1))).map Grid.toRows)
private def box13231_0_gram8_run32 : Option (Grid 12) := box13231_0_gram8_run32Rows.map Grid.ofRows
private theorem box13231_0_gram8_run32_eq : (box13231_0_gram8_run0.bind (run row13231Orientation.signs 5 0x761061976152605276a1)) = box13231_0_gram8_run32 := by decide +kernel

private theorem box13231_0_gram8_run : box13231_0_gram4_right.bind (run row13231Orientation.signs 37 0x761061976152605276a16071215060a7a184a0847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba749374917454b374838473a07370414031) = box13231_0_gram8_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x761061976152605276a16071215060a7a184a0847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba749374917454b374838473a07370414031 box13231_0_gram8_run0_eq (box13231_0_gram8_run32_eq)

def box13231_0_gram8 : Tree 12 := .close 37 0x761061976152605276a16071215060a7a184a0847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba749374917454b374838473a07370414031
private theorem box13231_0_gram8_checked : box13231_0_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram8_run (by decide +kernel)

def box13231_0_gram4 : Tree 12 := .split 4 0x6497758493748174 3 4 (37428308195352) box13231_0_gram5 box13231_0_gram8
private theorem box13231_0_gram4_checked : box13231_0_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram4_run box13231_0_gram4_left_eq box13231_0_gram4_right_eq box13231_0_gram5_checked box13231_0_gram8_checked

private def box13231_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram3_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_0_gram9_run0 : Option (Grid 12) := box13231_0_gram9_run0Rows.map Grid.ofRows
private theorem box13231_0_gram9_run0_eq : (box13231_0_gram3_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_0_gram9_run0 := by decide +kernel

private theorem box13231_0_gram9_run : box13231_0_gram3_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_0_gram9_run0 :=
  box13231_0_gram9_run0_eq

private def box13231_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram9_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box13231_0_gram9_left : Option (Grid 12) := box13231_0_gram9_leftRows.map Grid.ofRows
private theorem box13231_0_gram9_left_eq : splitChild? row13231Orientation.signs box13231_0_gram9_run0 0 0 3 4 (37428308195352) false = box13231_0_gram9_left := by decide +kernel

private def box13231_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram9_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box13231_0_gram9_right : Option (Grid 12) := box13231_0_gram9_rightRows.map Grid.ofRows
private theorem box13231_0_gram9_right_eq : splitChild? row13231Orientation.signs box13231_0_gram9_run0 0 0 3 4 (37428308195352) true = box13231_0_gram9_right := by decide +kernel

private def box13231_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram9_left.bind (run row13231Orientation.signs 8 0x50436120a3b454b36052b05450434031))).map Grid.toRows)
private def box13231_0_gram10_run0 : Option (Grid 12) := box13231_0_gram10_run0Rows.map Grid.ofRows
private theorem box13231_0_gram10_run0_eq : (box13231_0_gram9_left.bind (run row13231Orientation.signs 8 0x50436120a3b454b36052b05450434031)) = box13231_0_gram10_run0 := by decide +kernel

private theorem box13231_0_gram10_run : box13231_0_gram9_left.bind (run row13231Orientation.signs 8 0x50436120a3b454b36052b05450434031) = box13231_0_gram10_run0 :=
  box13231_0_gram10_run0_eq

private def box13231_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram10_run0 0 0 4 7 (-123285595551537) false).map Grid.toRows)
private def box13231_0_gram10_left : Option (Grid 12) := box13231_0_gram10_leftRows.map Grid.ofRows
private theorem box13231_0_gram10_left_eq : splitChild? row13231Orientation.signs box13231_0_gram10_run0 0 0 4 7 (-123285595551537) false = box13231_0_gram10_left := by decide +kernel

private def box13231_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram10_run0 0 0 4 7 (-123285595551537) true).map Grid.toRows)
private def box13231_0_gram10_right : Option (Grid 12) := box13231_0_gram10_rightRows.map Grid.ofRows
private theorem box13231_0_gram10_right_eq : splitChild? row13231Orientation.signs box13231_0_gram10_run0 0 0 4 7 (-123285595551537) true = box13231_0_gram10_right := by decide +kernel

private def box13231_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram10_left.bind (run row13231Orientation.signs 11 0x619454b370b3b043b3a76497a3b4ba74a37491748473))).map Grid.toRows)
private def box13231_0_gram11_run0 : Option (Grid 12) := box13231_0_gram11_run0Rows.map Grid.ofRows
private theorem box13231_0_gram11_run0_eq : (box13231_0_gram10_left.bind (run row13231Orientation.signs 11 0x619454b370b3b043b3a76497a3b4ba74a37491748473)) = box13231_0_gram11_run0 := by decide +kernel

private theorem box13231_0_gram11_run : box13231_0_gram10_left.bind (run row13231Orientation.signs 11 0x619454b370b3b043b3a76497a3b4ba74a37491748473) = box13231_0_gram11_run0 :=
  box13231_0_gram11_run0_eq

private def box13231_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram11_run0 0 0 3 4 (25519093134631) false).map Grid.toRows)
private def box13231_0_gram11_left : Option (Grid 12) := box13231_0_gram11_leftRows.map Grid.ofRows
private theorem box13231_0_gram11_left_eq : splitChild? row13231Orientation.signs box13231_0_gram11_run0 0 0 3 4 (25519093134631) false = box13231_0_gram11_left := by decide +kernel

private def box13231_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram11_run0 0 0 3 4 (25519093134631) true).map Grid.toRows)
private def box13231_0_gram11_right : Option (Grid 12) := box13231_0_gram11_rightRows.map Grid.ofRows
private theorem box13231_0_gram11_right_eq : splitChild? row13231Orientation.signs box13231_0_gram11_run0 0 0 3 4 (25519093134631) true = box13231_0_gram11_right := by decide +kernel

private def box13231_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram11_left.bind (run row13231Orientation.signs 30 0x321032b9219792a6a25172517230213051203210a9b7a5b7325454b3b9437543514350434251215051204210b3a775b49384a37454b3847351434031))).map Grid.toRows)
private def box13231_0_gram12_run0 : Option (Grid 12) := box13231_0_gram12_run0Rows.map Grid.ofRows
private theorem box13231_0_gram12_run0_eq : (box13231_0_gram11_left.bind (run row13231Orientation.signs 30 0x321032b9219792a6a25172517230213051203210a9b7a5b7325454b3b9437543514350434251215051204210b3a775b49384a37454b3847351434031)) = box13231_0_gram12_run0 := by decide +kernel

private theorem box13231_0_gram12_run : box13231_0_gram11_left.bind (run row13231Orientation.signs 30 0x321032b9219792a6a25172517230213051203210a9b7a5b7325454b3b9437543514350434251215051204210b3a775b49384a37454b3847351434031) = box13231_0_gram12_run0 :=
  box13231_0_gram12_run0_eq

def box13231_0_gram12 : Tree 12 := .close 30 0x321032b9219792a6a25172517230213051203210a9b7a5b7325454b3b9437543514350434251215051204210b3a775b49384a37454b3847351434031
private theorem box13231_0_gram12_checked : box13231_0_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram12_run (by decide +kernel)

private def box13231_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram11_right.bind (run row13231Orientation.signs 32 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b454b37183b1438143514350436052a971a25121b0b250b1405120a5b7b3a7b1a775b4a3b4a58493845384a37471838473754381435143b0437043504390414031))).map Grid.toRows)
private def box13231_0_gram13_run0 : Option (Grid 12) := box13231_0_gram13_run0Rows.map Grid.ofRows
private theorem box13231_0_gram13_run0_eq : (box13231_0_gram11_right.bind (run row13231Orientation.signs 32 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b454b37183b1438143514350436052a971a25121b0b250b1405120a5b7b3a7b1a775b4a3b4a58493845384a37471838473754381435143b0437043504390414031)) = box13231_0_gram13_run0 := by decide +kernel

private def box13231_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram13_run0.bind (run row13231Orientation.signs 14 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b4))).map Grid.toRows)
private def box13231_0_gram13_run32 : Option (Grid 12) := box13231_0_gram13_run32Rows.map Grid.ofRows
private theorem box13231_0_gram13_run32_eq : (box13231_0_gram13_run0.bind (run row13231Orientation.signs 14 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b4)) = box13231_0_gram13_run32 := by decide +kernel

private theorem box13231_0_gram13_run : box13231_0_gram11_right.bind (run row13231Orientation.signs 46 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b454b37183b1438143514350436052a971a25121b0b250b1405120a5b7b3a7b1a775b4a3b4a58493845384a37471838473754381435143b0437043504390414031) = box13231_0_gram13_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b454b37183b1438143514350436052a971a25121b0b250b1405120a5b7b3a7b1a775b4a3b4a58493845384a37471838473754381435143b0437043504390414031 box13231_0_gram13_run0_eq (box13231_0_gram13_run32_eq)

def box13231_0_gram13 : Tree 12 := .close 46 0x60949062605265a19071a52121306120321032b9a5b792a675b4a1b454b37183b1438143514350436052a971a25121b0b250b1405120a5b7b3a7b1a775b4a3b4a58493845384a37471838473754381435143b0437043504390414031
private theorem box13231_0_gram13_checked : box13231_0_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram13_run (by decide +kernel)

def box13231_0_gram11 : Tree 12 := .split 11 0x619454b370b3b043b3a76497a3b4ba74a37491748473 3 4 (25519093134631) box13231_0_gram12 box13231_0_gram13
private theorem box13231_0_gram11_checked : box13231_0_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram11_run box13231_0_gram11_left_eq box13231_0_gram11_right_eq box13231_0_gram12_checked box13231_0_gram13_checked

private def box13231_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram10_right.bind (run row13231Orientation.signs 32 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1a03193b8a9b7a5b775b4a3b4a1b4b9a465a46194a974b17454b370b3a073b853b843b143b0439041a9b7a5b7b3a7b1a7a3b476a4ba74b374a374917484737543))).map Grid.toRows)
private def box13231_0_gram14_run0 : Option (Grid 12) := box13231_0_gram14_run0Rows.map Grid.ofRows
private theorem box13231_0_gram14_run0_eq : (box13231_0_gram10_right.bind (run row13231Orientation.signs 32 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1a03193b8a9b7a5b775b4a3b4a1b4b9a465a46194a974b17454b370b3a073b853b843b143b0439041a9b7a5b7b3a7b1a7a3b476a4ba74b374a374917484737543)) = box13231_0_gram14_run0 := by decide +kernel

private def box13231_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram14_run0.bind (run row13231Orientation.signs 19 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1))).map Grid.toRows)
private def box13231_0_gram14_run32 : Option (Grid 12) := box13231_0_gram14_run32Rows.map Grid.ofRows
private theorem box13231_0_gram14_run32_eq : (box13231_0_gram14_run0.bind (run row13231Orientation.signs 19 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1)) = box13231_0_gram14_run32 := by decide +kernel

private theorem box13231_0_gram14_run : box13231_0_gram10_right.bind (run row13231Orientation.signs 51 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1a03193b8a9b7a5b775b4a3b4a1b4b9a465a46194a974b17454b370b3a073b853b843b143b0439041a9b7a5b7b3a7b1a7a3b476a4ba74b374a374917484737543) = box13231_0_gram14_run32 :=
  run_from_eq row13231Orientation.signs 32 19 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1a03193b8a9b7a5b775b4a3b4a1b4b9a465a46194a974b17454b370b3a073b853b843b143b0439041a9b7a5b7b3a7b1a7a3b476a4ba74b374a374917484737543 box13231_0_gram14_run0_eq (box13231_0_gram14_run32_eq)

def box13231_0_gram14 : Tree 12 := .close 51 0x107661946074605276a17690647091706170652060a790a6a09665a4904370435043605276a1a03193b8a9b7a5b775b4a3b4a1b4b9a465a46194a974b17454b370b3a073b853b843b143b0439041a9b7a5b7b3a7b1a7a3b476a4ba74b374a374917484737543
private theorem box13231_0_gram14_checked : box13231_0_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram14_run (by decide +kernel)

def box13231_0_gram10 : Tree 12 := .split 8 0x50436120a3b454b36052b05450434031 4 7 (-123285595551537) box13231_0_gram11 box13231_0_gram14
private theorem box13231_0_gram10_checked : box13231_0_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram10_run box13231_0_gram10_left_eq box13231_0_gram10_right_eq box13231_0_gram11_checked box13231_0_gram14_checked

private def box13231_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram9_right.bind (run row13231Orientation.signs 9 0x61206052b140514070b4b043504390414031))).map Grid.toRows)
private def box13231_0_gram15_run0 : Option (Grid 12) := box13231_0_gram15_run0Rows.map Grid.ofRows
private theorem box13231_0_gram15_run0_eq : (box13231_0_gram9_right.bind (run row13231Orientation.signs 9 0x61206052b140514070b4b043504390414031)) = box13231_0_gram15_run0 := by decide +kernel

private theorem box13231_0_gram15_run : box13231_0_gram9_right.bind (run row13231Orientation.signs 9 0x61206052b140514070b4b043504390414031) = box13231_0_gram15_run0 :=
  box13231_0_gram15_run0_eq

private def box13231_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram15_run0 0 0 4 7 (-123285595551537) false).map Grid.toRows)
private def box13231_0_gram15_left : Option (Grid 12) := box13231_0_gram15_leftRows.map Grid.ofRows
private theorem box13231_0_gram15_left_eq : splitChild? row13231Orientation.signs box13231_0_gram15_run0 0 0 4 7 (-123285595551537) false = box13231_0_gram15_left := by decide +kernel

private def box13231_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram15_run0 0 0 4 7 (-123285595551537) true).map Grid.toRows)
private def box13231_0_gram15_right : Option (Grid 12) := box13231_0_gram15_rightRows.map Grid.ofRows
private theorem box13231_0_gram15_right_eq : splitChild? row13231Orientation.signs box13231_0_gram15_run0 0 0 4 7 (-123285595551537) true = box13231_0_gram15_right := by decide +kernel

private def box13231_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram15_left.bind (run row13231Orientation.signs 8 0xa5b36497a5b4a3b4b8a4ba7491748473))).map Grid.toRows)
private def box13231_0_gram16_run0 : Option (Grid 12) := box13231_0_gram16_run0Rows.map Grid.ofRows
private theorem box13231_0_gram16_run0_eq : (box13231_0_gram15_left.bind (run row13231Orientation.signs 8 0xa5b36497a5b4a3b4b8a4ba7491748473)) = box13231_0_gram16_run0 := by decide +kernel

private theorem box13231_0_gram16_run : box13231_0_gram15_left.bind (run row13231Orientation.signs 8 0xa5b36497a5b4a3b4b8a4ba7491748473) = box13231_0_gram16_run0 :=
  box13231_0_gram16_run0_eq

private def box13231_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram16_run0 0 0 3 4 (49337523256073) false).map Grid.toRows)
private def box13231_0_gram16_left : Option (Grid 12) := box13231_0_gram16_leftRows.map Grid.ofRows
private theorem box13231_0_gram16_left_eq : splitChild? row13231Orientation.signs box13231_0_gram16_run0 0 0 3 4 (49337523256073) false = box13231_0_gram16_left := by decide +kernel

private def box13231_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram16_run0 0 0 3 4 (49337523256073) true).map Grid.toRows)
private def box13231_0_gram16_right : Option (Grid 12) := box13231_0_gram16_rightRows.map Grid.ofRows
private theorem box13231_0_gram16_right_eq : splitChild? row13231Orientation.signs box13231_0_gram16_run0 0 0 3 4 (49337523256073) true = box13231_0_gram16_right := by decide +kernel

private def box13231_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram16_left.bind (run row13231Orientation.signs 25 0x429692b3b2534253324092a642a6538454b3a971a25121504210b3a7a1b4a5849384a374b174718384738143514350434031))).map Grid.toRows)
private def box13231_0_gram17_run0 : Option (Grid 12) := box13231_0_gram17_run0Rows.map Grid.ofRows
private theorem box13231_0_gram17_run0_eq : (box13231_0_gram16_left.bind (run row13231Orientation.signs 25 0x429692b3b2534253324092a642a6538454b3a971a25121504210b3a7a1b4a5849384a374b174718384738143514350434031)) = box13231_0_gram17_run0 := by decide +kernel

private theorem box13231_0_gram17_run : box13231_0_gram16_left.bind (run row13231Orientation.signs 25 0x429692b3b2534253324092a642a6538454b3a971a25121504210b3a7a1b4a5849384a374b174718384738143514350434031) = box13231_0_gram17_run0 :=
  box13231_0_gram17_run0_eq

def box13231_0_gram17 : Tree 12 := .close 25 0x429692b3b2534253324092a642a6538454b3a971a25121504210b3a7a1b4a5849384a374b174718384738143514350434031
private theorem box13231_0_gram17_checked : box13231_0_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram17_run (by decide +kernel)

private def box13231_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram16_right.bind (run row13231Orientation.signs 31 0xa296a2b392b3b253a9713240b38742a6a1b47183b1438143a25142512150b840a230a3b4a1b4a0b4a5849384b1747183847381435143b043804350434031))).map Grid.toRows)
private def box13231_0_gram18_run0 : Option (Grid 12) := box13231_0_gram18_run0Rows.map Grid.ofRows
private theorem box13231_0_gram18_run0_eq : (box13231_0_gram16_right.bind (run row13231Orientation.signs 31 0xa296a2b392b3b253a9713240b38742a6a1b47183b1438143a25142512150b840a230a3b4a1b4a0b4a5849384b1747183847381435143b043804350434031)) = box13231_0_gram18_run0 := by decide +kernel

private theorem box13231_0_gram18_run : box13231_0_gram16_right.bind (run row13231Orientation.signs 31 0xa296a2b392b3b253a9713240b38742a6a1b47183b1438143a25142512150b840a230a3b4a1b4a0b4a5849384b1747183847381435143b043804350434031) = box13231_0_gram18_run0 :=
  box13231_0_gram18_run0_eq

def box13231_0_gram18 : Tree 12 := .close 31 0xa296a2b392b3b253a9713240b38742a6a1b47183b1438143a25142512150b840a230a3b4a1b4a0b4a5849384b1747183847381435143b043804350434031
private theorem box13231_0_gram18_checked : box13231_0_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram18_run (by decide +kernel)

def box13231_0_gram16 : Tree 12 := .split 8 0xa5b36497a5b4a3b4b8a4ba7491748473 3 4 (49337523256073) box13231_0_gram17 box13231_0_gram18
private theorem box13231_0_gram16_checked : box13231_0_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram16_run box13231_0_gram16_left_eq box13231_0_gram16_right_eq box13231_0_gram17_checked box13231_0_gram18_checked

private def box13231_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram15_right.bind (run row13231Orientation.signs 32 0x60949062605292b06470b250652092a690a665a4607454b3b043504376a16470a9b7b3a7a1b4a0b4b9a4a974a3749074607454b3b14376a19071a9b7a5b7b3a7b1a7a3b4a1b476a46194ba74b174917475437043))).map Grid.toRows)
private def box13231_0_gram19_run0 : Option (Grid 12) := box13231_0_gram19_run0Rows.map Grid.ofRows
private theorem box13231_0_gram19_run0_eq : (box13231_0_gram15_right.bind (run row13231Orientation.signs 32 0x60949062605292b06470b250652092a690a665a4607454b3b043504376a16470a9b7b3a7a1b4a0b4b9a4a974a3749074607454b3b14376a19071a9b7a5b7b3a7b1a7a3b4a1b476a46194ba74b174917475437043)) = box13231_0_gram19_run0 := by decide +kernel

private def box13231_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram19_run0.bind (run row13231Orientation.signs 10 0x60949062605292b06470b250652092a690a665a4))).map Grid.toRows)
private def box13231_0_gram19_run32 : Option (Grid 12) := box13231_0_gram19_run32Rows.map Grid.ofRows
private theorem box13231_0_gram19_run32_eq : (box13231_0_gram19_run0.bind (run row13231Orientation.signs 10 0x60949062605292b06470b250652092a690a665a4)) = box13231_0_gram19_run32 := by decide +kernel

private theorem box13231_0_gram19_run : box13231_0_gram15_right.bind (run row13231Orientation.signs 42 0x60949062605292b06470b250652092a690a665a4607454b3b043504376a16470a9b7b3a7a1b4a0b4b9a4a974a3749074607454b3b14376a19071a9b7a5b7b3a7b1a7a3b4a1b476a46194ba74b174917475437043) = box13231_0_gram19_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x60949062605292b06470b250652092a690a665a4607454b3b043504376a16470a9b7b3a7a1b4a0b4b9a4a974a3749074607454b3b14376a19071a9b7a5b7b3a7b1a7a3b4a1b476a46194ba74b174917475437043 box13231_0_gram19_run0_eq (box13231_0_gram19_run32_eq)

def box13231_0_gram19 : Tree 12 := .close 42 0x60949062605292b06470b250652092a690a665a4607454b3b043504376a16470a9b7b3a7a1b4a0b4b9a4a974a3749074607454b3b14376a19071a9b7a5b7b3a7b1a7a3b4a1b476a46194ba74b174917475437043
private theorem box13231_0_gram19_checked : box13231_0_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram19_run (by decide +kernel)

def box13231_0_gram15 : Tree 12 := .split 9 0x61206052b140514070b4b043504390414031 4 7 (-123285595551537) box13231_0_gram16 box13231_0_gram19
private theorem box13231_0_gram15_checked : box13231_0_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram15_run box13231_0_gram15_left_eq box13231_0_gram15_right_eq box13231_0_gram16_checked box13231_0_gram19_checked

def box13231_0_gram9 : Tree 12 := .split 1 0xba74 3 4 (37428308195352) box13231_0_gram10 box13231_0_gram15
private theorem box13231_0_gram9_checked : box13231_0_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram9_run box13231_0_gram9_left_eq box13231_0_gram9_right_eq box13231_0_gram10_checked box13231_0_gram15_checked

def box13231_0_gram3 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-142287938624629) box13231_0_gram4 box13231_0_gram9
private theorem box13231_0_gram3_checked : box13231_0_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram3_run box13231_0_gram3_left_eq box13231_0_gram3_right_eq box13231_0_gram4_checked box13231_0_gram9_checked

private def box13231_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram2_right.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_0_gram20_run0 : Option (Grid 12) := box13231_0_gram20_run0Rows.map Grid.ofRows
private theorem box13231_0_gram20_run0_eq : (box13231_0_gram2_right.bind (run row13231Orientation.signs 1 0x7483)) = box13231_0_gram20_run0 := by decide +kernel

private theorem box13231_0_gram20_run : box13231_0_gram2_right.bind (run row13231Orientation.signs 1 0x7483) = box13231_0_gram20_run0 :=
  box13231_0_gram20_run0_eq

private def box13231_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram20_run0 0 0 4 7 (-130355283873821) false).map Grid.toRows)
private def box13231_0_gram20_left : Option (Grid 12) := box13231_0_gram20_leftRows.map Grid.ofRows
private theorem box13231_0_gram20_left_eq : splitChild? row13231Orientation.signs box13231_0_gram20_run0 0 0 4 7 (-130355283873821) false = box13231_0_gram20_left := by decide +kernel

private def box13231_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram20_run0 0 0 4 7 (-130355283873821) true).map Grid.toRows)
private def box13231_0_gram20_right : Option (Grid 12) := box13231_0_gram20_rightRows.map Grid.ofRows
private theorem box13231_0_gram20_right_eq : splitChild? row13231Orientation.signs box13231_0_gram20_run0 0 0 4 7 (-130355283873821) true = box13231_0_gram20_right := by decide +kernel

private def box13231_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram20_left.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a3748384738073704363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380737043403154b7a3b7b3a764974387a3b47084ba7493748473))).map Grid.toRows)
private def box13231_0_gram21_run0 : Option (Grid 12) := box13231_0_gram21_run0Rows.map Grid.ofRows
private theorem box13231_0_gram21_run0_eq : (box13231_0_gram20_left.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a3748384738073704363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380737043403154b7a3b7b3a764974387a3b47084ba7493748473)) = box13231_0_gram21_run0 := by decide +kernel

private def box13231_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram21_run0.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3))).map Grid.toRows)
private def box13231_0_gram21_run32 : Option (Grid 12) := box13231_0_gram21_run32Rows.map Grid.ofRows
private theorem box13231_0_gram21_run32_eq : (box13231_0_gram21_run0.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3)) = box13231_0_gram21_run32 := by decide +kernel

private def box13231_0_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram21_run32.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b36480))).map Grid.toRows)
private def box13231_0_gram21_run64 : Option (Grid 12) := box13231_0_gram21_run64Rows.map Grid.ofRows
private theorem box13231_0_gram21_run64_eq : (box13231_0_gram21_run32.bind (run row13231Orientation.signs 32 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b36480)) = box13231_0_gram21_run64 := by decide +kernel

private def box13231_0_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram21_run64.bind (run row13231Orientation.signs 7 0x3160613063106398619760946052))).map Grid.toRows)
private def box13231_0_gram21_run96 : Option (Grid 12) := box13231_0_gram21_run96Rows.map Grid.ofRows
private theorem box13231_0_gram21_run96_eq : (box13231_0_gram21_run64.bind (run row13231Orientation.signs 7 0x3160613063106398619760946052)) = box13231_0_gram21_run96 := by decide +kernel

private theorem box13231_0_gram21_run : box13231_0_gram20_left.bind (run row13231Orientation.signs 103 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a3748384738073704363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380737043403154b7a3b7b3a764974387a3b47084ba7493748473) = box13231_0_gram21_run96 :=
  run_from_eq row13231Orientation.signs 32 71 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a3748384738073704363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380737043403154b7a3b7b3a764974387a3b47084ba7493748473 box13231_0_gram21_run0_eq (run_from_eq row13231Orientation.signs 32 39 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3 box13231_0_gram21_run32_eq (run_from_eq row13231Orientation.signs 32 7 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b36480 box13231_0_gram21_run64_eq (box13231_0_gram21_run96_eq)))

def box13231_0_gram21 : Tree 12 := .close 103 0x316061306310639861976094605276a16480864061306398619776a4619460945084605264808640907465b354b3748384738073704360529041403163984387b6a470845084ba7465b354b3648086406398b3878073605286407084508465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a3748384738073704363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380737043403154b7a3b7b3a764974387a3b47084ba7493748473
private theorem box13231_0_gram21_checked : box13231_0_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram21_run (by decide +kernel)

private def box13231_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74))).map Grid.toRows)
private def box13231_0_gram22_run0 : Option (Grid 12) := box13231_0_gram22_run0Rows.map Grid.ofRows
private theorem box13231_0_gram22_run0_eq : (box13231_0_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74)) = box13231_0_gram22_run0 := by decide +kernel

private theorem box13231_0_gram22_run : box13231_0_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74) = box13231_0_gram22_run0 :=
  box13231_0_gram22_run0_eq

private def box13231_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram22_run0 0 0 3 4 (85065168438236) false).map Grid.toRows)
private def box13231_0_gram22_left : Option (Grid 12) := box13231_0_gram22_leftRows.map Grid.ofRows
private theorem box13231_0_gram22_left_eq : splitChild? row13231Orientation.signs box13231_0_gram22_run0 0 0 3 4 (85065168438236) false = box13231_0_gram22_left := by decide +kernel

private def box13231_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram22_run0 0 0 3 4 (85065168438236) true).map Grid.toRows)
private def box13231_0_gram22_right : Option (Grid 12) := box13231_0_gram22_rightRows.map Grid.ofRows
private theorem box13231_0_gram22_right_eq : splitChild? row13231Orientation.signs box13231_0_gram22_run0 0 0 3 4 (85065168438236) true = box13231_0_gram22_right := by decide +kernel

private def box13231_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031))).map Grid.toRows)
private def box13231_0_gram23_run0 : Option (Grid 12) := box13231_0_gram23_run0Rows.map Grid.ofRows
private theorem box13231_0_gram23_run0_eq : (box13231_0_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031)) = box13231_0_gram23_run0 := by decide +kernel

private theorem box13231_0_gram23_run : box13231_0_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031) = box13231_0_gram23_run0 :=
  box13231_0_gram23_run0_eq

private def box13231_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram23_run0 0 0 4 7 (-117319268176133) false).map Grid.toRows)
private def box13231_0_gram23_left : Option (Grid 12) := box13231_0_gram23_leftRows.map Grid.ofRows
private theorem box13231_0_gram23_left_eq : splitChild? row13231Orientation.signs box13231_0_gram23_run0 0 0 4 7 (-117319268176133) false = box13231_0_gram23_left := by decide +kernel

private def box13231_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram23_run0 0 0 4 7 (-117319268176133) true).map Grid.toRows)
private def box13231_0_gram23_right : Option (Grid 12) := box13231_0_gram23_rightRows.map Grid.ofRows
private theorem box13231_0_gram23_right_eq : splitChild? row13231Orientation.signs box13231_0_gram23_run0 0 0 4 7 (-117319268176133) true = box13231_0_gram23_right := by decide +kernel

private def box13231_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram23_left.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324092a642a6b28582a0b840a2306497a296a3b4a0b4b9a4ba74a9748473))).map Grid.toRows)
private def box13231_0_gram24_run0 : Option (Grid 12) := box13231_0_gram24_run0Rows.map Grid.ofRows
private theorem box13231_0_gram24_run0_eq : (box13231_0_gram23_left.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324092a642a6b28582a0b840a2306497a296a3b4a0b4b9a4ba74a9748473)) = box13231_0_gram24_run0 := by decide +kernel

private theorem box13231_0_gram24_run : box13231_0_gram23_left.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324092a642a6b28582a0b840a2306497a296a3b4a0b4b9a4ba74a9748473) = box13231_0_gram24_run0 :=
  box13231_0_gram24_run0_eq

def box13231_0_gram24 : Tree 12 := .close 20 0xa296a29492b3b2534253324092a642a6b28582a0b840a2306497a296a3b4a0b4b9a4ba74a9748473
private theorem box13231_0_gram24_checked : box13231_0_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram24_run (by decide +kernel)

private def box13231_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram23_right.bind (run row13231Orientation.signs 22 0xb052b29092a690a6607476a1a2306120a9b7a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043))).map Grid.toRows)
private def box13231_0_gram25_run0 : Option (Grid 12) := box13231_0_gram25_run0Rows.map Grid.ofRows
private theorem box13231_0_gram25_run0_eq : (box13231_0_gram23_right.bind (run row13231Orientation.signs 22 0xb052b29092a690a6607476a1a2306120a9b7a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043)) = box13231_0_gram25_run0 := by decide +kernel

private theorem box13231_0_gram25_run : box13231_0_gram23_right.bind (run row13231Orientation.signs 22 0xb052b29092a690a6607476a1a2306120a9b7a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043) = box13231_0_gram25_run0 :=
  box13231_0_gram25_run0_eq

def box13231_0_gram25 : Tree 12 := .close 22 0xb052b29092a690a6607476a1a2306120a9b7a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043
private theorem box13231_0_gram25_checked : box13231_0_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram25_run (by decide +kernel)

def box13231_0_gram23 : Tree 12 := .split 10 0x6052708380435043421054b38473b04390414031 4 7 (-117319268176133) box13231_0_gram24 box13231_0_gram25
private theorem box13231_0_gram23_checked : box13231_0_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram23_run box13231_0_gram23_left_eq box13231_0_gram23_right_eq box13231_0_gram24_checked box13231_0_gram25_checked

private def box13231_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram22_right.bind (run row13231Orientation.signs 32 0x50929582905292b08240429892a682b5b28584734253b043904380435043b290b84082403240a2304310421092a642a6a3b4a0b4907495b354b38473b04390438043704390414031a2304310a3b4a0b493748473b0434031))).map Grid.toRows)
private def box13231_0_gram26_run0 : Option (Grid 12) := box13231_0_gram26_run0Rows.map Grid.ofRows
private theorem box13231_0_gram26_run0_eq : (box13231_0_gram22_right.bind (run row13231Orientation.signs 32 0x50929582905292b08240429892a682b5b28584734253b043904380435043b290b84082403240a2304310421092a642a6a3b4a0b4907495b354b38473b04390438043704390414031a2304310a3b4a0b493748473b0434031)) = box13231_0_gram26_run0 := by decide +kernel

private def box13231_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram26_run0.bind (run row13231Orientation.signs 12 0x50929582905292b08240429892a682b5b28584734253b043))).map Grid.toRows)
private def box13231_0_gram26_run32 : Option (Grid 12) := box13231_0_gram26_run32Rows.map Grid.ofRows
private theorem box13231_0_gram26_run32_eq : (box13231_0_gram26_run0.bind (run row13231Orientation.signs 12 0x50929582905292b08240429892a682b5b28584734253b043)) = box13231_0_gram26_run32 := by decide +kernel

private theorem box13231_0_gram26_run : box13231_0_gram22_right.bind (run row13231Orientation.signs 44 0x50929582905292b08240429892a682b5b28584734253b043904380435043b290b84082403240a2304310421092a642a6a3b4a0b4907495b354b38473b04390438043704390414031a2304310a3b4a0b493748473b0434031) = box13231_0_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x50929582905292b08240429892a682b5b28584734253b043904380435043b290b84082403240a2304310421092a642a6a3b4a0b4907495b354b38473b04390438043704390414031a2304310a3b4a0b493748473b0434031 box13231_0_gram26_run0_eq (box13231_0_gram26_run32_eq)

def box13231_0_gram26 : Tree 12 := .close 44 0x50929582905292b08240429892a682b5b28584734253b043904380435043b290b84082403240a2304310421092a642a6a3b4a0b4907495b354b38473b04390438043704390414031a2304310a3b4a0b493748473b0434031
private theorem box13231_0_gram26_checked : box13231_0_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram26_run (by decide +kernel)

def box13231_0_gram22 : Tree 12 := .split 5 0xb041a9b754b7b1a7ba74 3 4 (85065168438236) box13231_0_gram23 box13231_0_gram26
private theorem box13231_0_gram22_checked : box13231_0_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram22_run box13231_0_gram22_left_eq box13231_0_gram22_right_eq box13231_0_gram23_checked box13231_0_gram26_checked

def box13231_0_gram20 : Tree 12 := .split 1 0x7483 4 7 (-130355283873821) box13231_0_gram21 box13231_0_gram22
private theorem box13231_0_gram20_checked : box13231_0_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram20_run box13231_0_gram20_left_eq box13231_0_gram20_right_eq box13231_0_gram21_checked box13231_0_gram22_checked

def box13231_0_gram2 : Tree 12 := .split 2 0x64977584 3 4 (61246738316794) box13231_0_gram3 box13231_0_gram20
theorem box13231_0_gram2_checked : box13231_0_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram2_run box13231_0_gram2_left_eq box13231_0_gram2_right_eq box13231_0_gram3_checked box13231_0_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
