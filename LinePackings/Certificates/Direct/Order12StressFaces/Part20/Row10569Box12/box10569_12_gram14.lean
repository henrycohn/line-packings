module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box12.Bounds

/-! # Gram checks for row 10569 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram0_right.bind (run row10569Orientation.signs 11 0x40314380403143804310403143804310403143804031))).map Grid.toRows)
private def box10569_12_gram14_run0 : Option (Grid 12) := box10569_12_gram14_run0Rows.map Grid.ofRows
private theorem box10569_12_gram14_run0_eq : (box10569_12_gram0_right.bind (run row10569Orientation.signs 11 0x40314380403143804310403143804310403143804031)) = box10569_12_gram14_run0 := by decide +kernel

private theorem box10569_12_gram14_run : box10569_12_gram0_right.bind (run row10569Orientation.signs 11 0x40314380403143804310403143804310403143804031) = box10569_12_gram14_run0 :=
  box10569_12_gram14_run0_eq

private def box10569_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram14_run0 0 0 7 8 (83476327777921) false).map Grid.toRows)
private def box10569_12_gram14_left : Option (Grid 12) := box10569_12_gram14_leftRows.map Grid.ofRows
private theorem box10569_12_gram14_left_eq : splitChild? row10569Orientation.signs box10569_12_gram14_run0 0 0 7 8 (83476327777921) false = box10569_12_gram14_left := by decide +kernel

private def box10569_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram14_run0 0 0 7 8 (83476327777921) true).map Grid.toRows)
private def box10569_12_gram14_right : Option (Grid 12) := box10569_12_gram14_rightRows.map Grid.ofRows
private theorem box10569_12_gram14_right_eq : splitChild? row10569Orientation.signs box10569_12_gram14_run0 0 0 7 8 (83476327777921) true = box10569_12_gram14_right := by decide +kernel

private def box10569_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram14_left.bind (run row10569Orientation.signs 32 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a84092308230213043103210a29593849084a07470838041403121a0923043109084a074907470314031431093849874a17471837083438198a78174817340314310))).map Grid.toRows)
private def box10569_12_gram15_run0 : Option (Grid 12) := box10569_12_gram15_run0Rows.map Grid.ofRows
private theorem box10569_12_gram15_run0_eq : (box10569_12_gram14_left.bind (run row10569Orientation.signs 32 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a84092308230213043103210a29593849084a07470838041403121a0923043109084a074907470314031431093849874a17471837083438198a78174817340314310)) = box10569_12_gram15_run0 := by decide +kernel

private def box10569_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram15_run0.bind (run row10569Orientation.signs 19 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a840))).map Grid.toRows)
private def box10569_12_gram15_run32 : Option (Grid 12) := box10569_12_gram15_run32Rows.map Grid.ofRows
private theorem box10569_12_gram15_run32_eq : (box10569_12_gram15_run0.bind (run row10569Orientation.signs 19 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a840)) = box10569_12_gram15_run32 := by decide +kernel

private theorem box10569_12_gram15_run : box10569_12_gram14_left.bind (run row10569Orientation.signs 51 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a84092308230213043103210a29593849084a07470838041403121a0923043109084a074907470314031431093849874a17471837083438198a78174817340314310) = box10569_12_gram15_run32 :=
  run_from_eq row10569Orientation.signs 32 19 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a84092308230213043103210a29593849084a07470838041403121a0923043109084a074907470314031431093849874a17471837083438198a78174817340314310 box10569_12_gram15_run0_eq (box10569_12_gram15_run32_eq)

def box10569_12_gram15 : Tree 12 := .close 51 0xa82121a0a2802180a8402130321021a88296a295814382a182718041403186a072904380a84092308230213043103210a29593849084a07470838041403121a0923043109084a074907470314031431093849874a17471837083438198a78174817340314310
private theorem box10569_12_gram15_checked : box10569_12_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram15_run (by decide +kernel)

private def box10569_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram14_right.bind (run row10569Orientation.signs 6 0x90a487a34380987440314310))).map Grid.toRows)
private def box10569_12_gram16_run0 : Option (Grid 12) := box10569_12_gram16_run0Rows.map Grid.ofRows
private theorem box10569_12_gram16_run0_eq : (box10569_12_gram14_right.bind (run row10569Orientation.signs 6 0x90a487a34380987440314310)) = box10569_12_gram16_run0 := by decide +kernel

private theorem box10569_12_gram16_run : box10569_12_gram14_right.bind (run row10569Orientation.signs 6 0x90a487a34380987440314310) = box10569_12_gram16_run0 :=
  box10569_12_gram16_run0_eq

private def box10569_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram16_run0 0 0 4 11 (-70861200318567) false).map Grid.toRows)
private def box10569_12_gram16_left : Option (Grid 12) := box10569_12_gram16_leftRows.map Grid.ofRows
private theorem box10569_12_gram16_left_eq : splitChild? row10569Orientation.signs box10569_12_gram16_run0 0 0 4 11 (-70861200318567) false = box10569_12_gram16_left := by decide +kernel

private def box10569_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram16_run0 0 0 4 11 (-70861200318567) true).map Grid.toRows)
private def box10569_12_gram16_right : Option (Grid 12) := box10569_12_gram16_rightRows.map Grid.ofRows
private theorem box10569_12_gram16_right_eq : splitChild? row10569Orientation.signs box10569_12_gram16_run0 0 0 4 11 (-70861200318567) true = box10569_12_gram16_right := by decide +kernel

private theorem box10569_12_gram17_run : box10569_12_gram16_left.bind (run row10569Orientation.signs 0 0x0) = box10569_12_gram16_left :=
  run_from_zero row10569Orientation.signs 0 box10569_12_gram16_left

private def box10569_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram16_left 0 0 7 8 (108965921022949) false).map Grid.toRows)
private def box10569_12_gram17_left : Option (Grid 12) := box10569_12_gram17_leftRows.map Grid.ofRows
private theorem box10569_12_gram17_left_eq : splitChild? row10569Orientation.signs box10569_12_gram16_left 0 0 7 8 (108965921022949) false = box10569_12_gram17_left := by decide +kernel

private def box10569_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram16_left 0 0 7 8 (108965921022949) true).map Grid.toRows)
private def box10569_12_gram17_right : Option (Grid 12) := box10569_12_gram17_rightRows.map Grid.ofRows
private theorem box10569_12_gram17_right_eq : splitChild? row10569Orientation.signs box10569_12_gram16_left 0 0 7 8 (108965921022949) true = box10569_12_gram17_right := by decide +kernel

private def box10569_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram17_left.bind (run row10569Orientation.signs 6 0xb794987460a898a7a8748174))).map Grid.toRows)
private def box10569_12_gram18_run0 : Option (Grid 12) := box10569_12_gram18_run0Rows.map Grid.ofRows
private theorem box10569_12_gram18_run0_eq : (box10569_12_gram17_left.bind (run row10569Orientation.signs 6 0xb794987460a898a7a8748174)) = box10569_12_gram18_run0 := by decide +kernel

private theorem box10569_12_gram18_run : box10569_12_gram17_left.bind (run row10569Orientation.signs 6 0xb794987460a898a7a8748174) = box10569_12_gram18_run0 :=
  box10569_12_gram18_run0_eq

private def box10569_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram18_run0 0 0 4 11 (-92997719735622) false).map Grid.toRows)
private def box10569_12_gram18_left : Option (Grid 12) := box10569_12_gram18_leftRows.map Grid.ofRows
private theorem box10569_12_gram18_left_eq : splitChild? row10569Orientation.signs box10569_12_gram18_run0 0 0 4 11 (-92997719735622) false = box10569_12_gram18_left := by decide +kernel

private def box10569_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram18_run0 0 0 4 11 (-92997719735622) true).map Grid.toRows)
private def box10569_12_gram18_right : Option (Grid 12) := box10569_12_gram18_rightRows.map Grid.ofRows
private theorem box10569_12_gram18_right_eq : splitChild? row10569Orientation.signs box10569_12_gram18_run0 0 0 4 11 (-92997719735622) true = box10569_12_gram18_right := by decide +kernel

private def box10569_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram18_left.bind (run row10569Orientation.signs 20 0xb961b92121306120321021b661a46184b29121306120321086ba86b964b921b992b6b295b984b184))).map Grid.toRows)
private def box10569_12_gram19_run0 : Option (Grid 12) := box10569_12_gram19_run0Rows.map Grid.ofRows
private theorem box10569_12_gram19_run0_eq : (box10569_12_gram18_left.bind (run row10569Orientation.signs 20 0xb961b92121306120321021b661a46184b29121306120321086ba86b964b921b992b6b295b984b184)) = box10569_12_gram19_run0 := by decide +kernel

private theorem box10569_12_gram19_run : box10569_12_gram18_left.bind (run row10569Orientation.signs 20 0xb961b92121306120321021b661a46184b29121306120321086ba86b964b921b992b6b295b984b184) = box10569_12_gram19_run0 :=
  box10569_12_gram19_run0_eq

def box10569_12_gram19 : Tree 12 := .close 20 0xb961b92121306120321021b661a46184b29121306120321086ba86b964b921b992b6b295b984b184
private theorem box10569_12_gram19_checked : box10569_12_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram19_run (by decide +kernel)

private theorem box10569_12_gram20_run : box10569_12_gram18_right.bind (run row10569Orientation.signs 0 0x0) = box10569_12_gram18_right :=
  run_from_zero row10569Orientation.signs 0 box10569_12_gram18_right

private def box10569_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram18_right 0 0 7 8 (96221124400435) false).map Grid.toRows)
private def box10569_12_gram20_left : Option (Grid 12) := box10569_12_gram20_leftRows.map Grid.ofRows
private theorem box10569_12_gram20_left_eq : splitChild? row10569Orientation.signs box10569_12_gram18_right 0 0 7 8 (96221124400435) false = box10569_12_gram20_left := by decide +kernel

private def box10569_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram18_right 0 0 7 8 (96221124400435) true).map Grid.toRows)
private def box10569_12_gram20_right : Option (Grid 12) := box10569_12_gram20_rightRows.map Grid.ofRows
private theorem box10569_12_gram20_right_eq : splitChild? row10569Orientation.signs box10569_12_gram18_right 0 0 7 8 (96221124400435) true = box10569_12_gram20_right := by decide +kernel

private def box10569_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram20_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_12_gram21_run0 : Option (Grid 12) := box10569_12_gram21_run0Rows.map Grid.ofRows
private theorem box10569_12_gram21_run0_eq : (box10569_12_gram20_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_12_gram21_run0 := by decide +kernel

private theorem box10569_12_gram21_run : box10569_12_gram20_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_12_gram21_run0 :=
  box10569_12_gram21_run0_eq

def box10569_12_gram21 : Tree 12 := .close 2 0x30414387
private theorem box10569_12_gram21_checked : box10569_12_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram21_run (by decide +kernel)

private def box10569_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram20_right.bind (run row10569Orientation.signs 32 0xb21021b992b6b296b09691a490a4b184b08490848174b074a074807471838073b2438143704340313240923043104210b3849084937442a380a3a0414031b3a8a3874387ba94b984b784a8749874a1747183))).map Grid.toRows)
private def box10569_12_gram22_run0 : Option (Grid 12) := box10569_12_gram22_run0Rows.map Grid.ofRows
private theorem box10569_12_gram22_run0_eq : (box10569_12_gram20_right.bind (run row10569Orientation.signs 32 0xb21021b992b6b296b09691a490a4b184b08490848174b074a074807471838073b2438143704340313240923043104210b3849084937442a380a3a0414031b3a8a3874387ba94b984b784a8749874a1747183)) = box10569_12_gram22_run0 := by decide +kernel

private def box10569_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram22_run0.bind (run row10569Orientation.signs 9 0xb21021b992b6b296b09691a490a4b184b084))).map Grid.toRows)
private def box10569_12_gram22_run32 : Option (Grid 12) := box10569_12_gram22_run32Rows.map Grid.ofRows
private theorem box10569_12_gram22_run32_eq : (box10569_12_gram22_run0.bind (run row10569Orientation.signs 9 0xb21021b992b6b296b09691a490a4b184b084)) = box10569_12_gram22_run32 := by decide +kernel

private theorem box10569_12_gram22_run : box10569_12_gram20_right.bind (run row10569Orientation.signs 41 0xb21021b992b6b296b09691a490a4b184b08490848174b074a074807471838073b2438143704340313240923043104210b3849084937442a380a3a0414031b3a8a3874387ba94b984b784a8749874a1747183) = box10569_12_gram22_run32 :=
  run_from_eq row10569Orientation.signs 32 9 0xb21021b992b6b296b09691a490a4b184b08490848174b074a074807471838073b2438143704340313240923043104210b3849084937442a380a3a0414031b3a8a3874387ba94b984b784a8749874a1747183 box10569_12_gram22_run0_eq (box10569_12_gram22_run32_eq)

def box10569_12_gram22 : Tree 12 := .close 41 0xb21021b992b6b296b09691a490a4b184b08490848174b074a074807471838073b2438143704340313240923043104210b3849084937442a380a3a0414031b3a8a3874387ba94b984b784a8749874a1747183
private theorem box10569_12_gram22_checked : box10569_12_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram22_run (by decide +kernel)

def box10569_12_gram20 : Tree 12 := .split 0 0x0 7 8 (96221124400435) box10569_12_gram21 box10569_12_gram22
private theorem box10569_12_gram20_checked : box10569_12_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram20_run box10569_12_gram20_left_eq box10569_12_gram20_right_eq box10569_12_gram21_checked box10569_12_gram22_checked

def box10569_12_gram18 : Tree 12 := .split 6 0xb794987460a898a7a8748174 4 11 (-92997719735622) box10569_12_gram19 box10569_12_gram20
private theorem box10569_12_gram18_checked : box10569_12_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram18_run box10569_12_gram18_left_eq box10569_12_gram18_right_eq box10569_12_gram19_checked box10569_12_gram20_checked

private def box10569_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram17_right.bind (run row10569Orientation.signs 24 0x87a380a3a39743974387b0a6b791a041703193a893a7a38791a4a17487a37183632060a8a387b784b18498748174a873))).map Grid.toRows)
private def box10569_12_gram23_run0 : Option (Grid 12) := box10569_12_gram23_run0Rows.map Grid.ofRows
private theorem box10569_12_gram23_run0_eq : (box10569_12_gram17_right.bind (run row10569Orientation.signs 24 0x87a380a3a39743974387b0a6b791a041703193a893a7a38791a4a17487a37183632060a8a387b784b18498748174a873)) = box10569_12_gram23_run0 := by decide +kernel

private theorem box10569_12_gram23_run : box10569_12_gram17_right.bind (run row10569Orientation.signs 24 0x87a380a3a39743974387b0a6b791a041703193a893a7a38791a4a17487a37183632060a8a387b784b18498748174a873) = box10569_12_gram23_run0 :=
  box10569_12_gram23_run0_eq

private def box10569_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram23_run0 0 0 4 11 (-92997719735622) false).map Grid.toRows)
private def box10569_12_gram23_left : Option (Grid 12) := box10569_12_gram23_leftRows.map Grid.ofRows
private theorem box10569_12_gram23_left_eq : splitChild? row10569Orientation.signs box10569_12_gram23_run0 0 0 4 11 (-92997719735622) false = box10569_12_gram23_left := by decide +kernel

private def box10569_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram23_run0 0 0 4 11 (-92997719735622) true).map Grid.toRows)
private def box10569_12_gram23_right : Option (Grid 12) := box10569_12_gram23_rightRows.map Grid.ofRows
private theorem box10569_12_gram23_right_eq : splitChild? row10569Orientation.signs box10569_12_gram23_run0 0 0 4 11 (-92997719735622) true = box10569_12_gram23_right := by decide +kernel

private def box10569_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram23_left.bind (run row10569Orientation.signs 16 0x439790a49031403193a7a397439793a893a7a39787a393a893a7a39793a893a7))).map Grid.toRows)
private def box10569_12_gram24_run0 : Option (Grid 12) := box10569_12_gram24_run0Rows.map Grid.ofRows
private theorem box10569_12_gram24_run0_eq : (box10569_12_gram23_left.bind (run row10569Orientation.signs 16 0x439790a49031403193a7a397439793a893a7a39787a393a893a7a39793a893a7)) = box10569_12_gram24_run0 := by decide +kernel

private theorem box10569_12_gram24_run : box10569_12_gram23_left.bind (run row10569Orientation.signs 16 0x439790a49031403193a7a397439793a893a7a39787a393a893a7a39793a893a7) = box10569_12_gram24_run0 :=
  box10569_12_gram24_run0_eq

private def box10569_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram24_run0 0 0 4 11 (-104065979444149) false).map Grid.toRows)
private def box10569_12_gram24_left : Option (Grid 12) := box10569_12_gram24_leftRows.map Grid.ofRows
private theorem box10569_12_gram24_left_eq : splitChild? row10569Orientation.signs box10569_12_gram24_run0 0 0 4 11 (-104065979444149) false = box10569_12_gram24_left := by decide +kernel

private def box10569_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram24_run0 0 0 4 11 (-104065979444149) true).map Grid.toRows)
private def box10569_12_gram24_right : Option (Grid 12) := box10569_12_gram24_rightRows.map Grid.ofRows
private theorem box10569_12_gram24_right_eq : splitChild? row10569Orientation.signs box10569_12_gram24_run0 0 0 4 11 (-104065979444149) true = box10569_12_gram24_right := by decide +kernel

private def box10569_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram24_left.bind (run row10569Orientation.signs 9 0xb741213090a4b18472a34031329092304310))).map Grid.toRows)
private def box10569_12_gram25_run0 : Option (Grid 12) := box10569_12_gram25_run0Rows.map Grid.ofRows
private theorem box10569_12_gram25_run0_eq : (box10569_12_gram24_left.bind (run row10569Orientation.signs 9 0xb741213090a4b18472a34031329092304310)) = box10569_12_gram25_run0 := by decide +kernel

private theorem box10569_12_gram25_run : box10569_12_gram24_left.bind (run row10569Orientation.signs 9 0xb741213090a4b18472a34031329092304310) = box10569_12_gram25_run0 :=
  box10569_12_gram25_run0_eq

private def box10569_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram25_run0 0 0 7 8 (118104800358994) false).map Grid.toRows)
private def box10569_12_gram25_left : Option (Grid 12) := box10569_12_gram25_leftRows.map Grid.ofRows
private theorem box10569_12_gram25_left_eq : splitChild? row10569Orientation.signs box10569_12_gram25_run0 0 0 7 8 (118104800358994) false = box10569_12_gram25_left := by decide +kernel

private def box10569_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram25_run0 0 0 7 8 (118104800358994) true).map Grid.toRows)
private def box10569_12_gram25_right : Option (Grid 12) := box10569_12_gram25_rightRows.map Grid.ofRows
private theorem box10569_12_gram25_right_eq : splitChild? row10569Orientation.signs box10569_12_gram25_run0 0 0 7 8 (118104800358994) true = box10569_12_gram25_right := by decide +kernel

private def box10569_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram25_left.bind (run row10569Orientation.signs 24 0x90b6b09660b490a4b984b0849874b062b271903180314031723093a860a898a793a7a3874387b784b184a87481747083))).map Grid.toRows)
private def box10569_12_gram26_run0 : Option (Grid 12) := box10569_12_gram26_run0Rows.map Grid.ofRows
private theorem box10569_12_gram26_run0_eq : (box10569_12_gram25_left.bind (run row10569Orientation.signs 24 0x90b6b09660b490a4b984b0849874b062b271903180314031723093a860a898a793a7a3874387b784b184a87481747083)) = box10569_12_gram26_run0 := by decide +kernel

private theorem box10569_12_gram26_run : box10569_12_gram25_left.bind (run row10569Orientation.signs 24 0x90b6b09660b490a4b984b0849874b062b271903180314031723093a860a898a793a7a3874387b784b184a87481747083) = box10569_12_gram26_run0 :=
  box10569_12_gram26_run0_eq

def box10569_12_gram26 : Tree 12 := .close 24 0x90b6b09660b490a4b984b0849874b062b271903180314031723093a860a898a793a7a3874387b784b184a87481747083
private theorem box10569_12_gram26_checked : box10569_12_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram26_run (by decide +kernel)

private def box10569_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram25_right.bind (run row10569Orientation.signs 32 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084a174817487a3b293609371839263a0419031403163903290923063ba43a9b3a893a860a893a7a387438798a491a481a4ba94ba84b9849874a17481747183a873))).map Grid.toRows)
private def box10569_12_gram27_run0 : Option (Grid 12) := box10569_12_gram27_run0Rows.map Grid.ofRows
private theorem box10569_12_gram27_run0_eq : (box10569_12_gram25_right.bind (run row10569Orientation.signs 32 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084a174817487a3b293609371839263a0419031403163903290923063ba43a9b3a893a860a893a7a387438798a491a481a4ba94ba84b9849874a17481747183a873)) = box10569_12_gram27_run0 := by decide +kernel

private def box10569_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram27_run0.bind (run row10569Orientation.signs 13 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084))).map Grid.toRows)
private def box10569_12_gram27_run32 : Option (Grid 12) := box10569_12_gram27_run32Rows.map Grid.ofRows
private theorem box10569_12_gram27_run32_eq : (box10569_12_gram27_run0.bind (run row10569Orientation.signs 13 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084)) = box10569_12_gram27_run32 := by decide +kernel

private theorem box10569_12_gram27_run : box10569_12_gram25_right.bind (run row10569Orientation.signs 45 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084a174817487a3b293609371839263a0419031403163903290923063ba43a9b3a893a860a893a7a387438798a491a481a4ba94ba84b9849874a17481747183a873) = box10569_12_gram27_run32 :=
  run_from_eq row10569Orientation.signs 32 13 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084a174817487a3b293609371839263a0419031403163903290923063ba43a9b3a893a860a893a7a387438798a491a481a4ba94ba84b9849874a17481747183a873 box10569_12_gram27_run0_eq (box10569_12_gram27_run32_eq)

def box10569_12_gram27 : Tree 12 := .close 45 0xb92121b0b2902130321021b992b6b09691a490a4b984b184b084a174817487a3b293609371839263a0419031403163903290923063ba43a9b3a893a860a893a7a387438798a491a481a4ba94ba84b9849874a17481747183a873
private theorem box10569_12_gram27_checked : box10569_12_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram27_run (by decide +kernel)

def box10569_12_gram25 : Tree 12 := .split 9 0xb741213090a4b18472a34031329092304310 7 8 (118104800358994) box10569_12_gram26 box10569_12_gram27
private theorem box10569_12_gram25_checked : box10569_12_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram25_run box10569_12_gram25_left_eq box10569_12_gram25_right_eq box10569_12_gram26_checked box10569_12_gram27_checked

private def box10569_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram24_right.bind (run row10569Orientation.signs 6 0x213085baba94b98432909230))).map Grid.toRows)
private def box10569_12_gram28_run0 : Option (Grid 12) := box10569_12_gram28_run0Rows.map Grid.ofRows
private theorem box10569_12_gram28_run0_eq : (box10569_12_gram24_right.bind (run row10569Orientation.signs 6 0x213085baba94b98432909230)) = box10569_12_gram28_run0 := by decide +kernel

private theorem box10569_12_gram28_run : box10569_12_gram24_right.bind (run row10569Orientation.signs 6 0x213085baba94b98432909230) = box10569_12_gram28_run0 :=
  box10569_12_gram28_run0_eq

private def box10569_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram28_run0 0 0 7 8 (118104800358994) false).map Grid.toRows)
private def box10569_12_gram28_left : Option (Grid 12) := box10569_12_gram28_leftRows.map Grid.ofRows
private theorem box10569_12_gram28_left_eq : splitChild? row10569Orientation.signs box10569_12_gram28_run0 0 0 7 8 (118104800358994) false = box10569_12_gram28_left := by decide +kernel

private def box10569_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram28_run0 0 0 7 8 (118104800358994) true).map Grid.toRows)
private def box10569_12_gram28_right : Option (Grid 12) := box10569_12_gram28_rightRows.map Grid.ofRows
private theorem box10569_12_gram28_right_eq : splitChild? row10569Orientation.signs box10569_12_gram28_run0 0 0 7 8 (118104800358994) true = box10569_12_gram28_right := by decide +kernel

private def box10569_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram28_left.bind (run row10569Orientation.signs 16 0x321032ba21b9b3a8a2b692b6b296b295ba94b984987492b198a4b184a8748174))).map Grid.toRows)
private def box10569_12_gram29_run0 : Option (Grid 12) := box10569_12_gram29_run0Rows.map Grid.ofRows
private theorem box10569_12_gram29_run0_eq : (box10569_12_gram28_left.bind (run row10569Orientation.signs 16 0x321032ba21b9b3a8a2b692b6b296b295ba94b984987492b198a4b184a8748174)) = box10569_12_gram29_run0 := by decide +kernel

private theorem box10569_12_gram29_run : box10569_12_gram28_left.bind (run row10569Orientation.signs 16 0x321032ba21b9b3a8a2b692b6b296b295ba94b984987492b198a4b184a8748174) = box10569_12_gram29_run0 :=
  box10569_12_gram29_run0_eq

def box10569_12_gram29 : Tree 12 := .close 16 0x321032ba21b9b3a8a2b692b6b296b295ba94b984987492b198a4b184a8748174
private theorem box10569_12_gram29_checked : box10569_12_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram29_run (by decide +kernel)

private def box10569_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram28_right.bind (run row10569Orientation.signs 32 0xb062605250a860b4b084a07465a3b29392b1a04140316390329085ba63ba53ba43a9b3a893a863a853a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a174817471837083a873))).map Grid.toRows)
private def box10569_12_gram30_run0 : Option (Grid 12) := box10569_12_gram30_run0Rows.map Grid.ofRows
private theorem box10569_12_gram30_run0_eq : (box10569_12_gram28_right.bind (run row10569Orientation.signs 32 0xb062605250a860b4b084a07465a3b29392b1a04140316390329085ba63ba53ba43a9b3a893a863a853a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a174817471837083a873)) = box10569_12_gram30_run0 := by decide +kernel

private def box10569_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram30_run0.bind (run row10569Orientation.signs 7 0xb062605250a860b4b084a07465a3))).map Grid.toRows)
private def box10569_12_gram30_run32 : Option (Grid 12) := box10569_12_gram30_run32Rows.map Grid.ofRows
private theorem box10569_12_gram30_run32_eq : (box10569_12_gram30_run0.bind (run row10569Orientation.signs 7 0xb062605250a860b4b084a07465a3)) = box10569_12_gram30_run32 := by decide +kernel

private theorem box10569_12_gram30_run : box10569_12_gram28_right.bind (run row10569Orientation.signs 39 0xb062605250a860b4b084a07465a3b29392b1a04140316390329085ba63ba53ba43a9b3a893a863a853a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a174817471837083a873) = box10569_12_gram30_run32 :=
  run_from_eq row10569Orientation.signs 32 7 0xb062605250a860b4b084a07465a3b29392b1a04140316390329085ba63ba53ba43a9b3a893a863a853a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a174817471837083a873 box10569_12_gram30_run0_eq (box10569_12_gram30_run32_eq)

def box10569_12_gram30 : Tree 12 := .close 39 0xb062605250a860b4b084a07465a3b29392b1a04140316390329085ba63ba53ba43a9b3a893a863a853a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a174817471837083a873
private theorem box10569_12_gram30_checked : box10569_12_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram30_run (by decide +kernel)

def box10569_12_gram28 : Tree 12 := .split 6 0x213085baba94b98432909230 7 8 (118104800358994) box10569_12_gram29 box10569_12_gram30
private theorem box10569_12_gram28_checked : box10569_12_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram28_run box10569_12_gram28_left_eq box10569_12_gram28_right_eq box10569_12_gram29_checked box10569_12_gram30_checked

def box10569_12_gram24 : Tree 12 := .split 16 0x439790a49031403193a7a397439793a893a7a39787a393a893a7a39793a893a7 4 11 (-104065979444149) box10569_12_gram25 box10569_12_gram28
private theorem box10569_12_gram24_checked : box10569_12_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram24_run box10569_12_gram24_left_eq box10569_12_gram24_right_eq box10569_12_gram25_checked box10569_12_gram28_checked

private def box10569_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram23_right.bind (run row10569Orientation.signs 32 0x439790314031431093a7a39743974031431093a893a7a397439790a487a380a34031431093a893a7a397403193a893a7a39793a893a7a397439793a893a7a39793a893a7a39793a893a7a39793a893a7a39785a793a7b984b07470834031))).map Grid.toRows)
private def box10569_12_gram31_run0 : Option (Grid 12) := box10569_12_gram31_run0Rows.map Grid.ofRows
private theorem box10569_12_gram31_run0_eq : (box10569_12_gram23_right.bind (run row10569Orientation.signs 32 0x439790314031431093a7a39743974031431093a893a7a397439790a487a380a34031431093a893a7a397403193a893a7a39793a893a7a397439793a893a7a39793a893a7a39793a893a7a39793a893a7a39785a793a7b984b07470834031)) = box10569_12_gram31_run0 := by decide +kernel

private def box10569_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram31_run0.bind (run row10569Orientation.signs 15 0x439790314031431093a7a39743974031431093a893a7a397439790a487a3))).map Grid.toRows)
private def box10569_12_gram31_run32 : Option (Grid 12) := box10569_12_gram31_run32Rows.map Grid.ofRows
private theorem box10569_12_gram31_run32_eq : (box10569_12_gram31_run0.bind (run row10569Orientation.signs 15 0x439790314031431093a7a39743974031431093a893a7a397439790a487a3)) = box10569_12_gram31_run32 := by decide +kernel

private theorem box10569_12_gram31_run : box10569_12_gram23_right.bind (run row10569Orientation.signs 47 0x439790314031431093a7a39743974031431093a893a7a397439790a487a380a34031431093a893a7a397403193a893a7a39793a893a7a397439793a893a7a39793a893a7a39793a893a7a39793a893a7a39785a793a7b984b07470834031) = box10569_12_gram31_run32 :=
  run_from_eq row10569Orientation.signs 32 15 0x439790314031431093a7a39743974031431093a893a7a397439790a487a380a34031431093a893a7a397403193a893a7a39793a893a7a397439793a893a7a39793a893a7a39793a893a7a39793a893a7a39785a793a7b984b07470834031 box10569_12_gram31_run0_eq (box10569_12_gram31_run32_eq)

private def box10569_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram31_run32 0 0 4 11 (-81929460027095) false).map Grid.toRows)
private def box10569_12_gram31_left : Option (Grid 12) := box10569_12_gram31_leftRows.map Grid.ofRows
private theorem box10569_12_gram31_left_eq : splitChild? row10569Orientation.signs box10569_12_gram31_run32 0 0 4 11 (-81929460027095) false = box10569_12_gram31_left := by decide +kernel

private def box10569_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram31_run32 0 0 4 11 (-81929460027095) true).map Grid.toRows)
private def box10569_12_gram31_right : Option (Grid 12) := box10569_12_gram31_rightRows.map Grid.ofRows
private theorem box10569_12_gram31_right_eq : splitChild? row10569Orientation.signs box10569_12_gram31_run32 0 0 4 11 (-81929460027095) true = box10569_12_gram31_right := by decide +kernel

private def box10569_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram31_left.bind (run row10569Orientation.signs 10 0x213086ba85bab2a698b490a4ba94403132904310))).map Grid.toRows)
private def box10569_12_gram32_run0 : Option (Grid 12) := box10569_12_gram32_run0Rows.map Grid.ofRows
private theorem box10569_12_gram32_run0_eq : (box10569_12_gram31_left.bind (run row10569Orientation.signs 10 0x213086ba85bab2a698b490a4ba94403132904310)) = box10569_12_gram32_run0 := by decide +kernel

private theorem box10569_12_gram32_run : box10569_12_gram31_left.bind (run row10569Orientation.signs 10 0x213086ba85bab2a698b490a4ba94403132904310) = box10569_12_gram32_run0 :=
  box10569_12_gram32_run0_eq

private def box10569_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram32_run0 0 0 7 8 (118104800358994) false).map Grid.toRows)
private def box10569_12_gram32_left : Option (Grid 12) := box10569_12_gram32_leftRows.map Grid.ofRows
private theorem box10569_12_gram32_left_eq : splitChild? row10569Orientation.signs box10569_12_gram32_run0 0 0 7 8 (118104800358994) false = box10569_12_gram32_left := by decide +kernel

private def box10569_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram32_run0 0 0 7 8 (118104800358994) true).map Grid.toRows)
private def box10569_12_gram32_right : Option (Grid 12) := box10569_12_gram32_rightRows.map Grid.ofRows
private theorem box10569_12_gram32_right_eq : splitChild? row10569Orientation.signs box10569_12_gram32_run0 0 0 7 8 (118104800358994) true = box10569_12_gram32_right := by decide +kernel

private def box10569_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram32_left.bind (run row10569Orientation.signs 28 0x20b6b29660b4b084b2a3b062605292b1b2a1803140313290923064b965a8b3a893a850a8a387438792b6a2b5ba94b984b184a87498748174))).map Grid.toRows)
private def box10569_12_gram33_run0 : Option (Grid 12) := box10569_12_gram33_run0Rows.map Grid.ofRows
private theorem box10569_12_gram33_run0_eq : (box10569_12_gram32_left.bind (run row10569Orientation.signs 28 0x20b6b29660b4b084b2a3b062605292b1b2a1803140313290923064b965a8b3a893a850a8a387438792b6a2b5ba94b984b184a87498748174)) = box10569_12_gram33_run0 := by decide +kernel

private theorem box10569_12_gram33_run : box10569_12_gram32_left.bind (run row10569Orientation.signs 28 0x20b6b29660b4b084b2a3b062605292b1b2a1803140313290923064b965a8b3a893a850a8a387438792b6a2b5ba94b984b184a87498748174) = box10569_12_gram33_run0 :=
  box10569_12_gram33_run0_eq

def box10569_12_gram33 : Tree 12 := .close 28 0x20b6b29660b4b084b2a3b062605292b1b2a1803140313290923064b965a8b3a893a850a8a387438792b6a2b5ba94b984b184a87498748174
private theorem box10569_12_gram33_checked : box10569_12_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram33_run (by decide +kernel)

private def box10569_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram32_right.bind (run row10569Orientation.signs 32 0x312021bab19832a6a2b591a481a49874a17487a3b2a37183a25332a0639053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_12_gram34_run0 : Option (Grid 12) := box10569_12_gram34_run0Rows.map Grid.ofRows
private theorem box10569_12_gram34_run0_eq : (box10569_12_gram32_right.bind (run row10569Orientation.signs 32 0x312021bab19832a6a2b591a481a49874a17487a3b2a37183a25332a0639053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873)) = box10569_12_gram34_run0 := by decide +kernel

private theorem box10569_12_gram34_run : box10569_12_gram32_right.bind (run row10569Orientation.signs 32 0x312021bab19832a6a2b591a481a49874a17487a3b2a37183a25332a0639053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873) = box10569_12_gram34_run0 :=
  box10569_12_gram34_run0_eq

def box10569_12_gram34 : Tree 12 := .close 32 0x312021bab19832a6a2b591a481a49874a17487a3b2a37183a25332a0639053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873
private theorem box10569_12_gram34_checked : box10569_12_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram34_run (by decide +kernel)

def box10569_12_gram32 : Tree 12 := .split 10 0x213086ba85bab2a698b490a4ba94403132904310 7 8 (118104800358994) box10569_12_gram33 box10569_12_gram34
private theorem box10569_12_gram32_checked : box10569_12_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram32_run box10569_12_gram32_left_eq box10569_12_gram32_right_eq box10569_12_gram33_checked box10569_12_gram34_checked

private def box10569_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a2b2a082a032a06390a2b5a0b5b2a3b0625062605232a0823065a863a860a850a8a2b586ba85b9b387b2a698b4ba94b794b984b784b0843290))).map Grid.toRows)
private def box10569_12_gram35_run0 : Option (Grid 12) := box10569_12_gram35_run0Rows.map Grid.ofRows
private theorem box10569_12_gram35_run0_eq : (box10569_12_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a2b2a082a032a06390a2b5a0b5b2a3b0625062605232a0823065a863a860a850a8a2b586ba85b9b387b2a698b4ba94b794b984b784b0843290)) = box10569_12_gram35_run0 := by decide +kernel

private def box10569_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram35_run0.bind (run row10569Orientation.signs 2 0x82a6a2b5))).map Grid.toRows)
private def box10569_12_gram35_run32 : Option (Grid 12) := box10569_12_gram35_run32Rows.map Grid.ofRows
private theorem box10569_12_gram35_run32_eq : (box10569_12_gram35_run0.bind (run row10569Orientation.signs 2 0x82a6a2b5)) = box10569_12_gram35_run32 := by decide +kernel

private theorem box10569_12_gram35_run : box10569_12_gram31_right.bind (run row10569Orientation.signs 34 0x82a6a2b582b5b2a5a26363a2b2a082a032a06390a2b5a0b5b2a3b0625062605232a0823065a863a860a850a8a2b586ba85b9b387b2a698b4ba94b794b984b784b0843290) = box10569_12_gram35_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x82a6a2b582b5b2a5a26363a2b2a082a032a06390a2b5a0b5b2a3b0625062605232a0823065a863a860a850a8a2b586ba85b9b387b2a698b4ba94b794b984b784b0843290 box10569_12_gram35_run0_eq (box10569_12_gram35_run32_eq)

def box10569_12_gram35 : Tree 12 := .close 34 0x82a6a2b582b5b2a5a26363a2b2a082a032a06390a2b5a0b5b2a3b0625062605232a0823065a863a860a850a8a2b586ba85b9b387b2a698b4ba94b794b984b784b0843290
private theorem box10569_12_gram35_checked : box10569_12_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram35_run (by decide +kernel)

def box10569_12_gram31 : Tree 12 := .split 47 0x439790314031431093a7a39743974031431093a893a7a397439790a487a380a34031431093a893a7a397403193a893a7a39793a893a7a397439793a893a7a39793a893a7a39793a893a7a39793a893a7a39785a793a7b984b07470834031 4 11 (-81929460027095) box10569_12_gram32 box10569_12_gram35
private theorem box10569_12_gram31_checked : box10569_12_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram31_run box10569_12_gram31_left_eq box10569_12_gram31_right_eq box10569_12_gram32_checked box10569_12_gram35_checked

def box10569_12_gram23 : Tree 12 := .split 24 0x87a380a3a39743974387b0a6b791a041703193a893a7a38791a4a17487a37183632060a8a387b784b18498748174a873 4 11 (-92997719735622) box10569_12_gram24 box10569_12_gram31
private theorem box10569_12_gram23_checked : box10569_12_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram23_run box10569_12_gram23_left_eq box10569_12_gram23_right_eq box10569_12_gram24_checked box10569_12_gram31_checked

def box10569_12_gram17 : Tree 12 := .split 0 0x0 7 8 (108965921022949) box10569_12_gram18 box10569_12_gram23
private theorem box10569_12_gram17_checked : box10569_12_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram17_run box10569_12_gram17_left_eq box10569_12_gram17_right_eq box10569_12_gram18_checked box10569_12_gram23_checked

private def box10569_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram16_right.bind (run row10569Orientation.signs 6 0x85bab2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_12_gram36_run0 : Option (Grid 12) := box10569_12_gram36_run0Rows.map Grid.ofRows
private theorem box10569_12_gram36_run0_eq : (box10569_12_gram16_right.bind (run row10569Orientation.signs 6 0x85bab2a698b4ba94b984b184)) = box10569_12_gram36_run0 := by decide +kernel

private theorem box10569_12_gram36_run : box10569_12_gram16_right.bind (run row10569Orientation.signs 6 0x85bab2a698b4ba94b984b184) = box10569_12_gram36_run0 :=
  box10569_12_gram36_run0_eq

private def box10569_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram36_run0 0 0 7 8 (108370270376096) false).map Grid.toRows)
private def box10569_12_gram36_left : Option (Grid 12) := box10569_12_gram36_leftRows.map Grid.ofRows
private theorem box10569_12_gram36_left_eq : splitChild? row10569Orientation.signs box10569_12_gram36_run0 0 0 7 8 (108370270376096) false = box10569_12_gram36_left := by decide +kernel

private def box10569_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram36_run0 0 0 7 8 (108370270376096) true).map Grid.toRows)
private def box10569_12_gram36_right : Option (Grid 12) := box10569_12_gram36_rightRows.map Grid.ofRows
private theorem box10569_12_gram36_right_eq : splitChild? row10569Orientation.signs box10569_12_gram36_run0 0 0 7 8 (108370270376096) true = box10569_12_gram36_right := by decide +kernel

private def box10569_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram36_left.bind (run row10569Orientation.signs 18 0x53a885baba8585baba8585baba8585baba8585baba8585ba93a8b198a387a89498748174))).map Grid.toRows)
private def box10569_12_gram37_run0 : Option (Grid 12) := box10569_12_gram37_run0Rows.map Grid.ofRows
private theorem box10569_12_gram37_run0_eq : (box10569_12_gram36_left.bind (run row10569Orientation.signs 18 0x53a885baba8585baba8585baba8585baba8585baba8585ba93a8b198a387a89498748174)) = box10569_12_gram37_run0 := by decide +kernel

private theorem box10569_12_gram37_run : box10569_12_gram36_left.bind (run row10569Orientation.signs 18 0x53a885baba8585baba8585baba8585baba8585baba8585ba93a8b198a387a89498748174) = box10569_12_gram37_run0 :=
  box10569_12_gram37_run0_eq

private def box10569_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram37_run0 0 0 4 11 (-48724680901513) false).map Grid.toRows)
private def box10569_12_gram37_left : Option (Grid 12) := box10569_12_gram37_leftRows.map Grid.ofRows
private theorem box10569_12_gram37_left_eq : splitChild? row10569Orientation.signs box10569_12_gram37_run0 0 0 4 11 (-48724680901513) false = box10569_12_gram37_left := by decide +kernel

private def box10569_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram37_run0 0 0 4 11 (-48724680901513) true).map Grid.toRows)
private def box10569_12_gram37_right : Option (Grid 12) := box10569_12_gram37_rightRows.map Grid.ofRows
private theorem box10569_12_gram37_right_eq : splitChild? row10569Orientation.signs box10569_12_gram37_run0 0 0 4 11 (-48724680901513) true = box10569_12_gram37_right := by decide +kernel

private theorem box10569_12_gram38_run : box10569_12_gram37_left.bind (run row10569Orientation.signs 0 0x0) = box10569_12_gram37_left :=
  run_from_zero row10569Orientation.signs 0 box10569_12_gram37_left

private def box10569_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram37_left 0 0 7 8 (95923299077008) false).map Grid.toRows)
private def box10569_12_gram38_left : Option (Grid 12) := box10569_12_gram38_leftRows.map Grid.ofRows
private theorem box10569_12_gram38_left_eq : splitChild? row10569Orientation.signs box10569_12_gram37_left 0 0 7 8 (95923299077008) false = box10569_12_gram38_left := by decide +kernel

private def box10569_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_12_gram37_left 0 0 7 8 (95923299077008) true).map Grid.toRows)
private def box10569_12_gram38_right : Option (Grid 12) := box10569_12_gram38_rightRows.map Grid.ofRows
private theorem box10569_12_gram38_right_eq : splitChild? row10569Orientation.signs box10569_12_gram37_left 0 0 7 8 (95923299077008) true = box10569_12_gram38_right := by decide +kernel

private def box10569_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram38_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_12_gram39_run0 : Option (Grid 12) := box10569_12_gram39_run0Rows.map Grid.ofRows
private theorem box10569_12_gram39_run0_eq : (box10569_12_gram38_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_12_gram39_run0 := by decide +kernel

private theorem box10569_12_gram39_run : box10569_12_gram38_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_12_gram39_run0 :=
  box10569_12_gram39_run0_eq

def box10569_12_gram39 : Tree 12 := .close 2 0x30414387
private theorem box10569_12_gram39_checked : box10569_12_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_12_gram39_run (by decide +kernel)

private def box10569_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram38_right.bind (run row10569Orientation.signs 32 0x20a882a68296a2b5a0748074b2a3a2537043403132a092304310b3a853a8a2b590849374a043a041403186ba85baa3874387b2a6ba94b984a8749874a1747183))).map Grid.toRows)
private def box10569_12_gram40_run0 : Option (Grid 12) := box10569_12_gram40_run0Rows.map Grid.ofRows
private theorem box10569_12_gram40_run0_eq : (box10569_12_gram38_right.bind (run row10569Orientation.signs 32 0x20a882a68296a2b5a0748074b2a3a2537043403132a092304310b3a853a8a2b590849374a043a041403186ba85baa3874387b2a6ba94b984a8749874a1747183)) = box10569_12_gram40_run0 := by decide +kernel

private theorem box10569_12_gram40_run : box10569_12_gram38_right.bind (run row10569Orientation.signs 32 0x20a882a68296a2b5a0748074b2a3a2537043403132a092304310b3a853a8a2b590849374a043a041403186ba85baa3874387b2a6ba94b984a8749874a1747183) = box10569_12_gram40_run0 :=
  box10569_12_gram40_run0_eq

def box10569_12_gram40 : Tree 12 := .close 32 0x20a882a68296a2b5a0748074b2a3a2537043403132a092304310b3a853a8a2b590849374a043a041403186ba85baa3874387b2a6ba94b984a8749874a1747183
private theorem box10569_12_gram40_checked : box10569_12_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram40_run (by decide +kernel)

def box10569_12_gram38 : Tree 12 := .split 0 0x0 7 8 (95923299077008) box10569_12_gram39 box10569_12_gram40
private theorem box10569_12_gram38_checked : box10569_12_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram38_run box10569_12_gram38_left_eq box10569_12_gram38_right_eq box10569_12_gram39_checked box10569_12_gram40_checked

private def box10569_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram37_right.bind (run row10569Orientation.signs 32 0x321032a821a8a3878296a2b5a894b2a3a25392b1b2a182a082302130321086ba53ba21ba53b993b8b3a8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784))).map Grid.toRows)
private def box10569_12_gram41_run0 : Option (Grid 12) := box10569_12_gram41_run0Rows.map Grid.ofRows
private theorem box10569_12_gram41_run0_eq : (box10569_12_gram37_right.bind (run row10569Orientation.signs 32 0x321032a821a8a3878296a2b5a894b2a3a25392b1b2a182a082302130321086ba53ba21ba53b993b8b3a8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784)) = box10569_12_gram41_run0 := by decide +kernel

private theorem box10569_12_gram41_run : box10569_12_gram37_right.bind (run row10569Orientation.signs 32 0x321032a821a8a3878296a2b5a894b2a3a25392b1b2a182a082302130321086ba53ba21ba53b993b8b3a8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784) = box10569_12_gram41_run0 :=
  box10569_12_gram41_run0_eq

def box10569_12_gram41 : Tree 12 := .close 32 0x321032a821a8a3878296a2b5a894b2a3a25392b1b2a182a082302130321086ba53ba21ba53b993b8b3a8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784
private theorem box10569_12_gram41_checked : box10569_12_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram41_run (by decide +kernel)

def box10569_12_gram37 : Tree 12 := .split 18 0x53a885baba8585baba8585baba8585baba8585baba8585ba93a8b198a387a89498748174 4 11 (-48724680901513) box10569_12_gram38 box10569_12_gram41
private theorem box10569_12_gram37_checked : box10569_12_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box10569_12_gram37_run box10569_12_gram37_left_eq box10569_12_gram37_right_eq box10569_12_gram38_checked box10569_12_gram41_checked

private def box10569_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_12_gram36_right.bind (run row10569Orientation.signs 22 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386ba85b9ba94b98498748174a873))).map Grid.toRows)
private def box10569_12_gram42_run0 : Option (Grid 12) := box10569_12_gram42_run0Rows.map Grid.ofRows
private theorem box10569_12_gram42_run0_eq : (box10569_12_gram36_right.bind (run row10569Orientation.signs 22 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386ba85b9ba94b98498748174a873)) = box10569_12_gram42_run0 := by decide +kernel

private theorem box10569_12_gram42_run : box10569_12_gram36_right.bind (run row10569Orientation.signs 22 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386ba85b9ba94b98498748174a873) = box10569_12_gram42_run0 :=
  box10569_12_gram42_run0_eq

def box10569_12_gram42 : Tree 12 := .close 22 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386ba85b9ba94b98498748174a873
private theorem box10569_12_gram42_checked : box10569_12_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_12_gram42_run (by decide +kernel)

def box10569_12_gram36 : Tree 12 := .split 6 0x85bab2a698b4ba94b984b184 7 8 (108370270376096) box10569_12_gram37 box10569_12_gram42
private theorem box10569_12_gram36_checked : box10569_12_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram36_run box10569_12_gram36_left_eq box10569_12_gram36_right_eq box10569_12_gram37_checked box10569_12_gram42_checked

def box10569_12_gram16 : Tree 12 := .split 6 0x90a487a34380987440314310 4 11 (-70861200318567) box10569_12_gram17 box10569_12_gram36
private theorem box10569_12_gram16_checked : box10569_12_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram16_run box10569_12_gram16_left_eq box10569_12_gram16_right_eq box10569_12_gram17_checked box10569_12_gram36_checked

def box10569_12_gram14 : Tree 12 := .split 11 0x40314380403143804310403143804310403143804031 7 8 (83476327777921) box10569_12_gram15 box10569_12_gram16
theorem box10569_12_gram14_checked : box10569_12_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_12_gram14_run box10569_12_gram14_left_eq box10569_12_gram14_right_eq box10569_12_gram15_checked box10569_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
