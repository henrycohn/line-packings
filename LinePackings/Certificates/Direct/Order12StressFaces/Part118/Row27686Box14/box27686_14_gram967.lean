module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram967_run : box27686_14_gram945_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram945_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram945_right

private def box27686_14_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram945_right 0 0 1 10 (183382146069542) false).map Grid.toRows)
private def box27686_14_gram967_left : Option (Grid 12) := box27686_14_gram967_leftRows.map Grid.ofRows
private theorem box27686_14_gram967_left_eq : splitChild? row27686Orientation.signs box27686_14_gram945_right 0 0 1 10 (183382146069542) false = box27686_14_gram967_left := by decide +kernel

private def box27686_14_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram945_right 0 0 1 10 (183382146069542) true).map Grid.toRows)
private def box27686_14_gram967_right : Option (Grid 12) := box27686_14_gram967_rightRows.map Grid.ofRows
private theorem box27686_14_gram967_right_eq : splitChild? row27686Orientation.signs box27686_14_gram945_right 0 0 1 10 (183382146069542) true = box27686_14_gram967_right := by decide +kernel

private theorem box27686_14_gram968_run : box27686_14_gram967_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram967_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram967_left

private def box27686_14_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram967_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram968_left : Option (Grid 12) := box27686_14_gram968_leftRows.map Grid.ofRows
private theorem box27686_14_gram968_left_eq : splitChild? row27686Orientation.signs box27686_14_gram967_left 0 0 1 7 (-90676120585679) false = box27686_14_gram968_left := by decide +kernel

private def box27686_14_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram967_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram968_right : Option (Grid 12) := box27686_14_gram968_rightRows.map Grid.ofRows
private theorem box27686_14_gram968_right_eq : splitChild? row27686Orientation.signs box27686_14_gram967_left 0 0 1 7 (-90676120585679) true = box27686_14_gram968_right := by decide +kernel

private def box27686_14_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram968_left.bind (run row27686Orientation.signs 27 0x43a775a353714351a34175a354715371435175a354715371a34143a775a3a341537143515471974195419173507375a1a47154717031))).map Grid.toRows)
private def box27686_14_gram969_run0 : Option (Grid 12) := box27686_14_gram969_run0Rows.map Grid.ofRows
private theorem box27686_14_gram969_run0_eq : (box27686_14_gram968_left.bind (run row27686Orientation.signs 27 0x43a775a353714351a34175a354715371435175a354715371a34143a775a3a341537143515471974195419173507375a1a47154717031)) = box27686_14_gram969_run0 := by decide +kernel

private theorem box27686_14_gram969_run : box27686_14_gram968_left.bind (run row27686Orientation.signs 27 0x43a775a353714351a34175a354715371435175a354715371a34143a775a3a341537143515471974195419173507375a1a47154717031) = box27686_14_gram969_run0 :=
  box27686_14_gram969_run0_eq

private def box27686_14_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram969_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram969_left : Option (Grid 12) := box27686_14_gram969_leftRows.map Grid.ofRows
private theorem box27686_14_gram969_left_eq : splitChild? row27686Orientation.signs box27686_14_gram969_run0 0 0 3 7 (51003243083561) false = box27686_14_gram969_left := by decide +kernel

private def box27686_14_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram969_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram969_right : Option (Grid 12) := box27686_14_gram969_rightRows.map Grid.ofRows
private theorem box27686_14_gram969_right_eq : splitChild? row27686Orientation.signs box27686_14_gram969_run0 0 0 3 7 (51003243083561) true = box27686_14_gram969_right := by decide +kernel

private def box27686_14_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram969_left.bind (run row27686Orientation.signs 13 0x98408493a273403132a0984084a743a787a380a3a273a073a051))).map Grid.toRows)
private def box27686_14_gram970_run0 : Option (Grid 12) := box27686_14_gram970_run0Rows.map Grid.ofRows
private theorem box27686_14_gram970_run0_eq : (box27686_14_gram969_left.bind (run row27686Orientation.signs 13 0x98408493a273403132a0984084a743a787a380a3a273a073a051)) = box27686_14_gram970_run0 := by decide +kernel

private theorem box27686_14_gram970_run : box27686_14_gram969_left.bind (run row27686Orientation.signs 13 0x98408493a273403132a0984084a743a787a380a3a273a073a051) = box27686_14_gram970_run0 :=
  box27686_14_gram970_run0_eq

private def box27686_14_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram970_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram970_left : Option (Grid 12) := box27686_14_gram970_leftRows.map Grid.ofRows
private theorem box27686_14_gram970_left_eq : splitChild? row27686Orientation.signs box27686_14_gram970_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram970_left := by decide +kernel

private def box27686_14_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram970_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram970_right : Option (Grid 12) := box27686_14_gram970_rightRows.map Grid.ofRows
private theorem box27686_14_gram970_right_eq : splitChild? row27686Orientation.signs box27686_14_gram970_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram970_right := by decide +kernel

private def box27686_14_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram970_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3417531))).map Grid.toRows)
private def box27686_14_gram971_run0 : Option (Grid 12) := box27686_14_gram971_run0Rows.map Grid.ofRows
private theorem box27686_14_gram971_run0_eq : (box27686_14_gram970_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3417531)) = box27686_14_gram971_run0 := by decide +kernel

private theorem box27686_14_gram971_run : box27686_14_gram970_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3417531) = box27686_14_gram971_run0 :=
  box27686_14_gram971_run0_eq

def box27686_14_gram971 : Tree 12 := .close 5 0xa031a37575a3a3417531
private theorem box27686_14_gram971_checked : box27686_14_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram970_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram971_run (by decide +kernel)

private def box27686_14_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram970_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973a2732173a6536352537132a0a940974075a390a3a273527363725371403132a043a787a375a3a273a0739143a34132a0a940a273a47153714371a341703132a0))).map Grid.toRows)
private def box27686_14_gram972_run0 : Option (Grid 12) := box27686_14_gram972_run0Rows.map Grid.ofRows
private theorem box27686_14_gram972_run0_eq : (box27686_14_gram970_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973a2732173a6536352537132a0a940974075a390a3a273527363725371403132a043a787a375a3a273a0739143a34132a0a940a273a47153714371a341703132a0)) = box27686_14_gram972_run0 := by decide +kernel

private def box27686_14_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram972_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973))).map Grid.toRows)
private def box27686_14_gram972_run32 : Option (Grid 12) := box27686_14_gram972_run32Rows.map Grid.ofRows
private theorem box27686_14_gram972_run32_eq : (box27686_14_gram972_run0.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973)) = box27686_14_gram972_run32 := by decide +kernel

private def box27686_14_gram972_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram972_run32.bind (run row27686Orientation.signs 5 0x60828072607276816081))).map Grid.toRows)
private def box27686_14_gram972_run64 : Option (Grid 12) := box27686_14_gram972_run64Rows.map Grid.ofRows
private theorem box27686_14_gram972_run64_eq : (box27686_14_gram972_run32.bind (run row27686Orientation.signs 5 0x60828072607276816081)) = box27686_14_gram972_run64 := by decide +kernel

private theorem box27686_14_gram972_run : box27686_14_gram970_right.bind (run row27686Orientation.signs 69 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973a2732173a6536352537132a0a940974075a390a3a273527363725371403132a043a787a375a3a273a0739143a34132a0a940a273a47153714371a341703132a0) = box27686_14_gram972_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973a2732173a6536352537132a0a940974075a390a3a273527363725371403132a043a787a375a3a273a0739143a34132a0a940a273a47153714371a341703132a0 box27686_14_gram972_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973 box27686_14_gram972_run32_eq (box27686_14_gram972_run64_eq))

def box27686_14_gram972 : Tree 12 := .close 69 0x60828072607276816081826186b996b898b661a596759671a62186217621954061a5819398739573a27382732173807376a254315031a62132a09740914061a5a67575a390a38793a973a2732173a6536352537132a0a940974075a390a3a273527363725371403132a043a787a375a3a273a0739143a34132a0a940a273a47153714371a341703132a0
private theorem box27686_14_gram972_checked : box27686_14_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram970_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram972_run (by decide +kernel)

def box27686_14_gram970 : Tree 12 := .split 13 0x98408493a273403132a0984084a743a787a380a3a273a073a051 1 7 (-102264373771162) box27686_14_gram971 box27686_14_gram972
private theorem box27686_14_gram970_checked : box27686_14_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram969_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram970_run box27686_14_gram970_left_eq box27686_14_gram970_right_eq box27686_14_gram971_checked box27686_14_gram972_checked

private def box27686_14_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram969_right.bind (run row27686Orientation.signs 14 0x73a55371a341753171a5a4754375a17575a354715371a34175315431))).map Grid.toRows)
private def box27686_14_gram973_run0 : Option (Grid 12) := box27686_14_gram973_run0Rows.map Grid.ofRows
private theorem box27686_14_gram973_run0_eq : (box27686_14_gram969_right.bind (run row27686Orientation.signs 14 0x73a55371a341753171a5a4754375a17575a354715371a34175315431)) = box27686_14_gram973_run0 := by decide +kernel

private theorem box27686_14_gram973_run : box27686_14_gram969_right.bind (run row27686Orientation.signs 14 0x73a55371a341753171a5a4754375a17575a354715371a34175315431) = box27686_14_gram973_run0 :=
  box27686_14_gram973_run0_eq

def box27686_14_gram973 : Tree 12 := .close 14 0x73a55371a341753171a5a4754375a17575a354715371a34175315431
private theorem box27686_14_gram973_checked : box27686_14_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram969_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram973_run (by decide +kernel)

def box27686_14_gram969 : Tree 12 := .split 27 0x43a775a353714351a34175a354715371435175a354715371a34143a775a3a341537143515471974195419173507375a1a47154717031 3 7 (51003243083561) box27686_14_gram970 box27686_14_gram973
private theorem box27686_14_gram969_checked : box27686_14_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram968_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram969_run box27686_14_gram969_left_eq box27686_14_gram969_right_eq box27686_14_gram970_checked box27686_14_gram973_checked

private def box27686_14_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram968_right.bind (run row27686Orientation.signs 5 0x954175a1a47154719230))).map Grid.toRows)
private def box27686_14_gram974_run0 : Option (Grid 12) := box27686_14_gram974_run0Rows.map Grid.ofRows
private theorem box27686_14_gram974_run0_eq : (box27686_14_gram968_right.bind (run row27686Orientation.signs 5 0x954175a1a47154719230)) = box27686_14_gram974_run0 := by decide +kernel

private theorem box27686_14_gram974_run : box27686_14_gram968_right.bind (run row27686Orientation.signs 5 0x954175a1a47154719230) = box27686_14_gram974_run0 :=
  box27686_14_gram974_run0_eq

private def box27686_14_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram974_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram974_left : Option (Grid 12) := box27686_14_gram974_leftRows.map Grid.ofRows
private theorem box27686_14_gram974_left_eq : splitChild? row27686Orientation.signs box27686_14_gram974_run0 0 0 3 7 (51003243083561) false = box27686_14_gram974_left := by decide +kernel

private def box27686_14_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram974_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram974_right : Option (Grid 12) := box27686_14_gram974_rightRows.map Grid.ofRows
private theorem box27686_14_gram974_right_eq : splitChild? row27686Orientation.signs box27686_14_gram974_run0 0 0 3 7 (51003243083561) true = box27686_14_gram974_right := by decide +kernel

private def box27686_14_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram974_left.bind (run row27686Orientation.signs 18 0xa051a341403143a787a375a3a273a34143a7a341504143a75471a3414031327043a77031))).map Grid.toRows)
private def box27686_14_gram975_run0 : Option (Grid 12) := box27686_14_gram975_run0Rows.map Grid.ofRows
private theorem box27686_14_gram975_run0_eq : (box27686_14_gram974_left.bind (run row27686Orientation.signs 18 0xa051a341403143a787a375a3a273a34143a7a341504143a75471a3414031327043a77031)) = box27686_14_gram975_run0 := by decide +kernel

private theorem box27686_14_gram975_run : box27686_14_gram974_left.bind (run row27686Orientation.signs 18 0xa051a341403143a787a375a3a273a34143a7a341504143a75471a3414031327043a77031) = box27686_14_gram975_run0 :=
  box27686_14_gram975_run0_eq

private def box27686_14_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram975_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram975_left : Option (Grid 12) := box27686_14_gram975_leftRows.map Grid.ofRows
private theorem box27686_14_gram975_left_eq : splitChild? row27686Orientation.signs box27686_14_gram975_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram975_left := by decide +kernel

private def box27686_14_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram975_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram975_right : Option (Grid 12) := box27686_14_gram975_rightRows.map Grid.ofRows
private theorem box27686_14_gram975_right_eq : splitChild? row27686Orientation.signs box27686_14_gram975_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram975_right := by decide +kernel

private def box27686_14_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram975_left.bind (run row27686Orientation.signs 32 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a653914363525371a34190314031914043a775a3527391435371a34143a787a375a3217363725371a34140313270984084a743a775a38073a47163715371974170319140))).map Grid.toRows)
private def box27686_14_gram976_run0 : Option (Grid 12) := box27686_14_gram976_run0Rows.map Grid.ofRows
private theorem box27686_14_gram976_run0_eq : (box27686_14_gram975_left.bind (run row27686Orientation.signs 32 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a653914363525371a34190314031914043a775a3527391435371a34143a787a375a3217363725371a34140313270984084a743a775a38073a47163715371974170319140)) = box27686_14_gram976_run0 := by decide +kernel

private def box27686_14_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram976_run0.bind (run row27686Orientation.signs 32 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a6539143))).map Grid.toRows)
private def box27686_14_gram976_run32 : Option (Grid 12) := box27686_14_gram976_run32Rows.map Grid.ofRows
private theorem box27686_14_gram976_run32_eq : (box27686_14_gram976_run0.bind (run row27686Orientation.signs 32 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a6539143)) = box27686_14_gram976_run32 := by decide +kernel

private def box27686_14_gram976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram976_run32.bind (run row27686Orientation.signs 17 0x98b69683862186b996b898b663756175967186217621974086b996b861a576929671))).map Grid.toRows)
private def box27686_14_gram976_run64 : Option (Grid 12) := box27686_14_gram976_run64Rows.map Grid.ofRows
private theorem box27686_14_gram976_run64_eq : (box27686_14_gram976_run32.bind (run row27686Orientation.signs 17 0x98b69683862186b996b898b663756175967186217621974086b996b861a576929671)) = box27686_14_gram976_run64 := by decide +kernel

private theorem box27686_14_gram976_run : box27686_14_gram975_left.bind (run row27686Orientation.signs 81 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a653914363525371a34190314031914043a775a3527391435371a34143a787a375a3217363725371a34140313270984084a743a775a38073a47163715371974170319140) = box27686_14_gram976_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a653914363525371a34190314031914043a775a3527391435371a34143a787a375a3217363725371a34140313270984084a743a775a38073a47163715371974170319140 box27686_14_gram976_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a6539143 box27686_14_gram976_run32_eq (box27686_14_gram976_run64_eq))

def box27686_14_gram976 : Tree 12 := .close 81 0x98b69683862186b996b898b663756175967186217621974086b996b861a5769296719031a621862186b961a596a392a38193a973987376a263529671a621a9409740914061a5527376a2a05190315031a621914061a5a67575a3a2738273a653914363525371a34190314031914043a775a3527391435371a34143a787a375a3217363725371a34140313270984084a743a775a38073a47163715371974170319140
private theorem box27686_14_gram976_checked : box27686_14_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram976_run (by decide +kernel)

private def box27686_14_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram975_right.bind (run row27686Orientation.signs 32 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051503132a0a940984087a375a3a27352732173807391439043637284715371a051a3415031403132a084a743a775a3a273a07287a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_14_gram977_run0 : Option (Grid 12) := box27686_14_gram977_run0Rows.map Grid.ofRows
private theorem box27686_14_gram977_run0_eq : (box27686_14_gram975_right.bind (run row27686Orientation.signs 32 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051503132a0a940984087a375a3a27352732173807391439043637284715371a051a3415031403132a084a743a775a3a273a07287a1a471a37153714371703132a0)) = box27686_14_gram977_run0 := by decide +kernel

private def box27686_14_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram977_run0.bind (run row27686Orientation.signs 32 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051))).map Grid.toRows)
private def box27686_14_gram977_run32 : Option (Grid 12) := box27686_14_gram977_run32Rows.map Grid.ofRows
private theorem box27686_14_gram977_run32_eq : (box27686_14_gram977_run0.bind (run row27686Orientation.signs 32 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051)) = box27686_14_gram977_run32 := by decide +kernel

private def box27686_14_gram977_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram977_run32.bind (run row27686Orientation.signs 13 0x409898b680a396718471a05150318621762186b996b821a798b6))).map Grid.toRows)
private def box27686_14_gram977_run64 : Option (Grid 12) := box27686_14_gram977_run64Rows.map Grid.ofRows
private theorem box27686_14_gram977_run64_eq : (box27686_14_gram977_run32.bind (run row27686Orientation.signs 13 0x409898b680a396718471a05150318621762186b996b821a798b6)) = box27686_14_gram977_run64 := by decide +kernel

private theorem box27686_14_gram977_run : box27686_14_gram975_right.bind (run row27686Orientation.signs 77 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051503132a0a940984087a375a3a27352732173807391439043637284715371a051a3415031403132a084a743a775a3a273a07287a1a471a37153714371703132a0) = box27686_14_gram977_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051503132a0a940984087a375a3a27352732173807391439043637284715371a051a3415031403132a084a743a775a3a273a07287a1a471a37153714371703132a0 box27686_14_gram977_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051 box27686_14_gram977_run32_eq (box27686_14_gram977_run64_eq))

def box27686_14_gram977 : Tree 12 := .close 77 0x409898b680a396718471a05150318621762186b996b821a798b6617596718621762161a597a381939873a273827321737692a62192a032a0a9409740914021a761a5a67597a375a392a390a3a2732173a653635282a15371a051503132a0a940984087a375a3a27352732173807391439043637284715371a051a3415031403132a084a743a775a3a273a07287a1a471a37153714371703132a0
private theorem box27686_14_gram977_checked : box27686_14_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram977_run (by decide +kernel)

def box27686_14_gram975 : Tree 12 := .split 18 0xa051a341403143a787a375a3a273a34143a7a341504143a75471a3414031327043a77031 1 7 (-79087867400196) box27686_14_gram976 box27686_14_gram977
private theorem box27686_14_gram975_checked : box27686_14_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram974_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram975_run box27686_14_gram975_left_eq box27686_14_gram975_right_eq box27686_14_gram976_checked box27686_14_gram977_checked

private def box27686_14_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram974_right.bind (run row27686Orientation.signs 3 0x973150737031))).map Grid.toRows)
private def box27686_14_gram978_run0 : Option (Grid 12) := box27686_14_gram978_run0Rows.map Grid.ofRows
private theorem box27686_14_gram978_run0_eq : (box27686_14_gram974_right.bind (run row27686Orientation.signs 3 0x973150737031)) = box27686_14_gram978_run0 := by decide +kernel

private theorem box27686_14_gram978_run : box27686_14_gram974_right.bind (run row27686Orientation.signs 3 0x973150737031) = box27686_14_gram978_run0 :=
  box27686_14_gram978_run0_eq

private def box27686_14_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram978_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram978_left : Option (Grid 12) := box27686_14_gram978_leftRows.map Grid.ofRows
private theorem box27686_14_gram978_left_eq : splitChild? row27686Orientation.signs box27686_14_gram978_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram978_left := by decide +kernel

private def box27686_14_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram978_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram978_right : Option (Grid 12) := box27686_14_gram978_rightRows.map Grid.ofRows
private theorem box27686_14_gram978_right_eq : splitChild? row27686Orientation.signs box27686_14_gram978_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram978_right := by decide +kernel

private def box27686_14_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram978_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571a9739873a2738273527363725371a94098409740914032a787a375a32173a07380737653914390436372a3414031327084a743a787a3a471a371637153717031))).map Grid.toRows)
private def box27686_14_gram979_run0 : Option (Grid 12) := box27686_14_gram979_run0Rows.map Grid.ofRows
private theorem box27686_14_gram979_run0_eq : (box27686_14_gram978_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571a9739873a2738273527363725371a94098409740914032a787a375a32173a07380737653914390436372a3414031327084a743a787a3a471a371637153717031)) = box27686_14_gram979_run0 := by decide +kernel

private def box27686_14_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram979_run0.bind (run row27686Orientation.signs 18 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571))).map Grid.toRows)
private def box27686_14_gram979_run32 : Option (Grid 12) := box27686_14_gram979_run32Rows.map Grid.ofRows
private theorem box27686_14_gram979_run32_eq : (box27686_14_gram979_run0.bind (run row27686Orientation.signs 18 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571)) = box27686_14_gram979_run32 := by decide +kernel

private theorem box27686_14_gram979_run : box27686_14_gram978_left.bind (run row27686Orientation.signs 50 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571a9739873a2738273527363725371a94098409740914032a787a375a32173a07380737653914390436372a3414031327084a743a787a3a471a371637153717031) = box27686_14_gram979_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571a9739873a2738273527363725371a94098409740914032a787a375a32173a07380737653914390436372a3414031327084a743a787a3a471a371637153717031 box27686_14_gram979_run0_eq (box27686_14_gram979_run32_eq)

private def box27686_14_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram979_run32 0 0 1 10 (171793892884059) false).map Grid.toRows)
private def box27686_14_gram979_left : Option (Grid 12) := box27686_14_gram979_leftRows.map Grid.ofRows
private theorem box27686_14_gram979_left_eq : splitChild? row27686Orientation.signs box27686_14_gram979_run32 0 0 1 10 (171793892884059) false = box27686_14_gram979_left := by decide +kernel

private def box27686_14_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram979_run32 0 0 1 10 (171793892884059) true).map Grid.toRows)
private def box27686_14_gram979_right : Option (Grid 12) := box27686_14_gram979_rightRows.map Grid.ofRows
private theorem box27686_14_gram979_right_eq : splitChild? row27686Orientation.signs box27686_14_gram979_run32 0 0 1 10 (171793892884059) true = box27686_14_gram979_right := by decide +kernel

private def box27686_14_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram979_left.bind (run row27686Orientation.signs 27 0x98b69873967186217621974086b961a587a390a381938273217391439671a651a3414031a621762132a0a94043a761a5a471a051a621))).map Grid.toRows)
private def box27686_14_gram980_run0 : Option (Grid 12) := box27686_14_gram980_run0Rows.map Grid.ofRows
private theorem box27686_14_gram980_run0_eq : (box27686_14_gram979_left.bind (run row27686Orientation.signs 27 0x98b69873967186217621974086b961a587a390a381938273217391439671a651a3414031a621762132a0a94043a761a5a471a051a621)) = box27686_14_gram980_run0 := by decide +kernel

private theorem box27686_14_gram980_run : box27686_14_gram979_left.bind (run row27686Orientation.signs 27 0x98b69873967186217621974086b961a587a390a381938273217391439671a651a3414031a621762132a0a94043a761a5a471a051a621) = box27686_14_gram980_run0 :=
  box27686_14_gram980_run0_eq

def box27686_14_gram980 : Tree 12 := .close 27 0x98b69873967186217621974086b961a587a390a381938273217391439671a651a3414031a621762132a0a94043a761a5a471a051a621
private theorem box27686_14_gram980_checked : box27686_14_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram980_run (by decide +kernel)

private def box27686_14_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram979_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637597a375a395735371a34186217621a94098409740213086b984a743a732a721a761a5a67587a396a375a381a390a380a3a27387a182a180a19671a471a651a051a341a031a6216321))).map Grid.toRows)
private def box27686_14_gram981_run0 : Option (Grid 12) := box27686_14_gram981_run0Rows.map Grid.ofRows
private theorem box27686_14_gram981_run0_eq : (box27686_14_gram979_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69675637597a375a395735371a34186217621a94098409740213086b984a743a732a721a761a5a67587a396a375a381a390a380a3a27387a182a180a19671a471a651a051a341a031a6216321)) = box27686_14_gram981_run0 := by decide +kernel

private def box27686_14_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram981_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b69675637597a375a395735371))).map Grid.toRows)
private def box27686_14_gram981_run32 : Option (Grid 12) := box27686_14_gram981_run32Rows.map Grid.ofRows
private theorem box27686_14_gram981_run32_eq : (box27686_14_gram981_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b69675637597a375a395735371)) = box27686_14_gram981_run32 := by decide +kernel

private theorem box27686_14_gram981_run : box27686_14_gram979_right.bind (run row27686Orientation.signs 41 0x63b8b39898b69675637597a375a395735371a34186217621a94098409740213086b984a743a732a721a761a5a67587a396a375a381a390a380a3a27387a182a180a19671a471a651a051a341a031a6216321) = box27686_14_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b8b39898b69675637597a375a395735371a34186217621a94098409740213086b984a743a732a721a761a5a67587a396a375a381a390a380a3a27387a182a180a19671a471a651a051a341a031a6216321 box27686_14_gram981_run0_eq (box27686_14_gram981_run32_eq)

def box27686_14_gram981 : Tree 12 := .close 41 0x63b8b39898b69675637597a375a395735371a34186217621a94098409740213086b984a743a732a721a761a5a67587a396a375a381a390a380a3a27387a182a180a19671a471a651a051a341a031a6216321
private theorem box27686_14_gram981_checked : box27686_14_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram981_run (by decide +kernel)

def box27686_14_gram979 : Tree 12 := .split 50 0x61a576a2a62161a5a62161a5a62161a5a62161a5a67575a3a62161a5a675a65363529571a9739873a2738273527363725371a94098409740914032a787a375a32173a07380737653914390436372a3414031327084a743a787a3a471a371637153717031 1 10 (171793892884059) box27686_14_gram980 box27686_14_gram981
private theorem box27686_14_gram979_checked : box27686_14_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram979_run box27686_14_gram979_left_eq box27686_14_gram979_right_eq box27686_14_gram980_checked box27686_14_gram981_checked

private def box27686_14_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram978_right.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a6752173a65363525371a0515031a273527332a084a732a787a375a3a27380739143904363725371a051a3414031327043a775a3a07287a1a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram982_run0 : Option (Grid 12) := box27686_14_gram982_run0Rows.map Grid.ofRows
private theorem box27686_14_gram982_run0_eq : (box27686_14_gram978_right.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a6752173a65363525371a0515031a273527332a084a732a787a375a3a27380739143904363725371a051a3414031327043a775a3a07287a1a471a371537143717031)) = box27686_14_gram982_run0 := by decide +kernel

private def box27686_14_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram982_run0.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a675))).map Grid.toRows)
private def box27686_14_gram982_run32 : Option (Grid 12) := box27686_14_gram982_run32Rows.map Grid.ofRows
private theorem box27686_14_gram982_run32_eq : (box27686_14_gram982_run0.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a675)) = box27686_14_gram982_run32 := by decide +kernel

private def box27686_14_gram982_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram982_run32.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0))).map Grid.toRows)
private def box27686_14_gram982_run64 : Option (Grid 12) := box27686_14_gram982_run64Rows.map Grid.ofRows
private theorem box27686_14_gram982_run64_eq : (box27686_14_gram982_run32.bind (run row27686Orientation.signs 32 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0)) = box27686_14_gram982_run64 := by decide +kernel

private def box27686_14_gram982_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram982_run64.bind (run row27686Orientation.signs 19 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a7))).map Grid.toRows)
private def box27686_14_gram982_run96 : Option (Grid 12) := box27686_14_gram982_run96Rows.map Grid.ofRows
private theorem box27686_14_gram982_run96_eq : (box27686_14_gram982_run64.bind (run row27686Orientation.signs 19 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a7)) = box27686_14_gram982_run96 := by decide +kernel

private theorem box27686_14_gram982_run : box27686_14_gram978_right.bind (run row27686Orientation.signs 115 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a6752173a65363525371a0515031a273527332a084a732a787a375a3a27380739143904363725371a051a3414031327043a775a3a07287a1a471a371537143717031) = box27686_14_gram982_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a6752173a65363525371a0515031a273527332a084a732a787a375a3a27380739143904363725371a051a3414031327043a775a3a07287a1a471a371537143717031 box27686_14_gram982_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a675 box27686_14_gram982_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0 box27686_14_gram982_run64_eq (box27686_14_gram982_run96_eq)))

def box27686_14_gram982 : Tree 12 := .close 115 0x869196719861976186b996b898b686b996b898b6617596718621762198409740914086b921a798b6617597a390a380a3a273827321739671a05150318621762132a0a9409840974086b921a79675617597a390a3a2738273217382a1967195715371762132a0a94098409740914021a761a597a390a380a3a273217376a2a0515031a62132a0a94021a761a5a67575a390a3a2732173a62132a0a94061a5a62121a761a5a6752173a65363525371a0515031a273527332a084a732a787a375a3a27380739143904363725371a051a3414031327043a775a3a07287a1a471a371537143717031
private theorem box27686_14_gram982_checked : box27686_14_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram978_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram982_run (by decide +kernel)

def box27686_14_gram978 : Tree 12 := .split 3 0x973150737031 1 7 (-79087867400196) box27686_14_gram979 box27686_14_gram982
private theorem box27686_14_gram978_checked : box27686_14_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram974_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram978_run box27686_14_gram978_left_eq box27686_14_gram978_right_eq box27686_14_gram979_checked box27686_14_gram982_checked

def box27686_14_gram974 : Tree 12 := .split 5 0x954175a1a47154719230 3 7 (51003243083561) box27686_14_gram975 box27686_14_gram978
private theorem box27686_14_gram974_checked : box27686_14_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram968_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram974_run box27686_14_gram974_left_eq box27686_14_gram974_right_eq box27686_14_gram975_checked box27686_14_gram978_checked

def box27686_14_gram968 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram969 box27686_14_gram974
private theorem box27686_14_gram968_checked : box27686_14_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram967_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram968_run box27686_14_gram968_left_eq box27686_14_gram968_right_eq box27686_14_gram969_checked box27686_14_gram974_checked

private def box27686_14_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram967_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram983_run0 : Option (Grid 12) := box27686_14_gram983_run0Rows.map Grid.ofRows
private theorem box27686_14_gram983_run0_eq : (box27686_14_gram967_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram983_run0 := by decide +kernel

private theorem box27686_14_gram983_run : box27686_14_gram967_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram983_run0 :=
  box27686_14_gram983_run0_eq

def box27686_14_gram983 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram983_checked : box27686_14_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram983_run (by decide +kernel)

def box27686_14_gram967 : Tree 12 := .split 0 0x0 1 10 (183382146069542) box27686_14_gram968 box27686_14_gram983
theorem box27686_14_gram967_checked : box27686_14_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram945_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram967_run box27686_14_gram967_left_eq box27686_14_gram967_right_eq box27686_14_gram968_checked box27686_14_gram983_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
