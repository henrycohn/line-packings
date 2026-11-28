module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box07.Bounds

/-! # Gram checks for row 12077 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_7_gram17_run : box12077_7_gram16_left.bind (run row12077Orientation.signs 0 0x0) = box12077_7_gram16_left :=
  run_from_zero row12077Orientation.signs 0 box12077_7_gram16_left

private def box12077_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram16_left 0 0 8 10 (-67545793703079) false).map Grid.toRows)
private def box12077_7_gram17_left : Option (Grid 12) := box12077_7_gram17_leftRows.map Grid.ofRows
private theorem box12077_7_gram17_left_eq : splitChild? row12077Orientation.signs box12077_7_gram16_left 0 0 8 10 (-67545793703079) false = box12077_7_gram17_left := by decide +kernel

private def box12077_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram16_left 0 0 8 10 (-67545793703079) true).map Grid.toRows)
private def box12077_7_gram17_right : Option (Grid 12) := box12077_7_gram17_rightRows.map Grid.ofRows
private theorem box12077_7_gram17_right_eq : splitChild? row12077Orientation.signs box12077_7_gram16_left 0 0 8 10 (-67545793703079) true = box12077_7_gram17_right := by decide +kernel

private def box12077_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram17_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_7_gram18_run0 : Option (Grid 12) := box12077_7_gram18_run0Rows.map Grid.ofRows
private theorem box12077_7_gram18_run0_eq : (box12077_7_gram17_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_7_gram18_run0 := by decide +kernel

private theorem box12077_7_gram18_run : box12077_7_gram17_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_7_gram18_run0 :=
  box12077_7_gram18_run0_eq

private def box12077_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram18_run0 0 0 10 11 (-160344178163677) false).map Grid.toRows)
private def box12077_7_gram18_left : Option (Grid 12) := box12077_7_gram18_leftRows.map Grid.ofRows
private theorem box12077_7_gram18_left_eq : splitChild? row12077Orientation.signs box12077_7_gram18_run0 0 0 10 11 (-160344178163677) false = box12077_7_gram18_left := by decide +kernel

private def box12077_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram18_run0 0 0 10 11 (-160344178163677) true).map Grid.toRows)
private def box12077_7_gram18_right : Option (Grid 12) := box12077_7_gram18_rightRows.map Grid.ofRows
private theorem box12077_7_gram18_right_eq : splitChild? row12077Orientation.signs box12077_7_gram18_run0 0 0 10 11 (-160344178163677) true = box12077_7_gram18_right := by decide +kernel

private def box12077_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram18_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a3b7b3a7a3b7))).map Grid.toRows)
private def box12077_7_gram19_run0 : Option (Grid 12) := box12077_7_gram19_run0Rows.map Grid.ofRows
private theorem box12077_7_gram19_run0_eq : (box12077_7_gram18_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a3b7b3a7a3b7)) = box12077_7_gram19_run0 := by decide +kernel

private theorem box12077_7_gram19_run : box12077_7_gram18_left.bind (run row12077Orientation.signs 5 0xa3b7b3a7a3b7b3a7a3b7) = box12077_7_gram19_run0 :=
  box12077_7_gram19_run0_eq

private def box12077_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram19_run0 0 0 8 10 (-90745389818229) false).map Grid.toRows)
private def box12077_7_gram19_left : Option (Grid 12) := box12077_7_gram19_leftRows.map Grid.ofRows
private theorem box12077_7_gram19_left_eq : splitChild? row12077Orientation.signs box12077_7_gram19_run0 0 0 8 10 (-90745389818229) false = box12077_7_gram19_left := by decide +kernel

private def box12077_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram19_run0 0 0 8 10 (-90745389818229) true).map Grid.toRows)
private def box12077_7_gram19_right : Option (Grid 12) := box12077_7_gram19_rightRows.map Grid.ofRows
private theorem box12077_7_gram19_right_eq : splitChild? row12077Orientation.signs box12077_7_gram19_run0 0 0 8 10 (-90745389818229) true = box12077_7_gram19_right := by decide +kernel

private def box12077_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285))).map Grid.toRows)
private def box12077_7_gram20_run0 : Option (Grid 12) := box12077_7_gram20_run0Rows.map Grid.ofRows
private theorem box12077_7_gram20_run0_eq : (box12077_7_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285)) = box12077_7_gram20_run0 := by decide +kernel

private theorem box12077_7_gram20_run : box12077_7_gram19_left.bind (run row12077Orientation.signs 2 0x84a5a285) = box12077_7_gram20_run0 :=
  box12077_7_gram20_run0_eq

private def box12077_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram20_run0 0 0 10 11 (-183543774278827) false).map Grid.toRows)
private def box12077_7_gram20_left : Option (Grid 12) := box12077_7_gram20_leftRows.map Grid.ofRows
private theorem box12077_7_gram20_left_eq : splitChild? row12077Orientation.signs box12077_7_gram20_run0 0 0 10 11 (-183543774278827) false = box12077_7_gram20_left := by decide +kernel

private def box12077_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram20_run0 0 0 10 11 (-183543774278827) true).map Grid.toRows)
private def box12077_7_gram20_right : Option (Grid 12) := box12077_7_gram20_rightRows.map Grid.ofRows
private theorem box12077_7_gram20_right_eq : splitChild? row12077Orientation.signs box12077_7_gram20_run0 0 0 10 11 (-183543774278827) true = box12077_7_gram20_right := by decide +kernel

private def box12077_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7))).map Grid.toRows)
private def box12077_7_gram21_run0 : Option (Grid 12) := box12077_7_gram21_run0Rows.map Grid.ofRows
private theorem box12077_7_gram21_run0_eq : (box12077_7_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7)) = box12077_7_gram21_run0 := by decide +kernel

private theorem box12077_7_gram21_run : box12077_7_gram20_left.bind (run row12077Orientation.signs 5 0x97ba74baa9b8b4a8a9b7) = box12077_7_gram21_run0 :=
  box12077_7_gram21_run0_eq

private def box12077_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram21_run0 0 0 8 10 (-102345187875804) false).map Grid.toRows)
private def box12077_7_gram21_left : Option (Grid 12) := box12077_7_gram21_leftRows.map Grid.ofRows
private theorem box12077_7_gram21_left_eq : splitChild? row12077Orientation.signs box12077_7_gram21_run0 0 0 8 10 (-102345187875804) false = box12077_7_gram21_left := by decide +kernel

private def box12077_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram21_run0 0 0 8 10 (-102345187875804) true).map Grid.toRows)
private def box12077_7_gram21_right : Option (Grid 12) := box12077_7_gram21_rightRows.map Grid.ofRows
private theorem box12077_7_gram21_right_eq : splitChild? row12077Orientation.signs box12077_7_gram21_run0 0 0 8 10 (-102345187875804) true = box12077_7_gram21_right := by decide +kernel

private def box12077_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram21_left.bind (run row12077Orientation.signs 32 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260432095b865b8a0b8b5a8a3b7b3a743a6b5864286b0846084403165a8a3b7b3a743a682a665a3a6b853a8a3b7b3a797ba87baa6b984b9b4a9a9b8a3b8a9b782a5))).map Grid.toRows)
private def box12077_7_gram22_run0 : Option (Grid 12) := box12077_7_gram22_run0Rows.map Grid.ofRows
private theorem box12077_7_gram22_run0_eq : (box12077_7_gram21_left.bind (run row12077Orientation.signs 32 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260432095b865b8a0b8b5a8a3b7b3a743a6b5864286b0846084403165a8a3b7b3a743a682a665a3a6b853a8a3b7b3a797ba87baa6b984b9b4a9a9b8a3b8a9b782a5)) = box12077_7_gram22_run0 := by decide +kernel

private def box12077_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram22_run0.bind (run row12077Orientation.signs 32 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260))).map Grid.toRows)
private def box12077_7_gram22_run32 : Option (Grid 12) := box12077_7_gram22_run32Rows.map Grid.ofRows
private theorem box12077_7_gram22_run32_eq : (box12077_7_gram22_run0.bind (run row12077Orientation.signs 32 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260)) = box12077_7_gram22_run32 := by decide +kernel

private def box12077_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram22_run32.bind (run row12077Orientation.signs 2 0x80b9b0a7))).map Grid.toRows)
private def box12077_7_gram22_run64 : Option (Grid 12) := box12077_7_gram22_run64Rows.map Grid.ofRows
private theorem box12077_7_gram22_run64_eq : (box12077_7_gram22_run32.bind (run row12077Orientation.signs 2 0x80b9b0a7)) = box12077_7_gram22_run64 := by decide +kernel

private theorem box12077_7_gram22_run : box12077_7_gram21_left.bind (run row12077Orientation.signs 66 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260432095b865b8a0b8b5a8a3b7b3a743a6b5864286b0846084403165a8a3b7b3a743a682a665a3a6b853a8a3b7b3a797ba87baa6b984b9b4a9a9b8a3b8a9b782a5) = box12077_7_gram22_run64 :=
  run_from_eq row12077Orientation.signs 32 34 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260432095b865b8a0b8b5a8a3b7b3a743a6b5864286b0846084403165a8a3b7b3a743a682a665a3a6b853a8a3b7b3a797ba87baa6b984b9b4a9a9b8a3b8a9b782a5 box12077_7_gram22_run0_eq (run_from_eq row12077Orientation.signs 32 2 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260 box12077_7_gram22_run32_eq (box12077_7_gram22_run64_eq))

def box12077_7_gram22 : Tree 12 := .close 66 0x80b9b0a790a780a790b6a085a073b06350626032326063b870a8a3b7b3a7a0856084a364a073b053506260324031432070a843a642868295a0856084a064706440313260432095b865b8a0b8b5a8a3b7b3a743a6b5864286b0846084403165a8a3b7b3a743a682a665a3a6b853a8a3b7b3a797ba87baa6b984b9b4a9a9b8a3b8a9b782a5
private theorem box12077_7_gram22_checked : box12077_7_gram22.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram22_run (by decide +kernel)

private def box12077_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram21_right.bind (run row12077Orientation.signs 10 0x61306084403143a6a6b984b9b4a9a9b8a6b8a9b7))).map Grid.toRows)
private def box12077_7_gram23_run0 : Option (Grid 12) := box12077_7_gram23_run0Rows.map Grid.ofRows
private theorem box12077_7_gram23_run0_eq : (box12077_7_gram21_right.bind (run row12077Orientation.signs 10 0x61306084403143a6a6b984b9b4a9a9b8a6b8a9b7)) = box12077_7_gram23_run0 := by decide +kernel

private theorem box12077_7_gram23_run : box12077_7_gram21_right.bind (run row12077Orientation.signs 10 0x61306084403143a6a6b984b9b4a9a9b8a6b8a9b7) = box12077_7_gram23_run0 :=
  box12077_7_gram23_run0_eq

private def box12077_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram23_run0 0 0 10 11 (-195143572336402) false).map Grid.toRows)
private def box12077_7_gram23_left : Option (Grid 12) := box12077_7_gram23_leftRows.map Grid.ofRows
private theorem box12077_7_gram23_left_eq : splitChild? row12077Orientation.signs box12077_7_gram23_run0 0 0 10 11 (-195143572336402) false = box12077_7_gram23_left := by decide +kernel

private def box12077_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram23_run0 0 0 10 11 (-195143572336402) true).map Grid.toRows)
private def box12077_7_gram23_right : Option (Grid 12) := box12077_7_gram23_rightRows.map Grid.ofRows
private theorem box12077_7_gram23_right_eq : splitChild? row12077Orientation.signs box12077_7_gram23_run0 0 0 10 11 (-195143572336402) true = box12077_7_gram23_right := by decide +kernel

private def box12077_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram23_left.bind (run row12077Orientation.signs 17 0xa196918661a4a1948194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_7_gram24_run0 : Option (Grid 12) := box12077_7_gram24_run0Rows.map Grid.ofRows
private theorem box12077_7_gram24_run0_eq : (box12077_7_gram23_left.bind (run row12077Orientation.signs 17 0xa196918661a4a1948194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8)) = box12077_7_gram24_run0 := by decide +kernel

private theorem box12077_7_gram24_run : box12077_7_gram23_left.bind (run row12077Orientation.signs 17 0xa196918661a4a1948194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8) = box12077_7_gram24_run0 :=
  box12077_7_gram24_run0_eq

def box12077_7_gram24 : Tree 12 := .close 17 0xa196918661a4a1948194619491849174817397ba87ba74ba84b964b9b4a9a9b8a6b8
private theorem box12077_7_gram24_checked : box12077_7_gram24.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram24_run (by decide +kernel)

private def box12077_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram23_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram25_run0 : Option (Grid 12) := box12077_7_gram25_run0Rows.map Grid.ofRows
private theorem box12077_7_gram25_run0_eq : (box12077_7_gram23_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8)) = box12077_7_gram25_run0 := by decide +kernel

private theorem box12077_7_gram25_run : box12077_7_gram23_right.bind (run row12077Orientation.signs 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8) = box12077_7_gram25_run0 :=
  box12077_7_gram25_run0_eq

def box12077_7_gram25 : Tree 12 := .close 13 0x719661a4a19461947684917497ba87ba74ba84b964b9b4a9a9b8
private theorem box12077_7_gram25_checked : box12077_7_gram25.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram25_run (by decide +kernel)

def box12077_7_gram23 : Tree 12 := .split 10 0x61306084403143a6a6b984b9b4a9a9b8a6b8a9b7 10 11 (-195143572336402) box12077_7_gram24 box12077_7_gram25
private theorem box12077_7_gram23_checked : box12077_7_gram23.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram23_run box12077_7_gram23_left_eq box12077_7_gram23_right_eq box12077_7_gram24_checked box12077_7_gram25_checked

def box12077_7_gram21 : Tree 12 := .split 5 0x97ba74baa9b8b4a8a9b7 8 10 (-102345187875804) box12077_7_gram22 box12077_7_gram23
private theorem box12077_7_gram21_checked : box12077_7_gram21.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram21_run box12077_7_gram21_left_eq box12077_7_gram21_right_eq box12077_7_gram22_checked box12077_7_gram23_checked

private def box12077_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram20_right.bind (run row12077Orientation.signs 32 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a22130321072a972a8219792b682b6b295a285a194917272a972a892b682b6b286b2958295a285826595b865b8b5a8b58665a8a685658282a6a6b897ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram26_run0 : Option (Grid 12) := box12077_7_gram26_run0Rows.map Grid.ofRows
private theorem box12077_7_gram26_run0_eq : (box12077_7_gram20_right.bind (run row12077Orientation.signs 32 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a22130321072a972a8219792b682b6b295a285a194917272a972a892b682b6b286b2958295a285826595b865b8b5a8b58665a8a685658282a6a6b897ba87baa6b9b4a9a9b8)) = box12077_7_gram26_run0 := by decide +kernel

private def box12077_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram26_run0.bind (run row12077Orientation.signs 24 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a221303210))).map Grid.toRows)
private def box12077_7_gram26_run32 : Option (Grid 12) := box12077_7_gram26_run32Rows.map Grid.ofRows
private theorem box12077_7_gram26_run32_eq : (box12077_7_gram26_run0.bind (run row12077Orientation.signs 24 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a221303210)) = box12077_7_gram26_run32 := by decide +kernel

private theorem box12077_7_gram26_run : box12077_7_gram20_right.bind (run row12077Orientation.signs 56 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a22130321072a972a8219792b682b6b295a285a194917272a972a892b682b6b286b2958295a285826595b865b8b5a8b58665a8a685658282a6a6b897ba87baa6b9b4a9a9b8) = box12077_7_gram26_run32 :=
  run_from_eq row12077Orientation.signs 32 24 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a22130321072a972a8219792b682b6b295a285a194917272a972a892b682b6b286b2958295a285826595b865b8b5a8b58665a8a685658282a6a6b897ba87baa6b9b4a9a9b8 box12077_7_gram26_run0_eq (box12077_7_gram26_run32_eq)

def box12077_7_gram26 : Tree 12 := .close 56 0xa641a1b961b96198b1a791a781a7b1a6a19461a291a7b194a19491a7a19491a2213032102197a285a19491a22130321072a972a8219792b682b6b295a285a194917272a972a892b682b6b286b2958295a285826595b865b8b5a8b58665a8a685658282a6a6b897ba87baa6b9b4a9a9b8
private theorem box12077_7_gram26_checked : box12077_7_gram26.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram26_run (by decide +kernel)

def box12077_7_gram20 : Tree 12 := .split 2 0x84a5a285 10 11 (-183543774278827) box12077_7_gram21 box12077_7_gram26
private theorem box12077_7_gram20_checked : box12077_7_gram20.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram20_run box12077_7_gram20_left_eq box12077_7_gram20_right_eq box12077_7_gram21_checked box12077_7_gram26_checked

private theorem box12077_7_gram27_run : box12077_7_gram19_right.bind (run row12077Orientation.signs 0 0x0) = box12077_7_gram19_right :=
  run_from_zero row12077Orientation.signs 0 box12077_7_gram19_right

private def box12077_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram19_right 0 0 10 11 (-183543774278827) false).map Grid.toRows)
private def box12077_7_gram27_left : Option (Grid 12) := box12077_7_gram27_leftRows.map Grid.ofRows
private theorem box12077_7_gram27_left_eq : splitChild? row12077Orientation.signs box12077_7_gram19_right 0 0 10 11 (-183543774278827) false = box12077_7_gram27_left := by decide +kernel

private def box12077_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram19_right 0 0 10 11 (-183543774278827) true).map Grid.toRows)
private def box12077_7_gram27_right : Option (Grid 12) := box12077_7_gram27_rightRows.map Grid.ofRows
private theorem box12077_7_gram27_right_eq : splitChild? row12077Orientation.signs box12077_7_gram19_right 0 0 10 11 (-183543774278827) true = box12077_7_gram27_right := by decide +kernel

private def box12077_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_7_gram28_run0 : Option (Grid 12) := box12077_7_gram28_run0Rows.map Grid.ofRows
private theorem box12077_7_gram28_run0_eq : (box12077_7_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_7_gram28_run0 := by decide +kernel

private theorem box12077_7_gram28_run : box12077_7_gram27_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_7_gram28_run0 :=
  box12077_7_gram28_run0_eq

private def box12077_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram28_run0 0 0 8 10 (-79145591760654) false).map Grid.toRows)
private def box12077_7_gram28_left : Option (Grid 12) := box12077_7_gram28_leftRows.map Grid.ofRows
private theorem box12077_7_gram28_left_eq : splitChild? row12077Orientation.signs box12077_7_gram28_run0 0 0 8 10 (-79145591760654) false = box12077_7_gram28_left := by decide +kernel

private def box12077_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram28_run0 0 0 8 10 (-79145591760654) true).map Grid.toRows)
private def box12077_7_gram28_right : Option (Grid 12) := box12077_7_gram28_rightRows.map Grid.ofRows
private theorem box12077_7_gram28_right_eq : splitChild? row12077Orientation.signs box12077_7_gram28_run0 0 0 8 10 (-79145591760654) true = box12077_7_gram28_right := by decide +kernel

private def box12077_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a285))).map Grid.toRows)
private def box12077_7_gram29_run0 : Option (Grid 12) := box12077_7_gram29_run0Rows.map Grid.ofRows
private theorem box12077_7_gram29_run0_eq : (box12077_7_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a285)) = box12077_7_gram29_run0 := by decide +kernel

private theorem box12077_7_gram29_run : box12077_7_gram28_left.bind (run row12077Orientation.signs 7 0x729575a897ba87baa6b9a9b8a285) = box12077_7_gram29_run0 :=
  box12077_7_gram29_run0_eq

private def box12077_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram29_run0 0 0 10 11 (-195143572336402) false).map Grid.toRows)
private def box12077_7_gram29_left : Option (Grid 12) := box12077_7_gram29_leftRows.map Grid.ofRows
private theorem box12077_7_gram29_left_eq : splitChild? row12077Orientation.signs box12077_7_gram29_run0 0 0 10 11 (-195143572336402) false = box12077_7_gram29_left := by decide +kernel

private def box12077_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram29_run0 0 0 10 11 (-195143572336402) true).map Grid.toRows)
private def box12077_7_gram29_right : Option (Grid 12) := box12077_7_gram29_rightRows.map Grid.ofRows
private theorem box12077_7_gram29_right_eq : splitChild? row12077Orientation.signs box12077_7_gram29_run0 0 0 10 11 (-195143572336402) true = box12077_7_gram29_right := by decide +kernel

private def box12077_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram29_left.bind (run row12077Orientation.signs 12 0xa19661a4a19461949174917297ba74bab4a972a9a9b8a6b8))).map Grid.toRows)
private def box12077_7_gram30_run0 : Option (Grid 12) := box12077_7_gram30_run0Rows.map Grid.ofRows
private theorem box12077_7_gram30_run0_eq : (box12077_7_gram29_left.bind (run row12077Orientation.signs 12 0xa19661a4a19461949174917297ba74bab4a972a9a9b8a6b8)) = box12077_7_gram30_run0 := by decide +kernel

private theorem box12077_7_gram30_run : box12077_7_gram29_left.bind (run row12077Orientation.signs 12 0xa19661a4a19461949174917297ba74bab4a972a9a9b8a6b8) = box12077_7_gram30_run0 :=
  box12077_7_gram30_run0_eq

def box12077_7_gram30 : Tree 12 := .close 12 0xa19661a4a19461949174917297ba74bab4a972a9a9b8a6b8
private theorem box12077_7_gram30_checked : box12077_7_gram30.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram30_run (by decide +kernel)

private def box12077_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram29_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram31_run0 : Option (Grid 12) := box12077_7_gram31_run0Rows.map Grid.ofRows
private theorem box12077_7_gram31_run0_eq : (box12077_7_gram29_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8)) = box12077_7_gram31_run0 := by decide +kernel

private theorem box12077_7_gram31_run : box12077_7_gram29_right.bind (run row12077Orientation.signs 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8) = box12077_7_gram31_run0 :=
  box12077_7_gram31_run0_eq

def box12077_7_gram31 : Tree 12 := .close 12 0x719661a4a19461947684917497ba87ba74ba84b9b4a9a9b8
private theorem box12077_7_gram31_checked : box12077_7_gram31.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram31_run (by decide +kernel)

def box12077_7_gram29 : Tree 12 := .split 7 0x729575a897ba87baa6b9a9b8a285 10 11 (-195143572336402) box12077_7_gram30 box12077_7_gram31
private theorem box12077_7_gram29_checked : box12077_7_gram29.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram29_run box12077_7_gram29_left_eq box12077_7_gram29_right_eq box12077_7_gram30_checked box12077_7_gram31_checked

private def box12077_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram28_right.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram32_run0 : Option (Grid 12) := box12077_7_gram32_run0Rows.map Grid.ofRows
private theorem box12077_7_gram32_run0_eq : (box12077_7_gram28_right.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8)) = box12077_7_gram32_run0 := by decide +kernel

private theorem box12077_7_gram32_run : box12077_7_gram28_right.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8) = box12077_7_gram32_run0 :=
  box12077_7_gram32_run0_eq

private def box12077_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram32_run0 0 0 10 11 (-195143572336402) false).map Grid.toRows)
private def box12077_7_gram32_left : Option (Grid 12) := box12077_7_gram32_leftRows.map Grid.ofRows
private theorem box12077_7_gram32_left_eq : splitChild? row12077Orientation.signs box12077_7_gram32_run0 0 0 10 11 (-195143572336402) false = box12077_7_gram32_left := by decide +kernel

private def box12077_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram32_run0 0 0 10 11 (-195143572336402) true).map Grid.toRows)
private def box12077_7_gram32_right : Option (Grid 12) := box12077_7_gram32_rightRows.map Grid.ofRows
private theorem box12077_7_gram32_right_eq : splitChild? row12077Orientation.signs box12077_7_gram32_run0 0 0 10 11 (-195143572336402) true = box12077_7_gram32_right := by decide +kernel

private def box12077_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram33_run0 : Option (Grid 12) := box12077_7_gram33_run0Rows.map Grid.ofRows
private theorem box12077_7_gram33_run0_eq : (box12077_7_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_7_gram33_run0 := by decide +kernel

private theorem box12077_7_gram33_run : box12077_7_gram32_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_7_gram33_run0 :=
  box12077_7_gram33_run0_eq

def box12077_7_gram33 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_7_gram33_checked : box12077_7_gram33.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram33_run (by decide +kernel)

private def box12077_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram32_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram34_run0 : Option (Grid 12) := box12077_7_gram34_run0Rows.map Grid.ofRows
private theorem box12077_7_gram34_run0_eq : (box12077_7_gram32_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8)) = box12077_7_gram34_run0 := by decide +kernel

private theorem box12077_7_gram34_run : box12077_7_gram32_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8) = box12077_7_gram34_run0 :=
  box12077_7_gram34_run0_eq

def box12077_7_gram34 : Tree 12 := .close 9 0x719676b46194917497ba74ba64b9b4a9a9b8
private theorem box12077_7_gram34_checked : box12077_7_gram34.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram34_run (by decide +kernel)

def box12077_7_gram32 : Tree 12 := .split 5 0x76a8a6b887baa6b9a9b8 10 11 (-195143572336402) box12077_7_gram33 box12077_7_gram34
private theorem box12077_7_gram32_checked : box12077_7_gram32.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram32_run box12077_7_gram32_left_eq box12077_7_gram32_right_eq box12077_7_gram33_checked box12077_7_gram34_checked

def box12077_7_gram28 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-79145591760654) box12077_7_gram29 box12077_7_gram32
private theorem box12077_7_gram28_checked : box12077_7_gram28.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram28_run box12077_7_gram28_left_eq box12077_7_gram28_right_eq box12077_7_gram29_checked box12077_7_gram32_checked

private def box12077_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram35_run0 : Option (Grid 12) := box12077_7_gram35_run0Rows.map Grid.ofRows
private theorem box12077_7_gram35_run0_eq : (box12077_7_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8)) = box12077_7_gram35_run0 := by decide +kernel

private theorem box12077_7_gram35_run : box12077_7_gram27_right.bind (run row12077Orientation.signs 4 0xa6b887baa6b9a9b8) = box12077_7_gram35_run0 :=
  box12077_7_gram35_run0_eq

private def box12077_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram35_run0 0 0 8 10 (-79145591760654) false).map Grid.toRows)
private def box12077_7_gram35_left : Option (Grid 12) := box12077_7_gram35_leftRows.map Grid.ofRows
private theorem box12077_7_gram35_left_eq : splitChild? row12077Orientation.signs box12077_7_gram35_run0 0 0 8 10 (-79145591760654) false = box12077_7_gram35_left := by decide +kernel

private def box12077_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram35_run0 0 0 8 10 (-79145591760654) true).map Grid.toRows)
private def box12077_7_gram35_right : Option (Grid 12) := box12077_7_gram35_rightRows.map Grid.ofRows
private theorem box12077_7_gram35_right_eq : splitChild? row12077Orientation.signs box12077_7_gram35_run0 0 0 8 10 (-79145591760654) true = box12077_7_gram35_right := by decide +kernel

private def box12077_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram35_left.bind (run row12077Orientation.signs 32 0x917474837183879272a14361974161a8619891a781a761a7a285a194719491722130321072a972a8219792b682b6b286b29582957295a685a285826595b865b876a8b5a875a8b5a7658297ba87ba74ba84b9b4a9a9b8a6b875a882a6a285))).map Grid.toRows)
private def box12077_7_gram36_run0 : Option (Grid 12) := box12077_7_gram36_run0Rows.map Grid.ofRows
private theorem box12077_7_gram36_run0_eq : (box12077_7_gram35_left.bind (run row12077Orientation.signs 32 0x917474837183879272a14361974161a8619891a781a761a7a285a194719491722130321072a972a8219792b682b6b286b29582957295a685a285826595b865b876a8b5a875a8b5a7658297ba87ba74ba84b9b4a9a9b8a6b875a882a6a285)) = box12077_7_gram36_run0 := by decide +kernel

private def box12077_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram36_run0.bind (run row12077Orientation.signs 15 0x917474837183879272a14361974161a8619891a781a761a7a285a1947194))).map Grid.toRows)
private def box12077_7_gram36_run32 : Option (Grid 12) := box12077_7_gram36_run32Rows.map Grid.ofRows
private theorem box12077_7_gram36_run32_eq : (box12077_7_gram36_run0.bind (run row12077Orientation.signs 15 0x917474837183879272a14361974161a8619891a781a761a7a285a1947194)) = box12077_7_gram36_run32 := by decide +kernel

private theorem box12077_7_gram36_run : box12077_7_gram35_left.bind (run row12077Orientation.signs 47 0x917474837183879272a14361974161a8619891a781a761a7a285a194719491722130321072a972a8219792b682b6b286b29582957295a685a285826595b865b876a8b5a875a8b5a7658297ba87ba74ba84b9b4a9a9b8a6b875a882a6a285) = box12077_7_gram36_run32 :=
  run_from_eq row12077Orientation.signs 32 15 0x917474837183879272a14361974161a8619891a781a761a7a285a194719491722130321072a972a8219792b682b6b286b29582957295a685a285826595b865b876a8b5a875a8b5a7658297ba87ba74ba84b9b4a9a9b8a6b875a882a6a285 box12077_7_gram36_run0_eq (box12077_7_gram36_run32_eq)

def box12077_7_gram36 : Tree 12 := .close 47 0x917474837183879272a14361974161a8619891a781a761a7a285a194719491722130321072a972a8219792b682b6b286b29582957295a685a285826595b865b876a8b5a875a8b5a7658297ba87ba74ba84b9b4a9a9b8a6b875a882a6a285
private theorem box12077_7_gram36_checked : box12077_7_gram36.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram36_run (by decide +kernel)

private def box12077_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram35_right.bind (run row12077Orientation.signs 23 0xb1a9a1b891b8b1a791a781a7b1a4a1949164b1a66174613076a863a8a38787a697ba87ba74bab4a9a9b8a6b876a8))).map Grid.toRows)
private def box12077_7_gram37_run0 : Option (Grid 12) := box12077_7_gram37_run0Rows.map Grid.ofRows
private theorem box12077_7_gram37_run0_eq : (box12077_7_gram35_right.bind (run row12077Orientation.signs 23 0xb1a9a1b891b8b1a791a781a7b1a4a1949164b1a66174613076a863a8a38787a697ba87ba74bab4a9a9b8a6b876a8)) = box12077_7_gram37_run0 := by decide +kernel

private theorem box12077_7_gram37_run : box12077_7_gram35_right.bind (run row12077Orientation.signs 23 0xb1a9a1b891b8b1a791a781a7b1a4a1949164b1a66174613076a863a8a38787a697ba87ba74bab4a9a9b8a6b876a8) = box12077_7_gram37_run0 :=
  box12077_7_gram37_run0_eq

def box12077_7_gram37 : Tree 12 := .close 23 0xb1a9a1b891b8b1a791a781a7b1a4a1949164b1a66174613076a863a8a38787a697ba87ba74bab4a9a9b8a6b876a8
private theorem box12077_7_gram37_checked : box12077_7_gram37.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram37_run (by decide +kernel)

def box12077_7_gram35 : Tree 12 := .split 4 0xa6b887baa6b9a9b8 8 10 (-79145591760654) box12077_7_gram36 box12077_7_gram37
private theorem box12077_7_gram35_checked : box12077_7_gram35.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram35_run box12077_7_gram35_left_eq box12077_7_gram35_right_eq box12077_7_gram36_checked box12077_7_gram37_checked

def box12077_7_gram27 : Tree 12 := .split 0 0x0 10 11 (-183543774278827) box12077_7_gram28 box12077_7_gram35
private theorem box12077_7_gram27_checked : box12077_7_gram27.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram27_run box12077_7_gram27_left_eq box12077_7_gram27_right_eq box12077_7_gram28_checked box12077_7_gram35_checked

def box12077_7_gram19 : Tree 12 := .split 5 0xa3b7b3a7a3b7b3a7a3b7 8 10 (-90745389818229) box12077_7_gram20 box12077_7_gram27
private theorem box12077_7_gram19_checked : box12077_7_gram19.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram19_run box12077_7_gram19_left_eq box12077_7_gram19_right_eq box12077_7_gram20_checked box12077_7_gram27_checked

private def box12077_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8))).map Grid.toRows)
private def box12077_7_gram38_run0 : Option (Grid 12) := box12077_7_gram38_run0Rows.map Grid.ofRows
private theorem box12077_7_gram38_run0_eq : (box12077_7_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8)) = box12077_7_gram38_run0 := by decide +kernel

private theorem box12077_7_gram38_run : box12077_7_gram18_right.bind (run row12077Orientation.signs 3 0xa6b8a6b9a9b8) = box12077_7_gram38_run0 :=
  box12077_7_gram38_run0_eq

private def box12077_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram38_run0 0 0 8 10 (-90745389818229) false).map Grid.toRows)
private def box12077_7_gram38_left : Option (Grid 12) := box12077_7_gram38_leftRows.map Grid.ofRows
private theorem box12077_7_gram38_left_eq : splitChild? row12077Orientation.signs box12077_7_gram38_run0 0 0 8 10 (-90745389818229) false = box12077_7_gram38_left := by decide +kernel

private def box12077_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram38_run0 0 0 8 10 (-90745389818229) true).map Grid.toRows)
private def box12077_7_gram38_right : Option (Grid 12) := box12077_7_gram38_rightRows.map Grid.ofRows
private theorem box12077_7_gram38_right_eq : splitChild? row12077Orientation.signs box12077_7_gram38_run0 0 0 8 10 (-90745389818229) true = box12077_7_gram38_right := by decide +kernel

private def box12077_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram38_left.bind (run row12077Orientation.signs 9 0xb8a5b5a8b56265a86582b2a882a6a685a285))).map Grid.toRows)
private def box12077_7_gram39_run0 : Option (Grid 12) := box12077_7_gram39_run0Rows.map Grid.ofRows
private theorem box12077_7_gram39_run0_eq : (box12077_7_gram38_left.bind (run row12077Orientation.signs 9 0xb8a5b5a8b56265a86582b2a882a6a685a285)) = box12077_7_gram39_run0 := by decide +kernel

private theorem box12077_7_gram39_run : box12077_7_gram38_left.bind (run row12077Orientation.signs 9 0xb8a5b5a8b56265a86582b2a882a6a685a285) = box12077_7_gram39_run0 :=
  box12077_7_gram39_run0_eq

def box12077_7_gram39 : Tree 12 := .close 9 0xb8a5b5a8b56265a86582b2a882a6a685a285
private theorem box12077_7_gram39_checked : box12077_7_gram39.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram39_run (by decide +kernel)

private def box12077_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram38_right.bind (run row12077Orientation.signs 32 0xa94191baa1b9b1a9b1a791a7b1a4a194917272a972a8a285b17397ba87bab4a9a9b8a2b8b3a792b682b6b286b2958295ba8595b8b5a8b58665a8a685658282a6a286a376a6b8))).map Grid.toRows)
private def box12077_7_gram40_run0 : Option (Grid 12) := box12077_7_gram40_run0Rows.map Grid.ofRows
private theorem box12077_7_gram40_run0_eq : (box12077_7_gram38_right.bind (run row12077Orientation.signs 32 0xa94191baa1b9b1a9b1a791a7b1a4a194917272a972a8a285b17397ba87bab4a9a9b8a2b8b3a792b682b6b286b2958295ba8595b8b5a8b58665a8a685658282a6a286a376a6b8)) = box12077_7_gram40_run0 := by decide +kernel

private def box12077_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram40_run0.bind (run row12077Orientation.signs 3 0xa94191baa1b9))).map Grid.toRows)
private def box12077_7_gram40_run32 : Option (Grid 12) := box12077_7_gram40_run32Rows.map Grid.ofRows
private theorem box12077_7_gram40_run32_eq : (box12077_7_gram40_run0.bind (run row12077Orientation.signs 3 0xa94191baa1b9)) = box12077_7_gram40_run32 := by decide +kernel

private theorem box12077_7_gram40_run : box12077_7_gram38_right.bind (run row12077Orientation.signs 35 0xa94191baa1b9b1a9b1a791a7b1a4a194917272a972a8a285b17397ba87bab4a9a9b8a2b8b3a792b682b6b286b2958295ba8595b8b5a8b58665a8a685658282a6a286a376a6b8) = box12077_7_gram40_run32 :=
  run_from_eq row12077Orientation.signs 32 3 0xa94191baa1b9b1a9b1a791a7b1a4a194917272a972a8a285b17397ba87bab4a9a9b8a2b8b3a792b682b6b286b2958295ba8595b8b5a8b58665a8a685658282a6a286a376a6b8 box12077_7_gram40_run0_eq (box12077_7_gram40_run32_eq)

def box12077_7_gram40 : Tree 12 := .close 35 0xa94191baa1b9b1a9b1a791a7b1a4a194917272a972a8a285b17397ba87bab4a9a9b8a2b8b3a792b682b6b286b2958295ba8595b8b5a8b58665a8a685658282a6a286a376a6b8
private theorem box12077_7_gram40_checked : box12077_7_gram40.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram40_run (by decide +kernel)

def box12077_7_gram38 : Tree 12 := .split 3 0xa6b8a6b9a9b8 8 10 (-90745389818229) box12077_7_gram39 box12077_7_gram40
private theorem box12077_7_gram38_checked : box12077_7_gram38.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram38_run box12077_7_gram38_left_eq box12077_7_gram38_right_eq box12077_7_gram39_checked box12077_7_gram40_checked

def box12077_7_gram18 : Tree 12 := .split 1 0xa285 10 11 (-160344178163677) box12077_7_gram19 box12077_7_gram38
private theorem box12077_7_gram18_checked : box12077_7_gram18.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram18_run box12077_7_gram18_left_eq box12077_7_gram18_right_eq box12077_7_gram19_checked box12077_7_gram38_checked

private def box12077_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram17_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_7_gram41_run0 : Option (Grid 12) := box12077_7_gram41_run0Rows.map Grid.ofRows
private theorem box12077_7_gram41_run0_eq : (box12077_7_gram17_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_7_gram41_run0 := by decide +kernel

private theorem box12077_7_gram41_run : box12077_7_gram17_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_7_gram41_run0 :=
  box12077_7_gram41_run0_eq

private def box12077_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram41_run0 0 0 10 11 (-160344178163677) false).map Grid.toRows)
private def box12077_7_gram41_left : Option (Grid 12) := box12077_7_gram41_leftRows.map Grid.ofRows
private theorem box12077_7_gram41_left_eq : splitChild? row12077Orientation.signs box12077_7_gram41_run0 0 0 10 11 (-160344178163677) false = box12077_7_gram41_left := by decide +kernel

private def box12077_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram41_run0 0 0 10 11 (-160344178163677) true).map Grid.toRows)
private def box12077_7_gram41_right : Option (Grid 12) := box12077_7_gram41_rightRows.map Grid.ofRows
private theorem box12077_7_gram41_right_eq : splitChild? row12077Orientation.signs box12077_7_gram41_run0 0 0 10 11 (-160344178163677) true = box12077_7_gram41_right := by decide +kernel

private def box12077_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12077_7_gram42_run0 : Option (Grid 12) := box12077_7_gram42_run0Rows.map Grid.ofRows
private theorem box12077_7_gram42_run0_eq : (box12077_7_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_7_gram42_run0 := by decide +kernel

private theorem box12077_7_gram42_run : box12077_7_gram41_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_7_gram42_run0 :=
  box12077_7_gram42_run0_eq

private def box12077_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram42_run0 0 0 8 10 (-44346197587930) false).map Grid.toRows)
private def box12077_7_gram42_left : Option (Grid 12) := box12077_7_gram42_leftRows.map Grid.ofRows
private theorem box12077_7_gram42_left_eq : splitChild? row12077Orientation.signs box12077_7_gram42_run0 0 0 8 10 (-44346197587930) false = box12077_7_gram42_left := by decide +kernel

private def box12077_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram42_run0 0 0 8 10 (-44346197587930) true).map Grid.toRows)
private def box12077_7_gram42_right : Option (Grid 12) := box12077_7_gram42_rightRows.map Grid.ofRows
private theorem box12077_7_gram42_right_eq : splitChild? row12077Orientation.signs box12077_7_gram42_run0 0 0 8 10 (-44346197587930) true = box12077_7_gram42_right := by decide +kernel

private theorem box12077_7_gram43_run : box12077_7_gram42_left.bind (run row12077Orientation.signs 0 0x0) = box12077_7_gram42_left :=
  run_from_zero row12077Orientation.signs 0 box12077_7_gram42_left

private def box12077_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram42_left 0 0 10 11 (-183543774278827) false).map Grid.toRows)
private def box12077_7_gram43_left : Option (Grid 12) := box12077_7_gram43_leftRows.map Grid.ofRows
private theorem box12077_7_gram43_left_eq : splitChild? row12077Orientation.signs box12077_7_gram42_left 0 0 10 11 (-183543774278827) false = box12077_7_gram43_left := by decide +kernel

private def box12077_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram42_left 0 0 10 11 (-183543774278827) true).map Grid.toRows)
private def box12077_7_gram43_right : Option (Grid 12) := box12077_7_gram43_rightRows.map Grid.ofRows
private theorem box12077_7_gram43_right_eq : splitChild? row12077Orientation.signs box12077_7_gram42_left 0 0 10 11 (-183543774278827) true = box12077_7_gram43_right := by decide +kernel

private def box12077_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_7_gram44_run0 : Option (Grid 12) := box12077_7_gram44_run0Rows.map Grid.ofRows
private theorem box12077_7_gram44_run0_eq : (box12077_7_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_7_gram44_run0 := by decide +kernel

private theorem box12077_7_gram44_run : box12077_7_gram43_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_7_gram44_run0 :=
  box12077_7_gram44_run0_eq

private def box12077_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram44_run0 0 0 8 10 (-55945995645505) false).map Grid.toRows)
private def box12077_7_gram44_left : Option (Grid 12) := box12077_7_gram44_leftRows.map Grid.ofRows
private theorem box12077_7_gram44_left_eq : splitChild? row12077Orientation.signs box12077_7_gram44_run0 0 0 8 10 (-55945995645505) false = box12077_7_gram44_left := by decide +kernel

private def box12077_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram44_run0 0 0 8 10 (-55945995645505) true).map Grid.toRows)
private def box12077_7_gram44_right : Option (Grid 12) := box12077_7_gram44_rightRows.map Grid.ofRows
private theorem box12077_7_gram44_right_eq : splitChild? row12077Orientation.signs box12077_7_gram44_run0 0 0 8 10 (-55945995645505) true = box12077_7_gram44_right := by decide +kernel

private def box12077_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram44_left.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram45_run0 : Option (Grid 12) := box12077_7_gram45_run0Rows.map Grid.ofRows
private theorem box12077_7_gram45_run0_eq : (box12077_7_gram44_left.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8)) = box12077_7_gram45_run0 := by decide +kernel

private theorem box12077_7_gram45_run : box12077_7_gram44_left.bind (run row12077Orientation.signs 5 0x76a8a6b887baa6b9a9b8) = box12077_7_gram45_run0 :=
  box12077_7_gram45_run0_eq

private def box12077_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram45_run0 0 0 10 11 (-195143572336402) false).map Grid.toRows)
private def box12077_7_gram45_left : Option (Grid 12) := box12077_7_gram45_leftRows.map Grid.ofRows
private theorem box12077_7_gram45_left_eq : splitChild? row12077Orientation.signs box12077_7_gram45_run0 0 0 10 11 (-195143572336402) false = box12077_7_gram45_left := by decide +kernel

private def box12077_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram45_run0 0 0 10 11 (-195143572336402) true).map Grid.toRows)
private def box12077_7_gram45_right : Option (Grid 12) := box12077_7_gram45_rightRows.map Grid.ofRows
private theorem box12077_7_gram45_right_eq : splitChild? row12077Orientation.signs box12077_7_gram45_run0 0 0 10 11 (-195143572336402) true = box12077_7_gram45_right := by decide +kernel

private def box12077_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram45_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram46_run0 : Option (Grid 12) := box12077_7_gram46_run0Rows.map Grid.ofRows
private theorem box12077_7_gram46_run0_eq : (box12077_7_gram45_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8)) = box12077_7_gram46_run0 := by decide +kernel

private theorem box12077_7_gram46_run : box12077_7_gram45_left.bind (run row12077Orientation.signs 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8) = box12077_7_gram46_run0 :=
  box12077_7_gram46_run0_eq

def box12077_7_gram46 : Tree 12 := .close 10 0x719661a4a1946194917497ba74ba64b9b4a9a9b8
private theorem box12077_7_gram46_checked : box12077_7_gram46.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram46_run (by decide +kernel)

private def box12077_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram45_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8))).map Grid.toRows)
private def box12077_7_gram47_run0 : Option (Grid 12) := box12077_7_gram47_run0Rows.map Grid.ofRows
private theorem box12077_7_gram47_run0_eq : (box12077_7_gram45_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8)) = box12077_7_gram47_run0 := by decide +kernel

private theorem box12077_7_gram47_run : box12077_7_gram45_right.bind (run row12077Orientation.signs 9 0x719676b46194917497ba74ba64b9b4a9a9b8) = box12077_7_gram47_run0 :=
  box12077_7_gram47_run0_eq

def box12077_7_gram47 : Tree 12 := .close 9 0x719676b46194917497ba74ba64b9b4a9a9b8
private theorem box12077_7_gram47_checked : box12077_7_gram47.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram47_run (by decide +kernel)

def box12077_7_gram45 : Tree 12 := .split 5 0x76a8a6b887baa6b9a9b8 10 11 (-195143572336402) box12077_7_gram46 box12077_7_gram47
private theorem box12077_7_gram45_checked : box12077_7_gram45.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram45_run box12077_7_gram45_left_eq box12077_7_gram45_right_eq box12077_7_gram46_checked box12077_7_gram47_checked

private def box12077_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram44_right.bind (run row12077Orientation.signs 32 0x8763874376434361619891a781a761a774a643a6a19491722130321076a863a82197a38787a684a6729591a497baa9b8a6b8a986a68565b995b8b5a8b5a775a887baa6b8))).map Grid.toRows)
private def box12077_7_gram48_run0 : Option (Grid 12) := box12077_7_gram48_run0Rows.map Grid.ofRows
private theorem box12077_7_gram48_run0_eq : (box12077_7_gram44_right.bind (run row12077Orientation.signs 32 0x8763874376434361619891a781a761a774a643a6a19491722130321076a863a82197a38787a684a6729591a497baa9b8a6b8a986a68565b995b8b5a8b5a775a887baa6b8)) = box12077_7_gram48_run0 := by decide +kernel

private def box12077_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram48_run0.bind (run row12077Orientation.signs 2 0x87638743))).map Grid.toRows)
private def box12077_7_gram48_run32 : Option (Grid 12) := box12077_7_gram48_run32Rows.map Grid.ofRows
private theorem box12077_7_gram48_run32_eq : (box12077_7_gram48_run0.bind (run row12077Orientation.signs 2 0x87638743)) = box12077_7_gram48_run32 := by decide +kernel

private theorem box12077_7_gram48_run : box12077_7_gram44_right.bind (run row12077Orientation.signs 34 0x8763874376434361619891a781a761a774a643a6a19491722130321076a863a82197a38787a684a6729591a497baa9b8a6b8a986a68565b995b8b5a8b5a775a887baa6b8) = box12077_7_gram48_run32 :=
  run_from_eq row12077Orientation.signs 32 2 0x8763874376434361619891a781a761a774a643a6a19491722130321076a863a82197a38787a684a6729591a497baa9b8a6b8a986a68565b995b8b5a8b5a775a887baa6b8 box12077_7_gram48_run0_eq (box12077_7_gram48_run32_eq)

def box12077_7_gram48 : Tree 12 := .close 34 0x8763874376434361619891a781a761a774a643a6a19491722130321076a863a82197a38787a684a6729591a497baa9b8a6b8a986a68565b995b8b5a8b5a775a887baa6b8
private theorem box12077_7_gram48_checked : box12077_7_gram48.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram48_run (by decide +kernel)

def box12077_7_gram44 : Tree 12 := .split 3 0xa9b797b887ba 8 10 (-55945995645505) box12077_7_gram45 box12077_7_gram48
private theorem box12077_7_gram44_checked : box12077_7_gram44.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram44_run box12077_7_gram44_left_eq box12077_7_gram44_right_eq box12077_7_gram45_checked box12077_7_gram48_checked

private def box12077_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram43_right.bind (run row12077Orientation.signs 8 0x91a4a9b8a986a6b875a887baa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram49_run0 : Option (Grid 12) := box12077_7_gram49_run0Rows.map Grid.ofRows
private theorem box12077_7_gram49_run0_eq : (box12077_7_gram43_right.bind (run row12077Orientation.signs 8 0x91a4a9b8a986a6b875a887baa6b9a9b8)) = box12077_7_gram49_run0 := by decide +kernel

private theorem box12077_7_gram49_run : box12077_7_gram43_right.bind (run row12077Orientation.signs 8 0x91a4a9b8a986a6b875a887baa6b9a9b8) = box12077_7_gram49_run0 :=
  box12077_7_gram49_run0_eq

private def box12077_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram49_run0 0 0 10 11 (-171943976221252) false).map Grid.toRows)
private def box12077_7_gram49_left : Option (Grid 12) := box12077_7_gram49_leftRows.map Grid.ofRows
private theorem box12077_7_gram49_left_eq : splitChild? row12077Orientation.signs box12077_7_gram49_run0 0 0 10 11 (-171943976221252) false = box12077_7_gram49_left := by decide +kernel

private def box12077_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram49_run0 0 0 10 11 (-171943976221252) true).map Grid.toRows)
private def box12077_7_gram49_right : Option (Grid 12) := box12077_7_gram49_rightRows.map Grid.ofRows
private theorem box12077_7_gram49_right_eq : splitChild? row12077Orientation.signs box12077_7_gram49_run0 0 0 10 11 (-171943976221252) true = box12077_7_gram49_right := by decide +kernel

private def box12077_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram49_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_7_gram50_run0 : Option (Grid 12) := box12077_7_gram50_run0Rows.map Grid.ofRows
private theorem box12077_7_gram50_run0_eq : (box12077_7_gram49_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8)) = box12077_7_gram50_run0 := by decide +kernel

private theorem box12077_7_gram50_run : box12077_7_gram49_left.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8) = box12077_7_gram50_run0 :=
  box12077_7_gram50_run0_eq

def box12077_7_gram50 : Tree 12 := .close 8 0x312021977295917497ba74bab4a9a9b8
private theorem box12077_7_gram50_checked : box12077_7_gram50.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram50_run (by decide +kernel)

private def box12077_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram49_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8))).map Grid.toRows)
private def box12077_7_gram51_run0 : Option (Grid 12) := box12077_7_gram51_run0Rows.map Grid.ofRows
private theorem box12077_7_gram51_run0_eq : (box12077_7_gram49_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8)) = box12077_7_gram51_run0 := by decide +kernel

private theorem box12077_7_gram51_run : box12077_7_gram49_right.bind (run row12077Orientation.signs 8 0x312021977295917497ba74bab4a9a9b8) = box12077_7_gram51_run0 :=
  box12077_7_gram51_run0_eq

def box12077_7_gram51 : Tree 12 := .close 8 0x312021977295917497ba74bab4a9a9b8
private theorem box12077_7_gram51_checked : box12077_7_gram51.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram51_run (by decide +kernel)

def box12077_7_gram49 : Tree 12 := .split 8 0x91a4a9b8a986a6b875a887baa6b9a9b8 10 11 (-171943976221252) box12077_7_gram50 box12077_7_gram51
private theorem box12077_7_gram49_checked : box12077_7_gram49.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram43_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram49_run box12077_7_gram49_left_eq box12077_7_gram49_right_eq box12077_7_gram50_checked box12077_7_gram51_checked

def box12077_7_gram43 : Tree 12 := .split 0 0x0 10 11 (-183543774278827) box12077_7_gram44 box12077_7_gram49
private theorem box12077_7_gram43_checked : box12077_7_gram43.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram43_run box12077_7_gram43_left_eq box12077_7_gram43_right_eq box12077_7_gram44_checked box12077_7_gram49_checked

private def box12077_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram42_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_7_gram52_run0 : Option (Grid 12) := box12077_7_gram52_run0Rows.map Grid.ofRows
private theorem box12077_7_gram52_run0_eq : (box12077_7_gram42_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_7_gram52_run0 := by decide +kernel

private theorem box12077_7_gram52_run : box12077_7_gram42_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_7_gram52_run0 :=
  box12077_7_gram52_run0_eq

private def box12077_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram52_run0 0 0 10 11 (-183543774278827) false).map Grid.toRows)
private def box12077_7_gram52_left : Option (Grid 12) := box12077_7_gram52_leftRows.map Grid.ofRows
private theorem box12077_7_gram52_left_eq : splitChild? row12077Orientation.signs box12077_7_gram52_run0 0 0 10 11 (-183543774278827) false = box12077_7_gram52_left := by decide +kernel

private def box12077_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram52_run0 0 0 10 11 (-183543774278827) true).map Grid.toRows)
private def box12077_7_gram52_right : Option (Grid 12) := box12077_7_gram52_rightRows.map Grid.ofRows
private theorem box12077_7_gram52_right_eq : splitChild? row12077Orientation.signs box12077_7_gram52_run0 0 0 10 11 (-183543774278827) true = box12077_7_gram52_right := by decide +kernel

private def box12077_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram52_left.bind (run row12077Orientation.signs 5 0xb5a787a375a8a38787ba))).map Grid.toRows)
private def box12077_7_gram53_run0 : Option (Grid 12) := box12077_7_gram53_run0Rows.map Grid.ofRows
private theorem box12077_7_gram53_run0_eq : (box12077_7_gram52_left.bind (run row12077Orientation.signs 5 0xb5a787a375a8a38787ba)) = box12077_7_gram53_run0 := by decide +kernel

private theorem box12077_7_gram53_run : box12077_7_gram52_left.bind (run row12077Orientation.signs 5 0xb5a787a375a8a38787ba) = box12077_7_gram53_run0 :=
  box12077_7_gram53_run0_eq

private def box12077_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram53_run0 0 0 8 10 (-32746399530355) false).map Grid.toRows)
private def box12077_7_gram53_left : Option (Grid 12) := box12077_7_gram53_leftRows.map Grid.ofRows
private theorem box12077_7_gram53_left_eq : splitChild? row12077Orientation.signs box12077_7_gram53_run0 0 0 8 10 (-32746399530355) false = box12077_7_gram53_left := by decide +kernel

private def box12077_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram53_run0 0 0 8 10 (-32746399530355) true).map Grid.toRows)
private def box12077_7_gram53_right : Option (Grid 12) := box12077_7_gram53_rightRows.map Grid.ofRows
private theorem box12077_7_gram53_right_eq : splitChild? row12077Orientation.signs box12077_7_gram53_run0 0 0 8 10 (-32746399530355) true = box12077_7_gram53_right := by decide +kernel

private def box12077_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram53_left.bind (run row12077Orientation.signs 22 0xa074a0647064a063403163a874a643a6a6b8a3b7a68565b976b8b5a8b3a8a3b7b5a775a8b3a8b3a7a38787ba))).map Grid.toRows)
private def box12077_7_gram54_run0 : Option (Grid 12) := box12077_7_gram54_run0Rows.map Grid.ofRows
private theorem box12077_7_gram54_run0_eq : (box12077_7_gram53_left.bind (run row12077Orientation.signs 22 0xa074a0647064a063403163a874a643a6a6b8a3b7a68565b976b8b5a8b3a8a3b7b5a775a8b3a8b3a7a38787ba)) = box12077_7_gram54_run0 := by decide +kernel

private theorem box12077_7_gram54_run : box12077_7_gram53_left.bind (run row12077Orientation.signs 22 0xa074a0647064a063403163a874a643a6a6b8a3b7a68565b976b8b5a8b3a8a3b7b5a775a8b3a8b3a7a38787ba) = box12077_7_gram54_run0 :=
  box12077_7_gram54_run0_eq

def box12077_7_gram54 : Tree 12 := .close 22 0xa074a0647064a063403163a874a643a6a6b8a3b7a68565b976b8b5a8b3a8a3b7b5a775a8b3a8b3a7a38787ba
private theorem box12077_7_gram54_checked : box12077_7_gram54.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram54_run (by decide +kernel)

private def box12077_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram53_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985))).map Grid.toRows)
private def box12077_7_gram55_run0 : Option (Grid 12) := box12077_7_gram55_run0Rows.map Grid.ofRows
private theorem box12077_7_gram55_run0_eq : (box12077_7_gram53_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985)) = box12077_7_gram55_run0 := by decide +kernel

private theorem box12077_7_gram55_run : box12077_7_gram53_right.bind (run row12077Orientation.signs 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985) = box12077_7_gram55_run0 :=
  box12077_7_gram55_run0_eq

def box12077_7_gram55 : Tree 12 := .close 27 0x619891b781b7b1a781a761a7b1a4a1949172213097bab4a9a9b8a6b876b83295a985728587baa6b9a9b895b8b5a875a853a887a5a985
private theorem box12077_7_gram55_checked : box12077_7_gram55.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram55_run (by decide +kernel)

def box12077_7_gram53 : Tree 12 := .split 5 0xb5a787a375a8a38787ba 8 10 (-32746399530355) box12077_7_gram54 box12077_7_gram55
private theorem box12077_7_gram53_checked : box12077_7_gram53.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram53_run box12077_7_gram53_left_eq box12077_7_gram53_right_eq box12077_7_gram54_checked box12077_7_gram55_checked

private def box12077_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram52_right.bind (run row12077Orientation.signs 24 0x60a4a074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7))).map Grid.toRows)
private def box12077_7_gram56_run0 : Option (Grid 12) := box12077_7_gram56_run0Rows.map Grid.ofRows
private theorem box12077_7_gram56_run0_eq : (box12077_7_gram52_right.bind (run row12077Orientation.signs 24 0x60a4a074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7)) = box12077_7_gram56_run0 := by decide +kernel

private theorem box12077_7_gram56_run : box12077_7_gram52_right.bind (run row12077Orientation.signs 24 0x60a4a074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7) = box12077_7_gram56_run0 :=
  box12077_7_gram56_run0_eq

def box12077_7_gram56 : Tree 12 := .close 24 0x60a4a074a0647064a063403174bab4a9a9b876a863a8a3b743a6a986a6b8b3a8a3b7b3a787baa6b9a9b8b3a8a3b7b3a7
private theorem box12077_7_gram56_checked : box12077_7_gram56.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram56_run (by decide +kernel)

def box12077_7_gram52 : Tree 12 := .split 1 0xa085 10 11 (-183543774278827) box12077_7_gram53 box12077_7_gram56
private theorem box12077_7_gram52_checked : box12077_7_gram52.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram52_run box12077_7_gram52_left_eq box12077_7_gram52_right_eq box12077_7_gram53_checked box12077_7_gram56_checked

def box12077_7_gram42 : Tree 12 := .split 1 0xa3b7 8 10 (-44346197587930) box12077_7_gram43 box12077_7_gram52
private theorem box12077_7_gram42_checked : box12077_7_gram42.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram42_run box12077_7_gram42_left_eq box12077_7_gram42_right_eq box12077_7_gram43_checked box12077_7_gram52_checked

private def box12077_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram41_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_7_gram57_run0 : Option (Grid 12) := box12077_7_gram57_run0Rows.map Grid.ofRows
private theorem box12077_7_gram57_run0_eq : (box12077_7_gram41_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_7_gram57_run0 := by decide +kernel

private theorem box12077_7_gram57_run : box12077_7_gram41_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_7_gram57_run0 :=
  box12077_7_gram57_run0_eq

private def box12077_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram57_run0 0 0 8 10 (-44346197587930) false).map Grid.toRows)
private def box12077_7_gram57_left : Option (Grid 12) := box12077_7_gram57_leftRows.map Grid.ofRows
private theorem box12077_7_gram57_left_eq : splitChild? row12077Orientation.signs box12077_7_gram57_run0 0 0 8 10 (-44346197587930) false = box12077_7_gram57_left := by decide +kernel

private def box12077_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram57_run0 0 0 8 10 (-44346197587930) true).map Grid.toRows)
private def box12077_7_gram57_right : Option (Grid 12) := box12077_7_gram57_rightRows.map Grid.ofRows
private theorem box12077_7_gram57_right_eq : splitChild? row12077Orientation.signs box12077_7_gram57_run0 0 0 8 10 (-44346197587930) true = box12077_7_gram57_right := by decide +kernel

private def box12077_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram57_left.bind (run row12077Orientation.signs 9 0x65b960a8b5a7a08376a875a8a37687baa6b8))).map Grid.toRows)
private def box12077_7_gram58_run0 : Option (Grid 12) := box12077_7_gram58_run0Rows.map Grid.ofRows
private theorem box12077_7_gram58_run0_eq : (box12077_7_gram57_left.bind (run row12077Orientation.signs 9 0x65b960a8b5a7a08376a875a8a37687baa6b8)) = box12077_7_gram58_run0 := by decide +kernel

private theorem box12077_7_gram58_run : box12077_7_gram57_left.bind (run row12077Orientation.signs 9 0x65b960a8b5a7a08376a875a8a37687baa6b8) = box12077_7_gram58_run0 :=
  box12077_7_gram58_run0_eq

private def box12077_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram58_run0 0 0 10 11 (-137144582048528) false).map Grid.toRows)
private def box12077_7_gram58_left : Option (Grid 12) := box12077_7_gram58_leftRows.map Grid.ofRows
private theorem box12077_7_gram58_left_eq : splitChild? row12077Orientation.signs box12077_7_gram58_run0 0 0 10 11 (-137144582048528) false = box12077_7_gram58_left := by decide +kernel

private def box12077_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_7_gram58_run0 0 0 10 11 (-137144582048528) true).map Grid.toRows)
private def box12077_7_gram58_right : Option (Grid 12) := box12077_7_gram58_rightRows.map Grid.ofRows
private theorem box12077_7_gram58_right_eq : splitChild? row12077Orientation.signs box12077_7_gram58_run0 0 0 10 11 (-137144582048528) true = box12077_7_gram58_right := by decide +kernel

private def box12077_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram58_left.bind (run row12077Orientation.signs 29 0x917661b5b195b1a491a461a49164a18351838163516353a8a3b76174613076a8b3a863a8a38787a697ba87ba74bab4a9a9b8a6b865b8b5a8b4a6))).map Grid.toRows)
private def box12077_7_gram59_run0 : Option (Grid 12) := box12077_7_gram59_run0Rows.map Grid.ofRows
private theorem box12077_7_gram59_run0_eq : (box12077_7_gram58_left.bind (run row12077Orientation.signs 29 0x917661b5b195b1a491a461a49164a18351838163516353a8a3b76174613076a8b3a863a8a38787a697ba87ba74bab4a9a9b8a6b865b8b5a8b4a6)) = box12077_7_gram59_run0 := by decide +kernel

private theorem box12077_7_gram59_run : box12077_7_gram58_left.bind (run row12077Orientation.signs 29 0x917661b5b195b1a491a461a49164a18351838163516353a8a3b76174613076a8b3a863a8a38787a697ba87ba74bab4a9a9b8a6b865b8b5a8b4a6) = box12077_7_gram59_run0 :=
  box12077_7_gram59_run0_eq

def box12077_7_gram59 : Tree 12 := .close 29 0x917661b5b195b1a491a461a49164a18351838163516353a8a3b76174613076a8b3a863a8a38787a697ba87ba74bab4a9a9b8a6b865b8b5a8b4a6
private theorem box12077_7_gram59_checked : box12077_7_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box12077_7_gram59_run (by decide +kernel)

private def box12077_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram58_right.bind (run row12077Orientation.signs 28 0xb1a8b1a7b1a6b1a4a19461749172613097ba74bab4a963a872a8a38792b682b672b6b286a286b2958295a68587baa9b8a6b895b8b5a8b5a7))).map Grid.toRows)
private def box12077_7_gram60_run0 : Option (Grid 12) := box12077_7_gram60_run0Rows.map Grid.ofRows
private theorem box12077_7_gram60_run0_eq : (box12077_7_gram58_right.bind (run row12077Orientation.signs 28 0xb1a8b1a7b1a6b1a4a19461749172613097ba74bab4a963a872a8a38792b682b672b6b286a286b2958295a68587baa9b8a6b895b8b5a8b5a7)) = box12077_7_gram60_run0 := by decide +kernel

private theorem box12077_7_gram60_run : box12077_7_gram58_right.bind (run row12077Orientation.signs 28 0xb1a8b1a7b1a6b1a4a19461749172613097ba74bab4a963a872a8a38792b682b672b6b286a286b2958295a68587baa9b8a6b895b8b5a8b5a7) = box12077_7_gram60_run0 :=
  box12077_7_gram60_run0_eq

def box12077_7_gram60 : Tree 12 := .close 28 0xb1a8b1a7b1a6b1a4a19461749172613097ba74bab4a963a872a8a38792b682b672b6b286a286b2958295a68587baa9b8a6b895b8b5a8b5a7
private theorem box12077_7_gram60_checked : box12077_7_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram58_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram60_run (by decide +kernel)

def box12077_7_gram58 : Tree 12 := .split 9 0x65b960a8b5a7a08376a875a8a37687baa6b8 10 11 (-137144582048528) box12077_7_gram59 box12077_7_gram60
private theorem box12077_7_gram58_checked : box12077_7_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram58_run box12077_7_gram58_left_eq box12077_7_gram58_right_eq box12077_7_gram59_checked box12077_7_gram60_checked

private def box12077_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram57_right.bind (run row12077Orientation.signs 32 0x93212190326093b890b860b8b3a8609890b6b09691a490a460a49164a1838163a063603240313260613063a8a3b790b643a660323260b3a863a8a3b7b3a8a3b7b3a860a8a38787baa9b8a6b8a0b8b0a887a5a083))).map Grid.toRows)
private def box12077_7_gram61_run0 : Option (Grid 12) := box12077_7_gram61_run0Rows.map Grid.ofRows
private theorem box12077_7_gram61_run0_eq : (box12077_7_gram57_right.bind (run row12077Orientation.signs 32 0x93212190326093b890b860b8b3a8609890b6b09691a490a460a49164a1838163a063603240313260613063a8a3b790b643a660323260b3a863a8a3b7b3a8a3b7b3a860a8a38787baa9b8a6b8a0b8b0a887a5a083)) = box12077_7_gram61_run0 := by decide +kernel

private def box12077_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_7_gram61_run0.bind (run row12077Orientation.signs 10 0x93212190326093b890b860b8b3a8609890b6b096))).map Grid.toRows)
private def box12077_7_gram61_run32 : Option (Grid 12) := box12077_7_gram61_run32Rows.map Grid.ofRows
private theorem box12077_7_gram61_run32_eq : (box12077_7_gram61_run0.bind (run row12077Orientation.signs 10 0x93212190326093b890b860b8b3a8609890b6b096)) = box12077_7_gram61_run32 := by decide +kernel

private theorem box12077_7_gram61_run : box12077_7_gram57_right.bind (run row12077Orientation.signs 42 0x93212190326093b890b860b8b3a8609890b6b09691a490a460a49164a1838163a063603240313260613063a8a3b790b643a660323260b3a863a8a3b7b3a8a3b7b3a860a8a38787baa9b8a6b8a0b8b0a887a5a083) = box12077_7_gram61_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0x93212190326093b890b860b8b3a8609890b6b09691a490a460a49164a1838163a063603240313260613063a8a3b790b643a660323260b3a863a8a3b7b3a8a3b7b3a860a8a38787baa9b8a6b8a0b8b0a887a5a083 box12077_7_gram61_run0_eq (box12077_7_gram61_run32_eq)

def box12077_7_gram61 : Tree 12 := .close 42 0x93212190326093b890b860b8b3a8609890b6b09691a490a460a49164a1838163a063603240313260613063a8a3b790b643a660323260b3a863a8a3b7b3a8a3b7b3a860a8a38787baa9b8a6b8a0b8b0a887a5a083
private theorem box12077_7_gram61_checked : box12077_7_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box12077_7_gram61_run (by decide +kernel)

def box12077_7_gram57 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-44346197587930) box12077_7_gram58 box12077_7_gram61
private theorem box12077_7_gram57_checked : box12077_7_gram57.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram57_run box12077_7_gram57_left_eq box12077_7_gram57_right_eq box12077_7_gram58_checked box12077_7_gram61_checked

def box12077_7_gram41 : Tree 12 := .split 1 0xa085 10 11 (-160344178163677) box12077_7_gram42 box12077_7_gram57
private theorem box12077_7_gram41_checked : box12077_7_gram41.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box12077_7_gram41_run box12077_7_gram41_left_eq box12077_7_gram41_right_eq box12077_7_gram42_checked box12077_7_gram57_checked

def box12077_7_gram17 : Tree 12 := .split 0 0x0 8 10 (-67545793703079) box12077_7_gram18 box12077_7_gram41
theorem box12077_7_gram17_checked : box12077_7_gram17.checkToFrom row12077Orientation.signs (fun _ => false) box12077_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12077_7_gram17_run box12077_7_gram17_left_eq box12077_7_gram17_right_eq box12077_7_gram18_checked box12077_7_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
