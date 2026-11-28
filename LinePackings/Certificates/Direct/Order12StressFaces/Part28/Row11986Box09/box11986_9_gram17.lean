module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box09.Bounds

/-! # Gram checks for row 11986 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_9_gram17_run : box11986_9_gram16_left.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram16_left :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram16_left

private def box11986_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram16_left 0 0 0 10 (98041656476052) false).map Grid.toRows)
private def box11986_9_gram17_left : Option (Grid 12) := box11986_9_gram17_leftRows.map Grid.ofRows
private theorem box11986_9_gram17_left_eq : splitChild? row11986Orientation.signs box11986_9_gram16_left 0 0 0 10 (98041656476052) false = box11986_9_gram17_left := by decide +kernel

private def box11986_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram16_left 0 0 0 10 (98041656476052) true).map Grid.toRows)
private def box11986_9_gram17_right : Option (Grid 12) := box11986_9_gram17_rightRows.map Grid.ofRows
private theorem box11986_9_gram17_right_eq : splitChild? row11986Orientation.signs box11986_9_gram16_left 0 0 0 10 (98041656476052) true = box11986_9_gram17_right := by decide +kernel

private def box11986_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310))).map Grid.toRows)
private def box11986_9_gram18_run0 : Option (Grid 12) := box11986_9_gram18_run0Rows.map Grid.ofRows
private theorem box11986_9_gram18_run0_eq : (box11986_9_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310)) = box11986_9_gram18_run0 := by decide +kernel

private theorem box11986_9_gram18_run : box11986_9_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310) = box11986_9_gram18_run0 :=
  box11986_9_gram18_run0_eq

private def box11986_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram18_run0 0 0 0 5 (138957876023300) false).map Grid.toRows)
private def box11986_9_gram18_left : Option (Grid 12) := box11986_9_gram18_leftRows.map Grid.ofRows
private theorem box11986_9_gram18_left_eq : splitChild? row11986Orientation.signs box11986_9_gram18_run0 0 0 0 5 (138957876023300) false = box11986_9_gram18_left := by decide +kernel

private def box11986_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram18_run0 0 0 0 5 (138957876023300) true).map Grid.toRows)
private def box11986_9_gram18_right : Option (Grid 12) := box11986_9_gram18_rightRows.map Grid.ofRows
private theorem box11986_9_gram18_right_eq : splitChild? row11986Orientation.signs box11986_9_gram18_run0 0 0 0 5 (138957876023300) true = box11986_9_gram18_right := by decide +kernel

private def box11986_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram18_left.bind (run row11986Orientation.signs 11 0x907191729271817021707285a253825382a032a0a250))).map Grid.toRows)
private def box11986_9_gram19_run0 : Option (Grid 12) := box11986_9_gram19_run0Rows.map Grid.ofRows
private theorem box11986_9_gram19_run0_eq : (box11986_9_gram18_left.bind (run row11986Orientation.signs 11 0x907191729271817021707285a253825382a032a0a250)) = box11986_9_gram19_run0 := by decide +kernel

private theorem box11986_9_gram19_run : box11986_9_gram18_left.bind (run row11986Orientation.signs 11 0x907191729271817021707285a253825382a032a0a250) = box11986_9_gram19_run0 :=
  box11986_9_gram19_run0_eq

private def box11986_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram19_run0 0 0 0 10 (79801558854087) false).map Grid.toRows)
private def box11986_9_gram19_left : Option (Grid 12) := box11986_9_gram19_leftRows.map Grid.ofRows
private theorem box11986_9_gram19_left_eq : splitChild? row11986Orientation.signs box11986_9_gram19_run0 0 0 0 10 (79801558854087) false = box11986_9_gram19_left := by decide +kernel

private def box11986_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram19_run0 0 0 0 10 (79801558854087) true).map Grid.toRows)
private def box11986_9_gram19_right : Option (Grid 12) := box11986_9_gram19_rightRows.map Grid.ofRows
private theorem box11986_9_gram19_right_eq : splitChild? row11986Orientation.signs box11986_9_gram19_run0 0 0 0 10 (79801558854087) true = box11986_9_gram19_right := by decide +kernel

private def box11986_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram19_left.bind (run row11986Orientation.signs 32 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a194825391727132927132a0b980a9802170b0a8728580a3a2538253907271329271907132a0217070a57285a87591a47183a753a2538253815391727132a94132a051a0a350a250a130))).map Grid.toRows)
private def box11986_9_gram20_run0 : Option (Grid 12) := box11986_9_gram20_run0Rows.map Grid.ofRows
private theorem box11986_9_gram20_run0_eq : (box11986_9_gram19_left.bind (run row11986Orientation.signs 32 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a194825391727132927132a0b980a9802170b0a8728580a3a2538253907271329271907132a0217070a57285a87591a47183a753a2538253815391727132a94132a051a0a350a250a130)) = box11986_9_gram20_run0 := by decide +kernel

private def box11986_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram20_run0.bind (run row11986Orientation.signs 17 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a1948253917271329271))).map Grid.toRows)
private def box11986_9_gram20_run32 : Option (Grid 12) := box11986_9_gram20_run32Rows.map Grid.ofRows
private theorem box11986_9_gram20_run32_eq : (box11986_9_gram20_run0.bind (run row11986Orientation.signs 17 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a1948253917271329271)) = box11986_9_gram20_run32 := by decide +kernel

private theorem box11986_9_gram20_run : box11986_9_gram19_left.bind (run row11986Orientation.signs 49 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a194825391727132927132a0b980a9802170b0a8728580a3a2538253907271329271907132a0217070a57285a87591a47183a753a2538253815391727132a94132a051a0a350a250a130) = box11986_9_gram20_run32 :=
  run_from_eq row11986Orientation.signs 32 17 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a194825391727132927132a0b980a9802170b0a8728580a3a2538253907271329271907132a0217070a57285a87591a47183a753a2538253815391727132a94132a051a0a350a250a130 box11986_9_gram20_run0_eq (box11986_9_gram20_run32_eq)

def box11986_9_gram20 : Tree 12 := .close 49 0x82b5b8a3b5a3b5738253b372a31032102197b296728591a4a194825391727132927132a0b980a9802170b0a8728580a3a2538253907271329271907132a0217070a57285a87591a47183a753a2538253815391727132a94132a051a0a350a250a130
private theorem box11986_9_gram20_checked : box11986_9_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram20_run (by decide +kernel)

private def box11986_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram19_right.bind (run row11986Orientation.signs 18 0x90729052927190719580217095a870a5728591a47183825381535132a94132a0a250a130))).map Grid.toRows)
private def box11986_9_gram21_run0 : Option (Grid 12) := box11986_9_gram21_run0Rows.map Grid.ofRows
private theorem box11986_9_gram21_run0_eq : (box11986_9_gram19_right.bind (run row11986Orientation.signs 18 0x90729052927190719580217095a870a5728591a47183825381535132a94132a0a250a130)) = box11986_9_gram21_run0 := by decide +kernel

private theorem box11986_9_gram21_run : box11986_9_gram19_right.bind (run row11986Orientation.signs 18 0x90729052927190719580217095a870a5728591a47183825381535132a94132a0a250a130) = box11986_9_gram21_run0 :=
  box11986_9_gram21_run0_eq

private def box11986_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram21_run0 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box11986_9_gram21_left : Option (Grid 12) := box11986_9_gram21_leftRows.map Grid.ofRows
private theorem box11986_9_gram21_left_eq : splitChild? row11986Orientation.signs box11986_9_gram21_run0 0 0 0 5 (121287025409118) false = box11986_9_gram21_left := by decide +kernel

private def box11986_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram21_run0 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box11986_9_gram21_right : Option (Grid 12) := box11986_9_gram21_rightRows.map Grid.ofRows
private theorem box11986_9_gram21_right_eq : splitChild? row11986Orientation.signs box11986_9_gram21_run0 0 0 0 5 (121287025409118) true = box11986_9_gram21_right := by decide +kernel

private def box11986_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram21_left.bind (run row11986Orientation.signs 14 0x10a5a19491729271a980728591a471838253815380533250a1505130))).map Grid.toRows)
private def box11986_9_gram22_run0 : Option (Grid 12) := box11986_9_gram22_run0Rows.map Grid.ofRows
private theorem box11986_9_gram22_run0_eq : (box11986_9_gram21_left.bind (run row11986Orientation.signs 14 0x10a5a19491729271a980728591a471838253815380533250a1505130)) = box11986_9_gram22_run0 := by decide +kernel

private theorem box11986_9_gram22_run : box11986_9_gram21_left.bind (run row11986Orientation.signs 14 0x10a5a19491729271a980728591a471838253815380533250a1505130) = box11986_9_gram22_run0 :=
  box11986_9_gram22_run0_eq

def box11986_9_gram22 : Tree 12 := .close 14 0x10a5a19491729271a980728591a471838253815380533250a1505130
private theorem box11986_9_gram22_checked : box11986_9_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram22_run (by decide +kernel)

private def box11986_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram21_right.bind (run row11986Orientation.signs 16 0x92b69271b980b2702170b0a880a570a5a8757183a7538153705351a0a3505130))).map Grid.toRows)
private def box11986_9_gram23_run0 : Option (Grid 12) := box11986_9_gram23_run0Rows.map Grid.ofRows
private theorem box11986_9_gram23_run0_eq : (box11986_9_gram21_right.bind (run row11986Orientation.signs 16 0x92b69271b980b2702170b0a880a570a5a8757183a7538153705351a0a3505130)) = box11986_9_gram23_run0 := by decide +kernel

private theorem box11986_9_gram23_run : box11986_9_gram21_right.bind (run row11986Orientation.signs 16 0x92b69271b980b2702170b0a880a570a5a8757183a7538153705351a0a3505130) = box11986_9_gram23_run0 :=
  box11986_9_gram23_run0_eq

def box11986_9_gram23 : Tree 12 := .close 16 0x92b69271b980b2702170b0a880a570a5a8757183a7538153705351a0a3505130
private theorem box11986_9_gram23_checked : box11986_9_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram23_run (by decide +kernel)

def box11986_9_gram21 : Tree 12 := .split 18 0x90729052927190719580217095a870a5728591a47183825381535132a94132a0a250a130 0 5 (121287025409118) box11986_9_gram22 box11986_9_gram23
private theorem box11986_9_gram21_checked : box11986_9_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram21_run box11986_9_gram21_left_eq box11986_9_gram21_right_eq box11986_9_gram22_checked box11986_9_gram23_checked

def box11986_9_gram19 : Tree 12 := .split 11 0x907191729271817021707285a253825382a032a0a250 0 10 (79801558854087) box11986_9_gram20 box11986_9_gram21
private theorem box11986_9_gram19_checked : box11986_9_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram19_run box11986_9_gram19_left_eq box11986_9_gram19_right_eq box11986_9_gram20_checked box11986_9_gram21_checked

private def box11986_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram18_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_9_gram24_run0 : Option (Grid 12) := box11986_9_gram24_run0Rows.map Grid.ofRows
private theorem box11986_9_gram24_run0_eq : (box11986_9_gram18_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_9_gram24_run0 := by decide +kernel

private theorem box11986_9_gram24_run : box11986_9_gram18_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_9_gram24_run0 :=
  box11986_9_gram24_run0_eq

def box11986_9_gram24 : Tree 12 := .close 1 0x5130
private theorem box11986_9_gram24_checked : box11986_9_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram24_run (by decide +kernel)

def box11986_9_gram18 : Tree 12 := .split 7 0xa37591a490a440a1a780a130a310 0 5 (138957876023300) box11986_9_gram19 box11986_9_gram24
private theorem box11986_9_gram18_checked : box11986_9_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram18_run box11986_9_gram18_left_eq box11986_9_gram18_right_eq box11986_9_gram19_checked box11986_9_gram24_checked

private def box11986_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_9_gram25_run0 : Option (Grid 12) := box11986_9_gram25_run0Rows.map Grid.ofRows
private theorem box11986_9_gram25_run0_eq : (box11986_9_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_9_gram25_run0 := by decide +kernel

private theorem box11986_9_gram25_run : box11986_9_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_9_gram25_run0 :=
  box11986_9_gram25_run0_eq

private def box11986_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram25_run0 0 0 0 5 (138957876023300) false).map Grid.toRows)
private def box11986_9_gram25_left : Option (Grid 12) := box11986_9_gram25_leftRows.map Grid.ofRows
private theorem box11986_9_gram25_left_eq : splitChild? row11986Orientation.signs box11986_9_gram25_run0 0 0 0 5 (138957876023300) false = box11986_9_gram25_left := by decide +kernel

private def box11986_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram25_run0 0 0 0 5 (138957876023300) true).map Grid.toRows)
private def box11986_9_gram25_right : Option (Grid 12) := box11986_9_gram25_rightRows.map Grid.ofRows
private theorem box11986_9_gram25_right_eq : splitChild? row11986Orientation.signs box11986_9_gram25_run0 0 0 0 5 (138957876023300) true = box11986_9_gram25_right := by decide +kernel

private theorem box11986_9_gram26_run : box11986_9_gram25_left.bind (run row11986Orientation.signs 0 0x0) = box11986_9_gram25_left :=
  run_from_zero row11986Orientation.signs 0 box11986_9_gram25_left

private def box11986_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram25_left 0 0 0 10 (116281754098017) false).map Grid.toRows)
private def box11986_9_gram26_left : Option (Grid 12) := box11986_9_gram26_leftRows.map Grid.ofRows
private theorem box11986_9_gram26_left_eq : splitChild? row11986Orientation.signs box11986_9_gram25_left 0 0 0 10 (116281754098017) false = box11986_9_gram26_left := by decide +kernel

private def box11986_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram25_left 0 0 0 10 (116281754098017) true).map Grid.toRows)
private def box11986_9_gram26_right : Option (Grid 12) := box11986_9_gram26_rightRows.map Grid.ofRows
private theorem box11986_9_gram26_right_eq : splitChild? row11986Orientation.signs box11986_9_gram25_left 0 0 0 10 (116281754098017) true = box11986_9_gram26_right := by decide +kernel

private def box11986_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram26_left.bind (run row11986Orientation.signs 19 0x9071728591a4825332a0a980907182a591a451a490a4a253917240a132a021a0a250a130a310))).map Grid.toRows)
private def box11986_9_gram27_run0 : Option (Grid 12) := box11986_9_gram27_run0Rows.map Grid.ofRows
private theorem box11986_9_gram27_run0_eq : (box11986_9_gram26_left.bind (run row11986Orientation.signs 19 0x9071728591a4825332a0a980907182a591a451a490a4a253917240a132a021a0a250a130a310)) = box11986_9_gram27_run0 := by decide +kernel

private theorem box11986_9_gram27_run : box11986_9_gram26_left.bind (run row11986Orientation.signs 19 0x9071728591a4825332a0a980907182a591a451a490a4a253917240a132a021a0a250a130a310) = box11986_9_gram27_run0 :=
  box11986_9_gram27_run0_eq

private def box11986_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram27_run0 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box11986_9_gram27_left : Option (Grid 12) := box11986_9_gram27_leftRows.map Grid.ofRows
private theorem box11986_9_gram27_left_eq : splitChild? row11986Orientation.signs box11986_9_gram27_run0 0 0 0 5 (121287025409118) false = box11986_9_gram27_left := by decide +kernel

private def box11986_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram27_run0 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box11986_9_gram27_right : Option (Grid 12) := box11986_9_gram27_rightRows.map Grid.ofRows
private theorem box11986_9_gram27_right_eq : splitChild? row11986Orientation.signs box11986_9_gram27_run0 0 0 0 5 (121287025409118) true = box11986_9_gram27_right := by decide +kernel

private def box11986_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram27_left.bind (run row11986Orientation.signs 32 0xa094a984908490729271405154a08490a9809780a940409891a4718370539072927190714051a94184a054a021a0817072857085a87591a4a75382538153715380534051a94154a032a051a0a350a250a1505130))).map Grid.toRows)
private def box11986_9_gram28_run0 : Option (Grid 12) := box11986_9_gram28_run0Rows.map Grid.ofRows
private theorem box11986_9_gram28_run0_eq : (box11986_9_gram27_left.bind (run row11986Orientation.signs 32 0xa094a984908490729271405154a08490a9809780a940409891a4718370539072927190714051a94184a054a021a0817072857085a87591a4a75382538153715380534051a94154a032a051a0a350a250a1505130)) = box11986_9_gram28_run0 := by decide +kernel

private def box11986_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram28_run0.bind (run row11986Orientation.signs 10 0xa094a984908490729271405154a08490a9809780))).map Grid.toRows)
private def box11986_9_gram28_run32 : Option (Grid 12) := box11986_9_gram28_run32Rows.map Grid.ofRows
private theorem box11986_9_gram28_run32_eq : (box11986_9_gram28_run0.bind (run row11986Orientation.signs 10 0xa094a984908490729271405154a08490a9809780)) = box11986_9_gram28_run32 := by decide +kernel

private theorem box11986_9_gram28_run : box11986_9_gram27_left.bind (run row11986Orientation.signs 42 0xa094a984908490729271405154a08490a9809780a940409891a4718370539072927190714051a94184a054a021a0817072857085a87591a4a75382538153715380534051a94154a032a051a0a350a250a1505130) = box11986_9_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 10 0xa094a984908490729271405154a08490a9809780a940409891a4718370539072927190714051a94184a054a021a0817072857085a87591a4a75382538153715380534051a94154a032a051a0a350a250a1505130 box11986_9_gram28_run0_eq (box11986_9_gram28_run32_eq)

def box11986_9_gram28 : Tree 12 := .close 42 0xa094a984908490729271405154a08490a9809780a940409891a4718370539072927190714051a94184a054a021a0817072857085a87591a4a75382538153715380534051a94154a032a051a0a350a250a1505130
private theorem box11986_9_gram28_checked : box11986_9_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram28_run (by decide +kernel)

private def box11986_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram27_right.bind (run row11986Orientation.signs 32 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071b970b2702170b2967285718381539172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250))).map Grid.toRows)
private def box11986_9_gram29_run0 : Option (Grid 12) := box11986_9_gram29_run0Rows.map Grid.ofRows
private theorem box11986_9_gram29_run0_eq : (box11986_9_gram27_right.bind (run row11986Orientation.signs 32 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071b970b2702170b2967285718381539172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250)) = box11986_9_gram29_run0 := by decide +kernel

private def box11986_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram29_run0.bind (run row11986Orientation.signs 14 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071))).map Grid.toRows)
private def box11986_9_gram29_run32 : Option (Grid 12) := box11986_9_gram29_run32Rows.map Grid.ofRows
private theorem box11986_9_gram29_run32_eq : (box11986_9_gram29_run0.bind (run row11986Orientation.signs 14 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071)) = box11986_9_gram29_run32 := by decide +kernel

private theorem box11986_9_gram29_run : box11986_9_gram27_right.bind (run row11986Orientation.signs 46 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071b970b2702170b2967285718381539172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250) = box11986_9_gram29_run32 :=
  run_from_eq row11986Orientation.signs 32 14 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071b970b2702170b2967285718381539172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250 box11986_9_gram29_run0_eq (box11986_9_gram29_run32_eq)

def box11986_9_gram29 : Tree 12 := .close 46 0xa375a7b2b296b9629271b970b270b2969172b0729072b96292719071b970b2702170b2967285718381539172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250
private theorem box11986_9_gram29_checked : box11986_9_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram29_run (by decide +kernel)

def box11986_9_gram27 : Tree 12 := .split 19 0x9071728591a4825332a0a980907182a591a451a490a4a253917240a132a021a0a250a130a310 0 5 (121287025409118) box11986_9_gram28 box11986_9_gram29
private theorem box11986_9_gram27_checked : box11986_9_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram27_run box11986_9_gram27_left_eq box11986_9_gram27_right_eq box11986_9_gram28_checked box11986_9_gram29_checked

private def box11986_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram26_right.bind (run row11986Orientation.signs 9 0xb0a8a875a753a310431091a451a440a1a130))).map Grid.toRows)
private def box11986_9_gram30_run0 : Option (Grid 12) := box11986_9_gram30_run0Rows.map Grid.ofRows
private theorem box11986_9_gram30_run0_eq : (box11986_9_gram26_right.bind (run row11986Orientation.signs 9 0xb0a8a875a753a310431091a451a440a1a130)) = box11986_9_gram30_run0 := by decide +kernel

private theorem box11986_9_gram30_run : box11986_9_gram26_right.bind (run row11986Orientation.signs 9 0xb0a8a875a753a310431091a451a440a1a130) = box11986_9_gram30_run0 :=
  box11986_9_gram30_run0_eq

private def box11986_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram30_run0 0 0 0 5 (121287025409118) false).map Grid.toRows)
private def box11986_9_gram30_left : Option (Grid 12) := box11986_9_gram30_leftRows.map Grid.ofRows
private theorem box11986_9_gram30_left_eq : splitChild? row11986Orientation.signs box11986_9_gram30_run0 0 0 0 5 (121287025409118) false = box11986_9_gram30_left := by decide +kernel

private def box11986_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram30_run0 0 0 0 5 (121287025409118) true).map Grid.toRows)
private def box11986_9_gram30_right : Option (Grid 12) := box11986_9_gram30_rightRows.map Grid.ofRows
private theorem box11986_9_gram30_right_eq : splitChild? row11986Orientation.signs box11986_9_gram30_run0 0 0 0 5 (121287025409118) true = box11986_9_gram30_right := by decide +kernel

private def box11986_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram30_left.bind (run row11986Orientation.signs 9 0x541040a554a3435154a043a051a0a3505130))).map Grid.toRows)
private def box11986_9_gram31_run0 : Option (Grid 12) := box11986_9_gram31_run0Rows.map Grid.ofRows
private theorem box11986_9_gram31_run0_eq : (box11986_9_gram30_left.bind (run row11986Orientation.signs 9 0x541040a554a3435154a043a051a0a3505130)) = box11986_9_gram31_run0 := by decide +kernel

private theorem box11986_9_gram31_run : box11986_9_gram30_left.bind (run row11986Orientation.signs 9 0x541040a554a3435154a043a051a0a3505130) = box11986_9_gram31_run0 :=
  box11986_9_gram31_run0_eq

def box11986_9_gram31 : Tree 12 := .close 9 0x541040a554a3435154a043a051a0a3505130
private theorem box11986_9_gram31_checked : box11986_9_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram31_run (by decide +kernel)

private def box11986_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram30_right.bind (run row11986Orientation.signs 17 0xb97090719172907292719071217072858253817082a532a57053917221a0a2505130))).map Grid.toRows)
private def box11986_9_gram32_run0 : Option (Grid 12) := box11986_9_gram32_run0Rows.map Grid.ofRows
private theorem box11986_9_gram32_run0_eq : (box11986_9_gram30_right.bind (run row11986Orientation.signs 17 0xb97090719172907292719071217072858253817082a532a57053917221a0a2505130)) = box11986_9_gram32_run0 := by decide +kernel

private theorem box11986_9_gram32_run : box11986_9_gram30_right.bind (run row11986Orientation.signs 17 0xb97090719172907292719071217072858253817082a532a57053917221a0a2505130) = box11986_9_gram32_run0 :=
  box11986_9_gram32_run0_eq

private def box11986_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram32_run0 0 0 0 10 (125401802908999) false).map Grid.toRows)
private def box11986_9_gram32_left : Option (Grid 12) := box11986_9_gram32_leftRows.map Grid.ofRows
private theorem box11986_9_gram32_left_eq : splitChild? row11986Orientation.signs box11986_9_gram32_run0 0 0 0 10 (125401802908999) false = box11986_9_gram32_left := by decide +kernel

private def box11986_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_9_gram32_run0 0 0 0 10 (125401802908999) true).map Grid.toRows)
private def box11986_9_gram32_right : Option (Grid 12) := box11986_9_gram32_rightRows.map Grid.ofRows
private theorem box11986_9_gram32_right_eq : splitChild? row11986Orientation.signs box11986_9_gram32_run0 0 0 0 10 (125401802908999) true = box11986_9_gram32_right := by decide +kernel

private def box11986_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram32_left.bind (run row11986Orientation.signs 32 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b072907292719071435154a082a0b9704310b0a8b29682a542a570a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a042a032a051a021a0a250a130a310))).map Grid.toRows)
private def box11986_9_gram33_run0 : Option (Grid 12) := box11986_9_gram33_run0Rows.map Grid.ofRows
private theorem box11986_9_gram33_run0_eq : (box11986_9_gram32_left.bind (run row11986Orientation.signs 32 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b072907292719071435154a082a0b9704310b0a8b29682a542a570a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a042a032a051a021a0a250a130a310)) = box11986_9_gram33_run0 := by decide +kernel

private def box11986_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram33_run0.bind (run row11986Orientation.signs 32 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b0729072927190714351))).map Grid.toRows)
private def box11986_9_gram33_run32 : Option (Grid 12) := box11986_9_gram33_run32Rows.map Grid.ofRows
private theorem box11986_9_gram33_run32_eq : (box11986_9_gram33_run0.bind (run row11986Orientation.signs 32 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b0729072927190714351)) = box11986_9_gram33_run32 := by decide +kernel

private def box11986_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram33_run32.bind (run row11986Orientation.signs 9 0x97419780713074ba80a570a5a875a753a7b2))).map Grid.toRows)
private def box11986_9_gram33_run64 : Option (Grid 12) := box11986_9_gram33_run64Rows.map Grid.ofRows
private theorem box11986_9_gram33_run64_eq : (box11986_9_gram33_run32.bind (run row11986Orientation.signs 9 0x97419780713074ba80a570a5a875a753a7b2)) = box11986_9_gram33_run64 := by decide +kernel

private theorem box11986_9_gram33_run : box11986_9_gram32_left.bind (run row11986Orientation.signs 73 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b072907292719071435154a082a0b9704310b0a8b29682a542a570a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a042a032a051a021a0a250a130a310) = box11986_9_gram33_run64 :=
  run_from_eq row11986Orientation.signs 32 41 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b072907292719071435154a082a0b9704310b0a8b29682a542a570a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a042a032a051a021a0a250a130a310 box11986_9_gram33_run0_eq (run_from_eq row11986Orientation.signs 32 9 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b0729072927190714351 box11986_9_gram33_run32_eq (box11986_9_gram33_run64_eq))

def box11986_9_gram33 : Tree 12 := .close 73 0x97419780713074ba80a570a5a875a753a7b2b47291729072907121a0a31074bab296a19474539172b9627491927121a0b4807480b970b27074bab2967285a1947183845381539172b072907292719071435154a082a0b9704310b0a8b29682a542a570a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a042a032a051a021a0a250a130a310
private theorem box11986_9_gram33_checked : box11986_9_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box11986_9_gram33_run (by decide +kernel)

private def box11986_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram32_right.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a19474837183845381539172907292719071435184a054a04310b0a882a542a540a57285a87591a451a47183a753815340a154a082a051a021a0a980a250a130a310))).map Grid.toRows)
private def box11986_9_gram34_run0 : Option (Grid 12) := box11986_9_gram34_run0Rows.map Grid.ofRows
private theorem box11986_9_gram34_run0_eq : (box11986_9_gram32_right.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a19474837183845381539172907292719071435184a054a04310b0a882a542a540a57285a87591a451a47183a753815340a154a082a051a021a0a980a250a130a310)) = box11986_9_gram34_run0 := by decide +kernel

private def box11986_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram34_run0.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a194))).map Grid.toRows)
private def box11986_9_gram34_run32 : Option (Grid 12) := box11986_9_gram34_run32Rows.map Grid.ofRows
private theorem box11986_9_gram34_run32_eq : (box11986_9_gram34_run0.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a194)) = box11986_9_gram34_run32 := by decide +kernel

private def box11986_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram34_run32.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a310))).map Grid.toRows)
private def box11986_9_gram34_run64 : Option (Grid 12) := box11986_9_gram34_run64Rows.map Grid.ofRows
private theorem box11986_9_gram34_run64_eq : (box11986_9_gram34_run32.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a310)) = box11986_9_gram34_run64 := by decide +kernel

private def box11986_9_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram34_run64.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172))).map Grid.toRows)
private def box11986_9_gram34_run96 : Option (Grid 12) := box11986_9_gram34_run96Rows.map Grid.ofRows
private theorem box11986_9_gram34_run96_eq : (box11986_9_gram34_run64.bind (run row11986Orientation.signs 32 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172)) = box11986_9_gram34_run96 := by decide +kernel

private def box11986_9_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram34_run96.bind (run row11986Orientation.signs 3 0xb1a2b172a142))).map Grid.toRows)
private def box11986_9_gram34_run128 : Option (Grid 12) := box11986_9_gram34_run128Rows.map Grid.ofRows
private theorem box11986_9_gram34_run128_eq : (box11986_9_gram34_run96.bind (run row11986Orientation.signs 3 0xb1a2b172a142)) = box11986_9_gram34_run128 := by decide +kernel

private theorem box11986_9_gram34_run : box11986_9_gram32_right.bind (run row11986Orientation.signs 131 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a19474837183845381539172907292719071435184a054a04310b0a882a542a540a57285a87591a451a47183a753815340a154a082a051a021a0a980a250a130a310) = box11986_9_gram34_run128 :=
  run_from_eq row11986Orientation.signs 32 99 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a19474837183845381539172907292719071435184a054a04310b0a882a542a540a57285a87591a451a47183a753815340a154a082a051a021a0a980a250a130a310 box11986_9_gram34_run0_eq (run_from_eq row11986Orientation.signs 32 67 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a194 box11986_9_gram34_run32_eq (run_from_eq row11986Orientation.signs 32 35 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a310 box11986_9_gram34_run64_eq (run_from_eq row11986Orientation.signs 32 3 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172 box11986_9_gram34_run96_eq (box11986_9_gram34_run128_eq))))

def box11986_9_gram34 : Tree 12 := .close 131 0xb1a2b172a142b27172baa2b742b7429792b6b296718374538153b472b962b271927154a042a021a0b970431074ba429740a572854375b1a4a19491745174a7537453b4729172b0729072927190714071435154a082a042a051a021a0a31074bab29640a57285a875a194a7537453b472917292714071435154a082a042a051a021a0b970a31074baa875a194a7539172b072907292719071407121a0b470a31074bab2967285a1947453917240a174919271435154a082a051a021a0b480b97040a57285a19474837183845381539172907292719071435184a054a04310b0a882a542a540a57285a87591a451a47183a753815340a154a082a051a021a0a980a250a130a310
private theorem box11986_9_gram34_checked : box11986_9_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram34_run (by decide +kernel)

def box11986_9_gram32 : Tree 12 := .split 17 0xb97090719172907292719071217072858253817082a532a57053917221a0a2505130 0 10 (125401802908999) box11986_9_gram33 box11986_9_gram34
private theorem box11986_9_gram32_checked : box11986_9_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram32_run box11986_9_gram32_left_eq box11986_9_gram32_right_eq box11986_9_gram33_checked box11986_9_gram34_checked

def box11986_9_gram30 : Tree 12 := .split 9 0xb0a8a875a753a310431091a451a440a1a130 0 5 (121287025409118) box11986_9_gram31 box11986_9_gram32
private theorem box11986_9_gram30_checked : box11986_9_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram30_run box11986_9_gram30_left_eq box11986_9_gram30_right_eq box11986_9_gram31_checked box11986_9_gram32_checked

def box11986_9_gram26 : Tree 12 := .split 0 0x0 0 10 (116281754098017) box11986_9_gram27 box11986_9_gram30
private theorem box11986_9_gram26_checked : box11986_9_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram26_run box11986_9_gram26_left_eq box11986_9_gram26_right_eq box11986_9_gram27_checked box11986_9_gram30_checked

private def box11986_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_9_gram25_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_9_gram35_run0 : Option (Grid 12) := box11986_9_gram35_run0Rows.map Grid.ofRows
private theorem box11986_9_gram35_run0_eq : (box11986_9_gram25_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_9_gram35_run0 := by decide +kernel

private theorem box11986_9_gram35_run : box11986_9_gram25_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_9_gram35_run0 :=
  box11986_9_gram35_run0_eq

def box11986_9_gram35 : Tree 12 := .close 1 0x5130
private theorem box11986_9_gram35_checked : box11986_9_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_9_gram35_run (by decide +kernel)

def box11986_9_gram25 : Tree 12 := .split 2 0xa375a780 0 5 (138957876023300) box11986_9_gram26 box11986_9_gram35
private theorem box11986_9_gram25_checked : box11986_9_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box11986_9_gram25_run box11986_9_gram25_left_eq box11986_9_gram25_right_eq box11986_9_gram26_checked box11986_9_gram35_checked

def box11986_9_gram17 : Tree 12 := .split 0 0x0 0 10 (98041656476052) box11986_9_gram18 box11986_9_gram25
theorem box11986_9_gram17_checked : box11986_9_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_9_gram17_run box11986_9_gram17_left_eq box11986_9_gram17_right_eq box11986_9_gram18_checked box11986_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
