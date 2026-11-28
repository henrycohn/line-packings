module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.Bounds

/-! # Gram checks for row 11986 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_10_gram17_run : box11986_10_gram16_left.bind (run row11986Orientation.signs 0 0x0) = box11986_10_gram16_left :=
  run_from_zero row11986Orientation.signs 0 box11986_10_gram16_left

private def box11986_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_left 0 0 0 10 (98984110933831) false).map Grid.toRows)
private def box11986_10_gram17_left : Option (Grid 12) := box11986_10_gram17_leftRows.map Grid.ofRows
private theorem box11986_10_gram17_left_eq : splitChild? row11986Orientation.signs box11986_10_gram16_left 0 0 0 10 (98984110933831) false = box11986_10_gram17_left := by decide +kernel

private def box11986_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_left 0 0 0 10 (98984110933831) true).map Grid.toRows)
private def box11986_10_gram17_right : Option (Grid 12) := box11986_10_gram17_rightRows.map Grid.ofRows
private theorem box11986_10_gram17_right_eq : splitChild? row11986Orientation.signs box11986_10_gram16_left 0 0 0 10 (98984110933831) true = box11986_10_gram17_right := by decide +kernel

private def box11986_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310))).map Grid.toRows)
private def box11986_10_gram18_run0 : Option (Grid 12) := box11986_10_gram18_run0Rows.map Grid.ofRows
private theorem box11986_10_gram18_run0_eq : (box11986_10_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310)) = box11986_10_gram18_run0 := by decide +kernel

private theorem box11986_10_gram18_run : box11986_10_gram17_left.bind (run row11986Orientation.signs 7 0xa37591a490a440a1a780a130a310) = box11986_10_gram18_run0 :=
  box11986_10_gram18_run0_eq

private def box11986_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram18_run0 0 0 0 5 (137957681552585) false).map Grid.toRows)
private def box11986_10_gram18_left : Option (Grid 12) := box11986_10_gram18_leftRows.map Grid.ofRows
private theorem box11986_10_gram18_left_eq : splitChild? row11986Orientation.signs box11986_10_gram18_run0 0 0 0 5 (137957681552585) false = box11986_10_gram18_left := by decide +kernel

private def box11986_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram18_run0 0 0 0 5 (137957681552585) true).map Grid.toRows)
private def box11986_10_gram18_right : Option (Grid 12) := box11986_10_gram18_rightRows.map Grid.ofRows
private theorem box11986_10_gram18_right_eq : splitChild? row11986Orientation.signs box11986_10_gram18_run0 0 0 0 5 (137957681552585) true = box11986_10_gram18_right := by decide +kernel

private def box11986_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram18_left.bind (run row11986Orientation.signs 10 0x9172927121707285a253825332a0817082a0a250))).map Grid.toRows)
private def box11986_10_gram19_run0 : Option (Grid 12) := box11986_10_gram19_run0Rows.map Grid.ofRows
private theorem box11986_10_gram19_run0_eq : (box11986_10_gram18_left.bind (run row11986Orientation.signs 10 0x9172927121707285a253825332a0817082a0a250)) = box11986_10_gram19_run0 := by decide +kernel

private theorem box11986_10_gram19_run : box11986_10_gram18_left.bind (run row11986Orientation.signs 10 0x9172927121707285a253825332a0817082a0a250) = box11986_10_gram19_run0 :=
  box11986_10_gram19_run0_eq

private def box11986_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram19_run0 0 0 0 10 (80839516403674) false).map Grid.toRows)
private def box11986_10_gram19_left : Option (Grid 12) := box11986_10_gram19_leftRows.map Grid.ofRows
private theorem box11986_10_gram19_left_eq : splitChild? row11986Orientation.signs box11986_10_gram19_run0 0 0 0 10 (80839516403674) false = box11986_10_gram19_left := by decide +kernel

private def box11986_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram19_run0 0 0 0 10 (80839516403674) true).map Grid.toRows)
private def box11986_10_gram19_right : Option (Grid 12) := box11986_10_gram19_rightRows.map Grid.ofRows
private theorem box11986_10_gram19_right_eq : splitChild? row11986Orientation.signs box11986_10_gram19_run0 0 0 0 10 (80839516403674) true = box11986_10_gram19_right := by decide +kernel

private def box11986_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram19_left.bind (run row11986Orientation.signs 32 0xa052a2b7b296b962b980b270b296b072b96292719071b29691a4b980a980b270b0a880a3907292719071217070a57285a87591a47183a75382538153a94132a051a0a350a250a130))).map Grid.toRows)
private def box11986_10_gram20_run0 : Option (Grid 12) := box11986_10_gram20_run0Rows.map Grid.ofRows
private theorem box11986_10_gram20_run0_eq : (box11986_10_gram19_left.bind (run row11986Orientation.signs 32 0xa052a2b7b296b962b980b270b296b072b96292719071b29691a4b980a980b270b0a880a3907292719071217070a57285a87591a47183a75382538153a94132a051a0a350a250a130)) = box11986_10_gram20_run0 := by decide +kernel

private def box11986_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram20_run0.bind (run row11986Orientation.signs 4 0xa052a2b7b296b962))).map Grid.toRows)
private def box11986_10_gram20_run32 : Option (Grid 12) := box11986_10_gram20_run32Rows.map Grid.ofRows
private theorem box11986_10_gram20_run32_eq : (box11986_10_gram20_run0.bind (run row11986Orientation.signs 4 0xa052a2b7b296b962)) = box11986_10_gram20_run32 := by decide +kernel

private theorem box11986_10_gram20_run : box11986_10_gram19_left.bind (run row11986Orientation.signs 36 0xa052a2b7b296b962b980b270b296b072b96292719071b29691a4b980a980b270b0a880a3907292719071217070a57285a87591a47183a75382538153a94132a051a0a350a250a130) = box11986_10_gram20_run32 :=
  run_from_eq row11986Orientation.signs 32 4 0xa052a2b7b296b962b980b270b296b072b96292719071b29691a4b980a980b270b0a880a3907292719071217070a57285a87591a47183a75382538153a94132a051a0a350a250a130 box11986_10_gram20_run0_eq (box11986_10_gram20_run32_eq)

def box11986_10_gram20 : Tree 12 := .close 36 0xa052a2b7b296b962b980b270b296b072b96292719071b29691a4b980a980b270b0a880a3907292719071217070a57285a87591a47183a75382538153a94132a051a0a350a250a130
private theorem box11986_10_gram20_checked : box11986_10_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram20_run (by decide +kernel)

private def box11986_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram19_right.bind (run row11986Orientation.signs 24 0xb98090729052927195802170907195a8b0a870a57285a87591a47183a75382538153513240a1a94132a0a250a130a310))).map Grid.toRows)
private def box11986_10_gram21_run0 : Option (Grid 12) := box11986_10_gram21_run0Rows.map Grid.ofRows
private theorem box11986_10_gram21_run0_eq : (box11986_10_gram19_right.bind (run row11986Orientation.signs 24 0xb98090729052927195802170907195a8b0a870a57285a87591a47183a75382538153513240a1a94132a0a250a130a310)) = box11986_10_gram21_run0 := by decide +kernel

private theorem box11986_10_gram21_run : box11986_10_gram19_right.bind (run row11986Orientation.signs 24 0xb98090729052927195802170907195a8b0a870a57285a87591a47183a75382538153513240a1a94132a0a250a130a310) = box11986_10_gram21_run0 :=
  box11986_10_gram21_run0_eq

private def box11986_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram21_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box11986_10_gram21_left : Option (Grid 12) := box11986_10_gram21_leftRows.map Grid.ofRows
private theorem box11986_10_gram21_left_eq : splitChild? row11986Orientation.signs box11986_10_gram21_run0 0 0 0 5 (120692963312988) false = box11986_10_gram21_left := by decide +kernel

private def box11986_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram21_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box11986_10_gram21_right : Option (Grid 12) := box11986_10_gram21_rightRows.map Grid.ofRows
private theorem box11986_10_gram21_right_eq : splitChild? row11986Orientation.signs box11986_10_gram21_run0 0 0 0 5 (120692963312988) true = box11986_10_gram21_right := by decide +kernel

private def box11986_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram21_left.bind (run row11986Orientation.signs 32 0x42104098219792b691a4a194718391729072927184a042a0b980a980b27081702170a940b0a87285708591a47183825381538053405154a0a2503250a1505130))).map Grid.toRows)
private def box11986_10_gram22_run0 : Option (Grid 12) := box11986_10_gram22_run0Rows.map Grid.ofRows
private theorem box11986_10_gram22_run0_eq : (box11986_10_gram21_left.bind (run row11986Orientation.signs 32 0x42104098219792b691a4a194718391729072927184a042a0b980a980b27081702170a940b0a87285708591a47183825381538053405154a0a2503250a1505130)) = box11986_10_gram22_run0 := by decide +kernel

private theorem box11986_10_gram22_run : box11986_10_gram21_left.bind (run row11986Orientation.signs 32 0x42104098219792b691a4a194718391729072927184a042a0b980a980b27081702170a940b0a87285708591a47183825381538053405154a0a2503250a1505130) = box11986_10_gram22_run0 :=
  box11986_10_gram22_run0_eq

def box11986_10_gram22 : Tree 12 := .close 32 0x42104098219792b691a4a194718391729072927184a042a0b980a980b27081702170a940b0a87285708591a47183825381538053405154a0a2503250a1505130
private theorem box11986_10_gram22_checked : box11986_10_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram22_run (by decide +kernel)

private def box11986_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram21_right.bind (run row11986Orientation.signs 20 0x72baa2b7b296b9629271b980b2702170b0a8b29680a570a5a8757183a7538153705351a0a350a250))).map Grid.toRows)
private def box11986_10_gram23_run0 : Option (Grid 12) := box11986_10_gram23_run0Rows.map Grid.ofRows
private theorem box11986_10_gram23_run0_eq : (box11986_10_gram21_right.bind (run row11986Orientation.signs 20 0x72baa2b7b296b9629271b980b2702170b0a8b29680a570a5a8757183a7538153705351a0a350a250)) = box11986_10_gram23_run0 := by decide +kernel

private theorem box11986_10_gram23_run : box11986_10_gram21_right.bind (run row11986Orientation.signs 20 0x72baa2b7b296b9629271b980b2702170b0a8b29680a570a5a8757183a7538153705351a0a350a250) = box11986_10_gram23_run0 :=
  box11986_10_gram23_run0_eq

def box11986_10_gram23 : Tree 12 := .close 20 0x72baa2b7b296b9629271b980b2702170b0a8b29680a570a5a8757183a7538153705351a0a350a250
private theorem box11986_10_gram23_checked : box11986_10_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram23_run (by decide +kernel)

def box11986_10_gram21 : Tree 12 := .split 24 0xb98090729052927195802170907195a8b0a870a57285a87591a47183a75382538153513240a1a94132a0a250a130a310 0 5 (120692963312988) box11986_10_gram22 box11986_10_gram23
private theorem box11986_10_gram21_checked : box11986_10_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram21_run box11986_10_gram21_left_eq box11986_10_gram21_right_eq box11986_10_gram22_checked box11986_10_gram23_checked

def box11986_10_gram19 : Tree 12 := .split 10 0x9172927121707285a253825332a0817082a0a250 0 10 (80839516403674) box11986_10_gram20 box11986_10_gram21
private theorem box11986_10_gram19_checked : box11986_10_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram19_run box11986_10_gram19_left_eq box11986_10_gram19_right_eq box11986_10_gram20_checked box11986_10_gram21_checked

private def box11986_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram18_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_10_gram24_run0 : Option (Grid 12) := box11986_10_gram24_run0Rows.map Grid.ofRows
private theorem box11986_10_gram24_run0_eq : (box11986_10_gram18_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_10_gram24_run0 := by decide +kernel

private theorem box11986_10_gram24_run : box11986_10_gram18_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_10_gram24_run0 :=
  box11986_10_gram24_run0_eq

def box11986_10_gram24 : Tree 12 := .close 1 0x5130
private theorem box11986_10_gram24_checked : box11986_10_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram24_run (by decide +kernel)

def box11986_10_gram18 : Tree 12 := .split 7 0xa37591a490a440a1a780a130a310 0 5 (137957681552585) box11986_10_gram19 box11986_10_gram24
private theorem box11986_10_gram18_checked : box11986_10_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram18_run box11986_10_gram18_left_eq box11986_10_gram18_right_eq box11986_10_gram19_checked box11986_10_gram24_checked

private def box11986_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_10_gram25_run0 : Option (Grid 12) := box11986_10_gram25_run0Rows.map Grid.ofRows
private theorem box11986_10_gram25_run0_eq : (box11986_10_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_10_gram25_run0 := by decide +kernel

private theorem box11986_10_gram25_run : box11986_10_gram17_right.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_10_gram25_run0 :=
  box11986_10_gram25_run0_eq

private def box11986_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram25_run0 0 0 0 5 (137957681552585) false).map Grid.toRows)
private def box11986_10_gram25_left : Option (Grid 12) := box11986_10_gram25_leftRows.map Grid.ofRows
private theorem box11986_10_gram25_left_eq : splitChild? row11986Orientation.signs box11986_10_gram25_run0 0 0 0 5 (137957681552585) false = box11986_10_gram25_left := by decide +kernel

private def box11986_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram25_run0 0 0 0 5 (137957681552585) true).map Grid.toRows)
private def box11986_10_gram25_right : Option (Grid 12) := box11986_10_gram25_rightRows.map Grid.ofRows
private theorem box11986_10_gram25_right_eq : splitChild? row11986Orientation.signs box11986_10_gram25_run0 0 0 0 5 (137957681552585) true = box11986_10_gram25_right := by decide +kernel

private theorem box11986_10_gram26_run : box11986_10_gram25_left.bind (run row11986Orientation.signs 0 0x0) = box11986_10_gram25_left :=
  run_from_zero row11986Orientation.signs 0 box11986_10_gram25_left

private def box11986_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram25_left 0 0 0 10 (117128705463988) false).map Grid.toRows)
private def box11986_10_gram26_left : Option (Grid 12) := box11986_10_gram26_leftRows.map Grid.ofRows
private theorem box11986_10_gram26_left_eq : splitChild? row11986Orientation.signs box11986_10_gram25_left 0 0 0 10 (117128705463988) false = box11986_10_gram26_left := by decide +kernel

private def box11986_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram25_left 0 0 0 10 (117128705463988) true).map Grid.toRows)
private def box11986_10_gram26_right : Option (Grid 12) := box11986_10_gram26_rightRows.map Grid.ofRows
private theorem box11986_10_gram26_right_eq : splitChild? row11986Orientation.signs box11986_10_gram25_left 0 0 0 10 (117128705463988) true = box11986_10_gram26_right := by decide +kernel

private def box11986_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram26_left.bind (run row11986Orientation.signs 13 0x91a4a980907182a591a451a490a4917240a121a0a250a130a310))).map Grid.toRows)
private def box11986_10_gram27_run0 : Option (Grid 12) := box11986_10_gram27_run0Rows.map Grid.ofRows
private theorem box11986_10_gram27_run0_eq : (box11986_10_gram26_left.bind (run row11986Orientation.signs 13 0x91a4a980907182a591a451a490a4917240a121a0a250a130a310)) = box11986_10_gram27_run0 := by decide +kernel

private theorem box11986_10_gram27_run : box11986_10_gram26_left.bind (run row11986Orientation.signs 13 0x91a4a980907182a591a451a490a4917240a121a0a250a130a310) = box11986_10_gram27_run0 :=
  box11986_10_gram27_run0_eq

private def box11986_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram27_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box11986_10_gram27_left : Option (Grid 12) := box11986_10_gram27_leftRows.map Grid.ofRows
private theorem box11986_10_gram27_left_eq : splitChild? row11986Orientation.signs box11986_10_gram27_run0 0 0 0 5 (120692963312988) false = box11986_10_gram27_left := by decide +kernel

private def box11986_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram27_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box11986_10_gram27_right : Option (Grid 12) := box11986_10_gram27_rightRows.map Grid.ofRows
private theorem box11986_10_gram27_right_eq : splitChild? row11986Orientation.signs box11986_10_gram27_run0 0 0 0 5 (120692963312988) true = box11986_10_gram27_right := by decide +kernel

private def box11986_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram27_left.bind (run row11986Orientation.signs 32 0x219792b691a4a19471839172b980a9809780b870b27081702170a940b0a87053907292719071405154a072857085a87591a4a753825381537153805391724051a94154a032a051a021a0a350a250a1505130))).map Grid.toRows)
private def box11986_10_gram28_run0 : Option (Grid 12) := box11986_10_gram28_run0Rows.map Grid.ofRows
private theorem box11986_10_gram28_run0_eq : (box11986_10_gram27_left.bind (run row11986Orientation.signs 32 0x219792b691a4a19471839172b980a9809780b870b27081702170a940b0a87053907292719071405154a072857085a87591a4a753825381537153805391724051a94154a032a051a021a0a350a250a1505130)) = box11986_10_gram28_run0 := by decide +kernel

private def box11986_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram28_run0.bind (run row11986Orientation.signs 9 0x219792b691a4a19471839172b980a9809780))).map Grid.toRows)
private def box11986_10_gram28_run32 : Option (Grid 12) := box11986_10_gram28_run32Rows.map Grid.ofRows
private theorem box11986_10_gram28_run32_eq : (box11986_10_gram28_run0.bind (run row11986Orientation.signs 9 0x219792b691a4a19471839172b980a9809780)) = box11986_10_gram28_run32 := by decide +kernel

private theorem box11986_10_gram28_run : box11986_10_gram27_left.bind (run row11986Orientation.signs 41 0x219792b691a4a19471839172b980a9809780b870b27081702170a940b0a87053907292719071405154a072857085a87591a4a753825381537153805391724051a94154a032a051a021a0a350a250a1505130) = box11986_10_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 9 0x219792b691a4a19471839172b980a9809780b870b27081702170a940b0a87053907292719071405154a072857085a87591a4a753825381537153805391724051a94154a032a051a021a0a350a250a1505130 box11986_10_gram28_run0_eq (box11986_10_gram28_run32_eq)

def box11986_10_gram28 : Tree 12 := .close 41 0x219792b691a4a19471839172b980a9809780b870b27081702170a940b0a87053907292719071405154a072857085a87591a4a753825381537153805391724051a94154a032a051a021a0a350a250a1505130
private theorem box11986_10_gram28_checked : box11986_10_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram28_run (by decide +kernel)

private def box11986_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram27_right.bind (run row11986Orientation.signs 32 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b2969172907292719071b9702170728571838153917290729271907181702170b0a882a580a570a57285a875a753825370539172927132a051a021a0a350a2505130))).map Grid.toRows)
private def box11986_10_gram29_run0 : Option (Grid 12) := box11986_10_gram29_run0Rows.map Grid.ofRows
private theorem box11986_10_gram29_run0_eq : (box11986_10_gram27_right.bind (run row11986Orientation.signs 32 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b2969172907292719071b9702170728571838153917290729271907181702170b0a882a580a570a57285a875a753825370539172927132a051a021a0a350a2505130)) = box11986_10_gram29_run0 := by decide +kernel

private def box11986_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram29_run0.bind (run row11986Orientation.signs 28 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b296))).map Grid.toRows)
private def box11986_10_gram29_run32 : Option (Grid 12) := box11986_10_gram29_run32Rows.map Grid.ofRows
private theorem box11986_10_gram29_run32_eq : (box11986_10_gram29_run0.bind (run row11986Orientation.signs 28 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b296)) = box11986_10_gram29_run32 := by decide +kernel

private theorem box11986_10_gram29_run : box11986_10_gram27_right.bind (run row11986Orientation.signs 60 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b2969172907292719071b9702170728571838153917290729271907181702170b0a882a580a570a57285a875a753825370539172927132a051a021a0a350a2505130) = box11986_10_gram29_run32 :=
  run_from_eq row11986Orientation.signs 32 28 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b2969172907292719071b9702170728571838153917290729271907181702170b0a882a580a570a57285a875a753825370539172927132a051a021a0a350a2505130 box11986_10_gram29_run0_eq (box11986_10_gram29_run32_eq)

def box11986_10_gram29 : Tree 12 := .close 60 0xb052b580b870b270b520b0a870a8b8a7b29680a5a875a7b2b072b962b970b27092b6b296b072b9629271b970b270b296b0729071b970b2969172907292719071b9702170728571838153917290729271907181702170b0a882a580a570a57285a875a753825370539172927132a051a021a0a350a2505130
private theorem box11986_10_gram29_checked : box11986_10_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram29_run (by decide +kernel)

def box11986_10_gram27 : Tree 12 := .split 13 0x91a4a980907182a591a451a490a4917240a121a0a250a130a310 0 5 (120692963312988) box11986_10_gram28 box11986_10_gram29
private theorem box11986_10_gram27_checked : box11986_10_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram27_run box11986_10_gram27_left_eq box11986_10_gram27_right_eq box11986_10_gram28_checked box11986_10_gram29_checked

private def box11986_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram26_right.bind (run row11986Orientation.signs 2 0x40a1a130))).map Grid.toRows)
private def box11986_10_gram30_run0 : Option (Grid 12) := box11986_10_gram30_run0Rows.map Grid.ofRows
private theorem box11986_10_gram30_run0_eq : (box11986_10_gram26_right.bind (run row11986Orientation.signs 2 0x40a1a130)) = box11986_10_gram30_run0 := by decide +kernel

private theorem box11986_10_gram30_run : box11986_10_gram26_right.bind (run row11986Orientation.signs 2 0x40a1a130) = box11986_10_gram30_run0 :=
  box11986_10_gram30_run0_eq

private def box11986_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram30_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box11986_10_gram30_left : Option (Grid 12) := box11986_10_gram30_leftRows.map Grid.ofRows
private theorem box11986_10_gram30_left_eq : splitChild? row11986Orientation.signs box11986_10_gram30_run0 0 0 0 5 (120692963312988) false = box11986_10_gram30_left := by decide +kernel

private def box11986_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram30_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box11986_10_gram30_right : Option (Grid 12) := box11986_10_gram30_rightRows.map Grid.ofRows
private theorem box11986_10_gram30_right_eq : splitChild? row11986Orientation.signs box11986_10_gram30_run0 0 0 0 5 (120692963312988) true = box11986_10_gram30_right := by decide +kernel

private def box11986_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram30_left.bind (run row11986Orientation.signs 22 0xa54354a043a0a350a3405410a310431040a5405154a0a150513040a5518340a1a18081708130805354a051a0))).map Grid.toRows)
private def box11986_10_gram31_run0 : Option (Grid 12) := box11986_10_gram31_run0Rows.map Grid.ofRows
private theorem box11986_10_gram31_run0_eq : (box11986_10_gram30_left.bind (run row11986Orientation.signs 22 0xa54354a043a0a350a3405410a310431040a5405154a0a150513040a5518340a1a18081708130805354a051a0)) = box11986_10_gram31_run0 := by decide +kernel

private theorem box11986_10_gram31_run : box11986_10_gram30_left.bind (run row11986Orientation.signs 22 0xa54354a043a0a350a3405410a310431040a5405154a0a150513040a5518340a1a18081708130805354a051a0) = box11986_10_gram31_run0 :=
  box11986_10_gram31_run0_eq

def box11986_10_gram31 : Tree 12 := .close 22 0xa54354a043a0a350a3405410a310431040a5405154a0a150513040a5518340a1a18081708130805354a051a0
private theorem box11986_10_gram31_checked : box11986_10_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram31_run (by decide +kernel)

private def box11986_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram30_right.bind (run row11986Orientation.signs 6 0x81707053917221a0a2505130))).map Grid.toRows)
private def box11986_10_gram32_run0 : Option (Grid 12) := box11986_10_gram32_run0Rows.map Grid.ofRows
private theorem box11986_10_gram32_run0_eq : (box11986_10_gram30_right.bind (run row11986Orientation.signs 6 0x81707053917221a0a2505130)) = box11986_10_gram32_run0 := by decide +kernel

private theorem box11986_10_gram32_run : box11986_10_gram30_right.bind (run row11986Orientation.signs 6 0x81707053917221a0a2505130) = box11986_10_gram32_run0 :=
  box11986_10_gram32_run0_eq

private def box11986_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram32_run0 0 0 0 10 (126201002729066) false).map Grid.toRows)
private def box11986_10_gram32_left : Option (Grid 12) := box11986_10_gram32_leftRows.map Grid.ofRows
private theorem box11986_10_gram32_left_eq : splitChild? row11986Orientation.signs box11986_10_gram32_run0 0 0 0 10 (126201002729066) false = box11986_10_gram32_left := by decide +kernel

private def box11986_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram32_run0 0 0 0 10 (126201002729066) true).map Grid.toRows)
private def box11986_10_gram32_right : Option (Grid 12) := box11986_10_gram32_rightRows.map Grid.ofRows
private theorem box11986_10_gram32_right_eq : splitChild? row11986Orientation.signs box11986_10_gram32_run0 0 0 0 10 (126201002729066) true = box11986_10_gram32_right := by decide +kernel

private def box11986_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram32_left.bind (run row11986Orientation.signs 32 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172907292719071435154a082a04310b0a882a542a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a032a051a021a0a250a130a310))).map Grid.toRows)
private def box11986_10_gram33_run0 : Option (Grid 12) := box11986_10_gram33_run0Rows.map Grid.ofRows
private theorem box11986_10_gram33_run0_eq : (box11986_10_gram32_left.bind (run row11986Orientation.signs 32 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172907292719071435154a082a04310b0a882a542a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a032a051a021a0a250a130a310)) = box11986_10_gram33_run0 := by decide +kernel

private def box11986_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram33_run0.bind (run row11986Orientation.signs 32 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172))).map Grid.toRows)
private def box11986_10_gram33_run32 : Option (Grid 12) := box11986_10_gram33_run32Rows.map Grid.ofRows
private theorem box11986_10_gram33_run32_eq : (box11986_10_gram33_run0.bind (run row11986Orientation.signs 32 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172)) = box11986_10_gram33_run32 := by decide +kernel

private def box11986_10_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram33_run32.bind (run row11986Orientation.signs 26 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b9629271))).map Grid.toRows)
private def box11986_10_gram33_run64 : Option (Grid 12) := box11986_10_gram33_run64Rows.map Grid.ofRows
private theorem box11986_10_gram33_run64_eq : (box11986_10_gram33_run32.bind (run row11986Orientation.signs 26 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b9629271)) = box11986_10_gram33_run64 := by decide +kernel

private theorem box11986_10_gram33_run : box11986_10_gram32_left.bind (run row11986Orientation.signs 90 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172907292719071435154a082a04310b0a882a542a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a032a051a021a0a250a130a310) = box11986_10_gram33_run64 :=
  run_from_eq row11986Orientation.signs 32 58 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172907292719071435154a082a04310b0a882a542a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a032a051a021a0a250a130a310 box11986_10_gram33_run0_eq (run_from_eq row11986Orientation.signs 32 26 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172 box11986_10_gram33_run32_eq (box11986_10_gram33_run64_eq))

def box11986_10_gram33 : Tree 12 := .close 90 0x90747453907297414031432143a032a021a09780713074ba429774a580a570a540a5a285a875a375a1547453a7b2b296b96292719071435154a0b970b27091749172b072407174bab296b472b970b47040a57453b07290729271907174bab2967285749142a0b480b97074837183845381539172907292719071435154a082a04310b0a882a542a540a57285a87591a451a47183a753825381539172907240a19271a94154a082a032a051a021a0a250a130a310
private theorem box11986_10_gram33_checked : box11986_10_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram33_run (by decide +kernel)

private def box11986_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram32_right.bind (run row11986Orientation.signs 32 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a074ba9072b48040a572857483845392719071403184a07183a7538153435154a082a0a3104310b0a882a542a540a5a87591a451a4a75340a154a0a250a130a310))).map Grid.toRows)
private def box11986_10_gram34_run0 : Option (Grid 12) := box11986_10_gram34_run0Rows.map Grid.ofRows
private theorem box11986_10_gram34_run0_eq : (box11986_10_gram32_right.bind (run row11986Orientation.signs 32 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a074ba9072b48040a572857483845392719071403184a07183a7538153435154a082a0a3104310b0a882a542a540a5a87591a451a4a75340a154a0a250a130a310)) = box11986_10_gram34_run0 := by decide +kernel

private def box11986_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram34_run0.bind (run row11986Orientation.signs 32 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a0))).map Grid.toRows)
private def box11986_10_gram34_run32 : Option (Grid 12) := box11986_10_gram34_run32Rows.map Grid.ofRows
private theorem box11986_10_gram34_run32_eq : (box11986_10_gram34_run0.bind (run row11986Orientation.signs 32 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a0)) = box11986_10_gram34_run32 := by decide +kernel

private def box11986_10_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram34_run32.bind (run row11986Orientation.signs 29 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba))).map Grid.toRows)
private def box11986_10_gram34_run64 : Option (Grid 12) := box11986_10_gram34_run64Rows.map Grid.ofRows
private theorem box11986_10_gram34_run64_eq : (box11986_10_gram34_run32.bind (run row11986Orientation.signs 29 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba)) = box11986_10_gram34_run64 := by decide +kernel

private theorem box11986_10_gram34_run : box11986_10_gram32_right.bind (run row11986Orientation.signs 93 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a074ba9072b48040a572857483845392719071403184a07183a7538153435154a082a0a3104310b0a882a542a540a5a87591a451a4a75340a154a0a250a130a310) = box11986_10_gram34_run64 :=
  run_from_eq row11986Orientation.signs 32 61 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a074ba9072b48040a572857483845392719071403184a07183a7538153435154a082a0a3104310b0a882a542a540a5a87591a451a4a75340a154a0a250a130a310 box11986_10_gram34_run0_eq (run_from_eq row11986Orientation.signs 32 29 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a0 box11986_10_gram34_run32_eq (box11986_10_gram34_run64_eq))

private def box11986_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram34_run64 0 0 0 5 (129325322432786) false).map Grid.toRows)
private def box11986_10_gram34_left : Option (Grid 12) := box11986_10_gram34_leftRows.map Grid.ofRows
private theorem box11986_10_gram34_left_eq : splitChild? row11986Orientation.signs box11986_10_gram34_run64 0 0 0 5 (129325322432786) false = box11986_10_gram34_left := by decide +kernel

private def box11986_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram34_run64 0 0 0 5 (129325322432786) true).map Grid.toRows)
private def box11986_10_gram34_right : Option (Grid 12) := box11986_10_gram34_rightRows.map Grid.ofRows
private theorem box11986_10_gram34_right_eq : splitChild? row11986Orientation.signs box11986_10_gram34_run64 0 0 0 5 (129325322432786) true = box11986_10_gram34_right := by decide +kernel

private def box11986_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram34_left.bind (run row11986Orientation.signs 32 0x21b7b2967285b1a4a15471838153b472b962b271927142a051a021a0b970a14070a540a5b1a491745174a154718374538153b472407154a082a0a25051304310))).map Grid.toRows)
private def box11986_10_gram35_run0 : Option (Grid 12) := box11986_10_gram35_run0Rows.map Grid.ofRows
private theorem box11986_10_gram35_run0_eq : (box11986_10_gram34_left.bind (run row11986Orientation.signs 32 0x21b7b2967285b1a4a15471838153b472b962b271927142a051a021a0b970a14070a540a5b1a491745174a154718374538153b472407154a082a0a25051304310)) = box11986_10_gram35_run0 := by decide +kernel

private theorem box11986_10_gram35_run : box11986_10_gram34_left.bind (run row11986Orientation.signs 32 0x21b7b2967285b1a4a15471838153b472b962b271927142a051a021a0b970a14070a540a5b1a491745174a154718374538153b472407154a082a0a25051304310) = box11986_10_gram35_run0 :=
  box11986_10_gram35_run0_eq

def box11986_10_gram35 : Tree 12 := .close 32 0x21b7b2967285b1a4a15471838153b472b962b271927142a051a021a0b970a14070a540a5b1a491745174a154718374538153b472407154a082a0a25051304310
private theorem box11986_10_gram35_checked : box11986_10_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram35_run (by decide +kernel)

private def box11986_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram34_right.bind (run row11986Orientation.signs 32 0xb962b271927121a0b970b0a8b2967285a875b1a491749074a1547183a75374538253815380537053b4729172907292714071435154a042a021a0b970a350a2503250a1505130))).map Grid.toRows)
private def box11986_10_gram36_run0 : Option (Grid 12) := box11986_10_gram36_run0Rows.map Grid.ofRows
private theorem box11986_10_gram36_run0_eq : (box11986_10_gram34_right.bind (run row11986Orientation.signs 32 0xb962b271927121a0b970b0a8b2967285a875b1a491749074a1547183a75374538253815380537053b4729172907292714071435154a042a021a0b970a350a2503250a1505130)) = box11986_10_gram36_run0 := by decide +kernel

private def box11986_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram36_run0.bind (run row11986Orientation.signs 3 0xb962b2719271))).map Grid.toRows)
private def box11986_10_gram36_run32 : Option (Grid 12) := box11986_10_gram36_run32Rows.map Grid.ofRows
private theorem box11986_10_gram36_run32_eq : (box11986_10_gram36_run0.bind (run row11986Orientation.signs 3 0xb962b2719271)) = box11986_10_gram36_run32 := by decide +kernel

private theorem box11986_10_gram36_run : box11986_10_gram34_right.bind (run row11986Orientation.signs 35 0xb962b271927121a0b970b0a8b2967285a875b1a491749074a1547183a75374538253815380537053b4729172907292714071435154a042a021a0b970a350a2503250a1505130) = box11986_10_gram36_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0xb962b271927121a0b970b0a8b2967285a875b1a491749074a1547183a75374538253815380537053b4729172907292714071435154a042a021a0b970a350a2503250a1505130 box11986_10_gram36_run0_eq (box11986_10_gram36_run32_eq)

def box11986_10_gram36 : Tree 12 := .close 35 0xb962b271927121a0b970b0a8b2967285a875b1a491749074a1547183a75374538253815380537053b4729172907292714071435154a042a021a0b970a350a2503250a1505130
private theorem box11986_10_gram36_checked : box11986_10_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram36_run (by decide +kernel)

def box11986_10_gram34 : Tree 12 := .split 93 0x74bab0a84297b29640a551747183a753745381539071407154a0a310431074ba91745174a1547183a753815351747453407154a0a310431074ba40a5a875a154a753b472917290729271407154a042a021a0a31074ba40a5a154745354a0b480748040a584534071435154a074bab296b480b9709071407184a074ba9072b48040a572857483845392719071403184a07183a7538153435154a082a0a3104310b0a882a542a540a5a87591a451a4a75340a154a0a250a130a310 0 5 (129325322432786) box11986_10_gram35 box11986_10_gram36
private theorem box11986_10_gram34_checked : box11986_10_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram34_run box11986_10_gram34_left_eq box11986_10_gram34_right_eq box11986_10_gram35_checked box11986_10_gram36_checked

def box11986_10_gram32 : Tree 12 := .split 6 0x81707053917221a0a2505130 0 10 (126201002729066) box11986_10_gram33 box11986_10_gram34
private theorem box11986_10_gram32_checked : box11986_10_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram32_run box11986_10_gram32_left_eq box11986_10_gram32_right_eq box11986_10_gram33_checked box11986_10_gram34_checked

def box11986_10_gram30 : Tree 12 := .split 2 0x40a1a130 0 5 (120692963312988) box11986_10_gram31 box11986_10_gram32
private theorem box11986_10_gram30_checked : box11986_10_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram30_run box11986_10_gram30_left_eq box11986_10_gram30_right_eq box11986_10_gram31_checked box11986_10_gram32_checked

def box11986_10_gram26 : Tree 12 := .split 0 0x0 0 10 (117128705463988) box11986_10_gram27 box11986_10_gram30
private theorem box11986_10_gram26_checked : box11986_10_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram26_run box11986_10_gram26_left_eq box11986_10_gram26_right_eq box11986_10_gram27_checked box11986_10_gram30_checked

private def box11986_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram25_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_10_gram37_run0 : Option (Grid 12) := box11986_10_gram37_run0Rows.map Grid.ofRows
private theorem box11986_10_gram37_run0_eq : (box11986_10_gram25_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_10_gram37_run0 := by decide +kernel

private theorem box11986_10_gram37_run : box11986_10_gram25_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_10_gram37_run0 :=
  box11986_10_gram37_run0_eq

def box11986_10_gram37 : Tree 12 := .close 1 0x5130
private theorem box11986_10_gram37_checked : box11986_10_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram37_run (by decide +kernel)

def box11986_10_gram25 : Tree 12 := .split 2 0xa375a780 0 5 (137957681552585) box11986_10_gram26 box11986_10_gram37
private theorem box11986_10_gram25_checked : box11986_10_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram25_run box11986_10_gram25_left_eq box11986_10_gram25_right_eq box11986_10_gram26_checked box11986_10_gram37_checked

def box11986_10_gram17 : Tree 12 := .split 0 0x0 0 10 (98984110933831) box11986_10_gram18 box11986_10_gram25
theorem box11986_10_gram17_checked : box11986_10_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram17_run box11986_10_gram17_left_eq box11986_10_gram17_right_eq box11986_10_gram18_checked box11986_10_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
