module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box08.Bounds

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_8_gram19_run : box11986_8_gram18_left.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram18_left :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram18_left

private def box11986_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_left 0 0 0 10 (97109846193425) false).map Grid.toRows)
private def box11986_8_gram19_left : Option (Grid 12) := box11986_8_gram19_leftRows.map Grid.ofRows
private theorem box11986_8_gram19_left_eq : splitChild? row11986Orientation.signs box11986_8_gram18_left 0 0 0 10 (97109846193425) false = box11986_8_gram19_left := by decide +kernel

private def box11986_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_left 0 0 0 10 (97109846193425) true).map Grid.toRows)
private def box11986_8_gram19_right : Option (Grid 12) := box11986_8_gram19_rightRows.map Grid.ofRows
private theorem box11986_8_gram19_right_eq : splitChild? row11986Orientation.signs box11986_8_gram18_left 0 0 0 10 (97109846193425) true = box11986_8_gram19_right := by decide +kernel

private def box11986_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram19_left.bind (run row11986Orientation.signs 5 0xa37591a4a780a130a310))).map Grid.toRows)
private def box11986_8_gram20_run0 : Option (Grid 12) := box11986_8_gram20_run0Rows.map Grid.ofRows
private theorem box11986_8_gram20_run0_eq : (box11986_8_gram19_left.bind (run row11986Orientation.signs 5 0xa37591a4a780a130a310)) = box11986_8_gram20_run0 := by decide +kernel

private theorem box11986_8_gram20_run : box11986_8_gram19_left.bind (run row11986Orientation.signs 5 0xa37591a4a780a130a310) = box11986_8_gram20_run0 :=
  box11986_8_gram20_run0_eq

private def box11986_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram20_run0 0 0 0 5 (139948943295066) false).map Grid.toRows)
private def box11986_8_gram20_left : Option (Grid 12) := box11986_8_gram20_leftRows.map Grid.ofRows
private theorem box11986_8_gram20_left_eq : splitChild? row11986Orientation.signs box11986_8_gram20_run0 0 0 0 5 (139948943295066) false = box11986_8_gram20_left := by decide +kernel

private def box11986_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram20_run0 0 0 0 5 (139948943295066) true).map Grid.toRows)
private def box11986_8_gram20_right : Option (Grid 12) := box11986_8_gram20_rightRows.map Grid.ofRows
private theorem box11986_8_gram20_right_eq : splitChild? row11986Orientation.signs box11986_8_gram20_run0 0 0 0 5 (139948943295066) true = box11986_8_gram20_right := by decide +kernel

private def box11986_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram20_left.bind (run row11986Orientation.signs 7 0x917221707285825382a032a0a250))).map Grid.toRows)
private def box11986_8_gram21_run0 : Option (Grid 12) := box11986_8_gram21_run0Rows.map Grid.ofRows
private theorem box11986_8_gram21_run0_eq : (box11986_8_gram20_left.bind (run row11986Orientation.signs 7 0x917221707285825382a032a0a250)) = box11986_8_gram21_run0 := by decide +kernel

private theorem box11986_8_gram21_run : box11986_8_gram20_left.bind (run row11986Orientation.signs 7 0x917221707285825382a032a0a250) = box11986_8_gram21_run0 :=
  box11986_8_gram21_run0_eq

private def box11986_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram21_run0 0 0 0 10 (78776019508844) false).map Grid.toRows)
private def box11986_8_gram21_left : Option (Grid 12) := box11986_8_gram21_leftRows.map Grid.ofRows
private theorem box11986_8_gram21_left_eq : splitChild? row11986Orientation.signs box11986_8_gram21_run0 0 0 0 10 (78776019508844) false = box11986_8_gram21_left := by decide +kernel

private def box11986_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram21_run0 0 0 0 10 (78776019508844) true).map Grid.toRows)
private def box11986_8_gram21_right : Option (Grid 12) := box11986_8_gram21_rightRows.map Grid.ofRows
private theorem box11986_8_gram21_right_eq : splitChild? row11986Orientation.signs box11986_8_gram21_run0 0 0 0 10 (78776019508844) true = box11986_8_gram21_right := by decide +kernel

private def box11986_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram21_left.bind (run row11986Orientation.signs 26 0xa210219791a4a194a2539172713232a0a980217080a390729271907170a57285a87591a4a753a2538253a94132a0a350a250a130))).map Grid.toRows)
private def box11986_8_gram22_run0 : Option (Grid 12) := box11986_8_gram22_run0Rows.map Grid.ofRows
private theorem box11986_8_gram22_run0_eq : (box11986_8_gram21_left.bind (run row11986Orientation.signs 26 0xa210219791a4a194a2539172713232a0a980217080a390729271907170a57285a87591a4a753a2538253a94132a0a350a250a130)) = box11986_8_gram22_run0 := by decide +kernel

private theorem box11986_8_gram22_run : box11986_8_gram21_left.bind (run row11986Orientation.signs 26 0xa210219791a4a194a2539172713232a0a980217080a390729271907170a57285a87591a4a753a2538253a94132a0a350a250a130) = box11986_8_gram22_run0 :=
  box11986_8_gram22_run0_eq

def box11986_8_gram22 : Tree 12 := .close 26 0xa210219791a4a194a2539172713232a0a980217080a390729271907170a57285a87591a4a753a2538253a94132a0a350a250a130
private theorem box11986_8_gram22_checked : box11986_8_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram22_run (by decide +kernel)

private def box11986_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram21_right.bind (run row11986Orientation.signs 32 0xb0724031b296b980b072b296b980b072b296b9809072927190717285718382538153917290725132927180a332a02170b0a870a57285a87591a480a3a753a2538253a94132a0a250a130a310))).map Grid.toRows)
private def box11986_8_gram23_run0 : Option (Grid 12) := box11986_8_gram23_run0Rows.map Grid.ofRows
private theorem box11986_8_gram23_run0_eq : (box11986_8_gram21_right.bind (run row11986Orientation.signs 32 0xb0724031b296b980b072b296b980b072b296b9809072927190717285718382538153917290725132927180a332a02170b0a870a57285a87591a480a3a753a2538253a94132a0a250a130a310)) = box11986_8_gram23_run0 := by decide +kernel

private def box11986_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram23_run0.bind (run row11986Orientation.signs 6 0xb0724031b296b980b072b296))).map Grid.toRows)
private def box11986_8_gram23_run32 : Option (Grid 12) := box11986_8_gram23_run32Rows.map Grid.ofRows
private theorem box11986_8_gram23_run32_eq : (box11986_8_gram23_run0.bind (run row11986Orientation.signs 6 0xb0724031b296b980b072b296)) = box11986_8_gram23_run32 := by decide +kernel

private theorem box11986_8_gram23_run : box11986_8_gram21_right.bind (run row11986Orientation.signs 38 0xb0724031b296b980b072b296b980b072b296b9809072927190717285718382538153917290725132927180a332a02170b0a870a57285a87591a480a3a753a2538253a94132a0a250a130a310) = box11986_8_gram23_run32 :=
  run_from_eq row11986Orientation.signs 32 6 0xb0724031b296b980b072b296b980b072b296b9809072927190717285718382538153917290725132927180a332a02170b0a870a57285a87591a480a3a753a2538253a94132a0a250a130a310 box11986_8_gram23_run0_eq (box11986_8_gram23_run32_eq)

private def box11986_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram23_run32 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box11986_8_gram23_left : Option (Grid 12) := box11986_8_gram23_leftRows.map Grid.ofRows
private theorem box11986_8_gram23_left_eq : splitChild? row11986Orientation.signs box11986_8_gram23_run32 0 0 0 5 (121874990520226) false = box11986_8_gram23_left := by decide +kernel

private def box11986_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram23_run32 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box11986_8_gram23_right : Option (Grid 12) := box11986_8_gram23_rightRows.map Grid.ofRows
private theorem box11986_8_gram23_right_eq : splitChild? row11986Orientation.signs box11986_8_gram23_run32 0 0 0 5 (121874990520226) true = box11986_8_gram23_right := by decide +kernel

private def box11986_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram23_left.bind (run row11986Orientation.signs 16 0xa09490849072405184a054a08490a980a940728582538053405154a032505130))).map Grid.toRows)
private def box11986_8_gram24_run0 : Option (Grid 12) := box11986_8_gram24_run0Rows.map Grid.ofRows
private theorem box11986_8_gram24_run0_eq : (box11986_8_gram23_left.bind (run row11986Orientation.signs 16 0xa09490849072405184a054a08490a980a940728582538053405154a032505130)) = box11986_8_gram24_run0 := by decide +kernel

private theorem box11986_8_gram24_run : box11986_8_gram23_left.bind (run row11986Orientation.signs 16 0xa09490849072405184a054a08490a980a940728582538053405154a032505130) = box11986_8_gram24_run0 :=
  box11986_8_gram24_run0_eq

def box11986_8_gram24 : Tree 12 := .close 16 0xa09490849072405184a054a08490a980a940728582538053405154a032505130
private theorem box11986_8_gram24_checked : box11986_8_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram24_run (by decide +kernel)

private def box11986_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram23_right.bind (run row11986Orientation.signs 20 0x7210219792b6b2857285b5a37183825381537053b3729172927132a051a0b980a350a25021505130))).map Grid.toRows)
private def box11986_8_gram25_run0 : Option (Grid 12) := box11986_8_gram25_run0Rows.map Grid.ofRows
private theorem box11986_8_gram25_run0_eq : (box11986_8_gram23_right.bind (run row11986Orientation.signs 20 0x7210219792b6b2857285b5a37183825381537053b3729172927132a051a0b980a350a25021505130)) = box11986_8_gram25_run0 := by decide +kernel

private theorem box11986_8_gram25_run : box11986_8_gram23_right.bind (run row11986Orientation.signs 20 0x7210219792b6b2857285b5a37183825381537053b3729172927132a051a0b980a350a25021505130) = box11986_8_gram25_run0 :=
  box11986_8_gram25_run0_eq

def box11986_8_gram25 : Tree 12 := .close 20 0x7210219792b6b2857285b5a37183825381537053b3729172927132a051a0b980a350a25021505130
private theorem box11986_8_gram25_checked : box11986_8_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram25_run (by decide +kernel)

def box11986_8_gram23 : Tree 12 := .split 38 0xb0724031b296b980b072b296b980b072b296b9809072927190717285718382538153917290725132927180a332a02170b0a870a57285a87591a480a3a753a2538253a94132a0a250a130a310 0 5 (121874990520226) box11986_8_gram24 box11986_8_gram25
private theorem box11986_8_gram23_checked : box11986_8_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram23_run box11986_8_gram23_left_eq box11986_8_gram23_right_eq box11986_8_gram24_checked box11986_8_gram25_checked

def box11986_8_gram21 : Tree 12 := .split 7 0x917221707285825382a032a0a250 0 10 (78776019508844) box11986_8_gram22 box11986_8_gram23
private theorem box11986_8_gram21_checked : box11986_8_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram21_run box11986_8_gram21_left_eq box11986_8_gram21_right_eq box11986_8_gram22_checked box11986_8_gram23_checked

private def box11986_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram20_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_8_gram26_run0 : Option (Grid 12) := box11986_8_gram26_run0Rows.map Grid.ofRows
private theorem box11986_8_gram26_run0_eq : (box11986_8_gram20_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_8_gram26_run0 := by decide +kernel

private theorem box11986_8_gram26_run : box11986_8_gram20_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_8_gram26_run0 :=
  box11986_8_gram26_run0_eq

def box11986_8_gram26 : Tree 12 := .close 1 0x5130
private theorem box11986_8_gram26_checked : box11986_8_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram26_run (by decide +kernel)

def box11986_8_gram20 : Tree 12 := .split 5 0xa37591a4a780a130a310 0 5 (139948943295066) box11986_8_gram21 box11986_8_gram26
private theorem box11986_8_gram20_checked : box11986_8_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram20_run box11986_8_gram20_left_eq box11986_8_gram20_right_eq box11986_8_gram21_checked box11986_8_gram26_checked

private def box11986_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram19_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310))).map Grid.toRows)
private def box11986_8_gram27_run0 : Option (Grid 12) := box11986_8_gram27_run0Rows.map Grid.ofRows
private theorem box11986_8_gram27_run0_eq : (box11986_8_gram19_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310)) = box11986_8_gram27_run0 := by decide +kernel

private theorem box11986_8_gram27_run : box11986_8_gram19_right.bind (run row11986Orientation.signs 4 0xa375a780a130a310) = box11986_8_gram27_run0 :=
  box11986_8_gram27_run0_eq

private def box11986_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram27_run0 0 0 0 5 (139948943295066) false).map Grid.toRows)
private def box11986_8_gram27_left : Option (Grid 12) := box11986_8_gram27_leftRows.map Grid.ofRows
private theorem box11986_8_gram27_left_eq : splitChild? row11986Orientation.signs box11986_8_gram27_run0 0 0 0 5 (139948943295066) false = box11986_8_gram27_left := by decide +kernel

private def box11986_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram27_run0 0 0 0 5 (139948943295066) true).map Grid.toRows)
private def box11986_8_gram27_right : Option (Grid 12) := box11986_8_gram27_rightRows.map Grid.ofRows
private theorem box11986_8_gram27_right_eq : splitChild? row11986Orientation.signs box11986_8_gram27_run0 0 0 0 5 (139948943295066) true = box11986_8_gram27_right := by decide +kernel

private theorem box11986_8_gram28_run : box11986_8_gram27_left.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram27_left :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram27_left

private def box11986_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram27_left 0 0 0 10 (115443672878005) false).map Grid.toRows)
private def box11986_8_gram28_left : Option (Grid 12) := box11986_8_gram28_leftRows.map Grid.ofRows
private theorem box11986_8_gram28_left_eq : splitChild? row11986Orientation.signs box11986_8_gram27_left 0 0 0 10 (115443672878005) false = box11986_8_gram28_left := by decide +kernel

private def box11986_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram27_left 0 0 0 10 (115443672878005) true).map Grid.toRows)
private def box11986_8_gram28_right : Option (Grid 12) := box11986_8_gram28_rightRows.map Grid.ofRows
private theorem box11986_8_gram28_right_eq : splitChild? row11986Orientation.signs box11986_8_gram27_left 0 0 0 10 (115443672878005) true = box11986_8_gram28_right := by decide +kernel

private def box11986_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram28_left.bind (run row11986Orientation.signs 24 0x72858253907132a091a4a2538153a94132a095a8a87591a451a490a4a753a253917240a182a032a021a0a250a130a310))).map Grid.toRows)
private def box11986_8_gram29_run0 : Option (Grid 12) := box11986_8_gram29_run0Rows.map Grid.ofRows
private theorem box11986_8_gram29_run0_eq : (box11986_8_gram28_left.bind (run row11986Orientation.signs 24 0x72858253907132a091a4a2538153a94132a095a8a87591a451a490a4a753a253917240a182a032a021a0a250a130a310)) = box11986_8_gram29_run0 := by decide +kernel

private theorem box11986_8_gram29_run : box11986_8_gram28_left.bind (run row11986Orientation.signs 24 0x72858253907132a091a4a2538153a94132a095a8a87591a451a490a4a753a253917240a182a032a021a0a250a130a310) = box11986_8_gram29_run0 :=
  box11986_8_gram29_run0_eq

private def box11986_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram29_run0 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box11986_8_gram29_left : Option (Grid 12) := box11986_8_gram29_leftRows.map Grid.ofRows
private theorem box11986_8_gram29_left_eq : splitChild? row11986Orientation.signs box11986_8_gram29_run0 0 0 0 5 (121874990520226) false = box11986_8_gram29_left := by decide +kernel

private def box11986_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram29_run0 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box11986_8_gram29_right : Option (Grid 12) := box11986_8_gram29_rightRows.map Grid.ofRows
private theorem box11986_8_gram29_right_eq : splitChild? row11986Orientation.signs box11986_8_gram29_run0 0 0 0 5 (121874990520226) true = box11986_8_gram29_right := by decide +kernel

private def box11986_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram29_left.bind (run row11986Orientation.signs 27 0xa1949172927121a0a980a1307285a87591a47183a753a253825381538053907290529271a94151a021a09580a350a2503250a1505130))).map Grid.toRows)
private def box11986_8_gram30_run0 : Option (Grid 12) := box11986_8_gram30_run0Rows.map Grid.ofRows
private theorem box11986_8_gram30_run0_eq : (box11986_8_gram29_left.bind (run row11986Orientation.signs 27 0xa1949172927121a0a980a1307285a87591a47183a753a253825381538053907290529271a94151a021a09580a350a2503250a1505130)) = box11986_8_gram30_run0 := by decide +kernel

private theorem box11986_8_gram30_run : box11986_8_gram29_left.bind (run row11986Orientation.signs 27 0xa1949172927121a0a980a1307285a87591a47183a753a253825381538053907290529271a94151a021a09580a350a2503250a1505130) = box11986_8_gram30_run0 :=
  box11986_8_gram30_run0_eq

def box11986_8_gram30 : Tree 12 := .close 27 0xa1949172927121a0a980a1307285a87591a47183a753a253825381538053907290529271a94151a021a09580a350a2503250a1505130
private theorem box11986_8_gram30_checked : box11986_8_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram30_run (by decide +kernel)

private def box11986_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram29_right.bind (run row11986Orientation.signs 32 0xa7b2b296b9629271b970b2702170b296728571839172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250))).map Grid.toRows)
private def box11986_8_gram31_run0 : Option (Grid 12) := box11986_8_gram31_run0Rows.map Grid.ofRows
private theorem box11986_8_gram31_run0_eq : (box11986_8_gram29_right.bind (run row11986Orientation.signs 32 0xa7b2b296b9629271b970b2702170b296728571839172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250)) = box11986_8_gram31_run0 := by decide +kernel

private def box11986_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram31_run0.bind (run row11986Orientation.signs 3 0xa7b2b296b962))).map Grid.toRows)
private def box11986_8_gram31_run32 : Option (Grid 12) := box11986_8_gram31_run32Rows.map Grid.ofRows
private theorem box11986_8_gram31_run32_eq : (box11986_8_gram31_run0.bind (run row11986Orientation.signs 3 0xa7b2b296b962)) = box11986_8_gram31_run32 := by decide +kernel

private theorem box11986_8_gram31_run : box11986_8_gram29_right.bind (run row11986Orientation.signs 35 0xa7b2b296b9629271b970b2702170b296728571839172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250) = box11986_8_gram31_run32 :=
  run_from_eq row11986Orientation.signs 32 3 0xa7b2b296b9629271b970b2702170b296728571839172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250 box11986_8_gram31_run0_eq (box11986_8_gram31_run32_eq)

def box11986_8_gram31 : Tree 12 := .close 35 0xa7b2b296b9629271b970b2702170b296728571839172907292719071b97081702170b0a882a580a570a57285a875a75382537053917290729052927132a021a09580a350a250
private theorem box11986_8_gram31_checked : box11986_8_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram31_run (by decide +kernel)

def box11986_8_gram29 : Tree 12 := .split 24 0x72858253907132a091a4a2538153a94132a095a8a87591a451a490a4a753a253917240a182a032a021a0a250a130a310 0 5 (121874990520226) box11986_8_gram30 box11986_8_gram31
private theorem box11986_8_gram29_checked : box11986_8_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram29_run box11986_8_gram29_left_eq box11986_8_gram29_right_eq box11986_8_gram30_checked box11986_8_gram31_checked

private def box11986_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram28_right.bind (run row11986Orientation.signs 10 0xb1304310b0a8a87591a451a4a75340a1a130a310))).map Grid.toRows)
private def box11986_8_gram32_run0 : Option (Grid 12) := box11986_8_gram32_run0Rows.map Grid.ofRows
private theorem box11986_8_gram32_run0_eq : (box11986_8_gram28_right.bind (run row11986Orientation.signs 10 0xb1304310b0a8a87591a451a4a75340a1a130a310)) = box11986_8_gram32_run0 := by decide +kernel

private theorem box11986_8_gram32_run : box11986_8_gram28_right.bind (run row11986Orientation.signs 10 0xb1304310b0a8a87591a451a4a75340a1a130a310) = box11986_8_gram32_run0 :=
  box11986_8_gram32_run0_eq

private def box11986_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram32_run0 0 0 0 5 (121874990520226) false).map Grid.toRows)
private def box11986_8_gram32_left : Option (Grid 12) := box11986_8_gram32_leftRows.map Grid.ofRows
private theorem box11986_8_gram32_left_eq : splitChild? row11986Orientation.signs box11986_8_gram32_run0 0 0 0 5 (121874990520226) false = box11986_8_gram32_left := by decide +kernel

private def box11986_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram32_run0 0 0 0 5 (121874990520226) true).map Grid.toRows)
private def box11986_8_gram32_right : Option (Grid 12) := box11986_8_gram32_rightRows.map Grid.ofRows
private theorem box11986_8_gram32_right_eq : splitChild? row11986Orientation.signs box11986_8_gram32_run0 0 0 0 5 (121874990520226) true = box11986_8_gram32_right := by decide +kernel

private def box11986_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram32_left.bind (run row11986Orientation.signs 8 0x541040a554a3435154a051a0a3505130))).map Grid.toRows)
private def box11986_8_gram33_run0 : Option (Grid 12) := box11986_8_gram33_run0Rows.map Grid.ofRows
private theorem box11986_8_gram33_run0_eq : (box11986_8_gram32_left.bind (run row11986Orientation.signs 8 0x541040a554a3435154a051a0a3505130)) = box11986_8_gram33_run0 := by decide +kernel

private theorem box11986_8_gram33_run : box11986_8_gram32_left.bind (run row11986Orientation.signs 8 0x541040a554a3435154a051a0a3505130) = box11986_8_gram33_run0 :=
  box11986_8_gram33_run0_eq

def box11986_8_gram33 : Tree 12 := .close 8 0x541040a554a3435154a051a0a3505130
private theorem box11986_8_gram33_checked : box11986_8_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram33_run (by decide +kernel)

private def box11986_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram32_right.bind (run row11986Orientation.signs 32 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729071b970b2969172b07290729271b970b2969072b97021707285718382538153907292719071817082a532a5705391729052927121a0a250))).map Grid.toRows)
private def box11986_8_gram34_run0 : Option (Grid 12) := box11986_8_gram34_run0Rows.map Grid.ofRows
private theorem box11986_8_gram34_run0_eq : (box11986_8_gram32_right.bind (run row11986Orientation.signs 32 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729071b970b2969172b07290729271b970b2969072b97021707285718382538153907292719071817082a532a5705391729052927121a0a250)) = box11986_8_gram34_run0 := by decide +kernel

private def box11986_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram34_run0.bind (run row11986Orientation.signs 19 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296))).map Grid.toRows)
private def box11986_8_gram34_run32 : Option (Grid 12) := box11986_8_gram34_run32Rows.map Grid.ofRows
private theorem box11986_8_gram34_run32_eq : (box11986_8_gram34_run0.bind (run row11986Orientation.signs 19 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296)) = box11986_8_gram34_run32 := by decide +kernel

private theorem box11986_8_gram34_run : box11986_8_gram32_right.bind (run row11986Orientation.signs 51 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729071b970b2969172b07290729271b970b2969072b97021707285718382538153907292719071817082a532a5705391729052927121a0a250) = box11986_8_gram34_run32 :=
  run_from_eq row11986Orientation.signs 32 19 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729071b970b2969172b07290729271b970b2969072b97021707285718382538153907292719071817082a532a5705391729052927121a0a250 box11986_8_gram34_run0_eq (box11986_8_gram34_run32_eq)

private def box11986_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram34_run32 0 0 0 10 (124610586220295) false).map Grid.toRows)
private def box11986_8_gram34_left : Option (Grid 12) := box11986_8_gram34_leftRows.map Grid.ofRows
private theorem box11986_8_gram34_left_eq : splitChild? row11986Orientation.signs box11986_8_gram34_run32 0 0 0 10 (124610586220295) false = box11986_8_gram34_left := by decide +kernel

private def box11986_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram34_run32 0 0 0 10 (124610586220295) true).map Grid.toRows)
private def box11986_8_gram34_right : Option (Grid 12) := box11986_8_gram34_rightRows.map Grid.ofRows
private theorem box11986_8_gram34_right_eq : splitChild? row11986Orientation.signs box11986_8_gram34_run32 0 0 0 10 (124610586220295) true = box11986_8_gram34_right := by decide +kernel

private def box11986_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram34_left.bind (run row11986Orientation.signs 23 0x72baa2b7b2967285a7b2b9629271b270b0a882a570a57285a87591a4a7538253a94182a032a021a0a250a130a310))).map Grid.toRows)
private def box11986_8_gram35_run0 : Option (Grid 12) := box11986_8_gram35_run0Rows.map Grid.ofRows
private theorem box11986_8_gram35_run0_eq : (box11986_8_gram34_left.bind (run row11986Orientation.signs 23 0x72baa2b7b2967285a7b2b9629271b270b0a882a570a57285a87591a4a7538253a94182a032a021a0a250a130a310)) = box11986_8_gram35_run0 := by decide +kernel

private theorem box11986_8_gram35_run : box11986_8_gram34_left.bind (run row11986Orientation.signs 23 0x72baa2b7b2967285a7b2b9629271b270b0a882a570a57285a87591a4a7538253a94182a032a021a0a250a130a310) = box11986_8_gram35_run0 :=
  box11986_8_gram35_run0_eq

def box11986_8_gram35 : Tree 12 := .close 23 0x72baa2b7b2967285a7b2b9629271b270b0a882a570a57285a87591a4a7538253a94182a032a021a0a250a130a310
private theorem box11986_8_gram35_checked : box11986_8_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box11986_8_gram35_run (by decide +kernel)

private def box11986_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram34_right.bind (run row11986Orientation.signs 32 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520a3104310b3a8b0a8b5a7b29682a542a540a57285a87591a451a4a1947183a75381539172b072907240a19271a94154a082a032a051a021a0b970a250a130a310))).map Grid.toRows)
private def box11986_8_gram36_run0 : Option (Grid 12) := box11986_8_gram36_run0Rows.map Grid.ofRows
private theorem box11986_8_gram36_run0_eq : (box11986_8_gram34_right.bind (run row11986Orientation.signs 32 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520a3104310b3a8b0a8b5a7b29682a542a540a57285a87591a451a4a1947183a75381539172b072907240a19271a94154a082a032a051a021a0b970a250a130a310)) = box11986_8_gram36_run0 := by decide +kernel

private def box11986_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram36_run0.bind (run row11986Orientation.signs 32 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520))).map Grid.toRows)
private def box11986_8_gram36_run32 : Option (Grid 12) := box11986_8_gram36_run32Rows.map Grid.ofRows
private theorem box11986_8_gram36_run32_eq : (box11986_8_gram36_run0.bind (run row11986Orientation.signs 32 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520)) = box11986_8_gram36_run32 := by decide +kernel

private def box11986_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram36_run32.bind (run row11986Orientation.signs 27 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a0))).map Grid.toRows)
private def box11986_8_gram36_run64 : Option (Grid 12) := box11986_8_gram36_run64Rows.map Grid.ofRows
private theorem box11986_8_gram36_run64_eq : (box11986_8_gram36_run32.bind (run row11986Orientation.signs 27 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a0)) = box11986_8_gram36_run64 := by decide +kernel

private theorem box11986_8_gram36_run : box11986_8_gram34_right.bind (run row11986Orientation.signs 91 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520a3104310b3a8b0a8b5a7b29682a542a540a57285a87591a451a4a1947183a75381539172b072907240a19271a94154a082a032a051a021a0b970a250a130a310) = box11986_8_gram36_run64 :=
  run_from_eq row11986Orientation.signs 32 59 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520a3104310b3a8b0a8b5a7b29682a542a540a57285a87591a451a4a1947183a75381539172b072907240a19271a94154a082a032a051a021a0b970a250a130a310 box11986_8_gram36_run0_eq (run_from_eq row11986Orientation.signs 32 27 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520 box11986_8_gram36_run32_eq (box11986_8_gram36_run64_eq))

def box11986_8_gram36 : Tree 12 := .close 91 0x219792b691b49174b472b1729172b962b271927121a0b97074bab2967285b1a4a19474539172b0729072749192719071b451435182a042a051a021a0b970b0a8b5a7b2967285a875b1a4a19454a374837183a753b45384538153b372b1729172b072907292719071435154a082a051a021a0b970b520a3104310b3a8b0a8b5a7b29682a542a540a57285a87591a451a4a1947183a75381539172b072907240a19271a94154a082a032a051a021a0b970a250a130a310
private theorem box11986_8_gram36_checked : box11986_8_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram36_run (by decide +kernel)

def box11986_8_gram34 : Tree 12 := .split 51 0xb296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b072b970b296b0729071b970b2969172b07290729271b970b2969072b97021707285718382538153907292719071817082a532a5705391729052927121a0a250 0 10 (124610586220295) box11986_8_gram35 box11986_8_gram36
private theorem box11986_8_gram34_checked : box11986_8_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram34_run box11986_8_gram34_left_eq box11986_8_gram34_right_eq box11986_8_gram35_checked box11986_8_gram36_checked

def box11986_8_gram32 : Tree 12 := .split 10 0xb1304310b0a8a87591a451a4a75340a1a130a310 0 5 (121874990520226) box11986_8_gram33 box11986_8_gram34
private theorem box11986_8_gram32_checked : box11986_8_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram32_run box11986_8_gram32_left_eq box11986_8_gram32_right_eq box11986_8_gram33_checked box11986_8_gram34_checked

def box11986_8_gram28 : Tree 12 := .split 0 0x0 0 10 (115443672878005) box11986_8_gram29 box11986_8_gram32
private theorem box11986_8_gram28_checked : box11986_8_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram28_run box11986_8_gram28_left_eq box11986_8_gram28_right_eq box11986_8_gram29_checked box11986_8_gram32_checked

private def box11986_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram27_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_8_gram37_run0 : Option (Grid 12) := box11986_8_gram37_run0Rows.map Grid.ofRows
private theorem box11986_8_gram37_run0_eq : (box11986_8_gram27_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_8_gram37_run0 := by decide +kernel

private theorem box11986_8_gram37_run : box11986_8_gram27_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_8_gram37_run0 :=
  box11986_8_gram37_run0_eq

def box11986_8_gram37 : Tree 12 := .close 1 0x5130
private theorem box11986_8_gram37_checked : box11986_8_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box11986_8_gram37_run (by decide +kernel)

def box11986_8_gram27 : Tree 12 := .split 4 0xa375a780a130a310 0 5 (139948943295066) box11986_8_gram28 box11986_8_gram37
private theorem box11986_8_gram27_checked : box11986_8_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box11986_8_gram27_run box11986_8_gram27_left_eq box11986_8_gram27_right_eq box11986_8_gram28_checked box11986_8_gram37_checked

def box11986_8_gram19 : Tree 12 := .split 0 0x0 0 10 (97109846193425) box11986_8_gram20 box11986_8_gram27
theorem box11986_8_gram19_checked : box11986_8_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_8_gram19_run box11986_8_gram19_left_eq box11986_8_gram19_right_eq box11986_8_gram20_checked box11986_8_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
