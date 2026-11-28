module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box12.Bounds

/-! # Gram checks for row 29424 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram17_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_12_gram18_run0 : Option (Grid 12) := box29424_12_gram18_run0Rows.map Grid.ofRows
private theorem box29424_12_gram18_run0_eq : (box29424_12_gram17_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_12_gram18_run0 := by decide +kernel

private theorem box29424_12_gram18_run : box29424_12_gram17_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_12_gram18_run0 :=
  box29424_12_gram18_run0_eq

private def box29424_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram18_run0 0 0 2 4 (-135956630743118) false).map Grid.toRows)
private def box29424_12_gram18_left : Option (Grid 12) := box29424_12_gram18_leftRows.map Grid.ofRows
private theorem box29424_12_gram18_left_eq : splitChild? row29424Orientation.signs box29424_12_gram18_run0 0 0 2 4 (-135956630743118) false = box29424_12_gram18_left := by decide +kernel

private def box29424_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram18_run0 0 0 2 4 (-135956630743118) true).map Grid.toRows)
private def box29424_12_gram18_right : Option (Grid 12) := box29424_12_gram18_rightRows.map Grid.ofRows
private theorem box29424_12_gram18_right_eq : splitChild? row29424Orientation.signs box29424_12_gram18_run0 0 0 2 4 (-135956630743118) true = box29424_12_gram18_right := by decide +kernel

private def box29424_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram18_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_12_gram19_run0 : Option (Grid 12) := box29424_12_gram19_run0Rows.map Grid.ofRows
private theorem box29424_12_gram19_run0_eq : (box29424_12_gram18_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_12_gram19_run0 := by decide +kernel

private theorem box29424_12_gram19_run : box29424_12_gram18_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_12_gram19_run0 :=
  box29424_12_gram19_run0_eq

def box29424_12_gram19 : Tree 12 := .close 1 0x4120
private theorem box29424_12_gram19_checked : box29424_12_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram19_run (by decide +kernel)

private def box29424_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram18_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642))).map Grid.toRows)
private def box29424_12_gram20_run0 : Option (Grid 12) := box29424_12_gram20_run0Rows.map Grid.ofRows
private theorem box29424_12_gram20_run0_eq : (box29424_12_gram18_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642)) = box29424_12_gram20_run0 := by decide +kernel

private theorem box29424_12_gram20_run : box29424_12_gram18_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642) = box29424_12_gram20_run0 :=
  box29424_12_gram20_run0_eq

private def box29424_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram20_run0 0 0 0 8 (148766569557392) false).map Grid.toRows)
private def box29424_12_gram20_left : Option (Grid 12) := box29424_12_gram20_leftRows.map Grid.ofRows
private theorem box29424_12_gram20_left_eq : splitChild? row29424Orientation.signs box29424_12_gram20_run0 0 0 0 8 (148766569557392) false = box29424_12_gram20_left := by decide +kernel

private def box29424_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram20_run0 0 0 0 8 (148766569557392) true).map Grid.toRows)
private def box29424_12_gram20_right : Option (Grid 12) := box29424_12_gram20_rightRows.map Grid.ofRows
private theorem box29424_12_gram20_right_eq : splitChild? row29424Orientation.signs box29424_12_gram20_run0 0 0 0 8 (148766569557392) true = box29424_12_gram20_right := by decide +kernel

private def box29424_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram20_left.bind (run row29424Orientation.signs 12 0x762184703270734071402174708287407140708281308420))).map Grid.toRows)
private def box29424_12_gram21_run0 : Option (Grid 12) := box29424_12_gram21_run0Rows.map Grid.ofRows
private theorem box29424_12_gram21_run0_eq : (box29424_12_gram20_left.bind (run row29424Orientation.signs 12 0x762184703270734071402174708287407140708281308420)) = box29424_12_gram21_run0 := by decide +kernel

private theorem box29424_12_gram21_run : box29424_12_gram20_left.bind (run row29424Orientation.signs 12 0x762184703270734071402174708287407140708281308420) = box29424_12_gram21_run0 :=
  box29424_12_gram21_run0_eq

private def box29424_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram21_run0 0 0 2 4 (-119366132572167) false).map Grid.toRows)
private def box29424_12_gram21_left : Option (Grid 12) := box29424_12_gram21_leftRows.map Grid.ofRows
private theorem box29424_12_gram21_left_eq : splitChild? row29424Orientation.signs box29424_12_gram21_run0 0 0 2 4 (-119366132572167) false = box29424_12_gram21_left := by decide +kernel

private def box29424_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram21_run0 0 0 2 4 (-119366132572167) true).map Grid.toRows)
private def box29424_12_gram21_right : Option (Grid 12) := box29424_12_gram21_rightRows.map Grid.ofRows
private theorem box29424_12_gram21_right_eq : splitChild? row29424Orientation.signs box29424_12_gram21_run0 0 0 2 4 (-119366132572167) true = box29424_12_gram21_right := by decide +kernel

private def box29424_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram21_left.bind (run row29424Orientation.signs 8 0x87647682867284727642862181408420))).map Grid.toRows)
private def box29424_12_gram22_run0 : Option (Grid 12) := box29424_12_gram22_run0Rows.map Grid.ofRows
private theorem box29424_12_gram22_run0_eq : (box29424_12_gram21_left.bind (run row29424Orientation.signs 8 0x87647682867284727642862181408420)) = box29424_12_gram22_run0 := by decide +kernel

private theorem box29424_12_gram22_run : box29424_12_gram21_left.bind (run row29424Orientation.signs 8 0x87647682867284727642862181408420) = box29424_12_gram22_run0 :=
  box29424_12_gram22_run0_eq

def box29424_12_gram22 : Tree 12 := .close 8 0x87647682867284727642862181408420
private theorem box29424_12_gram22_checked : box29424_12_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram22_run (by decide +kernel)

private def box29424_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram21_right.bind (run row29424Orientation.signs 13 0xa682a382a072b7628340a2878672847287427642b26132402140))).map Grid.toRows)
private def box29424_12_gram23_run0 : Option (Grid 12) := box29424_12_gram23_run0Rows.map Grid.ofRows
private theorem box29424_12_gram23_run0_eq : (box29424_12_gram21_right.bind (run row29424Orientation.signs 13 0xa682a382a072b7628340a2878672847287427642b26132402140)) = box29424_12_gram23_run0 := by decide +kernel

private theorem box29424_12_gram23_run : box29424_12_gram21_right.bind (run row29424Orientation.signs 13 0xa682a382a072b7628340a2878672847287427642b26132402140) = box29424_12_gram23_run0 :=
  box29424_12_gram23_run0_eq

private def box29424_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram23_run0 0 0 0 8 (138795906162184) false).map Grid.toRows)
private def box29424_12_gram23_left : Option (Grid 12) := box29424_12_gram23_leftRows.map Grid.ofRows
private theorem box29424_12_gram23_left_eq : splitChild? row29424Orientation.signs box29424_12_gram23_run0 0 0 0 8 (138795906162184) false = box29424_12_gram23_left := by decide +kernel

private def box29424_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram23_run0 0 0 0 8 (138795906162184) true).map Grid.toRows)
private def box29424_12_gram23_right : Option (Grid 12) := box29424_12_gram23_rightRows.map Grid.ofRows
private theorem box29424_12_gram23_right_eq : splitChild? row29424Orientation.signs box29424_12_gram23_run0 0 0 0 8 (138795906162184) true = box29424_12_gram23_right := by decide +kernel

private def box29424_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram23_left.bind (run row29424Orientation.signs 32 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480a470a098b39661749043913296819281a97196218621942163219780948073407140617490437082973291329281547175419421978087649132928181408420))).map Grid.toRows)
private def box29424_12_gram24_run0 : Option (Grid 12) := box29424_12_gram24_run0Rows.map Grid.ofRows
private theorem box29424_12_gram24_run0_eq : (box29424_12_gram23_left.bind (run row29424Orientation.signs 32 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480a470a098b39661749043913296819281a97196218621942163219780948073407140617490437082973291329281547175419421978087649132928181408420)) = box29424_12_gram24_run0 := by decide +kernel

private def box29424_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram24_run0.bind (run row29424Orientation.signs 32 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480))).map Grid.toRows)
private def box29424_12_gram24_run32 : Option (Grid 12) := box29424_12_gram24_run32Rows.map Grid.ofRows
private theorem box29424_12_gram24_run32_eq : (box29424_12_gram24_run0.bind (run row29424Orientation.signs 32 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480)) = box29424_12_gram24_run32 := by decide +kernel

private def box29424_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram24_run32.bind (run row29424Orientation.signs 3 0xb39750a4a354))).map Grid.toRows)
private def box29424_12_gram24_run64 : Option (Grid 12) := box29424_12_gram24_run64Rows.map Grid.ofRows
private theorem box29424_12_gram24_run64_eq : (box29424_12_gram24_run32.bind (run row29424Orientation.signs 3 0xb39750a4a354)) = box29424_12_gram24_run64 := by decide +kernel

private theorem box29424_12_gram24_run : box29424_12_gram23_left.bind (run row29424Orientation.signs 67 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480a470a098b39661749043913296819281a97196218621942163219780948073407140617490437082973291329281547175419421978087649132928181408420) = box29424_12_gram24_run64 :=
  run_from_eq row29424Orientation.signs 32 35 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480a470a098b39661749043913296819281a97196218621942163219780948073407140617490437082973291329281547175419421978087649132928181408420 box29424_12_gram24_run0_eq (run_from_eq row29424Orientation.signs 32 3 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480 box29424_12_gram24_run32_eq (box29424_12_gram24_run64_eq))

private def box29424_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram24_run64 0 0 2 4 (-111070883486692) false).map Grid.toRows)
private def box29424_12_gram24_left : Option (Grid 12) := box29424_12_gram24_leftRows.map Grid.ofRows
private theorem box29424_12_gram24_left_eq : splitChild? row29424Orientation.signs box29424_12_gram24_run64 0 0 2 4 (-111070883486692) false = box29424_12_gram24_left := by decide +kernel

private def box29424_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram24_run64 0 0 2 4 (-111070883486692) true).map Grid.toRows)
private def box29424_12_gram24_right : Option (Grid 12) := box29424_12_gram24_rightRows.map Grid.ofRows
private theorem box29424_12_gram24_right_eq : splitChild? row29424Orientation.signs box29424_12_gram24_run64 0 0 2 4 (-111070883486692) true = box29424_12_gram24_right := by decide +kernel

private def box29424_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram24_left.bind (run row29424Orientation.signs 31 0xb1a2b192b2919281b261ba51a287b196a186b1a5a684a18461748764ba73ba63b76396728672847271627642973291329681928163213240814021408420))).map Grid.toRows)
private def box29424_12_gram25_run0 : Option (Grid 12) := box29424_12_gram25_run0Rows.map Grid.ofRows
private theorem box29424_12_gram25_run0_eq : (box29424_12_gram24_left.bind (run row29424Orientation.signs 31 0xb1a2b192b2919281b261ba51a287b196a186b1a5a684a18461748764ba73ba63b76396728672847271627642973291329681928163213240814021408420)) = box29424_12_gram25_run0 := by decide +kernel

private theorem box29424_12_gram25_run : box29424_12_gram24_left.bind (run row29424Orientation.signs 31 0xb1a2b192b2919281b261ba51a287b196a186b1a5a684a18461748764ba73ba63b76396728672847271627642973291329681928163213240814021408420) = box29424_12_gram25_run0 :=
  box29424_12_gram25_run0_eq

def box29424_12_gram25 : Tree 12 := .close 31 0xb1a2b192b2919281b261ba51a287b196a186b1a5a684a18461748764ba73ba63b76396728672847271627642973291329681928163213240814021408420
private theorem box29424_12_gram25_checked : box29424_12_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram25_run (by decide +kernel)

private def box29424_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram24_right.bind (run row29424Orientation.signs 32 0xb1a5a17575b375a3ba73b763b392b1929132b2919281b2616321a37073408140b196a186b1a5a084a6746174a354ba73b7637082867284728742764291329281632132408140214084205410))).map Grid.toRows)
private def box29424_12_gram26_run0 : Option (Grid 12) := box29424_12_gram26_run0Rows.map Grid.ofRows
private theorem box29424_12_gram26_run0_eq : (box29424_12_gram24_right.bind (run row29424Orientation.signs 32 0xb1a5a17575b375a3ba73b763b392b1929132b2919281b2616321a37073408140b196a186b1a5a084a6746174a354ba73b7637082867284728742764291329281632132408140214084205410)) = box29424_12_gram26_run0 := by decide +kernel

private def box29424_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram26_run0.bind (run row29424Orientation.signs 6 0xb1a5a17575b375a3ba73b763))).map Grid.toRows)
private def box29424_12_gram26_run32 : Option (Grid 12) := box29424_12_gram26_run32Rows.map Grid.ofRows
private theorem box29424_12_gram26_run32_eq : (box29424_12_gram26_run0.bind (run row29424Orientation.signs 6 0xb1a5a17575b375a3ba73b763)) = box29424_12_gram26_run32 := by decide +kernel

private theorem box29424_12_gram26_run : box29424_12_gram24_right.bind (run row29424Orientation.signs 38 0xb1a5a17575b375a3ba73b763b392b1929132b2919281b2616321a37073408140b196a186b1a5a084a6746174a354ba73b7637082867284728742764291329281632132408140214084205410) = box29424_12_gram26_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0xb1a5a17575b375a3ba73b763b392b1929132b2919281b2616321a37073408140b196a186b1a5a084a6746174a354ba73b7637082867284728742764291329281632132408140214084205410 box29424_12_gram26_run0_eq (box29424_12_gram26_run32_eq)

def box29424_12_gram26 : Tree 12 := .close 38 0xb1a5a17575b375a3ba73b763b392b1929132b2919281b2616321a37073408140b196a186b1a5a084a6746174a354ba73b7637082867284728742764291329281632132408140214084205410
private theorem box29424_12_gram26_checked : box29424_12_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram26_run (by decide +kernel)

def box29424_12_gram24 : Tree 12 := .split 67 0xb39750a4a354b7635410b39750a4b7635410b39750a4b763a3705410b397a18650a4a684a084b763a4705410b39750a4a084b763978090439421a470b397a084b76397809480a470a098b39661749043913296819281a97196218621942163219780948073407140617490437082973291329281547175419421978087649132928181408420 2 4 (-111070883486692) box29424_12_gram25 box29424_12_gram26
private theorem box29424_12_gram24_checked : box29424_12_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram24_run box29424_12_gram24_left_eq box29424_12_gram24_right_eq box29424_12_gram25_checked box29424_12_gram26_checked

private def box29424_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram23_right.bind (run row29424Orientation.signs 20 0xa470a084a470a098a970617490439732913292819421978073407140a09870829132903292818140))).map Grid.toRows)
private def box29424_12_gram27_run0 : Option (Grid 12) := box29424_12_gram27_run0Rows.map Grid.ofRows
private theorem box29424_12_gram27_run0_eq : (box29424_12_gram23_right.bind (run row29424Orientation.signs 20 0xa470a084a470a098a970617490439732913292819421978073407140a09870829132903292818140)) = box29424_12_gram27_run0 := by decide +kernel

private theorem box29424_12_gram27_run : box29424_12_gram23_right.bind (run row29424Orientation.signs 20 0xa470a084a470a098a970617490439732913292819421978073407140a09870829132903292818140) = box29424_12_gram27_run0 :=
  box29424_12_gram27_run0_eq

private def box29424_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram27_run0 0 0 2 4 (-111070883486692) false).map Grid.toRows)
private def box29424_12_gram27_left : Option (Grid 12) := box29424_12_gram27_leftRows.map Grid.ofRows
private theorem box29424_12_gram27_left_eq : splitChild? row29424Orientation.signs box29424_12_gram27_run0 0 0 2 4 (-111070883486692) false = box29424_12_gram27_left := by decide +kernel

private def box29424_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram27_run0 0 0 2 4 (-111070883486692) true).map Grid.toRows)
private def box29424_12_gram27_right : Option (Grid 12) := box29424_12_gram27_rightRows.map Grid.ofRows
private theorem box29424_12_gram27_right_eq : splitChild? row29424Orientation.signs box29424_12_gram27_run0 0 0 2 4 (-111070883486692) true = box29424_12_gram27_right := by decide +kernel

private def box29424_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram27_left.bind (run row29424Orientation.signs 26 0x91b6b1a5ba63913296816321a670a370b396a186a684a08461749672867284727642604296218621632160213240814021408420))).map Grid.toRows)
private def box29424_12_gram28_run0 : Option (Grid 12) := box29424_12_gram28_run0Rows.map Grid.ofRows
private theorem box29424_12_gram28_run0_eq : (box29424_12_gram27_left.bind (run row29424Orientation.signs 26 0x91b6b1a5ba63913296816321a670a370b396a186a684a08461749672867284727642604296218621632160213240814021408420)) = box29424_12_gram28_run0 := by decide +kernel

private theorem box29424_12_gram28_run : box29424_12_gram27_left.bind (run row29424Orientation.signs 26 0x91b6b1a5ba63913296816321a670a370b396a186a684a08461749672867284727642604296218621632160213240814021408420) = box29424_12_gram28_run0 :=
  box29424_12_gram28_run0_eq

def box29424_12_gram28 : Tree 12 := .close 26 0x91b6b1a5ba63913296816321a670a370b396a186a684a08461749672867284727642604296218621632160213240814021408420
private theorem box29424_12_gram28_checked : box29424_12_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram28_run (by decide +kernel)

private def box29424_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram27_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b76391329681928186216321a3707340a398a098b396a186a684a084617490437062764260429132968186219421632160213240814021408420))).map Grid.toRows)
private def box29424_12_gram29_run0 : Option (Grid 12) := box29424_12_gram29_run0Rows.map Grid.ofRows
private theorem box29424_12_gram29_run0_eq : (box29424_12_gram27_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b76391329681928186216321a3707340a398a098b396a186a684a084617490437062764260429132968186219421632160213240814021408420)) = box29424_12_gram29_run0 := by decide +kernel

private theorem box29424_12_gram29_run : box29424_12_gram27_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b76391329681928186216321a3707340a398a098b396a186a684a084617490437062764260429132968186219421632160213240814021408420) = box29424_12_gram29_run0 :=
  box29424_12_gram29_run0_eq

def box29424_12_gram29 : Tree 12 := .close 32 0x91b6b1a5ba73b76391329681928186216321a3707340a398a098b396a186a684a084617490437062764260429132968186219421632160213240814021408420
private theorem box29424_12_gram29_checked : box29424_12_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram29_run (by decide +kernel)

def box29424_12_gram27 : Tree 12 := .split 20 0xa470a084a470a098a970617490439732913292819421978073407140a09870829132903292818140 2 4 (-111070883486692) box29424_12_gram28 box29424_12_gram29
private theorem box29424_12_gram27_checked : box29424_12_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram27_run box29424_12_gram27_left_eq box29424_12_gram27_right_eq box29424_12_gram28_checked box29424_12_gram29_checked

def box29424_12_gram23 : Tree 12 := .split 13 0xa682a382a072b7628340a2878672847287427642b26132402140 0 8 (138795906162184) box29424_12_gram24 box29424_12_gram27
private theorem box29424_12_gram23_checked : box29424_12_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram23_run box29424_12_gram23_left_eq box29424_12_gram23_right_eq box29424_12_gram24_checked box29424_12_gram27_checked

def box29424_12_gram21 : Tree 12 := .split 12 0x762184703270734071402174708287407140708281308420 2 4 (-119366132572167) box29424_12_gram22 box29424_12_gram23
private theorem box29424_12_gram21_checked : box29424_12_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram21_run box29424_12_gram21_left_eq box29424_12_gram21_right_eq box29424_12_gram22_checked box29424_12_gram23_checked

private def box29424_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram20_right.bind (run row29424Orientation.signs 7 0x2174607432707340714070828130))).map Grid.toRows)
private def box29424_12_gram30_run0 : Option (Grid 12) := box29424_12_gram30_run0Rows.map Grid.ofRows
private theorem box29424_12_gram30_run0_eq : (box29424_12_gram20_right.bind (run row29424Orientation.signs 7 0x2174607432707340714070828130)) = box29424_12_gram30_run0 := by decide +kernel

private theorem box29424_12_gram30_run : box29424_12_gram20_right.bind (run row29424Orientation.signs 7 0x2174607432707340714070828130) = box29424_12_gram30_run0 :=
  box29424_12_gram30_run0_eq

private def box29424_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram30_run0 0 0 2 4 (-119366132572167) false).map Grid.toRows)
private def box29424_12_gram30_left : Option (Grid 12) := box29424_12_gram30_leftRows.map Grid.ofRows
private theorem box29424_12_gram30_left_eq : splitChild? row29424Orientation.signs box29424_12_gram30_run0 0 0 2 4 (-119366132572167) false = box29424_12_gram30_left := by decide +kernel

private def box29424_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram30_run0 0 0 2 4 (-119366132572167) true).map Grid.toRows)
private def box29424_12_gram30_right : Option (Grid 12) := box29424_12_gram30_rightRows.map Grid.ofRows
private theorem box29424_12_gram30_right_eq : splitChild? row29424Orientation.signs box29424_12_gram30_run0 0 0 2 4 (-119366132572167) true = box29424_12_gram30_right := by decide +kernel

private def box29424_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram30_left.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062973291329032968165819481928186219780327083407340814071408320a2876174217487648672847260727062874276426042913290329281324081408420))).map Grid.toRows)
private def box29424_12_gram31_run0 : Option (Grid 12) := box29424_12_gram31_run0Rows.map Grid.ofRows
private theorem box29424_12_gram31_run0_eq : (box29424_12_gram30_left.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062973291329032968165819481928186219780327083407340814071408320a2876174217487648672847260727062874276426042913290329281324081408420)) = box29424_12_gram31_run0 := by decide +kernel

private def box29424_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram31_run0.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062))).map Grid.toRows)
private def box29424_12_gram31_run32 : Option (Grid 12) := box29424_12_gram31_run32Rows.map Grid.ofRows
private theorem box29424_12_gram31_run32_eq : (box29424_12_gram31_run0.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062)) = box29424_12_gram31_run32 := by decide +kernel

private def box29424_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram31_run32.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196))).map Grid.toRows)
private def box29424_12_gram31_run64 : Option (Grid 12) := box29424_12_gram31_run64Rows.map Grid.ofRows
private theorem box29424_12_gram31_run64_eq : (box29424_12_gram31_run32.bind (run row29424Orientation.signs 32 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196)) = box29424_12_gram31_run64 := by decide +kernel

private def box29424_12_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram31_run64.bind (run row29424Orientation.signs 2 0xba73ba53))).map Grid.toRows)
private def box29424_12_gram31_run96 : Option (Grid 12) := box29424_12_gram31_run96Rows.map Grid.ofRows
private theorem box29424_12_gram31_run96_eq : (box29424_12_gram31_run64.bind (run row29424Orientation.signs 2 0xba73ba53)) = box29424_12_gram31_run96 := by decide +kernel

private theorem box29424_12_gram31_run : box29424_12_gram30_left.bind (run row29424Orientation.signs 98 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062973291329032968165819481928186219780327083407340814071408320a2876174217487648672847260727062874276426042913290329281324081408420) = box29424_12_gram31_run96 :=
  run_from_eq row29424Orientation.signs 32 66 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062973291329032968165819481928186219780327083407340814071408320a2876174217487648672847260727062874276426042913290329281324081408420 box29424_12_gram31_run0_eq (run_from_eq row29424Orientation.signs 32 34 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062 box29424_12_gram31_run32_eq (run_from_eq row29424Orientation.signs 32 2 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196 box29424_12_gram31_run64_eq (box29424_12_gram31_run96_eq)))

def box29424_12_gram31 : Tree 12 := .close 98 0xba73ba53a3b2b392b372b762b2919281a371b261ba51b7517541a198b396b196a1b5b1a5ba8475a3a273b8919681b861a970a470a370327097a8a398a198a098b496b196b165a0846174217490439732913265b19681948192817341862194216321a970a47032707340714097a8a098a087b196b165617421749043a982a07271627062973291329032968165819481928186219780327083407340814071408320a2876174217487648672847260727062874276426042913290329281324081408420
private theorem box29424_12_gram31_checked : box29424_12_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram31_run (by decide +kernel)

private def box29424_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram30_right.bind (run row29424Orientation.signs 11 0x97619621617497647642968196219421814021408420))).map Grid.toRows)
private def box29424_12_gram32_run0 : Option (Grid 12) := box29424_12_gram32_run0Rows.map Grid.ofRows
private theorem box29424_12_gram32_run0_eq : (box29424_12_gram30_right.bind (run row29424Orientation.signs 11 0x97619621617497647642968196219421814021408420)) = box29424_12_gram32_run0 := by decide +kernel

private theorem box29424_12_gram32_run : box29424_12_gram30_right.bind (run row29424Orientation.signs 11 0x97619621617497647642968196219421814021408420) = box29424_12_gram32_run0 :=
  box29424_12_gram32_run0_eq

private def box29424_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram32_run0 0 0 0 8 (158737232952600) false).map Grid.toRows)
private def box29424_12_gram32_left : Option (Grid 12) := box29424_12_gram32_leftRows.map Grid.ofRows
private theorem box29424_12_gram32_left_eq : splitChild? row29424Orientation.signs box29424_12_gram32_run0 0 0 0 8 (158737232952600) false = box29424_12_gram32_left := by decide +kernel

private def box29424_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram32_run0 0 0 0 8 (158737232952600) true).map Grid.toRows)
private def box29424_12_gram32_right : Option (Grid 12) := box29424_12_gram32_rightRows.map Grid.ofRows
private theorem box29424_12_gram32_right_eq : splitChild? row29424Orientation.signs box29424_12_gram32_run0 0 0 0 8 (158737232952600) true = box29424_12_gram32_right := by decide +kernel

private def box29424_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram32_left.bind (run row29424Orientation.signs 18 0xa470a084a674a374a470a0989043a072a471942173407140a28770828742913292818420))).map Grid.toRows)
private def box29424_12_gram33_run0 : Option (Grid 12) := box29424_12_gram33_run0Rows.map Grid.ofRows
private theorem box29424_12_gram33_run0_eq : (box29424_12_gram32_left.bind (run row29424Orientation.signs 18 0xa470a084a674a374a470a0989043a072a471942173407140a28770828742913292818420)) = box29424_12_gram33_run0 := by decide +kernel

private theorem box29424_12_gram33_run : box29424_12_gram32_left.bind (run row29424Orientation.signs 18 0xa470a084a674a374a470a0989043a072a471942173407140a28770828742913292818420) = box29424_12_gram33_run0 :=
  box29424_12_gram33_run0_eq

private def box29424_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram33_run0 0 0 2 4 (-111070883486692) false).map Grid.toRows)
private def box29424_12_gram33_left : Option (Grid 12) := box29424_12_gram33_leftRows.map Grid.ofRows
private theorem box29424_12_gram33_left_eq : splitChild? row29424Orientation.signs box29424_12_gram33_run0 0 0 2 4 (-111070883486692) false = box29424_12_gram33_left := by decide +kernel

private def box29424_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram33_run0 0 0 2 4 (-111070883486692) true).map Grid.toRows)
private def box29424_12_gram33_right : Option (Grid 12) := box29424_12_gram33_rightRows.map Grid.ofRows
private theorem box29424_12_gram33_right_eq : splitChild? row29424Orientation.signs box29424_12_gram33_run0 0 0 2 4 (-111070883486692) true = box29424_12_gram33_right := by decide +kernel

private def box29424_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram33_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b3927162913296819281b2616321a3708140b396b196a186b165a684a084617496728672847271627642973291326581928163213240814021408420))).map Grid.toRows)
private def box29424_12_gram34_run0 : Option (Grid 12) := box29424_12_gram34_run0Rows.map Grid.ofRows
private theorem box29424_12_gram34_run0_eq : (box29424_12_gram33_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73b763b3927162913296819281b2616321a3708140b396b196a186b165a684a084617496728672847271627642973291326581928163213240814021408420)) = box29424_12_gram34_run0 := by decide +kernel

private def box29424_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram34_run0.bind (run row29424Orientation.signs 3 0x91b6b1a56174))).map Grid.toRows)
private def box29424_12_gram34_run32 : Option (Grid 12) := box29424_12_gram34_run32Rows.map Grid.ofRows
private theorem box29424_12_gram34_run32_eq : (box29424_12_gram34_run0.bind (run row29424Orientation.signs 3 0x91b6b1a56174)) = box29424_12_gram34_run32 := by decide +kernel

private theorem box29424_12_gram34_run : box29424_12_gram33_left.bind (run row29424Orientation.signs 35 0x91b6b1a56174ba73b763b3927162913296819281b2616321a3708140b396b196a186b165a684a084617496728672847271627642973291326581928163213240814021408420) = box29424_12_gram34_run32 :=
  run_from_eq row29424Orientation.signs 32 3 0x91b6b1a56174ba73b763b3927162913296819281b2616321a3708140b396b196a186b165a684a084617496728672847271627642973291326581928163213240814021408420 box29424_12_gram34_run0_eq (box29424_12_gram34_run32_eq)

def box29424_12_gram34 : Tree 12 := .close 35 0x91b6b1a56174ba73b763b3927162913296819281b2616321a3708140b396b196a186b165a684a084617496728672847271627642973291326581928163213240814021408420
private theorem box29424_12_gram34_checked : box29424_12_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram34_run (by decide +kernel)

private def box29424_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram33_right.bind (run row29424Orientation.signs 29 0x91b6b1a5ba73b763913296819281962186216321a3707340b396a186a684a0846174706276426042913296819621862163213240814021408420))).map Grid.toRows)
private def box29424_12_gram35_run0 : Option (Grid 12) := box29424_12_gram35_run0Rows.map Grid.ofRows
private theorem box29424_12_gram35_run0_eq : (box29424_12_gram33_right.bind (run row29424Orientation.signs 29 0x91b6b1a5ba73b763913296819281962186216321a3707340b396a186a684a0846174706276426042913296819621862163213240814021408420)) = box29424_12_gram35_run0 := by decide +kernel

private theorem box29424_12_gram35_run : box29424_12_gram33_right.bind (run row29424Orientation.signs 29 0x91b6b1a5ba73b763913296819281962186216321a3707340b396a186a684a0846174706276426042913296819621862163213240814021408420) = box29424_12_gram35_run0 :=
  box29424_12_gram35_run0_eq

def box29424_12_gram35 : Tree 12 := .close 29 0x91b6b1a5ba73b763913296819281962186216321a3707340b396a186a684a0846174706276426042913296819621862163213240814021408420
private theorem box29424_12_gram35_checked : box29424_12_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram35_run (by decide +kernel)

def box29424_12_gram33 : Tree 12 := .split 18 0xa470a084a674a374a470a0989043a072a471942173407140a28770828742913292818420 2 4 (-111070883486692) box29424_12_gram34 box29424_12_gram35
private theorem box29424_12_gram33_checked : box29424_12_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram33_run box29424_12_gram33_left_eq box29424_12_gram33_right_eq box29424_12_gram34_checked box29424_12_gram35_checked

private def box29424_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram32_right.bind (run row29424Orientation.signs 2 0x91329281))).map Grid.toRows)
private def box29424_12_gram36_run0 : Option (Grid 12) := box29424_12_gram36_run0Rows.map Grid.ofRows
private theorem box29424_12_gram36_run0_eq : (box29424_12_gram32_right.bind (run row29424Orientation.signs 2 0x91329281)) = box29424_12_gram36_run0 := by decide +kernel

private theorem box29424_12_gram36_run : box29424_12_gram32_right.bind (run row29424Orientation.signs 2 0x91329281) = box29424_12_gram36_run0 :=
  box29424_12_gram36_run0_eq

private def box29424_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram36_run0 0 0 2 4 (-111070883486692) false).map Grid.toRows)
private def box29424_12_gram36_left : Option (Grid 12) := box29424_12_gram36_leftRows.map Grid.ofRows
private theorem box29424_12_gram36_left_eq : splitChild? row29424Orientation.signs box29424_12_gram36_run0 0 0 2 4 (-111070883486692) false = box29424_12_gram36_left := by decide +kernel

private def box29424_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_12_gram36_run0 0 0 2 4 (-111070883486692) true).map Grid.toRows)
private def box29424_12_gram36_right : Option (Grid 12) := box29424_12_gram36_rightRows.map Grid.ofRows
private theorem box29424_12_gram36_right_eq : splitChild? row29424Orientation.signs box29424_12_gram36_run0 0 0 2 4 (-111070883486692) true = box29424_12_gram36_right := by decide +kernel

private def box29424_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram36_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639132928196216321a370a398a198a098a087b39661749043a072a97196219421632163408320a28771628742764260429732913292813240814021408420))).map Grid.toRows)
private def box29424_12_gram37_run0 : Option (Grid 12) := box29424_12_gram37_run0Rows.map Grid.ofRows
private theorem box29424_12_gram37_run0_eq : (box29424_12_gram36_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b7639132928196216321a370a398a198a098a087b39661749043a072a97196219421632163408320a28771628742764260429732913292813240814021408420)) = box29424_12_gram37_run0 := by decide +kernel

private def box29424_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram37_run0.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73))).map Grid.toRows)
private def box29424_12_gram37_run32 : Option (Grid 12) := box29424_12_gram37_run32Rows.map Grid.ofRows
private theorem box29424_12_gram37_run32_eq : (box29424_12_gram37_run0.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73)) = box29424_12_gram37_run32 := by decide +kernel

private theorem box29424_12_gram37_run : box29424_12_gram36_left.bind (run row29424Orientation.signs 35 0x91b6b1a5ba73b7639132928196216321a370a398a198a098a087b39661749043a072a97196219421632163408320a28771628742764260429732913292813240814021408420) = box29424_12_gram37_run32 :=
  run_from_eq row29424Orientation.signs 32 3 0x91b6b1a5ba73b7639132928196216321a370a398a198a098a087b39661749043a072a97196219421632163408320a28771628742764260429732913292813240814021408420 box29424_12_gram37_run0_eq (box29424_12_gram37_run32_eq)

def box29424_12_gram37 : Tree 12 := .close 35 0x91b6b1a5ba73b7639132928196216321a370a398a198a098a087b39661749043a072a97196219421632163408320a28771628742764260429732913292813240814021408420
private theorem box29424_12_gram37_checked : box29424_12_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box29424_12_gram37_run (by decide +kernel)

private def box29424_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram36_right.bind (run row29424Orientation.signs 32 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392a6729132903265b196819281a971b2619621862171408320b396b196b1656584a284617470627642604297329132968192819621862163213240814021408420))).map Grid.toRows)
private def box29424_12_gram38_run0 : Option (Grid 12) := box29424_12_gram38_run0Rows.map Grid.ofRows
private theorem box29424_12_gram38_run0_eq : (box29424_12_gram36_right.bind (run row29424Orientation.signs 32 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392a6729132903265b196819281a971b2619621862171408320b396b196b1656584a284617470627642604297329132968192819621862163213240814021408420)) = box29424_12_gram38_run0 := by decide +kernel

private def box29424_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_12_gram38_run0.bind (run row29424Orientation.signs 16 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392))).map Grid.toRows)
private def box29424_12_gram38_run32 : Option (Grid 12) := box29424_12_gram38_run32Rows.map Grid.ofRows
private theorem box29424_12_gram38_run32_eq : (box29424_12_gram38_run0.bind (run row29424Orientation.signs 16 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392)) = box29424_12_gram38_run32 := by decide +kernel

private theorem box29424_12_gram38_run : box29424_12_gram36_right.bind (run row29424Orientation.signs 48 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392a6729132903265b196819281a971b2619621862171408320b396b196b1656584a284617470627642604297329132968192819621862163213240814021408420) = box29424_12_gram38_run32 :=
  run_from_eq row29424Orientation.signs 32 16 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392a6729132903265b196819281a971b2619621862171408320b396b196b1656584a284617470627642604297329132968192819621862163213240814021408420 box29424_12_gram38_run0_eq (box29424_12_gram38_run32_eq)

def box29424_12_gram38 : Tree 12 := .close 48 0xa186a1b5ba73b763a6516321a3707340a398a098b396b196a186617465b3b392a6729132903265b196819281a971b2619621862171408320b396b196b1656584a284617470627642604297329132968192819621862163213240814021408420
private theorem box29424_12_gram38_checked : box29424_12_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box29424_12_gram38_run (by decide +kernel)

def box29424_12_gram36 : Tree 12 := .split 2 0x91329281 2 4 (-111070883486692) box29424_12_gram37 box29424_12_gram38
private theorem box29424_12_gram36_checked : box29424_12_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram36_run box29424_12_gram36_left_eq box29424_12_gram36_right_eq box29424_12_gram37_checked box29424_12_gram38_checked

def box29424_12_gram32 : Tree 12 := .split 11 0x97619621617497647642968196219421814021408420 0 8 (158737232952600) box29424_12_gram33 box29424_12_gram36
private theorem box29424_12_gram32_checked : box29424_12_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram32_run box29424_12_gram32_left_eq box29424_12_gram32_right_eq box29424_12_gram33_checked box29424_12_gram36_checked

def box29424_12_gram30 : Tree 12 := .split 7 0x2174607432707340714070828130 2 4 (-119366132572167) box29424_12_gram31 box29424_12_gram32
private theorem box29424_12_gram30_checked : box29424_12_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram30_run box29424_12_gram30_left_eq box29424_12_gram30_right_eq box29424_12_gram31_checked box29424_12_gram32_checked

def box29424_12_gram20 : Tree 12 := .split 6 0x847287408472876484727642 0 8 (148766569557392) box29424_12_gram21 box29424_12_gram30
private theorem box29424_12_gram20_checked : box29424_12_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box29424_12_gram20_run box29424_12_gram20_left_eq box29424_12_gram20_right_eq box29424_12_gram21_checked box29424_12_gram30_checked

def box29424_12_gram18 : Tree 12 := .split 1 0x8420 2 4 (-135956630743118) box29424_12_gram19 box29424_12_gram20
theorem box29424_12_gram18_checked : box29424_12_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box29424_12_gram18_run box29424_12_gram18_left_eq box29424_12_gram18_right_eq box29424_12_gram19_checked box29424_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
