module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box15.Bounds

/-! # Gram checks for row 30243 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30243_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram1_left.bind (run row30243Orientation.signs 2 0x31848453))).map Grid.toRows)
private def box30243_15_gram2_run0 : Option (Grid 12) := box30243_15_gram2_run0Rows.map Grid.ofRows
private theorem box30243_15_gram2_run0_eq : (box30243_15_gram1_left.bind (run row30243Orientation.signs 2 0x31848453)) = box30243_15_gram2_run0 := by decide +kernel

private theorem box30243_15_gram2_run : box30243_15_gram1_left.bind (run row30243Orientation.signs 2 0x31848453) = box30243_15_gram2_run0 :=
  box30243_15_gram2_run0_eq

private def box30243_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram2_run0 0 0 3 4 (-25613781454523) false).map Grid.toRows)
private def box30243_15_gram2_left : Option (Grid 12) := box30243_15_gram2_leftRows.map Grid.ofRows
private theorem box30243_15_gram2_left_eq : splitChild? row30243Orientation.signs box30243_15_gram2_run0 0 0 3 4 (-25613781454523) false = box30243_15_gram2_left := by decide +kernel

private def box30243_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram2_run0 0 0 3 4 (-25613781454523) true).map Grid.toRows)
private def box30243_15_gram2_right : Option (Grid 12) := box30243_15_gram2_rightRows.map Grid.ofRows
private theorem box30243_15_gram2_right_eq : splitChild? row30243Orientation.signs box30243_15_gram2_run0 0 0 3 4 (-25613781454523) true = box30243_15_gram2_right := by decide +kernel

private def box30243_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram2_left.bind (run row30243Orientation.signs 32 0x4361612064a821858265a684608440638453605386436543614380434381408164318031403164a8817584537153a681648154316430613061a8a1843184715474835483845381435431))).map Grid.toRows)
private def box30243_15_gram3_run0 : Option (Grid 12) := box30243_15_gram3_run0Rows.map Grid.ofRows
private theorem box30243_15_gram3_run0_eq : (box30243_15_gram2_left.bind (run row30243Orientation.signs 32 0x4361612064a821858265a684608440638453605386436543614380434381408164318031403164a8817584537153a681648154316430613061a8a1843184715474835483845381435431)) = box30243_15_gram3_run0 := by decide +kernel

private def box30243_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram3_run0.bind (run row30243Orientation.signs 5 0x4361612064a821858265))).map Grid.toRows)
private def box30243_15_gram3_run32 : Option (Grid 12) := box30243_15_gram3_run32Rows.map Grid.ofRows
private theorem box30243_15_gram3_run32_eq : (box30243_15_gram3_run0.bind (run row30243Orientation.signs 5 0x4361612064a821858265)) = box30243_15_gram3_run32 := by decide +kernel

private theorem box30243_15_gram3_run : box30243_15_gram2_left.bind (run row30243Orientation.signs 37 0x4361612064a821858265a684608440638453605386436543614380434381408164318031403164a8817584537153a681648154316430613061a8a1843184715474835483845381435431) = box30243_15_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x4361612064a821858265a684608440638453605386436543614380434381408164318031403164a8817584537153a681648154316430613061a8a1843184715474835483845381435431 box30243_15_gram3_run0_eq (box30243_15_gram3_run32_eq)

def box30243_15_gram3 : Tree 12 := .close 37 0x4361612064a821858265a684608440638453605386436543614380434381408164318031403164a8817584537153a681648154316430613061a8a1843184715474835483845381435431
private theorem box30243_15_gram3_checked : box30243_15_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram3_run (by decide +kernel)

private def box30243_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram2_right.bind (run row30243Orientation.signs 9 0x643031848453745360535041543140315483))).map Grid.toRows)
private def box30243_15_gram4_run0 : Option (Grid 12) := box30243_15_gram4_run0Rows.map Grid.ofRows
private theorem box30243_15_gram4_run0_eq : (box30243_15_gram2_right.bind (run row30243Orientation.signs 9 0x643031848453745360535041543140315483)) = box30243_15_gram4_run0 := by decide +kernel

private theorem box30243_15_gram4_run : box30243_15_gram2_right.bind (run row30243Orientation.signs 9 0x643031848453745360535041543140315483) = box30243_15_gram4_run0 :=
  box30243_15_gram4_run0_eq

private def box30243_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram4_run0 0 0 1 3 (62579895122232) false).map Grid.toRows)
private def box30243_15_gram4_left : Option (Grid 12) := box30243_15_gram4_leftRows.map Grid.ofRows
private theorem box30243_15_gram4_left_eq : splitChild? row30243Orientation.signs box30243_15_gram4_run0 0 0 1 3 (62579895122232) false = box30243_15_gram4_left := by decide +kernel

private def box30243_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram4_run0 0 0 1 3 (62579895122232) true).map Grid.toRows)
private def box30243_15_gram4_right : Option (Grid 12) := box30243_15_gram4_rightRows.map Grid.ofRows
private theorem box30243_15_gram4_right_eq : splitChild? row30243Orientation.signs box30243_15_gram4_run0 0 0 1 3 (62579895122232) true = box30243_15_gram4_right := by decide +kernel

private def box30243_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram4_left.bind (run row30243Orientation.signs 21 0x6084406364a88043a68140818031217064ba81757153a681b497a1847183845374538153543140316130))).map Grid.toRows)
private def box30243_15_gram5_run0 : Option (Grid 12) := box30243_15_gram5_run0Rows.map Grid.ofRows
private theorem box30243_15_gram5_run0_eq : (box30243_15_gram4_left.bind (run row30243Orientation.signs 21 0x6084406364a88043a68140818031217064ba81757153a681b497a1847183845374538153543140316130)) = box30243_15_gram5_run0 := by decide +kernel

private theorem box30243_15_gram5_run : box30243_15_gram4_left.bind (run row30243Orientation.signs 21 0x6084406364a88043a68140818031217064ba81757153a681b497a1847183845374538153543140316130) = box30243_15_gram5_run0 :=
  box30243_15_gram5_run0_eq

private def box30243_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram5_run0 0 0 3 4 (-8805735804240) false).map Grid.toRows)
private def box30243_15_gram5_left : Option (Grid 12) := box30243_15_gram5_leftRows.map Grid.ofRows
private theorem box30243_15_gram5_left_eq : splitChild? row30243Orientation.signs box30243_15_gram5_run0 0 0 3 4 (-8805735804240) false = box30243_15_gram5_left := by decide +kernel

private def box30243_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_15_gram5_run0 0 0 3 4 (-8805735804240) true).map Grid.toRows)
private def box30243_15_gram5_right : Option (Grid 12) := box30243_15_gram5_rightRows.map Grid.ofRows
private theorem box30243_15_gram5_right_eq : splitChild? row30243Orientation.signs box30243_15_gram5_run0 0 0 3 4 (-8805735804240) true = box30243_15_gram5_right := by decide +kernel

private def box30243_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram5_left.bind (run row30243Orientation.signs 18 0x61526542421064a8428682654063864365436143604364a8a68484536431543140314270))).map Grid.toRows)
private def box30243_15_gram6_run0 : Option (Grid 12) := box30243_15_gram6_run0Rows.map Grid.ofRows
private theorem box30243_15_gram6_run0_eq : (box30243_15_gram5_left.bind (run row30243Orientation.signs 18 0x61526542421064a8428682654063864365436143604364a8a68484536431543140314270)) = box30243_15_gram6_run0 := by decide +kernel

private theorem box30243_15_gram6_run : box30243_15_gram5_left.bind (run row30243Orientation.signs 18 0x61526542421064a8428682654063864365436143604364a8a68484536431543140314270) = box30243_15_gram6_run0 :=
  box30243_15_gram6_run0_eq

def box30243_15_gram6 : Tree 12 := .close 18 0x61526542421064a8428682654063864365436143604364a8a68484536431543140314270
private theorem box30243_15_gram6_checked : box30243_15_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box30243_15_gram6_run (by decide +kernel)

private def box30243_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram5_right.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa1868643764365436152a681653164baa186864365436152a6816431612064baa1868643654361436043a6816431612064a8b497a186a1848453745386436043643154316120))).map Grid.toRows)
private def box30243_15_gram7_run0 : Option (Grid 12) := box30243_15_gram7_run0Rows.map Grid.ofRows
private theorem box30243_15_gram7_run0_eq : (box30243_15_gram5_right.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa1868643764365436152a681653164baa186864365436152a6816431612064baa1868643654361436043a6816431612064a8b497a186a1848453745386436043643154316120)) = box30243_15_gram7_run0 := by decide +kernel

private def box30243_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram7_run0.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa18686437643))).map Grid.toRows)
private def box30243_15_gram7_run32 : Option (Grid 12) := box30243_15_gram7_run32Rows.map Grid.ofRows
private theorem box30243_15_gram7_run32_eq : (box30243_15_gram7_run0.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa18686437643)) = box30243_15_gram7_run32 := by decide +kernel

private def box30243_15_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram7_run32.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653))).map Grid.toRows)
private def box30243_15_gram7_run64 : Option (Grid 12) := box30243_15_gram7_run64Rows.map Grid.ofRows
private theorem box30243_15_gram7_run64_eq : (box30243_15_gram7_run32.bind (run row30243Orientation.signs 32 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653)) = box30243_15_gram7_run64 := by decide +kernel

private def box30243_15_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram7_run64.bind (run row30243Orientation.signs 1 0x5162))).map Grid.toRows)
private def box30243_15_gram7_run96 : Option (Grid 12) := box30243_15_gram7_run96Rows.map Grid.ofRows
private theorem box30243_15_gram7_run96_eq : (box30243_15_gram7_run64.bind (run row30243Orientation.signs 1 0x5162)) = box30243_15_gram7_run96 := by decide +kernel

private theorem box30243_15_gram7_run : box30243_15_gram5_right.bind (run row30243Orientation.signs 97 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa1868643764365436152a681653164baa186864365436152a6816431612064baa1868643654361436043a6816431612064a8b497a186a1848453745386436043643154316120) = box30243_15_gram7_run96 :=
  run_from_eq row30243Orientation.signs 32 65 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa1868643764365436152a681653164baa186864365436152a6816431612064baa1868643654361436043a6816431612064a8b497a186a1848453745386436043643154316120 box30243_15_gram7_run0_eq (run_from_eq row30243Orientation.signs 32 33 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa18686437643 box30243_15_gram7_run32_eq (run_from_eq row30243Orientation.signs 32 1 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653 box30243_15_gram7_run64_eq (box30243_15_gram7_run96_eq)))

def box30243_15_gram7 : Tree 12 := .close 97 0x5162615265422150421042868265405365436143504350626052546165316431316486737653405365436143604350435062615260526531421064bab47676a47653405365436043504350626152a6816531643164bab7a6a186867376534053654350626152a681653164baa186864365436152a6816531643164baa1868643764365436152a681653164baa186864365436152a6816431612064baa1868643654361436043a6816431612064a8b497a186a1848453745386436043643154316120
private theorem box30243_15_gram7_checked : box30243_15_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram7_run (by decide +kernel)

def box30243_15_gram5 : Tree 12 := .split 21 0x6084406364a88043a68140818031217064ba81757153a681b497a1847183845374538153543140316130 3 4 (-8805735804240) box30243_15_gram6 box30243_15_gram7
private theorem box30243_15_gram5_checked : box30243_15_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram5_run box30243_15_gram5_left_eq box30243_15_gram5_right_eq box30243_15_gram6_checked box30243_15_gram7_checked

private def box30243_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_15_gram4_right.bind (run row30243Orientation.signs 15 0x76a4a6847483867376538453745364537643a68143816451653154316130))).map Grid.toRows)
private def box30243_15_gram8_run0 : Option (Grid 12) := box30243_15_gram8_run0Rows.map Grid.ofRows
private theorem box30243_15_gram8_run0_eq : (box30243_15_gram4_right.bind (run row30243Orientation.signs 15 0x76a4a6847483867376538453745364537643a68143816451653154316130)) = box30243_15_gram8_run0 := by decide +kernel

private theorem box30243_15_gram8_run : box30243_15_gram4_right.bind (run row30243Orientation.signs 15 0x76a4a6847483867376538453745364537643a68143816451653154316130) = box30243_15_gram8_run0 :=
  box30243_15_gram8_run0_eq

def box30243_15_gram8 : Tree 12 := .close 15 0x76a4a6847483867376538453745364537643a68143816451653154316130
private theorem box30243_15_gram8_checked : box30243_15_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box30243_15_gram8_run (by decide +kernel)

def box30243_15_gram4 : Tree 12 := .split 9 0x643031848453745360535041543140315483 1 3 (62579895122232) box30243_15_gram5 box30243_15_gram8
private theorem box30243_15_gram4_checked : box30243_15_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30243_15_gram4_run box30243_15_gram4_left_eq box30243_15_gram4_right_eq box30243_15_gram5_checked box30243_15_gram8_checked

def box30243_15_gram2 : Tree 12 := .split 2 0x31848453 3 4 (-25613781454523) box30243_15_gram3 box30243_15_gram4
theorem box30243_15_gram2_checked : box30243_15_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_15_gram2_run box30243_15_gram2_left_eq box30243_15_gram2_right_eq box30243_15_gram3_checked box30243_15_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
