module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram220_run : box36647_7_gram190_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram190_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram190_right

private def box36647_7_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_right 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram220_left : Option (Grid 11) := box36647_7_gram220_leftRows.map Grid.ofRows
private theorem box36647_7_gram220_left_eq : splitChild? row36647Orientation.signs box36647_7_gram190_right 0 0 4 6 (-172313925735363) false = box36647_7_gram220_left := by decide +kernel

private def box36647_7_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram190_right 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram220_right : Option (Grid 11) := box36647_7_gram220_rightRows.map Grid.ofRows
private theorem box36647_7_gram220_right_eq : splitChild? row36647Orientation.signs box36647_7_gram190_right 0 0 4 6 (-172313925735363) true = box36647_7_gram220_right := by decide +kernel

private def box36647_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram220_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_7_gram221_run0 : Option (Grid 11) := box36647_7_gram221_run0Rows.map Grid.ofRows
private theorem box36647_7_gram221_run0_eq : (box36647_7_gram220_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_7_gram221_run0 := by decide +kernel

private theorem box36647_7_gram221_run : box36647_7_gram220_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_7_gram221_run0 :=
  box36647_7_gram221_run0_eq

private def box36647_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram221_run0 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram221_left : Option (Grid 11) := box36647_7_gram221_leftRows.map Grid.ofRows
private theorem box36647_7_gram221_left_eq : splitChild? row36647Orientation.signs box36647_7_gram221_run0 0 0 5 6 (121628468289456) false = box36647_7_gram221_left := by decide +kernel

private def box36647_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram221_run0 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram221_right : Option (Grid 11) := box36647_7_gram221_rightRows.map Grid.ofRows
private theorem box36647_7_gram221_right_eq : splitChild? row36647Orientation.signs box36647_7_gram221_run0 0 0 5 6 (121628468289456) true = box36647_7_gram221_right := by decide +kernel

private def box36647_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram221_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_7_gram222_run0 : Option (Grid 11) := box36647_7_gram222_run0Rows.map Grid.ofRows
private theorem box36647_7_gram222_run0_eq : (box36647_7_gram221_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_7_gram222_run0 := by decide +kernel

private theorem box36647_7_gram222_run : box36647_7_gram221_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_7_gram222_run0 :=
  box36647_7_gram222_run0_eq

private def box36647_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram222_run0 0 0 4 5 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram222_left : Option (Grid 11) := box36647_7_gram222_leftRows.map Grid.ofRows
private theorem box36647_7_gram222_left_eq : splitChild? row36647Orientation.signs box36647_7_gram222_run0 0 0 4 5 (83614375205027) false = box36647_7_gram222_left := by decide +kernel

private def box36647_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram222_run0 0 0 4 5 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram222_right : Option (Grid 11) := box36647_7_gram222_rightRows.map Grid.ofRows
private theorem box36647_7_gram222_right_eq : splitChild? row36647Orientation.signs box36647_7_gram222_run0 0 0 4 5 (83614375205027) true = box36647_7_gram222_right := by decide +kernel

private def box36647_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram222_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_7_gram223_run0 : Option (Grid 11) := box36647_7_gram223_run0Rows.map Grid.ofRows
private theorem box36647_7_gram223_run0_eq : (box36647_7_gram222_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_7_gram223_run0 := by decide +kernel

private theorem box36647_7_gram223_run : box36647_7_gram222_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_7_gram223_run0 :=
  box36647_7_gram223_run0_eq

private def box36647_7_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram223_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram223_left : Option (Grid 11) := box36647_7_gram223_leftRows.map Grid.ofRows
private theorem box36647_7_gram223_left_eq : splitChild? row36647Orientation.signs box36647_7_gram223_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram223_left := by decide +kernel

private def box36647_7_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram223_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram223_right : Option (Grid 11) := box36647_7_gram223_rightRows.map Grid.ofRows
private theorem box36647_7_gram223_right_eq : splitChild? row36647Orientation.signs box36647_7_gram223_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram223_right := by decide +kernel

private def box36647_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram223_left.bind (run row36647Orientation.signs 8 0xa052502131202154425142a621a661949154a49686949564))).map Grid.toRows)
private def box36647_7_gram224_run0 : Option (Grid 11) := box36647_7_gram224_run0Rows.map Grid.ofRows
private theorem box36647_7_gram224_run0_eq : (box36647_7_gram223_left.bind (run row36647Orientation.signs 8 0xa052502131202154425142a621a661949154a49686949564)) = box36647_7_gram224_run0 := by decide +kernel

private def box36647_7_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram224_run0.bind (run row36647Orientation.signs 4 0xa052502131202154))).map Grid.toRows)
private def box36647_7_gram224_run8 : Option (Grid 11) := box36647_7_gram224_run8Rows.map Grid.ofRows
private theorem box36647_7_gram224_run8_eq : (box36647_7_gram224_run0.bind (run row36647Orientation.signs 4 0xa052502131202154)) = box36647_7_gram224_run8 := by decide +kernel

private theorem box36647_7_gram224_run : box36647_7_gram223_left.bind (run row36647Orientation.signs 12 0xa052502131202154425142a621a661949154a49686949564) = box36647_7_gram224_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa052502131202154425142a621a661949154a49686949564 box36647_7_gram224_run0_eq (box36647_7_gram224_run8_eq)

private def box36647_7_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram224_run8 0 0 5 6 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram224_left : Option (Grid 11) := box36647_7_gram224_leftRows.map Grid.ofRows
private theorem box36647_7_gram224_left_eq : splitChild? row36647Orientation.signs box36647_7_gram224_run8 0 0 5 6 (108957103927980) false = box36647_7_gram224_left := by decide +kernel

private def box36647_7_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram224_run8 0 0 5 6 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram224_right : Option (Grid 11) := box36647_7_gram224_rightRows.map Grid.ofRows
private theorem box36647_7_gram224_right_eq : splitChild? row36647Orientation.signs box36647_7_gram224_run8 0 0 5 6 (108957103927980) true = box36647_7_gram224_right := by decide +kernel

private def box36647_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram224_left.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_7_gram225_run0 : Option (Grid 11) := box36647_7_gram225_run0Rows.map Grid.ofRows
private theorem box36647_7_gram225_run0_eq : (box36647_7_gram224_left.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195a465a265a16571652165956461546152)) = box36647_7_gram225_run0 := by decide +kernel

private def box36647_7_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run0.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195))).map Grid.toRows)
private def box36647_7_gram225_run8 : Option (Grid 11) := box36647_7_gram225_run8Rows.map Grid.ofRows
private theorem box36647_7_gram225_run8_eq : (box36647_7_gram225_run0.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195)) = box36647_7_gram225_run8 := by decide +kernel

private def box36647_7_gram225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run8.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a791))).map Grid.toRows)
private def box36647_7_gram225_run16 : Option (Grid 11) := box36647_7_gram225_run16Rows.map Grid.ofRows
private theorem box36647_7_gram225_run16_eq : (box36647_7_gram225_run8.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a791)) = box36647_7_gram225_run16 := by decide +kernel

private def box36647_7_gram225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run16.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a69276))).map Grid.toRows)
private def box36647_7_gram225_run24 : Option (Grid 11) := box36647_7_gram225_run24Rows.map Grid.ofRows
private theorem box36647_7_gram225_run24_eq : (box36647_7_gram225_run16.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a69276)) = box36647_7_gram225_run24 := by decide +kernel

private def box36647_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run24.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a761))).map Grid.toRows)
private def box36647_7_gram225_run32 : Option (Grid 11) := box36647_7_gram225_run32Rows.map Grid.ofRows
private theorem box36647_7_gram225_run32_eq : (box36647_7_gram225_run24.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a761)) = box36647_7_gram225_run32 := by decide +kernel

private def box36647_7_gram225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run32.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5))).map Grid.toRows)
private def box36647_7_gram225_run40 : Option (Grid 11) := box36647_7_gram225_run40Rows.map Grid.ofRows
private theorem box36647_7_gram225_run40_eq : (box36647_7_gram225_run32.bind (run row36647Orientation.signs 8 0x40a840757083807374928742a0617061821081a972a5)) = box36647_7_gram225_run40 := by decide +kernel

private def box36647_7_gram225_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram225_run40.bind (run row36647Orientation.signs 3 0x40a840757083))).map Grid.toRows)
private def box36647_7_gram225_run48 : Option (Grid 11) := box36647_7_gram225_run48Rows.map Grid.ofRows
private theorem box36647_7_gram225_run48_eq : (box36647_7_gram225_run40.bind (run row36647Orientation.signs 3 0x40a840757083)) = box36647_7_gram225_run48 := by decide +kernel

private theorem box36647_7_gram225_run : box36647_7_gram224_left.bind (run row36647Orientation.signs 51 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195a465a265a16571652165956461546152) = box36647_7_gram225_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195a465a265a16571652165956461546152 box36647_7_gram225_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195 box36647_7_gram225_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a791 box36647_7_gram225_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a69276 box36647_7_gram225_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a761 box36647_7_gram225_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x40a840757083807374928742a0617061821081a972a5 box36647_7_gram225_run40_eq (box36647_7_gram225_run48_eq))))))

def box36647_7_gram225 : Tree 11 := .close 51 0x40a840757083807374928742a0617061821081a972a5a765985471547492605276914081a76150618041a021502185a981a985a6927672a598a4915471542154a4526052a7917691a96176514051502142a674957195a465a265a16571652165956461546152
private theorem box36647_7_gram225_checked : box36647_7_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram224_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram225_run (by decide +kernel)

private def box36647_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram224_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a165216598649154615461522154a465a2654265956431203210))).map Grid.toRows)
private def box36647_7_gram226_run0 : Option (Grid 11) := box36647_7_gram226_run0Rows.map Grid.ofRows
private theorem box36647_7_gram226_run0_eq : (box36647_7_gram224_right.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a165216598649154615461522154a465a2654265956431203210)) = box36647_7_gram226_run0 := by decide +kernel

private def box36647_7_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram226_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a1652165986491546154))).map Grid.toRows)
private def box36647_7_gram226_run8 : Option (Grid 11) := box36647_7_gram226_run8Rows.map Grid.ofRows
private theorem box36647_7_gram226_run8_eq : (box36647_7_gram226_run0.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a1652165986491546154)) = box36647_7_gram226_run8 := by decide +kernel

private def box36647_7_gram226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram226_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051))).map Grid.toRows)
private def box36647_7_gram226_run16 : Option (Grid 11) := box36647_7_gram226_run16Rows.map Grid.ofRows
private theorem box36647_7_gram226_run16_eq : (box36647_7_gram226_run8.bind (run row36647Orientation.signs 8 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051)) = box36647_7_gram226_run16 := by decide +kernel

private def box36647_7_gram226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram226_run16.bind (run row36647Orientation.signs 7 0xa120a083a3428041321043a83184))).map Grid.toRows)
private def box36647_7_gram226_run24 : Option (Grid 11) := box36647_7_gram226_run24Rows.map Grid.ofRows
private theorem box36647_7_gram226_run24_eq : (box36647_7_gram226_run16.bind (run row36647Orientation.signs 7 0xa120a083a3428041321043a83184)) = box36647_7_gram226_run24 := by decide +kernel

private theorem box36647_7_gram226_run : box36647_7_gram224_right.bind (run row36647Orientation.signs 31 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a165216598649154615461522154a465a2654265956431203210) = box36647_7_gram226_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a165216598649154615461522154a465a2654265956431203210 box36647_7_gram226_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a1652165986491546154 box36647_7_gram226_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051 box36647_7_gram226_run16_eq (box36647_7_gram226_run24_eq)))

def box36647_7_gram226 : Tree 11 := .close 31 0xa120a083a3428041321043a83184a34281a943a8a39293a192a1a9614051a02150219276a165216598649154615461522154a465a2654265956431203210
private theorem box36647_7_gram226_checked : box36647_7_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram224_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram226_run (by decide +kernel)

def box36647_7_gram224 : Tree 11 := .split 12 0xa052502131202154425142a621a661949154a49686949564 5 6 (108957103927980) box36647_7_gram225 box36647_7_gram226
private theorem box36647_7_gram224_checked : box36647_7_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram223_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram224_run box36647_7_gram224_left_eq box36647_7_gram224_right_eq box36647_7_gram225_checked box36647_7_gram226_checked

private def box36647_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram223_right.bind (run row36647Orientation.signs 8 0x6542425142a62154a452425142a621a6a4656194))).map Grid.toRows)
private def box36647_7_gram227_run0 : Option (Grid 11) := box36647_7_gram227_run0Rows.map Grid.ofRows
private theorem box36647_7_gram227_run0_eq : (box36647_7_gram223_right.bind (run row36647Orientation.signs 8 0x6542425142a62154a452425142a621a6a4656194)) = box36647_7_gram227_run0 := by decide +kernel

private def box36647_7_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram227_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram227_run8 : Option (Grid 11) := box36647_7_gram227_run8Rows.map Grid.ofRows
private theorem box36647_7_gram227_run8_eq : (box36647_7_gram227_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram227_run8 := by decide +kernel

private theorem box36647_7_gram227_run : box36647_7_gram223_right.bind (run row36647Orientation.signs 10 0x6542425142a62154a452425142a621a6a4656194) = box36647_7_gram227_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425142a62154a452425142a621a6a4656194 box36647_7_gram227_run0_eq (box36647_7_gram227_run8_eq)

def box36647_7_gram227 : Tree 11 := .close 10 0x6542425142a62154a452425142a621a6a4656194
private theorem box36647_7_gram227_checked : box36647_7_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram227_run (by decide +kernel)

def box36647_7_gram223 : Tree 11 := .split 2 0x91549564 4 6 (-184985290096839) box36647_7_gram224 box36647_7_gram227
private theorem box36647_7_gram223_checked : box36647_7_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram222_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram223_run box36647_7_gram223_left_eq box36647_7_gram223_right_eq box36647_7_gram224_checked box36647_7_gram227_checked

private def box36647_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram222_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_7_gram228_run0 : Option (Grid 11) := box36647_7_gram228_run0Rows.map Grid.ofRows
private theorem box36647_7_gram228_run0_eq : (box36647_7_gram222_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_7_gram228_run0 := by decide +kernel

private theorem box36647_7_gram228_run : box36647_7_gram222_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_7_gram228_run0 :=
  box36647_7_gram228_run0_eq

private def box36647_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram228_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram228_left : Option (Grid 11) := box36647_7_gram228_leftRows.map Grid.ofRows
private theorem box36647_7_gram228_left_eq : splitChild? row36647Orientation.signs box36647_7_gram228_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram228_left := by decide +kernel

private def box36647_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram228_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram228_right : Option (Grid 11) := box36647_7_gram228_rightRows.map Grid.ofRows
private theorem box36647_7_gram228_right_eq : splitChild? row36647Orientation.signs box36647_7_gram228_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram228_right := by decide +kernel

private def box36647_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram228_left.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a964915442a6a4969276a4659864956486547654))).map Grid.toRows)
private def box36647_7_gram229_run0 : Option (Grid 11) := box36647_7_gram229_run0Rows.map Grid.ofRows
private theorem box36647_7_gram229_run0_eq : (box36647_7_gram228_left.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a964915442a6a4969276a4659864956486547654)) = box36647_7_gram229_run0 := by decide +kernel

private def box36647_7_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram229_run0.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a9649154))).map Grid.toRows)
private def box36647_7_gram229_run8 : Option (Grid 11) := box36647_7_gram229_run8Rows.map Grid.ofRows
private theorem box36647_7_gram229_run8_eq : (box36647_7_gram229_run0.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a9649154)) = box36647_7_gram229_run8 := by decide +kernel

private def box36647_7_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram229_run8.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154))).map Grid.toRows)
private def box36647_7_gram229_run16 : Option (Grid 11) := box36647_7_gram229_run16Rows.map Grid.ofRows
private theorem box36647_7_gram229_run16_eq : (box36647_7_gram229_run8.bind (run row36647Orientation.signs 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154)) = box36647_7_gram229_run16 := by decide +kernel

private def box36647_7_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram229_run16.bind (run row36647Orientation.signs 8 0x3120321082a921543120321042962154))).map Grid.toRows)
private def box36647_7_gram229_run24 : Option (Grid 11) := box36647_7_gram229_run24Rows.map Grid.ofRows
private theorem box36647_7_gram229_run24_eq : (box36647_7_gram229_run16.bind (run row36647Orientation.signs 8 0x3120321082a921543120321042962154)) = box36647_7_gram229_run24 := by decide +kernel

private theorem box36647_7_gram229_run : box36647_7_gram228_left.bind (run row36647Orientation.signs 32 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a964915442a6a4969276a4659864956486547654) = box36647_7_gram229_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a964915442a6a4969276a4659864956486547654 box36647_7_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a9649154 box36647_7_gram229_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x3120321082a92154312032104296215492a1a961312082a64296618482542154 box36647_7_gram229_run16_eq (box36647_7_gram229_run24_eq)))

private def box36647_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram229_run24 0 0 5 6 (108957103927980) false).map Grid.toRows)
private def box36647_7_gram229_left : Option (Grid 11) := box36647_7_gram229_leftRows.map Grid.ofRows
private theorem box36647_7_gram229_left_eq : splitChild? row36647Orientation.signs box36647_7_gram229_run24 0 0 5 6 (108957103927980) false = box36647_7_gram229_left := by decide +kernel

private def box36647_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram229_run24 0 0 5 6 (108957103927980) true).map Grid.toRows)
private def box36647_7_gram229_right : Option (Grid 11) := box36647_7_gram229_rightRows.map Grid.ofRows
private theorem box36647_7_gram229_right_eq : splitChild? row36647Orientation.signs box36647_7_gram229_run24 0 0 5 6 (108957103927980) true = box36647_7_gram229_right := by decide +kernel

private def box36647_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram229_left.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465a265a165216595646154615231203210))).map Grid.toRows)
private def box36647_7_gram230_run0 : Option (Grid 11) := box36647_7_gram230_run0Rows.map Grid.ofRows
private theorem box36647_7_gram230_run0_eq : (box36647_7_gram229_left.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465a265a165216595646154615231203210)) = box36647_7_gram230_run0 := by decide +kernel

private def box36647_7_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run0.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465))).map Grid.toRows)
private def box36647_7_gram230_run8 : Option (Grid 11) := box36647_7_gram230_run8Rows.map Grid.ofRows
private theorem box36647_7_gram230_run8_eq : (box36647_7_gram230_run0.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465)) = box36647_7_gram230_run8 := by decide +kernel

private def box36647_7_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run8.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692))).map Grid.toRows)
private def box36647_7_gram230_run16 : Option (Grid 11) := box36647_7_gram230_run16Rows.map Grid.ofRows
private theorem box36647_7_gram230_run16_eq : (box36647_7_gram230_run8.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692)) = box36647_7_gram230_run16 := by decide +kernel

private def box36647_7_gram230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run16.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961))).map Grid.toRows)
private def box36647_7_gram230_run24 : Option (Grid 11) := box36647_7_gram230_run24Rows.map Grid.ofRows
private theorem box36647_7_gram230_run24_eq : (box36647_7_gram230_run16.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961)) = box36647_7_gram230_run24 := by decide +kernel

private def box36647_7_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run24.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a571953184))).map Grid.toRows)
private def box36647_7_gram230_run32 : Option (Grid 11) := box36647_7_gram230_run32Rows.map Grid.ofRows
private theorem box36647_7_gram230_run32_eq : (box36647_7_gram230_run24.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a571953184)) = box36647_7_gram230_run32 := by decide +kernel

private def box36647_7_gram230_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run32.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120))).map Grid.toRows)
private def box36647_7_gram230_run40 : Option (Grid 11) := box36647_7_gram230_run40Rows.map Grid.ofRows
private theorem box36647_7_gram230_run40_eq : (box36647_7_gram230_run32.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120)) = box36647_7_gram230_run40 := by decide +kernel

private def box36647_7_gram230_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run40.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a874969276))).map Grid.toRows)
private def box36647_7_gram230_run48 : Option (Grid 11) := box36647_7_gram230_run48Rows.map Grid.ofRows
private theorem box36647_7_gram230_run48_eq : (box36647_7_gram230_run40.bind (run row36647Orientation.signs 8 0x2175216565947184957471547243749287327432321043a874969276)) = box36647_7_gram230_run48 := by decide +kernel

private def box36647_7_gram230_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram230_run48.bind (run row36647Orientation.signs 6 0x217521656594718495747154))).map Grid.toRows)
private def box36647_7_gram230_run56 : Option (Grid 11) := box36647_7_gram230_run56Rows.map Grid.ofRows
private theorem box36647_7_gram230_run56_eq : (box36647_7_gram230_run48.bind (run row36647Orientation.signs 6 0x217521656594718495747154)) = box36647_7_gram230_run56 := by decide +kernel

private theorem box36647_7_gram230_run : box36647_7_gram229_left.bind (run row36647Orientation.signs 62 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465a265a165216595646154615231203210) = box36647_7_gram230_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465a265a165216595646154615231203210 box36647_7_gram230_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465 box36647_7_gram230_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692 box36647_7_gram230_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961 box36647_7_gram230_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a571953184 box36647_7_gram230_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120 box36647_7_gram230_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x2175216565947184957471547243749287327432321043a874969276 box36647_7_gram230_run48_eq (box36647_7_gram230_run56_eq)))))))

def box36647_7_gram230 : Tree 11 := .close 62 0x2175216565947184957471547243749287327432321043a87496927672a53184a7924382a34292a176913120321082a981a943a8927672a57195318498549154a7927692a34292a1a791a961956185a981a943a89276915471547692a392a45293a192a1a961956142a6a465a265a165216595646154615231203210
private theorem box36647_7_gram230_checked : box36647_7_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram229_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram230_run (by decide +kernel)

private def box36647_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram229_right.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a16571656184956486549154615295428542956150213210))).map Grid.toRows)
private def box36647_7_gram231_run0 : Option (Grid 11) := box36647_7_gram231_run0Rows.map Grid.ofRows
private theorem box36647_7_gram231_run0_eq : (box36647_7_gram229_right.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a16571656184956486549154615295428542956150213210)) = box36647_7_gram231_run0 := by decide +kernel

private def box36647_7_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run0.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a165716561849564))).map Grid.toRows)
private def box36647_7_gram231_run8 : Option (Grid 11) := box36647_7_gram231_run8Rows.map Grid.ofRows
private theorem box36647_7_gram231_run8_eq : (box36647_7_gram231_run0.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a165716561849564)) = box36647_7_gram231_run8 := by decide +kernel

private def box36647_7_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run8.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a961))).map Grid.toRows)
private def box36647_7_gram231_run16 : Option (Grid 11) := box36647_7_gram231_run16Rows.map Grid.ofRows
private theorem box36647_7_gram231_run16_eq : (box36647_7_gram231_run8.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a961)) = box36647_7_gram231_run16 := by decide +kernel

private def box36647_7_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run16.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a1657694))).map Grid.toRows)
private def box36647_7_gram231_run24 : Option (Grid 11) := box36647_7_gram231_run24Rows.map Grid.ofRows
private theorem box36647_7_gram231_run24_eq : (box36647_7_gram231_run16.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a1657694)) = box36647_7_gram231_run24 := by decide +kernel

private def box36647_7_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run24.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a9))).map Grid.toRows)
private def box36647_7_gram231_run32 : Option (Grid 11) := box36647_7_gram231_run32Rows.map Grid.ofRows
private theorem box36647_7_gram231_run32_eq : (box36647_7_gram231_run24.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a9)) = box36647_7_gram231_run32 := by decide +kernel

private def box36647_7_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run32.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742))).map Grid.toRows)
private def box36647_7_gram231_run40 : Option (Grid 11) := box36647_7_gram231_run40Rows.map Grid.ofRows
private theorem box36647_7_gram231_run40_eq : (box36647_7_gram231_run32.bind (run row36647Orientation.signs 8 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742)) = box36647_7_gram231_run40 := by decide +kernel

private def box36647_7_gram231_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run40.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769432748754915471547492748243829562))).map Grid.toRows)
private def box36647_7_gram231_run48 : Option (Grid 11) := box36647_7_gram231_run48Rows.map Grid.ofRows
private theorem box36647_7_gram231_run48_eq : (box36647_7_gram231_run40.bind (run row36647Orientation.signs 8 0x32103197328772a5a765769432748754915471547492748243829562)) = box36647_7_gram231_run48 := by decide +kernel

private def box36647_7_gram231_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram231_run48.bind (run row36647Orientation.signs 6 0x32103197328772a5a7657694))).map Grid.toRows)
private def box36647_7_gram231_run56 : Option (Grid 11) := box36647_7_gram231_run56Rows.map Grid.ofRows
private theorem box36647_7_gram231_run56_eq : (box36647_7_gram231_run48.bind (run row36647Orientation.signs 6 0x32103197328772a5a7657694)) = box36647_7_gram231_run56 := by decide +kernel

private theorem box36647_7_gram231_run : box36647_7_gram229_right.bind (run row36647Orientation.signs 62 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a16571656184956486549154615295428542956150213210) = box36647_7_gram231_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a16571656184956486549154615295428542956150213210 box36647_7_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a165716561849564 box36647_7_gram231_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a961 box36647_7_gram231_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a1657694 box36647_7_gram231_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a9 box36647_7_gram231_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742 box36647_7_gram231_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x32103197328772a5a765769432748754915471547492748243829562 box36647_7_gram231_run48_eq (box36647_7_gram231_run56_eq)))))))

def box36647_7_gram231 : Tree 11 := .close 62 0x32103197328772a5a7657694327487549154715474927482438295628732324093a843a84296927672a58742a34292a1a79176914081a961804185a982a981a94296927674957195a165769461849864915443729562a45292a1a9617451405186a5a265a16571656184956486549154615295428542956150213210
private theorem box36647_7_gram231_checked : box36647_7_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram231_run (by decide +kernel)

def box36647_7_gram229 : Tree 11 := .split 32 0x3120321082a92154312032104296215492a1a961312082a64296618482542154615292a14251854181a921a9a964915442a6a4969276a4659864956486547654 5 6 (108957103927980) box36647_7_gram230 box36647_7_gram231
private theorem box36647_7_gram229_checked : box36647_7_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram229_run box36647_7_gram229_left_eq box36647_7_gram229_right_eq box36647_7_gram230_checked box36647_7_gram231_checked

private def box36647_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram228_right.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154425121a942a69276a465a96495647654))).map Grid.toRows)
private def box36647_7_gram232_run0 : Option (Grid 11) := box36647_7_gram232_run0Rows.map Grid.ofRows
private theorem box36647_7_gram232_run0_eq : (box36647_7_gram228_right.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154425121a942a69276a465a96495647654)) = box36647_7_gram232_run0 := by decide +kernel

private def box36647_7_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram232_run0.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154))).map Grid.toRows)
private def box36647_7_gram232_run8 : Option (Grid 11) := box36647_7_gram232_run8Rows.map Grid.ofRows
private theorem box36647_7_gram232_run8_eq : (box36647_7_gram232_run0.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154)) = box36647_7_gram232_run8 := by decide +kernel

private def box36647_7_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram232_run8.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2))).map Grid.toRows)
private def box36647_7_gram232_run16 : Option (Grid 11) := box36647_7_gram232_run16Rows.map Grid.ofRows
private theorem box36647_7_gram232_run16_eq : (box36647_7_gram232_run8.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2)) = box36647_7_gram232_run16 := by decide +kernel

private def box36647_7_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram232_run16.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961))).map Grid.toRows)
private def box36647_7_gram232_run24 : Option (Grid 11) := box36647_7_gram232_run24Rows.map Grid.ofRows
private theorem box36647_7_gram232_run24_eq : (box36647_7_gram232_run16.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5a795719595a4956293a192a1a791a961)) = box36647_7_gram232_run24 := by decide +kernel

private def box36647_7_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram232_run24.bind (run row36647Orientation.signs 6 0x321032973197927676a572a5))).map Grid.toRows)
private def box36647_7_gram232_run32 : Option (Grid 11) := box36647_7_gram232_run32Rows.map Grid.ofRows
private theorem box36647_7_gram232_run32_eq : (box36647_7_gram232_run24.bind (run row36647Orientation.signs 6 0x321032973197927676a572a5)) = box36647_7_gram232_run32 := by decide +kernel

private theorem box36647_7_gram232_run : box36647_7_gram228_right.bind (run row36647Orientation.signs 38 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154425121a942a69276a465a96495647654) = box36647_7_gram232_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154425121a942a69276a465a96495647654 box36647_7_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154 box36647_7_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2 box36647_7_gram232_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x321032973197927676a572a5a795719595a4956293a192a1a791a961 box36647_7_gram232_run24_eq (box36647_7_gram232_run32_eq))))

def box36647_7_gram232 : Tree 11 := .close 38 0x321032973197927676a572a5a795719595a4956293a192a1a791a961a46131203210a16591647154615474a2a462a452615265424251312091542154425121a942a69276a465a96495647654
private theorem box36647_7_gram232_checked : box36647_7_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram228_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram232_run (by decide +kernel)

def box36647_7_gram228 : Tree 11 := .split 2 0x91549564 4 6 (-184985290096839) box36647_7_gram229 box36647_7_gram232
private theorem box36647_7_gram228_checked : box36647_7_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram222_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram228_run box36647_7_gram228_left_eq box36647_7_gram228_right_eq box36647_7_gram229_checked box36647_7_gram232_checked

def box36647_7_gram222 : Tree 11 := .split 1 0xa265 4 5 (83614375205027) box36647_7_gram223 box36647_7_gram228
private theorem box36647_7_gram222_checked : box36647_7_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram221_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram222_run box36647_7_gram222_left_eq box36647_7_gram222_right_eq box36647_7_gram223_checked box36647_7_gram228_checked

private def box36647_7_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram221_right.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a465a2659864956486547652))).map Grid.toRows)
private def box36647_7_gram233_run0 : Option (Grid 11) := box36647_7_gram233_run0Rows.map Grid.ofRows
private theorem box36647_7_gram233_run0_eq : (box36647_7_gram221_right.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a465a2659864956486547652)) = box36647_7_gram233_run0 := by decide +kernel

private def box36647_7_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a964))).map Grid.toRows)
private def box36647_7_gram233_run8 : Option (Grid 11) := box36647_7_gram233_run8Rows.map Grid.ofRows
private theorem box36647_7_gram233_run8_eq : (box36647_7_gram233_run0.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a964)) = box36647_7_gram233_run8 := by decide +kernel

private def box36647_7_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a14251))).map Grid.toRows)
private def box36647_7_gram233_run16 : Option (Grid 11) := box36647_7_gram233_run16Rows.map Grid.ofRows
private theorem box36647_7_gram233_run16_eq : (box36647_7_gram233_run8.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a14251)) = box36647_7_gram233_run16 := by decide +kernel

private def box36647_7_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296))).map Grid.toRows)
private def box36647_7_gram233_run24 : Option (Grid 11) := box36647_7_gram233_run24Rows.map Grid.ofRows
private theorem box36647_7_gram233_run24_eq : (box36647_7_gram233_run16.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296)) = box36647_7_gram233_run24 := by decide +kernel

private def box36647_7_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_run24.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a14251))).map Grid.toRows)
private def box36647_7_gram233_run32 : Option (Grid 11) := box36647_7_gram233_run32Rows.map Grid.ofRows
private theorem box36647_7_gram233_run32_eq : (box36647_7_gram233_run24.bind (run row36647Orientation.signs 8 0x81a921a94296a964a45292a1425121a94296a964a45292a14251)) = box36647_7_gram233_run32 := by decide +kernel

private def box36647_7_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_run32.bind (run row36647Orientation.signs 5 0x81a921a94296a964a452))).map Grid.toRows)
private def box36647_7_gram233_run40 : Option (Grid 11) := box36647_7_gram233_run40Rows.map Grid.ofRows
private theorem box36647_7_gram233_run40_eq : (box36647_7_gram233_run32.bind (run row36647Orientation.signs 5 0x81a921a94296a964a452)) = box36647_7_gram233_run40 := by decide +kernel

private theorem box36647_7_gram233_run : box36647_7_gram221_right.bind (run row36647Orientation.signs 45 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a465a2659864956486547652) = box36647_7_gram233_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a465a2659864956486547652 box36647_7_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a964 box36647_7_gram233_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a14251 box36647_7_gram233_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296 box36647_7_gram233_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x81a921a94296a964a45292a1425121a94296a964a45292a14251 box36647_7_gram233_run32_eq (box36647_7_gram233_run40_eq)))))

private def box36647_7_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram233_run40 0 0 4 5 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram233_left : Option (Grid 11) := box36647_7_gram233_leftRows.map Grid.ofRows
private theorem box36647_7_gram233_left_eq : splitChild? row36647Orientation.signs box36647_7_gram233_run40 0 0 4 5 (83614375205027) false = box36647_7_gram233_left := by decide +kernel

private def box36647_7_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram233_run40 0 0 4 5 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram233_right : Option (Grid 11) := box36647_7_gram233_rightRows.map Grid.ofRows
private theorem box36647_7_gram233_right_eq : splitChild? row36647Orientation.signs box36647_7_gram233_run40 0 0 4 5 (83614375205027) true = box36647_7_gram233_right := by decide +kernel

private def box36647_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_left.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154615292a1425182a69564915421544251))).map Grid.toRows)
private def box36647_7_gram234_run0 : Option (Grid 11) := box36647_7_gram234_run0Rows.map Grid.ofRows
private theorem box36647_7_gram234_run0_eq : (box36647_7_gram233_left.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154615292a1425182a69564915421544251)) = box36647_7_gram234_run0 := by decide +kernel

private def box36647_7_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run0.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154))).map Grid.toRows)
private def box36647_7_gram234_run8 : Option (Grid 11) := box36647_7_gram234_run8Rows.map Grid.ofRows
private theorem box36647_7_gram234_run8_eq : (box36647_7_gram234_run0.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154)) = box36647_7_gram234_run8 := by decide +kernel

private def box36647_7_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run8.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9))).map Grid.toRows)
private def box36647_7_gram234_run16 : Option (Grid 11) := box36647_7_gram234_run16Rows.map Grid.ofRows
private theorem box36647_7_gram234_run16_eq : (box36647_7_gram234_run8.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9)) = box36647_7_gram234_run16 := by decide +kernel

private def box36647_7_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run16.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152))).map Grid.toRows)
private def box36647_7_gram234_run24 : Option (Grid 11) := box36647_7_gram234_run24Rows.map Grid.ofRows
private theorem box36647_7_gram234_run24_eq : (box36647_7_gram234_run16.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152)) = box36647_7_gram234_run24 := by decide +kernel

private def box36647_7_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run24.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a9429691542154956261529842))).map Grid.toRows)
private def box36647_7_gram234_run32 : Option (Grid 11) := box36647_7_gram234_run32Rows.map Grid.ofRows
private theorem box36647_7_gram234_run32_eq : (box36647_7_gram234_run24.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a9429691542154956261529842)) = box36647_7_gram234_run32 := by decide +kernel

private def box36647_7_gram234_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run32.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120))).map Grid.toRows)
private def box36647_7_gram234_run40 : Option (Grid 11) := box36647_7_gram234_run40Rows.map Grid.ofRows
private theorem box36647_7_gram234_run40_eq : (box36647_7_gram234_run32.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120)) = box36647_7_gram234_run40 := by decide +kernel

private def box36647_7_gram234_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run40.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a942969276716598549154215476929562))).map Grid.toRows)
private def box36647_7_gram234_run48 : Option (Grid 11) := box36647_7_gram234_run48Rows.map Grid.ofRows
private theorem box36647_7_gram234_run48_eq : (box36647_7_gram234_run40.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a942969276716598549154215476929562)) = box36647_7_gram234_run48 := by decide +kernel

private def box36647_7_gram234_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run48.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a9))).map Grid.toRows)
private def box36647_7_gram234_run56 : Option (Grid 11) := box36647_7_gram234_run56Rows.map Grid.ofRows
private theorem box36647_7_gram234_run56_eq : (box36647_7_gram234_run48.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a9)) = box36647_7_gram234_run56 := by decide +kernel

private def box36647_7_gram234_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run56.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1))).map Grid.toRows)
private def box36647_7_gram234_run64 : Option (Grid 11) := box36647_7_gram234_run64Rows.map Grid.ofRows
private theorem box36647_7_gram234_run64_eq : (box36647_7_gram234_run56.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1)) = box36647_7_gram234_run64 := by decide +kernel

private def box36647_7_gram234_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run64.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a99276))).map Grid.toRows)
private def box36647_7_gram234_run72 : Option (Grid 11) := box36647_7_gram234_run72Rows.map Grid.ofRows
private theorem box36647_7_gram234_run72_eq : (box36647_7_gram234_run64.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a99276)) = box36647_7_gram234_run72 := by decide +kernel

private def box36647_7_gram234_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run72.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a392))).map Grid.toRows)
private def box36647_7_gram234_run80 : Option (Grid 11) := box36647_7_gram234_run80Rows.map Grid.ofRows
private theorem box36647_7_gram234_run80_eq : (box36647_7_gram234_run72.bind (run row36647Orientation.signs 8 0xa120a083a34243828210321082a943a842963184985481548054a492a392)) = box36647_7_gram234_run80 := by decide +kernel

private def box36647_7_gram234_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram234_run80.bind (run row36647Orientation.signs 7 0xa120a083a34243828210321082a9))).map Grid.toRows)
private def box36647_7_gram234_run88 : Option (Grid 11) := box36647_7_gram234_run88Rows.map Grid.ofRows
private theorem box36647_7_gram234_run88_eq : (box36647_7_gram234_run80.bind (run row36647Orientation.signs 7 0xa120a083a34243828210321082a9)) = box36647_7_gram234_run88 := by decide +kernel

private theorem box36647_7_gram234_run : box36647_7_gram233_left.bind (run row36647Orientation.signs 95 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154615292a1425182a69564915421544251) = box36647_7_gram234_run88 :=
  run_from_eq row36647Orientation.signs 8 87 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154615292a1425182a69564915421544251 box36647_7_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 79 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154 box36647_7_gram234_run8_eq (run_from_eq row36647Orientation.signs 8 71 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9 box36647_7_gram234_run16_eq (run_from_eq row36647Orientation.signs 8 63 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152 box36647_7_gram234_run24_eq (run_from_eq row36647Orientation.signs 8 55 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a9429691542154956261529842 box36647_7_gram234_run32_eq (run_from_eq row36647Orientation.signs 8 47 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120 box36647_7_gram234_run40_eq (run_from_eq row36647Orientation.signs 8 39 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a942969276716598549154215476929562 box36647_7_gram234_run48_eq (run_from_eq row36647Orientation.signs 8 31 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a9 box36647_7_gram234_run56_eq (run_from_eq row36647Orientation.signs 8 23 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1 box36647_7_gram234_run64_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a99276 box36647_7_gram234_run72_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a083a34243828210321082a943a842963184985481548054a492a392 box36647_7_gram234_run80_eq (box36647_7_gram234_run88_eq)))))))))))

def box36647_7_gram234 : Tree 11 := .close 95 0xa120a083a34243828210321082a943a842963184985481548054a492a3929382a02150213120321085a982a9927698542154769243729562a452954292a1a96174514051804150213120321085a94296927671659854915421547692956261529542504292a1a961405150213120321085a942969154215495626152984292a1a961429682549154215495626152a05292a1a96185415021312082a981a9429691542154956292a1a96142969154615292a1425182a69564915421544251
private theorem box36647_7_gram234_checked : box36647_7_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram233_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram234_run (by decide +kernel)

private def box36647_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram233_right.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a96498649564865491542154a45261524251))).map Grid.toRows)
private def box36647_7_gram235_run0 : Option (Grid 11) := box36647_7_gram235_run0Rows.map Grid.ofRows
private theorem box36647_7_gram235_run0_eq : (box36647_7_gram233_right.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a96498649564865491542154a45261524251)) = box36647_7_gram235_run0 := by decide +kernel

private def box36647_7_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run0.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a964))).map Grid.toRows)
private def box36647_7_gram235_run8 : Option (Grid 11) := box36647_7_gram235_run8Rows.map Grid.ofRows
private theorem box36647_7_gram235_run8_eq : (box36647_7_gram235_run0.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a964)) = box36647_7_gram235_run8 := by decide +kernel

private def box36647_7_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run8.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251))).map Grid.toRows)
private def box36647_7_gram235_run16 : Option (Grid 11) := box36647_7_gram235_run16Rows.map Grid.ofRows
private theorem box36647_7_gram235_run16_eq : (box36647_7_gram235_run8.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251)) = box36647_7_gram235_run16 := by decide +kernel

private def box36647_7_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run16.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154))).map Grid.toRows)
private def box36647_7_gram235_run24 : Option (Grid 11) := box36647_7_gram235_run24Rows.map Grid.ofRows
private theorem box36647_7_gram235_run24_eq : (box36647_7_gram235_run16.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154)) = box36647_7_gram235_run24 := by decide +kernel

private def box36647_7_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run24.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a9))).map Grid.toRows)
private def box36647_7_gram235_run32 : Option (Grid 11) := box36647_7_gram235_run32Rows.map Grid.ofRows
private theorem box36647_7_gram235_run32_eq : (box36647_7_gram235_run24.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a9)) = box36647_7_gram235_run32 := by decide +kernel

private def box36647_7_gram235_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run32.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842))).map Grid.toRows)
private def box36647_7_gram235_run40 : Option (Grid 11) := box36647_7_gram235_run40Rows.map Grid.ofRows
private theorem box36647_7_gram235_run40_eq : (box36647_7_gram235_run32.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842)) = box36647_7_gram235_run40 := by decide +kernel

private def box36647_7_gram235_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run40.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184))).map Grid.toRows)
private def box36647_7_gram235_run48 : Option (Grid 11) := box36647_7_gram235_run48Rows.map Grid.ofRows
private theorem box36647_7_gram235_run48_eq : (box36647_7_gram235_run40.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184)) = box36647_7_gram235_run48 := by decide +kernel

private def box36647_7_gram235_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run48.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a342))).map Grid.toRows)
private def box36647_7_gram235_run56 : Option (Grid 11) := box36647_7_gram235_run56Rows.map Grid.ofRows
private theorem box36647_7_gram235_run56_eq : (box36647_7_gram235_run48.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a342)) = box36647_7_gram235_run56 := by decide +kernel

private def box36647_7_gram235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run56.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a842969276749571959154))).map Grid.toRows)
private def box36647_7_gram235_run64 : Option (Grid 11) := box36647_7_gram235_run64Rows.map Grid.ofRows
private theorem box36647_7_gram235_run64_eq : (box36647_7_gram235_run56.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a842969276749571959154)) = box36647_7_gram235_run64 := by decide +kernel

private def box36647_7_gram235_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run64.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a96131203210))).map Grid.toRows)
private def box36647_7_gram235_run72 : Option (Grid 11) := box36647_7_gram235_run72Rows.map Grid.ofRows
private theorem box36647_7_gram235_run72_eq : (box36647_7_gram235_run64.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a96131203210)) = box36647_7_gram235_run72 := by decide +kernel

private def box36647_7_gram235_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run72.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382))).map Grid.toRows)
private def box36647_7_gram235_run80 : Option (Grid 11) := box36647_7_gram235_run80Rows.map Grid.ofRows
private theorem box36647_7_gram235_run80_eq : (box36647_7_gram235_run72.bind (run row36647Orientation.signs 8 0x547374537492435153413120321043a85397927632a4a4924382)) = box36647_7_gram235_run80 := by decide +kernel

private def box36647_7_gram235_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram235_run80.bind (run row36647Orientation.signs 5 0x54737453749243515341))).map Grid.toRows)
private def box36647_7_gram235_run88 : Option (Grid 11) := box36647_7_gram235_run88Rows.map Grid.ofRows
private theorem box36647_7_gram235_run88_eq : (box36647_7_gram235_run80.bind (run row36647Orientation.signs 5 0x54737453749243515341)) = box36647_7_gram235_run88 := by decide +kernel

private theorem box36647_7_gram235_run : box36647_7_gram233_right.bind (run row36647Orientation.signs 93 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a96498649564865491542154a45261524251) = box36647_7_gram235_run88 :=
  run_from_eq row36647Orientation.signs 8 85 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a96498649564865491542154a45261524251 box36647_7_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 77 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a964 box36647_7_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 69 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251 box36647_7_gram235_run16_eq (run_from_eq row36647Orientation.signs 8 61 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154 box36647_7_gram235_run24_eq (run_from_eq row36647Orientation.signs 8 53 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a9 box36647_7_gram235_run32_eq (run_from_eq row36647Orientation.signs 8 45 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842 box36647_7_gram235_run40_eq (run_from_eq row36647Orientation.signs 8 37 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184 box36647_7_gram235_run48_eq (run_from_eq row36647Orientation.signs 8 29 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a342 box36647_7_gram235_run56_eq (run_from_eq row36647Orientation.signs 8 21 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a842969276749571959154 box36647_7_gram235_run64_eq (run_from_eq row36647Orientation.signs 8 13 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a96131203210 box36647_7_gram235_run72_eq (run_from_eq row36647Orientation.signs 8 5 0x547374537492435153413120321043a85397927632a4a4924382 box36647_7_gram235_run80_eq (box36647_7_gram235_run88_eq)))))))))))

def box36647_7_gram235 : Tree 11 := .close 93 0x547374537492435153413120321043a85397927632a4a4924382a4529542a34292a17691a9613120321082a993a843a8429692767495719591547692a4929562a452615298429542a34292a1a9613120321082a9429692766184825491542154769243729562a4529842954292a1a96185413120321082a981a94296927692a476946184825491542154a4929562a4526152a94292a1a9614251312081a982a64296746592a46184a96498649564865491542154a45261524251
private theorem box36647_7_gram235_checked : box36647_7_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram233_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram235_run (by decide +kernel)

def box36647_7_gram233 : Tree 11 := .split 45 0x81a921a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a14296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a465a2659864956486547652 4 5 (83614375205027) box36647_7_gram234 box36647_7_gram235
private theorem box36647_7_gram233_checked : box36647_7_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram221_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram233_run box36647_7_gram233_left_eq box36647_7_gram233_right_eq box36647_7_gram234_checked box36647_7_gram235_checked

def box36647_7_gram221 : Tree 11 := .split 1 0xa496 5 6 (121628468289456) box36647_7_gram222 box36647_7_gram233
private theorem box36647_7_gram221_checked : box36647_7_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram220_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram221_run box36647_7_gram221_left_eq box36647_7_gram221_right_eq box36647_7_gram222_checked box36647_7_gram233_checked

private theorem box36647_7_gram236_run : box36647_7_gram220_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram220_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram220_right

private def box36647_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram220_right 0 0 5 6 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram236_left : Option (Grid 11) := box36647_7_gram236_leftRows.map Grid.ofRows
private theorem box36647_7_gram236_left_eq : splitChild? row36647Orientation.signs box36647_7_gram220_right 0 0 5 6 (121628468289456) false = box36647_7_gram236_left := by decide +kernel

private def box36647_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram220_right 0 0 5 6 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram236_right : Option (Grid 11) := box36647_7_gram236_rightRows.map Grid.ofRows
private theorem box36647_7_gram236_right_eq : splitChild? row36647Orientation.signs box36647_7_gram220_right 0 0 5 6 (121628468289456) true = box36647_7_gram236_right := by decide +kernel

private def box36647_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram236_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194a45264526542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_7_gram237_run0 : Option (Grid 11) := box36647_7_gram237_run0Rows.map Grid.ofRows
private theorem box36647_7_gram237_run0_eq : (box36647_7_gram236_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194a45264526542425121a642656194915442a6a2659564)) = box36647_7_gram237_run0 := by decide +kernel

private def box36647_7_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram237_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194a45264526542))).map Grid.toRows)
private def box36647_7_gram237_run8 : Option (Grid 11) := box36647_7_gram237_run8Rows.map Grid.ofRows
private theorem box36647_7_gram237_run8_eq : (box36647_7_gram237_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a465a2656194a45264526542)) = box36647_7_gram237_run8 := by decide +kernel

private def box36647_7_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram237_run8.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram237_run16 : Option (Grid 11) := box36647_7_gram237_run16Rows.map Grid.ofRows
private theorem box36647_7_gram237_run16_eq : (box36647_7_gram237_run8.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram237_run16 := by decide +kernel

private theorem box36647_7_gram237_run : box36647_7_gram236_left.bind (run row36647Orientation.signs 18 0x6542425142a621a6a465a2656194a45264526542425121a642656194915442a6a2659564) = box36647_7_gram237_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6542425142a621a6a465a2656194a45264526542425121a642656194915442a6a2659564 box36647_7_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425142a621a6a465a2656194a45264526542 box36647_7_gram237_run8_eq (box36647_7_gram237_run16_eq))

def box36647_7_gram237 : Tree 11 := .close 18 0x6542425142a621a6a465a2656194a45264526542425121a642656194915442a6a2659564
private theorem box36647_7_gram237_checked : box36647_7_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram237_run (by decide +kernel)

private def box36647_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram236_right.bind (run row36647Orientation.signs 8 0x429692a1a96491546152927621a5a26595647652))).map Grid.toRows)
private def box36647_7_gram238_run0 : Option (Grid 11) := box36647_7_gram238_run0Rows.map Grid.ofRows
private theorem box36647_7_gram238_run0_eq : (box36647_7_gram236_right.bind (run row36647Orientation.signs 8 0x429692a1a96491546152927621a5a26595647652)) = box36647_7_gram238_run0 := by decide +kernel

private def box36647_7_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram238_run0.bind (run row36647Orientation.signs 2 0x429692a1))).map Grid.toRows)
private def box36647_7_gram238_run8 : Option (Grid 11) := box36647_7_gram238_run8Rows.map Grid.ofRows
private theorem box36647_7_gram238_run8_eq : (box36647_7_gram238_run0.bind (run row36647Orientation.signs 2 0x429692a1)) = box36647_7_gram238_run8 := by decide +kernel

private theorem box36647_7_gram238_run : box36647_7_gram236_right.bind (run row36647Orientation.signs 10 0x429692a1a96491546152927621a5a26595647652) = box36647_7_gram238_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692a1a96491546152927621a5a26595647652 box36647_7_gram238_run0_eq (box36647_7_gram238_run8_eq)

private def box36647_7_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram238_run8 0 0 4 5 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram238_left : Option (Grid 11) := box36647_7_gram238_leftRows.map Grid.ofRows
private theorem box36647_7_gram238_left_eq : splitChild? row36647Orientation.signs box36647_7_gram238_run8 0 0 4 5 (83614375205027) false = box36647_7_gram238_left := by decide +kernel

private def box36647_7_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram238_run8 0 0 4 5 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram238_right : Option (Grid 11) := box36647_7_gram238_rightRows.map Grid.ofRows
private theorem box36647_7_gram238_right_eq : splitChild? row36647Orientation.signs box36647_7_gram238_run8 0 0 4 5 (83614375205027) true = box36647_7_gram238_right := by decide +kernel

private def box36647_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram238_left.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961425121a94296915492a1a9616194a96495649154a4524251))).map Grid.toRows)
private def box36647_7_gram239_run0 : Option (Grid 11) := box36647_7_gram239_run0Rows.map Grid.ofRows
private theorem box36647_7_gram239_run0_eq : (box36647_7_gram238_left.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961425121a94296915492a1a9616194a96495649154a4524251)) = box36647_7_gram239_run0 := by decide +kernel

private def box36647_7_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram239_run0.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961425121a942969154))).map Grid.toRows)
private def box36647_7_gram239_run8 : Option (Grid 11) := box36647_7_gram239_run8Rows.map Grid.ofRows
private theorem box36647_7_gram239_run8_eq : (box36647_7_gram239_run0.bind (run row36647Orientation.signs 8 0x42969264925495626452654292a1a961425121a942969154)) = box36647_7_gram239_run8 := by decide +kernel

private def box36647_7_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram239_run8.bind (run row36647Orientation.signs 4 0x4296926492549562))).map Grid.toRows)
private def box36647_7_gram239_run16 : Option (Grid 11) := box36647_7_gram239_run16Rows.map Grid.ofRows
private theorem box36647_7_gram239_run16_eq : (box36647_7_gram239_run8.bind (run row36647Orientation.signs 4 0x4296926492549562)) = box36647_7_gram239_run16 := by decide +kernel

private theorem box36647_7_gram239_run : box36647_7_gram238_left.bind (run row36647Orientation.signs 20 0x42969264925495626452654292a1a961425121a94296915492a1a9616194a96495649154a4524251) = box36647_7_gram239_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42969264925495626452654292a1a961425121a94296915492a1a9616194a96495649154a4524251 box36647_7_gram239_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42969264925495626452654292a1a961425121a942969154 box36647_7_gram239_run8_eq (box36647_7_gram239_run16_eq))

def box36647_7_gram239 : Tree 11 := .close 20 0x42969264925495626452654292a1a961425121a94296915492a1a9616194a96495649154a4524251
private theorem box36647_7_gram239_checked : box36647_7_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram238_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram239_run (by decide +kernel)

private def box36647_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram238_right.bind (run row36647Orientation.signs 8 0x429692646452425121a9429692a1a9616194a9649154a4524251))).map Grid.toRows)
private def box36647_7_gram240_run0 : Option (Grid 11) := box36647_7_gram240_run0Rows.map Grid.ofRows
private theorem box36647_7_gram240_run0_eq : (box36647_7_gram238_right.bind (run row36647Orientation.signs 8 0x429692646452425121a9429692a1a9616194a9649154a4524251)) = box36647_7_gram240_run0 := by decide +kernel

private def box36647_7_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram240_run0.bind (run row36647Orientation.signs 5 0x429692646452425121a9))).map Grid.toRows)
private def box36647_7_gram240_run8 : Option (Grid 11) := box36647_7_gram240_run8Rows.map Grid.ofRows
private theorem box36647_7_gram240_run8_eq : (box36647_7_gram240_run0.bind (run row36647Orientation.signs 5 0x429692646452425121a9)) = box36647_7_gram240_run8 := by decide +kernel

private theorem box36647_7_gram240_run : box36647_7_gram238_right.bind (run row36647Orientation.signs 13 0x429692646452425121a9429692a1a9616194a9649154a4524251) = box36647_7_gram240_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x429692646452425121a9429692a1a9616194a9649154a4524251 box36647_7_gram240_run0_eq (box36647_7_gram240_run8_eq)

def box36647_7_gram240 : Tree 11 := .close 13 0x429692646452425121a9429692a1a9616194a9649154a4524251
private theorem box36647_7_gram240_checked : box36647_7_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram238_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram240_run (by decide +kernel)

def box36647_7_gram238 : Tree 11 := .split 10 0x429692a1a96491546152927621a5a26595647652 4 5 (83614375205027) box36647_7_gram239 box36647_7_gram240
private theorem box36647_7_gram238_checked : box36647_7_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram236_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram238_run box36647_7_gram238_left_eq box36647_7_gram238_right_eq box36647_7_gram239_checked box36647_7_gram240_checked

def box36647_7_gram236 : Tree 11 := .split 0 0x0 5 6 (121628468289456) box36647_7_gram237 box36647_7_gram238
private theorem box36647_7_gram236_checked : box36647_7_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram220_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram236_run box36647_7_gram236_left_eq box36647_7_gram236_right_eq box36647_7_gram237_checked box36647_7_gram238_checked

def box36647_7_gram220 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram221 box36647_7_gram236
theorem box36647_7_gram220_checked : box36647_7_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram190_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram220_run box36647_7_gram220_left_eq box36647_7_gram220_right_eq box36647_7_gram221_checked box36647_7_gram236_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
