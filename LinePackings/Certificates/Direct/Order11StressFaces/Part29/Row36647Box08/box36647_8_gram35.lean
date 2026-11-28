module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564))).map Grid.toRows)
private def box36647_8_gram35_run0 : Option (Grid 11) := box36647_8_gram35_run0Rows.map Grid.ofRows
private theorem box36647_8_gram35_run0_eq : (box36647_8_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564)) = box36647_8_gram35_run0 := by decide +kernel

private theorem box36647_8_gram35_run : box36647_8_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564) = box36647_8_gram35_run0 :=
  box36647_8_gram35_run0_eq

private def box36647_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram35_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram35_left : Option (Grid 11) := box36647_8_gram35_leftRows.map Grid.ofRows
private theorem box36647_8_gram35_left_eq : splitChild? row36647Orientation.signs box36647_8_gram35_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram35_left := by decide +kernel

private def box36647_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram35_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram35_right : Option (Grid 11) := box36647_8_gram35_rightRows.map Grid.ofRows
private theorem box36647_8_gram35_right_eq : splitChild? row36647Orientation.signs box36647_8_gram35_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram35_right := by decide +kernel

private def box36647_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram35_left.bind (run row36647Orientation.signs 6 0x42a6a452426542a6a4968694))).map Grid.toRows)
private def box36647_8_gram36_run0 : Option (Grid 11) := box36647_8_gram36_run0Rows.map Grid.ofRows
private theorem box36647_8_gram36_run0_eq : (box36647_8_gram35_left.bind (run row36647Orientation.signs 6 0x42a6a452426542a6a4968694)) = box36647_8_gram36_run0 := by decide +kernel

private theorem box36647_8_gram36_run : box36647_8_gram35_left.bind (run row36647Orientation.signs 6 0x42a6a452426542a6a4968694) = box36647_8_gram36_run0 :=
  box36647_8_gram36_run0_eq

private def box36647_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram36_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram36_left : Option (Grid 11) := box36647_8_gram36_leftRows.map Grid.ofRows
private theorem box36647_8_gram36_left_eq : splitChild? row36647Orientation.signs box36647_8_gram36_run0 0 0 5 6 (71858036567557) false = box36647_8_gram36_left := by decide +kernel

private def box36647_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram36_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram36_right : Option (Grid 11) := box36647_8_gram36_rightRows.map Grid.ofRows
private theorem box36647_8_gram36_right_eq : splitChild? row36647Orientation.signs box36647_8_gram36_run0 0 0 5 6 (71858036567557) true = box36647_8_gram36_right := by decide +kernel

private def box36647_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram36_left.bind (run row36647Orientation.signs 4 0xa2652165a4526152))).map Grid.toRows)
private def box36647_8_gram37_run0 : Option (Grid 11) := box36647_8_gram37_run0Rows.map Grid.ofRows
private theorem box36647_8_gram37_run0_eq : (box36647_8_gram36_left.bind (run row36647Orientation.signs 4 0xa2652165a4526152)) = box36647_8_gram37_run0 := by decide +kernel

private theorem box36647_8_gram37_run : box36647_8_gram36_left.bind (run row36647Orientation.signs 4 0xa2652165a4526152) = box36647_8_gram37_run0 :=
  box36647_8_gram37_run0_eq

private def box36647_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram37_run0 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram37_left : Option (Grid 11) := box36647_8_gram37_leftRows.map Grid.ofRows
private theorem box36647_8_gram37_left_eq : splitChild? row36647Orientation.signs box36647_8_gram37_run0 0 0 4 5 (33989491680531) false = box36647_8_gram37_left := by decide +kernel

private def box36647_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram37_run0 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram37_right : Option (Grid 11) := box36647_8_gram37_rightRows.map Grid.ofRows
private theorem box36647_8_gram37_right_eq : splitChild? row36647Orientation.signs box36647_8_gram37_run0 0 0 4 5 (33989491680531) true = box36647_8_gram37_right := by decide +kernel

private def box36647_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram37_left.bind (run row36647Orientation.signs 8 0x312085a686a49254915421547495a465426595644251))).map Grid.toRows)
private def box36647_8_gram38_run0 : Option (Grid 11) := box36647_8_gram38_run0Rows.map Grid.ofRows
private theorem box36647_8_gram38_run0_eq : (box36647_8_gram37_left.bind (run row36647Orientation.signs 8 0x312085a686a49254915421547495a465426595644251)) = box36647_8_gram38_run0 := by decide +kernel

private def box36647_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram38_run0.bind (run row36647Orientation.signs 3 0x312085a686a4))).map Grid.toRows)
private def box36647_8_gram38_run8 : Option (Grid 11) := box36647_8_gram38_run8Rows.map Grid.ofRows
private theorem box36647_8_gram38_run8_eq : (box36647_8_gram38_run0.bind (run row36647Orientation.signs 3 0x312085a686a4)) = box36647_8_gram38_run8 := by decide +kernel

private theorem box36647_8_gram38_run : box36647_8_gram37_left.bind (run row36647Orientation.signs 11 0x312085a686a49254915421547495a465426595644251) = box36647_8_gram38_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x312085a686a49254915421547495a465426595644251 box36647_8_gram38_run0_eq (box36647_8_gram38_run8_eq)

private def box36647_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram38_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram38_left : Option (Grid 11) := box36647_8_gram38_leftRows.map Grid.ofRows
private theorem box36647_8_gram38_left_eq : splitChild? row36647Orientation.signs box36647_8_gram38_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram38_left := by decide +kernel

private def box36647_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram38_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram38_right : Option (Grid 11) := box36647_8_gram38_rightRows.map Grid.ofRows
private theorem box36647_8_gram38_right_eq : splitChild? row36647Orientation.signs box36647_8_gram38_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram38_right := by decide +kernel

private def box36647_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram38_left.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a685648654925472547492405150213120321085a64265216586946194956486546154))).map Grid.toRows)
private def box36647_8_gram39_run0 : Option (Grid 11) := box36647_8_gram39_run0Rows.map Grid.ofRows
private theorem box36647_8_gram39_run0_eq : (box36647_8_gram38_left.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a685648654925472547492405150213120321085a64265216586946194956486546154)) = box36647_8_gram39_run0 := by decide +kernel

private def box36647_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run0.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a6856486549254725474924051502131203210))).map Grid.toRows)
private def box36647_8_gram39_run8 : Option (Grid 11) := box36647_8_gram39_run8Rows.map Grid.ofRows
private theorem box36647_8_gram39_run8_eq : (box36647_8_gram39_run0.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a6856486549254725474924051502131203210)) = box36647_8_gram39_run8 := by decide +kernel

private def box36647_8_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run8.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a68564))).map Grid.toRows)
private def box36647_8_gram39_run16 : Option (Grid 11) := box36647_8_gram39_run16Rows.map Grid.ofRows
private theorem box36647_8_gram39_run16_eq : (box36647_8_gram39_run8.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a68564)) = box36647_8_gram39_run16 := by decide +kernel

private def box36647_8_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run16.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864))).map Grid.toRows)
private def box36647_8_gram39_run24 : Option (Grid 11) := box36647_8_gram39_run24Rows.map Grid.ofRows
private theorem box36647_8_gram39_run24_eq : (box36647_8_gram39_run16.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864)) = box36647_8_gram39_run24 := by decide +kernel

private def box36647_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run24.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a692862165619491843184957486547254815471547083827387927492938293724372))).map Grid.toRows)
private def box36647_8_gram39_run32 : Option (Grid 11) := box36647_8_gram39_run32Rows.map Grid.ofRows
private theorem box36647_8_gram39_run32_eq : (box36647_8_gram39_run24.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a692862165619491843184957486547254815471547083827387927492938293724372)) = box36647_8_gram39_run32 := by decide +kernel

private def box36647_8_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run32.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154))).map Grid.toRows)
private def box36647_8_gram39_run40 : Option (Grid 11) := box36647_8_gram39_run40Rows.map Grid.ofRows
private theorem box36647_8_gram39_run40_eq : (box36647_8_gram39_run32.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a6928621656194918431849574865472548154)) = box36647_8_gram39_run40 := by decide +kernel

private def box36647_8_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run40.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a69286))).map Grid.toRows)
private def box36647_8_gram39_run48 : Option (Grid 11) := box36647_8_gram39_run48Rows.map Grid.ofRows
private theorem box36647_8_gram39_run48_eq : (box36647_8_gram39_run40.bind (run row36647Orientation.signs 8 0x532121702130312032103298539782a69286)) = box36647_8_gram39_run48 := by decide +kernel

private def box36647_8_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram39_run48.bind (run row36647Orientation.signs 1 0x5321))).map Grid.toRows)
private def box36647_8_gram39_run56 : Option (Grid 11) := box36647_8_gram39_run56Rows.map Grid.ofRows
private theorem box36647_8_gram39_run56_eq : (box36647_8_gram39_run48.bind (run row36647Orientation.signs 1 0x5321)) = box36647_8_gram39_run56 := by decide +kernel

private theorem box36647_8_gram39_run : box36647_8_gram38_left.bind (run row36647Orientation.signs 57 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a685648654925472547492405150213120321085a64265216586946194956486546154) = box36647_8_gram39_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a685648654925472547492405150213120321085a64265216586946194956486546154 box36647_8_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a6856486549254725474924051502131203210 box36647_8_gram39_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a68564 box36647_8_gram39_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864 box36647_8_gram39_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x532121702130312032103298539782a692862165619491843184957486547254815471547083827387927492938293724372 box36647_8_gram39_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x532121702130312032103298539782a6928621656194918431849574865472548154 box36647_8_gram39_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x532121702130312032103298539782a69286 box36647_8_gram39_run48_eq (box36647_8_gram39_run56_eq)))))))

def box36647_8_gram39 : Tree 11 := .close 57 0x532121702130312032103298539782a6928621656194918431849574865472548154715470838273879274929382937243728041321085a682652165619491849864865472548154749285a682a681a685648654925472547492405150213120321085a64265216586946194956486546154
private theorem box36647_8_gram39_checked : box36647_8_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram39_run (by decide +kernel)

private def box36647_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram38_right.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a57495a465426521656194956485648654))).map Grid.toRows)
private def box36647_8_gram40_run0 : Option (Grid 11) := box36647_8_gram40_run0Rows.map Grid.ofRows
private theorem box36647_8_gram40_run0_eq : (box36647_8_gram38_right.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a57495a465426521656194956485648654)) = box36647_8_gram40_run0 := by decide +kernel

private def box36647_8_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run0.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a5))).map Grid.toRows)
private def box36647_8_gram40_run8 : Option (Grid 11) := box36647_8_gram40_run8Rows.map Grid.ofRows
private theorem box36647_8_gram40_run8_eq : (box36647_8_gram40_run0.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a5)) = box36647_8_gram40_run8 := by decide +kernel

private def box36647_8_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run8.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a96498648654))).map Grid.toRows)
private def box36647_8_gram40_run16 : Option (Grid 11) := box36647_8_gram40_run16Rows.map Grid.ofRows
private theorem box36647_8_gram40_run16_eq : (box36647_8_gram40_run8.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a96498648654)) = box36647_8_gram40_run16 := by decide +kernel

private def box36647_8_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run16.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492))).map Grid.toRows)
private def box36647_8_gram40_run24 : Option (Grid 11) := box36647_8_gram40_run24Rows.map Grid.ofRows
private theorem box36647_8_gram40_run24_eq : (box36647_8_gram40_run16.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492)) = box36647_8_gram40_run24 := by decide +kernel

private def box36647_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run24.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a384986486547654725471547083827374928092937243728742904180413210))).map Grid.toRows)
private def box36647_8_gram40_run32 : Option (Grid 11) := box36647_8_gram40_run32Rows.map Grid.ofRows
private theorem box36647_8_gram40_run32_eq : (box36647_8_gram40_run24.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a384986486547654725471547083827374928092937243728742904180413210)) = box36647_8_gram40_run32 := by decide +kernel

private def box36647_8_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run32.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a3849864865476547254715470838273))).map Grid.toRows)
private def box36647_8_gram40_run40 : Option (Grid 11) := box36647_8_gram40_run40Rows.map Grid.ofRows
private theorem box36647_8_gram40_run40_eq : (box36647_8_gram40_run32.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765a3849864865476547254715470838273)) = box36647_8_gram40_run40 := by decide +kernel

private def box36647_8_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run40.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765))).map Grid.toRows)
private def box36647_8_gram40_run48 : Option (Grid 11) := box36647_8_gram40_run48Rows.map Grid.ofRows
private theorem box36647_8_gram40_run48_eq : (box36647_8_gram40_run40.bind (run row36647Orientation.signs 8 0xa391a3719371a76171203120a398329882a69286a765)) = box36647_8_gram40_run48 := by decide +kernel

private def box36647_8_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram40_run48.bind (run row36647Orientation.signs 3 0xa391a3719371))).map Grid.toRows)
private def box36647_8_gram40_run56 : Option (Grid 11) := box36647_8_gram40_run56Rows.map Grid.ofRows
private theorem box36647_8_gram40_run56_eq : (box36647_8_gram40_run48.bind (run row36647Orientation.signs 3 0xa391a3719371)) = box36647_8_gram40_run56 := by decide +kernel

private theorem box36647_8_gram40_run : box36647_8_gram38_right.bind (run row36647Orientation.signs 59 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a57495a465426521656194956485648654) = box36647_8_gram40_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a57495a465426521656194956485648654 box36647_8_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 43 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a5 box36647_8_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 35 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a96498648654 box36647_8_gram40_run16_eq (run_from_eq row36647Orientation.signs 8 27 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492 box36647_8_gram40_run24_eq (run_from_eq row36647Orientation.signs 8 19 0xa391a3719371a76171203120a398329882a69286a765a384986486547654725471547083827374928092937243728742904180413210 box36647_8_gram40_run32_eq (run_from_eq row36647Orientation.signs 8 11 0xa391a3719371a76171203120a398329882a69286a765a3849864865476547254715470838273 box36647_8_gram40_run40_eq (run_from_eq row36647Orientation.signs 8 3 0xa391a3719371a76171203120a398329882a69286a765 box36647_8_gram40_run48_eq (box36647_8_gram40_run56_eq)))))))

def box36647_8_gram40 : Tree 11 := .close 59 0xa391a3719371a76171203120a398329882a69286a765a38498648654765472547154708382737492809293724372874290418041321085a682a681a686547254827387927492405150213120321085a6a9649864865492547254915421543120321085a682a57495a465426521656194956485648654
private theorem box36647_8_gram40_checked : box36647_8_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram40_run (by decide +kernel)

def box36647_8_gram38 : Tree 11 := .split 11 0x312085a686a49254915421547495a465426595644251 4 6 (-185463671228635) box36647_8_gram39 box36647_8_gram40
private theorem box36647_8_gram38_checked : box36647_8_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram38_run box36647_8_gram38_left_eq box36647_8_gram38_right_eq box36647_8_gram39_checked box36647_8_gram40_checked

private def box36647_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram37_right.bind (run row36647Orientation.signs 8 0x32103120321031207495a46542652165956461544251))).map Grid.toRows)
private def box36647_8_gram41_run0 : Option (Grid 11) := box36647_8_gram41_run0Rows.map Grid.ofRows
private theorem box36647_8_gram41_run0_eq : (box36647_8_gram37_right.bind (run row36647Orientation.signs 8 0x32103120321031207495a46542652165956461544251)) = box36647_8_gram41_run0 := by decide +kernel

private def box36647_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram41_run0.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_8_gram41_run8 : Option (Grid 11) := box36647_8_gram41_run8Rows.map Grid.ofRows
private theorem box36647_8_gram41_run8_eq : (box36647_8_gram41_run0.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_8_gram41_run8 := by decide +kernel

private theorem box36647_8_gram41_run : box36647_8_gram37_right.bind (run row36647Orientation.signs 11 0x32103120321031207495a46542652165956461544251) = box36647_8_gram41_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x32103120321031207495a46542652165956461544251 box36647_8_gram41_run0_eq (box36647_8_gram41_run8_eq)

private def box36647_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram41_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram41_left : Option (Grid 11) := box36647_8_gram41_leftRows.map Grid.ofRows
private theorem box36647_8_gram41_left_eq : splitChild? row36647Orientation.signs box36647_8_gram41_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram41_left := by decide +kernel

private def box36647_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram41_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram41_right : Option (Grid 11) := box36647_8_gram41_rightRows.map Grid.ofRows
private theorem box36647_8_gram41_right_eq : splitChild? row36647Orientation.signs box36647_8_gram41_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram41_right := by decide +kernel

private def box36647_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram41_left.bind (run row36647Orientation.signs 8 0x87323210318481544372874285a682a68654725474927254749285a681a685648654925485a686a486949564))).map Grid.toRows)
private def box36647_8_gram42_run0 : Option (Grid 11) := box36647_8_gram42_run0Rows.map Grid.ofRows
private theorem box36647_8_gram42_run0_eq : (box36647_8_gram41_left.bind (run row36647Orientation.signs 8 0x87323210318481544372874285a682a68654725474927254749285a681a685648654925485a686a486949564)) = box36647_8_gram42_run0 := by decide +kernel

private def box36647_8_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram42_run0.bind (run row36647Orientation.signs 8 0x87323210318481544372874285a682a68654725474927254749285a6))).map Grid.toRows)
private def box36647_8_gram42_run8 : Option (Grid 11) := box36647_8_gram42_run8Rows.map Grid.ofRows
private theorem box36647_8_gram42_run8_eq : (box36647_8_gram42_run0.bind (run row36647Orientation.signs 8 0x87323210318481544372874285a682a68654725474927254749285a6)) = box36647_8_gram42_run8 := by decide +kernel

private def box36647_8_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram42_run8.bind (run row36647Orientation.signs 6 0x873232103184815443728742))).map Grid.toRows)
private def box36647_8_gram42_run16 : Option (Grid 11) := box36647_8_gram42_run16Rows.map Grid.ofRows
private theorem box36647_8_gram42_run16_eq : (box36647_8_gram42_run8.bind (run row36647Orientation.signs 6 0x873232103184815443728742)) = box36647_8_gram42_run16 := by decide +kernel

private theorem box36647_8_gram42_run : box36647_8_gram41_left.bind (run row36647Orientation.signs 22 0x87323210318481544372874285a682a68654725474927254749285a681a685648654925485a686a486949564) = box36647_8_gram42_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x87323210318481544372874285a682a68654725474927254749285a681a685648654925485a686a486949564 box36647_8_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x87323210318481544372874285a682a68654725474927254749285a6 box36647_8_gram42_run8_eq (box36647_8_gram42_run16_eq))

def box36647_8_gram42 : Tree 11 := .close 22 0x87323210318481544372874285a682a68654725474927254749285a681a685648654925485a686a486949564
private theorem box36647_8_gram42_checked : box36647_8_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram42_run (by decide +kernel)

private def box36647_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram41_right.bind (run row36647Orientation.signs 8 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964925472547495a4654265216595646154))).map Grid.toRows)
private def box36647_8_gram43_run0 : Option (Grid 11) := box36647_8_gram43_run0Rows.map Grid.ofRows
private theorem box36647_8_gram43_run0_eq : (box36647_8_gram41_right.bind (run row36647Orientation.signs 8 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964925472547495a4654265216595646154)) = box36647_8_gram43_run0 := by decide +kernel

private def box36647_8_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram43_run0.bind (run row36647Orientation.signs 8 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964))).map Grid.toRows)
private def box36647_8_gram43_run8 : Option (Grid 11) := box36647_8_gram43_run8Rows.map Grid.ofRows
private theorem box36647_8_gram43_run8_eq : (box36647_8_gram43_run0.bind (run row36647Orientation.signs 8 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964)) = box36647_8_gram43_run8 := by decide +kernel

private def box36647_8_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram43_run8.bind (run row36647Orientation.signs 8 0x73212130312032103284318471548273749243728742))).map Grid.toRows)
private def box36647_8_gram43_run16 : Option (Grid 11) := box36647_8_gram43_run16Rows.map Grid.ofRows
private theorem box36647_8_gram43_run16_eq : (box36647_8_gram43_run8.bind (run row36647Orientation.signs 8 0x73212130312032103284318471548273749243728742)) = box36647_8_gram43_run16 := by decide +kernel

private def box36647_8_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram43_run16.bind (run row36647Orientation.signs 3 0x732121303120))).map Grid.toRows)
private def box36647_8_gram43_run24 : Option (Grid 11) := box36647_8_gram43_run24Rows.map Grid.ofRows
private theorem box36647_8_gram43_run24_eq : (box36647_8_gram43_run16.bind (run row36647Orientation.signs 3 0x732121303120)) = box36647_8_gram43_run24 := by decide +kernel

private theorem box36647_8_gram43_run : box36647_8_gram41_right.bind (run row36647Orientation.signs 27 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964925472547495a4654265216595646154) = box36647_8_gram43_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964925472547495a4654265216595646154 box36647_8_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964 box36647_8_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x73212130312032103284318471548273749243728742 box36647_8_gram43_run16_eq (box36647_8_gram43_run24_eq)))

def box36647_8_gram43 : Tree 11 := .close 27 0x7321213031203210328431847154827374924372874282a998647254749282a681a686a4a964925472547495a4654265216595646154
private theorem box36647_8_gram43_checked : box36647_8_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram43_run (by decide +kernel)

def box36647_8_gram41 : Tree 11 := .split 11 0x32103120321031207495a46542652165956461544251 4 6 (-185463671228635) box36647_8_gram42 box36647_8_gram43
private theorem box36647_8_gram41_checked : box36647_8_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram41_run box36647_8_gram41_left_eq box36647_8_gram41_right_eq box36647_8_gram42_checked box36647_8_gram43_checked

def box36647_8_gram37 : Tree 11 := .split 4 0xa2652165a4526152 4 5 (33989491680531) box36647_8_gram38 box36647_8_gram41
private theorem box36647_8_gram37_checked : box36647_8_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram37_run box36647_8_gram37_left_eq box36647_8_gram37_right_eq box36647_8_gram38_checked box36647_8_gram41_checked

private theorem box36647_8_gram44_run : box36647_8_gram36_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram36_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram36_right

private def box36647_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram36_right 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram44_left : Option (Grid 11) := box36647_8_gram44_leftRows.map Grid.ofRows
private theorem box36647_8_gram44_left_eq : splitChild? row36647Orientation.signs box36647_8_gram36_right 0 0 4 5 (33989491680531) false = box36647_8_gram44_left := by decide +kernel

private def box36647_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram36_right 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram44_right : Option (Grid 11) := box36647_8_gram44_rightRows.map Grid.ofRows
private theorem box36647_8_gram44_right_eq : splitChild? row36647Orientation.signs box36647_8_gram36_right 0 0 4 5 (33989491680531) true = box36647_8_gram44_right := by decide +kernel

private def box36647_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram44_left.bind (run row36647Orientation.signs 7 0x3210312086a4a465216561544251))).map Grid.toRows)
private def box36647_8_gram45_run0 : Option (Grid 11) := box36647_8_gram45_run0Rows.map Grid.ofRows
private theorem box36647_8_gram45_run0_eq : (box36647_8_gram44_left.bind (run row36647Orientation.signs 7 0x3210312086a4a465216561544251)) = box36647_8_gram45_run0 := by decide +kernel

private theorem box36647_8_gram45_run : box36647_8_gram44_left.bind (run row36647Orientation.signs 7 0x3210312086a4a465216561544251) = box36647_8_gram45_run0 :=
  box36647_8_gram45_run0_eq

private def box36647_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram45_run0 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram45_left : Option (Grid 11) := box36647_8_gram45_leftRows.map Grid.ofRows
private theorem box36647_8_gram45_left_eq : splitChild? row36647Orientation.signs box36647_8_gram45_run0 0 0 5 6 (84480884863232) false = box36647_8_gram45_left := by decide +kernel

private def box36647_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram45_run0 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram45_right : Option (Grid 11) := box36647_8_gram45_rightRows.map Grid.ofRows
private theorem box36647_8_gram45_right_eq : splitChild? row36647Orientation.signs box36647_8_gram45_run0 0 0 5 6 (84480884863232) true = box36647_8_gram45_right := by decide +kernel

private def box36647_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram45_left.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681657254749285a692a6a984a964865485a6a465a2654265))).map Grid.toRows)
private def box36647_8_gram46_run0 : Option (Grid 11) := box36647_8_gram46_run0Rows.map Grid.ofRows
private theorem box36647_8_gram46_run0_eq : (box36647_8_gram45_left.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681657254749285a692a6a984a964865485a6a465a2654265)) = box36647_8_gram46_run0 := by decide +kernel

private def box36647_8_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram46_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681657254749285a6))).map Grid.toRows)
private def box36647_8_gram46_run8 : Option (Grid 11) := box36647_8_gram46_run8Rows.map Grid.ofRows
private theorem box36647_8_gram46_run8_eq : (box36647_8_gram46_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a681657254749285a6)) = box36647_8_gram46_run8 := by decide +kernel

private def box36647_8_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram46_run8.bind (run row36647Orientation.signs 3 0x321032843184))).map Grid.toRows)
private def box36647_8_gram46_run16 : Option (Grid 11) := box36647_8_gram46_run16Rows.map Grid.ofRows
private theorem box36647_8_gram46_run16_eq : (box36647_8_gram46_run8.bind (run row36647Orientation.signs 3 0x321032843184)) = box36647_8_gram46_run16 := by decide +kernel

private theorem box36647_8_gram46_run : box36647_8_gram45_left.bind (run row36647Orientation.signs 19 0x32103284318482734372874282a681657254749285a692a6a984a964865485a6a465a2654265) = box36647_8_gram46_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x32103284318482734372874282a681657254749285a692a6a984a964865485a6a465a2654265 box36647_8_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x32103284318482734372874282a681657254749285a6 box36647_8_gram46_run8_eq (box36647_8_gram46_run16_eq))

def box36647_8_gram46 : Tree 11 := .close 19 0x32103284318482734372874282a681657254749285a692a6a984a964865485a6a465a2654265
private theorem box36647_8_gram46_checked : box36647_8_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram46_run (by decide +kernel)

private def box36647_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram45_right.bind (run row36647Orientation.signs 8 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984865485a6a465a2654265a16561546152))).map Grid.toRows)
private def box36647_8_gram47_run0 : Option (Grid 11) := box36647_8_gram47_run0Rows.map Grid.ofRows
private theorem box36647_8_gram47_run0_eq : (box36647_8_gram45_right.bind (run row36647Orientation.signs 8 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984865485a6a465a2654265a16561546152)) = box36647_8_gram47_run0 := by decide +kernel

private def box36647_8_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram47_run0.bind (run row36647Orientation.signs 8 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984))).map Grid.toRows)
private def box36647_8_gram47_run8 : Option (Grid 11) := box36647_8_gram47_run8Rows.map Grid.ofRows
private theorem box36647_8_gram47_run8_eq : (box36647_8_gram47_run0.bind (run row36647Orientation.signs 8 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984)) = box36647_8_gram47_run8 := by decide +kernel

private def box36647_8_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram47_run8.bind (run row36647Orientation.signs 8 0x3210328431848273437287427254827374928742))).map Grid.toRows)
private def box36647_8_gram47_run16 : Option (Grid 11) := box36647_8_gram47_run16Rows.map Grid.ofRows
private theorem box36647_8_gram47_run16_eq : (box36647_8_gram47_run8.bind (run row36647Orientation.signs 8 0x3210328431848273437287427254827374928742)) = box36647_8_gram47_run16 := by decide +kernel

private def box36647_8_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram47_run16.bind (run row36647Orientation.signs 2 0x32103284))).map Grid.toRows)
private def box36647_8_gram47_run24 : Option (Grid 11) := box36647_8_gram47_run24Rows.map Grid.ofRows
private theorem box36647_8_gram47_run24_eq : (box36647_8_gram47_run16.bind (run row36647Orientation.signs 2 0x32103284)) = box36647_8_gram47_run24 := by decide +kernel

private theorem box36647_8_gram47_run : box36647_8_gram45_right.bind (run row36647Orientation.signs 26 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984865485a6a465a2654265a16561546152) = box36647_8_gram47_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984865485a6a465a2654265a16561546152 box36647_8_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984 box36647_8_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x3210328431848273437287427254827374928742 box36647_8_gram47_run16_eq (box36647_8_gram47_run24_eq)))

def box36647_8_gram47 : Tree 11 := .close 26 0x321032843184827343728742725482737492874282a681a686547254749285a692a6a984865485a6a465a2654265a16561546152
private theorem box36647_8_gram47_checked : box36647_8_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram47_run (by decide +kernel)

def box36647_8_gram45 : Tree 11 := .split 7 0x3210312086a4a465216561544251 5 6 (84480884863232) box36647_8_gram46 box36647_8_gram47
private theorem box36647_8_gram45_checked : box36647_8_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram45_run box36647_8_gram45_left_eq box36647_8_gram45_right_eq box36647_8_gram46_checked box36647_8_gram47_checked

private def box36647_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram44_right.bind (run row36647Orientation.signs 8 0x321031203210312086a4a465216561544251))).map Grid.toRows)
private def box36647_8_gram48_run0 : Option (Grid 11) := box36647_8_gram48_run0Rows.map Grid.ofRows
private theorem box36647_8_gram48_run0_eq : (box36647_8_gram44_right.bind (run row36647Orientation.signs 8 0x321031203210312086a4a465216561544251)) = box36647_8_gram48_run0 := by decide +kernel

private def box36647_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram48_run0.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_8_gram48_run8 : Option (Grid 11) := box36647_8_gram48_run8Rows.map Grid.ofRows
private theorem box36647_8_gram48_run8_eq : (box36647_8_gram48_run0.bind (run row36647Orientation.signs 1 0x3210)) = box36647_8_gram48_run8 := by decide +kernel

private theorem box36647_8_gram48_run : box36647_8_gram44_right.bind (run row36647Orientation.signs 9 0x321031203210312086a4a465216561544251) = box36647_8_gram48_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x321031203210312086a4a465216561544251 box36647_8_gram48_run0_eq (box36647_8_gram48_run8_eq)

private def box36647_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram48_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram48_left : Option (Grid 11) := box36647_8_gram48_leftRows.map Grid.ofRows
private theorem box36647_8_gram48_left_eq : splitChild? row36647Orientation.signs box36647_8_gram48_run8 0 0 5 6 (84480884863232) false = box36647_8_gram48_left := by decide +kernel

private def box36647_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram48_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram48_right : Option (Grid 11) := box36647_8_gram48_rightRows.map Grid.ofRows
private theorem box36647_8_gram48_right_eq : splitChild? row36647Orientation.signs box36647_8_gram48_run8 0 0 5 6 (84480884863232) true = box36647_8_gram48_right := by decide +kernel

private def box36647_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram48_left.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a674958654925495424051502185a6a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_8_gram49_run0 : Option (Grid 11) := box36647_8_gram49_run0Rows.map Grid.ofRows
private theorem box36647_8_gram49_run0_eq : (box36647_8_gram48_left.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a674958654925495424051502185a6a2654265a1652165956461546152)) = box36647_8_gram49_run0 := by decide +kernel

private def box36647_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram49_run0.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a6749586549254954240515021))).map Grid.toRows)
private def box36647_8_gram49_run8 : Option (Grid 11) := box36647_8_gram49_run8Rows.map Grid.ofRows
private theorem box36647_8_gram49_run8_eq : (box36647_8_gram49_run0.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a6749586549254954240515021)) = box36647_8_gram49_run8 := by decide +kernel

private def box36647_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram49_run8.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254))).map Grid.toRows)
private def box36647_8_gram49_run16 : Option (Grid 11) := box36647_8_gram49_run16Rows.map Grid.ofRows
private theorem box36647_8_gram49_run16_eq : (box36647_8_gram49_run8.bind (run row36647Orientation.signs 8 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254)) = box36647_8_gram49_run16 := by decide +kernel

private def box36647_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram49_run16.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451702171207254715470838273749287428041))).map Grid.toRows)
private def box36647_8_gram49_run24 : Option (Grid 11) := box36647_8_gram49_run24Rows.map Grid.ofRows
private theorem box36647_8_gram49_run24_eq : (box36647_8_gram49_run16.bind (run row36647Orientation.signs 8 0x7210715470837492807287427451702171207254715470838273749287428041)) = box36647_8_gram49_run24 := by decide +kernel

private def box36647_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram49_run24.bind (run row36647Orientation.signs 8 0x72107154708374928072874274517021))).map Grid.toRows)
private def box36647_8_gram49_run32 : Option (Grid 11) := box36647_8_gram49_run32Rows.map Grid.ofRows
private theorem box36647_8_gram49_run32_eq : (box36647_8_gram49_run24.bind (run row36647Orientation.signs 8 0x72107154708374928072874274517021)) = box36647_8_gram49_run32 := by decide +kernel

private theorem box36647_8_gram49_run : box36647_8_gram48_left.bind (run row36647Orientation.signs 40 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a674958654925495424051502185a6a2654265a1652165956461546152) = box36647_8_gram49_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a674958654925495424051502185a6a2654265a1652165956461546152 box36647_8_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a6749586549254954240515021 box36647_8_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254 box36647_8_gram49_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x7210715470837492807287427451702171207254715470838273749287428041 box36647_8_gram49_run24_eq (box36647_8_gram49_run32_eq))))

def box36647_8_gram49 : Tree 11 := .close 40 0x721071547083749280728742745170217120725471547083827374928742804182a681a686547254749285a686547254749285a674958654925495424051502185a6a2654265a1652165956461546152
private theorem box36647_8_gram49_checked : box36647_8_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram49_run (by decide +kernel)

private def box36647_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram48_right.bind (run row36647Orientation.signs 8 0x81a685a68654405185a6502121a6a265426561546152))).map Grid.toRows)
private def box36647_8_gram50_run0 : Option (Grid 11) := box36647_8_gram50_run0Rows.map Grid.ofRows
private theorem box36647_8_gram50_run0_eq : (box36647_8_gram48_right.bind (run row36647Orientation.signs 8 0x81a685a68654405185a6502121a6a265426561546152)) = box36647_8_gram50_run0 := by decide +kernel

private def box36647_8_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram50_run0.bind (run row36647Orientation.signs 3 0x81a685a68654))).map Grid.toRows)
private def box36647_8_gram50_run8 : Option (Grid 11) := box36647_8_gram50_run8Rows.map Grid.ofRows
private theorem box36647_8_gram50_run8_eq : (box36647_8_gram50_run0.bind (run row36647Orientation.signs 3 0x81a685a68654)) = box36647_8_gram50_run8 := by decide +kernel

private theorem box36647_8_gram50_run : box36647_8_gram48_right.bind (run row36647Orientation.signs 11 0x81a685a68654405185a6502121a6a265426561546152) = box36647_8_gram50_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x81a685a68654405185a6502121a6a265426561546152 box36647_8_gram50_run0_eq (box36647_8_gram50_run8_eq)

private def box36647_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram50_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram50_left : Option (Grid 11) := box36647_8_gram50_leftRows.map Grid.ofRows
private theorem box36647_8_gram50_left_eq : splitChild? row36647Orientation.signs box36647_8_gram50_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram50_left := by decide +kernel

private def box36647_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram50_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram50_right : Option (Grid 11) := box36647_8_gram50_rightRows.map Grid.ofRows
private theorem box36647_8_gram50_right_eq : splitChild? row36647Orientation.signs box36647_8_gram50_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram50_right := by decide +kernel

private def box36647_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram50_left.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a681a67495a165869495646154))).map Grid.toRows)
private def box36647_8_gram51_run0 : Option (Grid 11) := box36647_8_gram51_run0Rows.map Grid.ofRows
private theorem box36647_8_gram51_run0_eq : (box36647_8_gram50_left.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a681a67495a165869495646154)) = box36647_8_gram51_run0 := by decide +kernel

private def box36647_8_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram51_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742))).map Grid.toRows)
private def box36647_8_gram51_run8 : Option (Grid 11) := box36647_8_gram51_run8Rows.map Grid.ofRows
private theorem box36647_8_gram51_run8_eq : (box36647_8_gram51_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742)) = box36647_8_gram51_run8 := by decide +kernel

private def box36647_8_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram51_run8.bind (run row36647Orientation.signs 1 0x9574))).map Grid.toRows)
private def box36647_8_gram51_run16 : Option (Grid 11) := box36647_8_gram51_run16Rows.map Grid.ofRows
private theorem box36647_8_gram51_run16_eq : (box36647_8_gram51_run8.bind (run row36647Orientation.signs 1 0x9574)) = box36647_8_gram51_run16 := by decide +kernel

private theorem box36647_8_gram51_run : box36647_8_gram50_left.bind (run row36647Orientation.signs 17 0x957474927451712092547254715470838742804182a681a67495a165869495646154) = box36647_8_gram51_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x957474927451712092547254715470838742804182a681a67495a165869495646154 box36647_8_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x957474927451712092547254715470838742 box36647_8_gram51_run8_eq (box36647_8_gram51_run16_eq))

def box36647_8_gram51 : Tree 11 := .close 17 0x957474927451712092547254715470838742804182a681a67495a165869495646154
private theorem box36647_8_gram51_checked : box36647_8_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram51_run (by decide +kernel)

private def box36647_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram50_right.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a681a621a674954265a165819498649564916486546154615265418041))).map Grid.toRows)
private def box36647_8_gram52_run0 : Option (Grid 11) := box36647_8_gram52_run0Rows.map Grid.ofRows
private theorem box36647_8_gram52_run0_eq : (box36647_8_gram50_right.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a681a621a674954265a165819498649564916486546154615265418041)) = box36647_8_gram52_run0 := by decide +kernel

private def box36647_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram52_run0.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a681a621a674954265a1658194))).map Grid.toRows)
private def box36647_8_gram52_run8 : Option (Grid 11) := box36647_8_gram52_run8Rows.map Grid.ofRows
private theorem box36647_8_gram52_run8_eq : (box36647_8_gram52_run0.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a681a621a674954265a1658194)) = box36647_8_gram52_run8 := by decide +kernel

private def box36647_8_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram52_run8.bind (run row36647Orientation.signs 5 0x80738742704240818021))).map Grid.toRows)
private def box36647_8_gram52_run16 : Option (Grid 11) := box36647_8_gram52_run16Rows.map Grid.ofRows
private theorem box36647_8_gram52_run16_eq : (box36647_8_gram52_run8.bind (run row36647Orientation.signs 5 0x80738742704240818021)) = box36647_8_gram52_run16 := by decide +kernel

private theorem box36647_8_gram52_run : box36647_8_gram50_right.bind (run row36647Orientation.signs 21 0x80738742704240818021821082a681a621a674954265a165819498649564916486546154615265418041) = box36647_8_gram52_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x80738742704240818021821082a681a621a674954265a165819498649564916486546154615265418041 box36647_8_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x80738742704240818021821082a681a621a674954265a1658194 box36647_8_gram52_run8_eq (box36647_8_gram52_run16_eq))

def box36647_8_gram52 : Tree 11 := .close 21 0x80738742704240818021821082a681a621a674954265a165819498649564916486546154615265418041
private theorem box36647_8_gram52_checked : box36647_8_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram52_run (by decide +kernel)

def box36647_8_gram50 : Tree 11 := .split 11 0x81a685a68654405185a6502121a6a265426561546152 4 6 (-185463671228635) box36647_8_gram51 box36647_8_gram52
private theorem box36647_8_gram50_checked : box36647_8_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram50_run box36647_8_gram50_left_eq box36647_8_gram50_right_eq box36647_8_gram51_checked box36647_8_gram52_checked

def box36647_8_gram48 : Tree 11 := .split 9 0x321031203210312086a4a465216561544251 5 6 (84480884863232) box36647_8_gram49 box36647_8_gram50
private theorem box36647_8_gram48_checked : box36647_8_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram48_run box36647_8_gram48_left_eq box36647_8_gram48_right_eq box36647_8_gram49_checked box36647_8_gram50_checked

def box36647_8_gram44 : Tree 11 := .split 0 0x0 4 5 (33989491680531) box36647_8_gram45 box36647_8_gram48
private theorem box36647_8_gram44_checked : box36647_8_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram44_run box36647_8_gram44_left_eq box36647_8_gram44_right_eq box36647_8_gram45_checked box36647_8_gram48_checked

def box36647_8_gram36 : Tree 11 := .split 6 0x42a6a452426542a6a4968694 5 6 (71858036567557) box36647_8_gram37 box36647_8_gram44
private theorem box36647_8_gram36_checked : box36647_8_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram36_run box36647_8_gram36_left_eq box36647_8_gram36_right_eq box36647_8_gram37_checked box36647_8_gram44_checked

private def box36647_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram35_right.bind (run row36647Orientation.signs 5 0x6154a45242a661949864))).map Grid.toRows)
private def box36647_8_gram53_run0 : Option (Grid 11) := box36647_8_gram53_run0Rows.map Grid.ofRows
private theorem box36647_8_gram53_run0_eq : (box36647_8_gram35_right.bind (run row36647Orientation.signs 5 0x6154a45242a661949864)) = box36647_8_gram53_run0 := by decide +kernel

private theorem box36647_8_gram53_run : box36647_8_gram35_right.bind (run row36647Orientation.signs 5 0x6154a45242a661949864) = box36647_8_gram53_run0 :=
  box36647_8_gram53_run0_eq

private def box36647_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram53_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram53_left : Option (Grid 11) := box36647_8_gram53_leftRows.map Grid.ofRows
private theorem box36647_8_gram53_left_eq : splitChild? row36647Orientation.signs box36647_8_gram53_run0 0 0 5 6 (71858036567557) false = box36647_8_gram53_left := by decide +kernel

private def box36647_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram53_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram53_right : Option (Grid 11) := box36647_8_gram53_rightRows.map Grid.ofRows
private theorem box36647_8_gram53_right_eq : splitChild? row36647Orientation.signs box36647_8_gram53_run0 0 0 5 6 (71858036567557) true = box36647_8_gram53_right := by decide +kernel

private def box36647_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram53_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120749586a49254954243a8a465a2654265216595646152))).map Grid.toRows)
private def box36647_8_gram54_run0 : Option (Grid 11) := box36647_8_gram54_run0Rows.map Grid.ofRows
private theorem box36647_8_gram54_run0_eq : (box36647_8_gram53_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120749586a49254954243a8a465a2654265216595646152)) = box36647_8_gram54_run0 := by decide +kernel

private def box36647_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram54_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120749586a49254))).map Grid.toRows)
private def box36647_8_gram54_run8 : Option (Grid 11) := box36647_8_gram54_run8Rows.map Grid.ofRows
private theorem box36647_8_gram54_run8_eq : (box36647_8_gram54_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120749586a49254)) = box36647_8_gram54_run8 := by decide +kernel

private def box36647_8_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram54_run8.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_8_gram54_run16 : Option (Grid 11) := box36647_8_gram54_run16Rows.map Grid.ofRows
private theorem box36647_8_gram54_run16_eq : (box36647_8_gram54_run8.bind (run row36647Orientation.signs 1 0x3210)) = box36647_8_gram54_run16 := by decide +kernel

private theorem box36647_8_gram54_run : box36647_8_gram53_left.bind (run row36647Orientation.signs 17 0x321031203210312032103120749586a49254954243a8a465a2654265216595646152) = box36647_8_gram54_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x321031203210312032103120749586a49254954243a8a465a2654265216595646152 box36647_8_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x321031203210312032103120749586a49254 box36647_8_gram54_run8_eq (box36647_8_gram54_run16_eq))

private def box36647_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram54_run16 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram54_left : Option (Grid 11) := box36647_8_gram54_leftRows.map Grid.ofRows
private theorem box36647_8_gram54_left_eq : splitChild? row36647Orientation.signs box36647_8_gram54_run16 0 0 4 5 (33989491680531) false = box36647_8_gram54_left := by decide +kernel

private def box36647_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram54_run16 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram54_right : Option (Grid 11) := box36647_8_gram54_rightRows.map Grid.ofRows
private theorem box36647_8_gram54_right_eq : splitChild? row36647Orientation.signs box36647_8_gram54_run16 0 0 4 5 (33989491680531) true = box36647_8_gram54_right := by decide +kernel

private def box36647_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram54_left.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a46542659564856492547254615474924251))).map Grid.toRows)
private def box36647_8_gram55_run0 : Option (Grid 11) := box36647_8_gram55_run0Rows.map Grid.ofRows
private theorem box36647_8_gram55_run0_eq : (box36647_8_gram54_left.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a46542659564856492547254615474924251)) = box36647_8_gram55_run0 := by decide +kernel

private def box36647_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run0.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a465))).map Grid.toRows)
private def box36647_8_gram55_run8 : Option (Grid 11) := box36647_8_gram55_run8Rows.map Grid.ofRows
private theorem box36647_8_gram55_run8_eq : (box36647_8_gram55_run0.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a465)) = box36647_8_gram55_run8 := by decide +kernel

private def box36647_8_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run8.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4))).map Grid.toRows)
private def box36647_8_gram55_run16 : Option (Grid 11) := box36647_8_gram55_run16Rows.map Grid.ofRows
private theorem box36647_8_gram55_run16_eq : (box36647_8_gram55_run8.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4)) = box36647_8_gram55_run16 := by decide +kernel

private def box36647_8_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run16.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a38472548273749243728742))).map Grid.toRows)
private def box36647_8_gram55_run24 : Option (Grid 11) := box36647_8_gram55_run24Rows.map Grid.ofRows
private theorem box36647_8_gram55_run24_eq : (box36647_8_gram55_run16.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a38472548273749243728742)) = box36647_8_gram55_run24 := by decide +kernel

private def box36647_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run24.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742))).map Grid.toRows)
private def box36647_8_gram55_run32 : Option (Grid 11) := box36647_8_gram55_run32Rows.map Grid.ofRows
private theorem box36647_8_gram55_run32_eq : (box36647_8_gram55_run24.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742)) = box36647_8_gram55_run32 := by decide +kernel

private def box36647_8_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run32.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a53284725470838273749243728742))).map Grid.toRows)
private def box36647_8_gram55_run40 : Option (Grid 11) := box36647_8_gram55_run40Rows.map Grid.ofRows
private theorem box36647_8_gram55_run40_eq : (box36647_8_gram55_run32.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a53284725470838273749243728742)) = box36647_8_gram55_run40 := by decide +kernel

private def box36647_8_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run40.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a38432848273637243728742854232703120))).map Grid.toRows)
private def box36647_8_gram55_run48 : Option (Grid 11) := box36647_8_gram55_run48Rows.map Grid.ofRows
private theorem box36647_8_gram55_run48_eq : (box36647_8_gram55_run40.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a38432848273637243728742854232703120)) = box36647_8_gram55_run48 := by decide +kernel

private def box36647_8_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run48.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a384))).map Grid.toRows)
private def box36647_8_gram55_run56 : Option (Grid 11) := box36647_8_gram55_run56Rows.map Grid.ofRows
private theorem box36647_8_gram55_run56_eq : (box36647_8_gram55_run48.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a384)) = box36647_8_gram55_run56 := by decide +kernel

private def box36647_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run56.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492))).map Grid.toRows)
private def box36647_8_gram55_run64 : Option (Grid 11) := box36647_8_gram55_run64Rows.map Grid.ofRows
private theorem box36647_8_gram55_run64_eq : (box36647_8_gram55_run56.bind (run row36647Orientation.signs 8 0xa761a731763131203210a384327476546354725471547492)) = box36647_8_gram55_run64 := by decide +kernel

private def box36647_8_gram55_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram55_run64.bind (run row36647Orientation.signs 4 0xa761a73176313120))).map Grid.toRows)
private def box36647_8_gram55_run72 : Option (Grid 11) := box36647_8_gram55_run72Rows.map Grid.ofRows
private theorem box36647_8_gram55_run72_eq : (box36647_8_gram55_run64.bind (run row36647Orientation.signs 4 0xa761a73176313120)) = box36647_8_gram55_run72 := by decide +kernel

private theorem box36647_8_gram55_run : box36647_8_gram54_left.bind (run row36647Orientation.signs 76 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a46542659564856492547254615474924251) = box36647_8_gram55_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a46542659564856492547254615474924251 box36647_8_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 60 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a465 box36647_8_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 52 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4 box36647_8_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 44 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a38472548273749243728742 box36647_8_gram55_run24_eq (run_from_eq row36647Orientation.signs 8 36 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742 box36647_8_gram55_run32_eq (run_from_eq row36647Orientation.signs 8 28 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a53284725470838273749243728742 box36647_8_gram55_run40_eq (run_from_eq row36647Orientation.signs 8 20 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a38432848273637243728742854232703120 box36647_8_gram55_run48_eq (run_from_eq row36647Orientation.signs 8 12 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a384 box36647_8_gram55_run56_eq (run_from_eq row36647Orientation.signs 8 4 0xa761a731763131203210a384327476546354725471547492 box36647_8_gram55_run64_eq (box36647_8_gram55_run72_eq)))))))))

def box36647_8_gram55 : Tree 11 := .close 76 0xa761a731763131203210a384327476546354725471547492437263a1534131203210928686a5a3843284827363724372874285423270312082a532847254708382737492437287428542702182a572547154827374928742854243a8a3847254827374924372874282a99864725482737492874282a986a4a9649864925472542154749282a5a46542659564856492547254615474924251
private theorem box36647_8_gram55_checked : box36647_8_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram55_run (by decide +kernel)

private def box36647_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram54_right.bind (run row36647Orientation.signs 8 0x63716341763163203120327476547254715474924392937260525021926492547254215474924265956492547254615474924251))).map Grid.toRows)
private def box36647_8_gram56_run0 : Option (Grid 11) := box36647_8_gram56_run0Rows.map Grid.ofRows
private theorem box36647_8_gram56_run0_eq : (box36647_8_gram54_right.bind (run row36647Orientation.signs 8 0x63716341763163203120327476547254715474924392937260525021926492547254215474924265956492547254615474924251)) = box36647_8_gram56_run0 := by decide +kernel

private def box36647_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram56_run0.bind (run row36647Orientation.signs 8 0x637163417631632031203274765472547154749243929372605250219264925472542154))).map Grid.toRows)
private def box36647_8_gram56_run8 : Option (Grid 11) := box36647_8_gram56_run8Rows.map Grid.ofRows
private theorem box36647_8_gram56_run8_eq : (box36647_8_gram56_run0.bind (run row36647Orientation.signs 8 0x637163417631632031203274765472547154749243929372605250219264925472542154)) = box36647_8_gram56_run8 := by decide +kernel

private def box36647_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram56_run8.bind (run row36647Orientation.signs 8 0x6371634176316320312032747654725471547492))).map Grid.toRows)
private def box36647_8_gram56_run16 : Option (Grid 11) := box36647_8_gram56_run16Rows.map Grid.ofRows
private theorem box36647_8_gram56_run16_eq : (box36647_8_gram56_run8.bind (run row36647Orientation.signs 8 0x6371634176316320312032747654725471547492)) = box36647_8_gram56_run16 := by decide +kernel

private def box36647_8_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram56_run16.bind (run row36647Orientation.signs 2 0x63716341))).map Grid.toRows)
private def box36647_8_gram56_run24 : Option (Grid 11) := box36647_8_gram56_run24Rows.map Grid.ofRows
private theorem box36647_8_gram56_run24_eq : (box36647_8_gram56_run16.bind (run row36647Orientation.signs 2 0x63716341)) = box36647_8_gram56_run24 := by decide +kernel

private theorem box36647_8_gram56_run : box36647_8_gram54_right.bind (run row36647Orientation.signs 26 0x63716341763163203120327476547254715474924392937260525021926492547254215474924265956492547254615474924251) = box36647_8_gram56_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x63716341763163203120327476547254715474924392937260525021926492547254215474924265956492547254615474924251 box36647_8_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x637163417631632031203274765472547154749243929372605250219264925472542154 box36647_8_gram56_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x6371634176316320312032747654725471547492 box36647_8_gram56_run16_eq (box36647_8_gram56_run24_eq)))

def box36647_8_gram56 : Tree 11 := .close 26 0x63716341763163203120327476547254715474924392937260525021926492547254215474924265956492547254615474924251
private theorem box36647_8_gram56_checked : box36647_8_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram56_run (by decide +kernel)

def box36647_8_gram54 : Tree 11 := .split 17 0x321031203210312032103120749586a49254954243a8a465a2654265216595646152 4 5 (33989491680531) box36647_8_gram55 box36647_8_gram56
private theorem box36647_8_gram54_checked : box36647_8_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram54_run box36647_8_gram54_left_eq box36647_8_gram54_right_eq box36647_8_gram55_checked box36647_8_gram56_checked

private def box36647_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram53_right.bind (run row36647Orientation.signs 8 0x321086a131203210749586a49254a4529542925195413120a265426521658194916461546152))).map Grid.toRows)
private def box36647_8_gram57_run0 : Option (Grid 11) := box36647_8_gram57_run0Rows.map Grid.ofRows
private theorem box36647_8_gram57_run0_eq : (box36647_8_gram53_right.bind (run row36647Orientation.signs 8 0x321086a131203210749586a49254a4529542925195413120a265426521658194916461546152)) = box36647_8_gram57_run0 := by decide +kernel

private def box36647_8_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram57_run0.bind (run row36647Orientation.signs 8 0x321086a131203210749586a49254a452954292519541))).map Grid.toRows)
private def box36647_8_gram57_run8 : Option (Grid 11) := box36647_8_gram57_run8Rows.map Grid.ofRows
private theorem box36647_8_gram57_run8_eq : (box36647_8_gram57_run0.bind (run row36647Orientation.signs 8 0x321086a131203210749586a49254a452954292519541)) = box36647_8_gram57_run8 := by decide +kernel

private def box36647_8_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram57_run8.bind (run row36647Orientation.signs 3 0x321086a13120))).map Grid.toRows)
private def box36647_8_gram57_run16 : Option (Grid 11) := box36647_8_gram57_run16Rows.map Grid.ofRows
private theorem box36647_8_gram57_run16_eq : (box36647_8_gram57_run8.bind (run row36647Orientation.signs 3 0x321086a13120)) = box36647_8_gram57_run16 := by decide +kernel

private theorem box36647_8_gram57_run : box36647_8_gram53_right.bind (run row36647Orientation.signs 19 0x321086a131203210749586a49254a4529542925195413120a265426521658194916461546152) = box36647_8_gram57_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x321086a131203210749586a49254a4529542925195413120a265426521658194916461546152 box36647_8_gram57_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x321086a131203210749586a49254a452954292519541 box36647_8_gram57_run8_eq (box36647_8_gram57_run16_eq))

private def box36647_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram57_run16 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram57_left : Option (Grid 11) := box36647_8_gram57_leftRows.map Grid.ofRows
private theorem box36647_8_gram57_left_eq : splitChild? row36647Orientation.signs box36647_8_gram57_run16 0 0 4 5 (33989491680531) false = box36647_8_gram57_left := by decide +kernel

private def box36647_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram57_run16 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram57_right : Option (Grid 11) := box36647_8_gram57_rightRows.map Grid.ofRows
private theorem box36647_8_gram57_right_eq : splitChild? row36647Orientation.signs box36647_8_gram57_run16 0 0 4 5 (33989491680531) true = box36647_8_gram57_right := by decide +kernel

private def box36647_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram57_left.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a1856142658694819495649164925472546154749264524251))).map Grid.toRows)
private def box36647_8_gram58_run0 : Option (Grid 11) := box36647_8_gram58_run0Rows.map Grid.ofRows
private theorem box36647_8_gram58_run0_eq : (box36647_8_gram57_left.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a1856142658694819495649164925472546154749264524251)) = box36647_8_gram58_run0 := by decide +kernel

private def box36647_8_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run0.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a18561426586948194))).map Grid.toRows)
private def box36647_8_gram58_run8 : Option (Grid 11) := box36647_8_gram58_run8Rows.map Grid.ofRows
private theorem box36647_8_gram58_run8_eq : (box36647_8_gram58_run0.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a18561426586948194)) = box36647_8_gram58_run8 := by decide +kernel

private def box36647_8_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run8.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a964986491649254825472542154))).map Grid.toRows)
private def box36647_8_gram58_run16 : Option (Grid 11) := box36647_8_gram58_run16Rows.map Grid.ofRows
private theorem box36647_8_gram58_run16_eq : (box36647_8_gram58_run8.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a964986491649254825472542154)) = box36647_8_gram58_run16 := by decide +kernel

private def box36647_8_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run16.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194))).map Grid.toRows)
private def box36647_8_gram58_run24 : Option (Grid 11) := box36647_8_gram58_run24Rows.map Grid.ofRows
private theorem box36647_8_gram58_run24_eq : (box36647_8_gram58_run16.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194)) = box36647_8_gram58_run24 := by decide +kernel

private def box36647_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run24.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a880653284986472547154827374924372605287426542))).map Grid.toRows)
private def box36647_8_gram58_run32 : Option (Grid 11) := box36647_8_gram58_run32Rows.map Grid.ofRows
private theorem box36647_8_gram58_run32_eq : (box36647_8_gram58_run24.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a880653284986472547154827374924372605287426542)) = box36647_8_gram58_run32 := by decide +kernel

private def box36647_8_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run32.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a8806532849864))).map Grid.toRows)
private def box36647_8_gram58_run40 : Option (Grid 11) := box36647_8_gram58_run40Rows.map Grid.ofRows
private theorem box36647_8_gram58_run40_eq : (box36647_8_gram58_run32.bind (run row36647Orientation.signs 8 0x7054708340838073749243828072407287427032327170218230312082a943a8806532849864)) = box36647_8_gram58_run40 := by decide +kernel

private def box36647_8_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run40.bind (run row36647Orientation.signs 8 0x70547083408380737492438280724072874270323271))).map Grid.toRows)
private def box36647_8_gram58_run48 : Option (Grid 11) := box36647_8_gram58_run48Rows.map Grid.ofRows
private theorem box36647_8_gram58_run48_eq : (box36647_8_gram58_run40.bind (run row36647Orientation.signs 8 0x70547083408380737492438280724072874270323271)) = box36647_8_gram58_run48 := by decide +kernel

private def box36647_8_gram58_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram58_run48.bind (run row36647Orientation.signs 3 0x705470834083))).map Grid.toRows)
private def box36647_8_gram58_run56 : Option (Grid 11) := box36647_8_gram58_run56Rows.map Grid.ofRows
private theorem box36647_8_gram58_run56_eq : (box36647_8_gram58_run48.bind (run row36647Orientation.signs 3 0x705470834083)) = box36647_8_gram58_run56 := by decide +kernel

private theorem box36647_8_gram58_run : box36647_8_gram57_left.bind (run row36647Orientation.signs 59 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a1856142658694819495649164925472546154749264524251) = box36647_8_gram58_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a1856142658694819495649164925472546154749264524251 box36647_8_gram58_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a18561426586948194 box36647_8_gram58_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a964986491649254825472542154 box36647_8_gram58_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194 box36647_8_gram58_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x7054708340838073749243828072407287427032327170218230312082a943a880653284986472547154827374924372605287426542 box36647_8_gram58_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x7054708340838073749243828072407287427032327170218230312082a943a8806532849864 box36647_8_gram58_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083408380737492438280724072874270323271 box36647_8_gram58_run48_eq (box36647_8_gram58_run56_eq)))))))

def box36647_8_gram58 : Tree 11 := .close 59 0x7054708340838073749243828072407287427032327170218230312082a943a88065328498647254715482737492437260528742654286a18561502182a985a682a686948194a984a9649864916492548254725421547492a452645286a1856142658694819495649164925472546154749264524251
private theorem box36647_8_gram58_checked : box36647_8_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram58_run (by decide +kernel)

private def box36647_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram57_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_8_gram59_run0 : Option (Grid 11) := box36647_8_gram59_run0Rows.map Grid.ofRows
private theorem box36647_8_gram59_run0_eq : (box36647_8_gram57_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_8_gram59_run0 := by decide +kernel

private theorem box36647_8_gram59_run : box36647_8_gram57_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_8_gram59_run0 :=
  box36647_8_gram59_run0_eq

def box36647_8_gram59 : Tree 11 := .close 2 0x54624251
private theorem box36647_8_gram59_checked : box36647_8_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram59_run (by decide +kernel)

def box36647_8_gram57 : Tree 11 := .split 19 0x321086a131203210749586a49254a4529542925195413120a265426521658194916461546152 4 5 (33989491680531) box36647_8_gram58 box36647_8_gram59
private theorem box36647_8_gram57_checked : box36647_8_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram57_run box36647_8_gram57_left_eq box36647_8_gram57_right_eq box36647_8_gram58_checked box36647_8_gram59_checked

def box36647_8_gram53 : Tree 11 := .split 5 0x6154a45242a661949864 5 6 (71858036567557) box36647_8_gram54 box36647_8_gram57
private theorem box36647_8_gram53_checked : box36647_8_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram53_run box36647_8_gram53_left_eq box36647_8_gram53_right_eq box36647_8_gram54_checked box36647_8_gram57_checked

def box36647_8_gram35 : Tree 11 := .split 7 0x425121a661949154615221a69564 4 6 (-172840822932960) box36647_8_gram36 box36647_8_gram53
theorem box36647_8_gram35_checked : box36647_8_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram35_run box36647_8_gram35_left_eq box36647_8_gram35_right_eq box36647_8_gram36_checked box36647_8_gram53_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
