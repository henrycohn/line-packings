module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram55_left.bind (run row36647Orientation.signs 8 0x43a8a4659154a45221a642656194956491547451))).map Grid.toRows)
private def box36647_11_gram56_run0 : Option (Grid 11) := box36647_11_gram56_run0Rows.map Grid.ofRows
private theorem box36647_11_gram56_run0_eq : (box36647_11_gram55_left.bind (run row36647Orientation.signs 8 0x43a8a4659154a45221a642656194956491547451)) = box36647_11_gram56_run0 := by decide +kernel

private def box36647_11_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram56_run0.bind (run row36647Orientation.signs 2 0x43a8a465))).map Grid.toRows)
private def box36647_11_gram56_run8 : Option (Grid 11) := box36647_11_gram56_run8Rows.map Grid.ofRows
private theorem box36647_11_gram56_run8_eq : (box36647_11_gram56_run0.bind (run row36647Orientation.signs 2 0x43a8a465)) = box36647_11_gram56_run8 := by decide +kernel

private theorem box36647_11_gram56_run : box36647_11_gram55_left.bind (run row36647Orientation.signs 10 0x43a8a4659154a45221a642656194956491547451) = box36647_11_gram56_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x43a8a4659154a45221a642656194956491547451 box36647_11_gram56_run0_eq (box36647_11_gram56_run8_eq)

private def box36647_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram56_run8 0 0 4 6 (-174423483979418) false).map Grid.toRows)
private def box36647_11_gram56_left : Option (Grid 11) := box36647_11_gram56_leftRows.map Grid.ofRows
private theorem box36647_11_gram56_left_eq : splitChild? row36647Orientation.signs box36647_11_gram56_run8 0 0 4 6 (-174423483979418) false = box36647_11_gram56_left := by decide +kernel

private def box36647_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram56_run8 0 0 4 6 (-174423483979418) true).map Grid.toRows)
private def box36647_11_gram56_right : Option (Grid 11) := box36647_11_gram56_rightRows.map Grid.ofRows
private theorem box36647_11_gram56_right_eq : splitChild? row36647Orientation.signs box36647_11_gram56_run8 0 0 4 6 (-174423483979418) true = box36647_11_gram56_right := by decide +kernel

private def box36647_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram56_left.bind (run row36647Orientation.signs 7 0x85a6865485a6856486a486946194))).map Grid.toRows)
private def box36647_11_gram57_run0 : Option (Grid 11) := box36647_11_gram57_run0Rows.map Grid.ofRows
private theorem box36647_11_gram57_run0_eq : (box36647_11_gram56_left.bind (run row36647Orientation.signs 7 0x85a6865485a6856486a486946194)) = box36647_11_gram57_run0 := by decide +kernel

private theorem box36647_11_gram57_run : box36647_11_gram56_left.bind (run row36647Orientation.signs 7 0x85a6865485a6856486a486946194) = box36647_11_gram57_run0 :=
  box36647_11_gram57_run0_eq

private def box36647_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram57_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram57_left : Option (Grid 11) := box36647_11_gram57_leftRows.map Grid.ofRows
private theorem box36647_11_gram57_left_eq : splitChild? row36647Orientation.signs box36647_11_gram57_run0 0 0 5 6 (87089276379343) false = box36647_11_gram57_left := by decide +kernel

private def box36647_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram57_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram57_right : Option (Grid 11) := box36647_11_gram57_rightRows.map Grid.ofRows
private theorem box36647_11_gram57_right_eq : splitChild? row36647Orientation.signs box36647_11_gram57_run0 0 0 5 6 (87089276379343) true = box36647_11_gram57_right := by decide +kernel

private def box36647_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram57_left.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a964865491544051502185a6a465a26542652165956486546152))).map Grid.toRows)
private def box36647_11_gram58_run0 : Option (Grid 11) := box36647_11_gram58_run0Rows.map Grid.ofRows
private theorem box36647_11_gram58_run0_eq : (box36647_11_gram57_left.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a964865491544051502185a6a465a26542652165956486546152)) = box36647_11_gram58_run0 := by decide +kernel

private def box36647_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run0.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a9648654915440515021))).map Grid.toRows)
private def box36647_11_gram58_run8 : Option (Grid 11) := box36647_11_gram58_run8Rows.map Grid.ofRows
private theorem box36647_11_gram58_run8_eq : (box36647_11_gram58_run0.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a9648654915440515021)) = box36647_11_gram58_run8 := by decide +kernel

private def box36647_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run8.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a681658654725474929041))).map Grid.toRows)
private def box36647_11_gram58_run16 : Option (Grid 11) := box36647_11_gram58_run16Rows.map Grid.ofRows
private theorem box36647_11_gram58_run16_eq : (box36647_11_gram58_run8.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a681658654725474929041)) = box36647_11_gram58_run16 := by decide +kernel

private def box36647_11_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run16.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742))).map Grid.toRows)
private def box36647_11_gram58_run24 : Option (Grid 11) := box36647_11_gram58_run24Rows.map Grid.ofRows
private theorem box36647_11_gram58_run24_eq : (box36647_11_gram58_run16.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742)) = box36647_11_gram58_run24 := by decide +kernel

private def box36647_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run24.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a686547254708382737492874280413270))).map Grid.toRows)
private def box36647_11_gram58_run32 : Option (Grid 11) := box36647_11_gram58_run32Rows.map Grid.ofRows
private theorem box36647_11_gram58_run32_eq : (box36647_11_gram58_run24.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a686547254708382737492874280413270)) = box36647_11_gram58_run32 := by decide +kernel

private def box36647_11_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run32.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a6))).map Grid.toRows)
private def box36647_11_gram58_run40 : Option (Grid 11) := box36647_11_gram58_run40Rows.map Grid.ofRows
private theorem box36647_11_gram58_run40_eq : (box36647_11_gram58_run32.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a6)) = box36647_11_gram58_run40 := by decide +kernel

private def box36647_11_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run40.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a38453748654725470838273807374928092))).map Grid.toRows)
private def box36647_11_gram58_run48 : Option (Grid 11) := box36647_11_gram58_run48Rows.map Grid.ofRows
private theorem box36647_11_gram58_run48_eq : (box36647_11_gram58_run40.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a38453748654725470838273807374928092)) = box36647_11_gram58_run48 := by decide +kernel

private def box36647_11_gram58_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run48.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a384))).map Grid.toRows)
private def box36647_11_gram58_run56 : Option (Grid 11) := box36647_11_gram58_run56Rows.map Grid.ofRows
private theorem box36647_11_gram58_run56_eq : (box36647_11_gram58_run48.bind (run row36647Orientation.signs 8 0x7042408181308120312042a882a632a54285a384)) = box36647_11_gram58_run56 := by decide +kernel

private def box36647_11_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram58_run56.bind (run row36647Orientation.signs 2 0x70424081))).map Grid.toRows)
private def box36647_11_gram58_run64 : Option (Grid 11) := box36647_11_gram58_run64Rows.map Grid.ofRows
private theorem box36647_11_gram58_run64_eq : (box36647_11_gram58_run56.bind (run row36647Orientation.signs 2 0x70424081)) = box36647_11_gram58_run64 := by decide +kernel

private theorem box36647_11_gram58_run : box36647_11_gram57_left.bind (run row36647Orientation.signs 66 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a964865491544051502185a6a465a26542652165956486546152) = box36647_11_gram58_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a964865491544051502185a6a465a26542652165956486546152 box36647_11_gram58_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a9648654915440515021 box36647_11_gram58_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a681658654725474929041 box36647_11_gram58_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742 box36647_11_gram58_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a686547254708382737492874280413270 box36647_11_gram58_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a6 box36647_11_gram58_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x7042408181308120312042a882a632a54285a38453748654725470838273807374928092 box36647_11_gram58_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x7042408181308120312042a882a632a54285a384 box36647_11_gram58_run56_eq (box36647_11_gram58_run64_eq))))))))

def box36647_11_gram58 : Tree 11 := .close 66 0x7042408181308120312042a882a632a54285a3845374865472547083827380737492809243824372907298428742327085a682a68654725470838273749287428041327085a68165865472547083827374928742804185a682a68165865472547492904185a692a6a984a964865491544051502185a6a465a26542652165956486546152
private theorem box36647_11_gram58_checked : box36647_11_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram58_run (by decide +kernel)

private def box36647_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram57_right.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a68654749285a692a6a9848654502185a642a6a465a2652165))).map Grid.toRows)
private def box36647_11_gram59_run0 : Option (Grid 11) := box36647_11_gram59_run0Rows.map Grid.ofRows
private theorem box36647_11_gram59_run0_eq : (box36647_11_gram57_right.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a68654749285a692a6a9848654502185a642a6a465a2652165)) = box36647_11_gram59_run0 := by decide +kernel

private def box36647_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram59_run0.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a68654749285a692a6))).map Grid.toRows)
private def box36647_11_gram59_run8 : Option (Grid 11) := box36647_11_gram59_run8Rows.map Grid.ofRows
private theorem box36647_11_gram59_run8_eq : (box36647_11_gram59_run0.bind (run row36647Orientation.signs 8 0x85a682a695869864865485a6865485a6865485a68654749285a692a6)) = box36647_11_gram59_run8 := by decide +kernel

private def box36647_11_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram59_run8.bind (run row36647Orientation.signs 6 0x85a682a695869864865485a6))).map Grid.toRows)
private def box36647_11_gram59_run16 : Option (Grid 11) := box36647_11_gram59_run16Rows.map Grid.ofRows
private theorem box36647_11_gram59_run16_eq : (box36647_11_gram59_run8.bind (run row36647Orientation.signs 6 0x85a682a695869864865485a6)) = box36647_11_gram59_run16 := by decide +kernel

private theorem box36647_11_gram59_run : box36647_11_gram57_right.bind (run row36647Orientation.signs 22 0x85a682a695869864865485a6865485a6865485a68654749285a692a6a9848654502185a642a6a465a2652165) = box36647_11_gram59_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a682a695869864865485a6865485a6865485a68654749285a692a6a9848654502185a642a6a465a2652165 box36647_11_gram59_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a682a695869864865485a6865485a6865485a68654749285a692a6 box36647_11_gram59_run8_eq (box36647_11_gram59_run16_eq))

private def box36647_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram59_run16 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram59_left : Option (Grid 11) := box36647_11_gram59_leftRows.map Grid.ofRows
private theorem box36647_11_gram59_left_eq : splitChild? row36647Orientation.signs box36647_11_gram59_run16 0 0 4 5 (12231384150709) false = box36647_11_gram59_left := by decide +kernel

private def box36647_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram59_run16 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram59_right : Option (Grid 11) := box36647_11_gram59_rightRows.map Grid.ofRows
private theorem box36647_11_gram59_right_eq : splitChild? row36647Orientation.signs box36647_11_gram59_run16 0 0 4 5 (12231384150709) true = box36647_11_gram59_right := by decide +kernel

private def box36647_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram59_left.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a4654265816580658194986485648654725491546154705493826052405195415041))).map Grid.toRows)
private def box36647_11_gram60_run0 : Option (Grid 11) := box36647_11_gram60_run0Rows.map Grid.ofRows
private theorem box36647_11_gram60_run0_eq : (box36647_11_gram59_left.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a4654265816580658194986485648654725491546154705493826052405195415041)) = box36647_11_gram60_run0 := by decide +kernel

private def box36647_11_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram60_run0.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a46542658165806581949864856486547254))).map Grid.toRows)
private def box36647_11_gram60_run8 : Option (Grid 11) := box36647_11_gram60_run8Rows.map Grid.ofRows
private theorem box36647_11_gram60_run8_eq : (box36647_11_gram60_run0.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a46542658165806581949864856486547254)) = box36647_11_gram60_run8 := by decide +kernel

private def box36647_11_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram60_run8.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a465))).map Grid.toRows)
private def box36647_11_gram60_run16 : Option (Grid 11) := box36647_11_gram60_run16Rows.map Grid.ofRows
private theorem box36647_11_gram60_run16_eq : (box36647_11_gram60_run8.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a465)) = box36647_11_gram60_run16 := by decide +kernel

private def box36647_11_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram60_run16.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742))).map Grid.toRows)
private def box36647_11_gram60_run24 : Option (Grid 11) := box36647_11_gram60_run24Rows.map Grid.ofRows
private theorem box36647_11_gram60_run24_eq : (box36647_11_gram60_run16.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742)) = box36647_11_gram60_run24 := by decide +kernel

private def box36647_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram60_run24.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a9845374))).map Grid.toRows)
private def box36647_11_gram60_run32 : Option (Grid 11) := box36647_11_gram60_run32Rows.map Grid.ofRows
private theorem box36647_11_gram60_run32_eq : (box36647_11_gram60_run24.bind (run row36647Orientation.signs 8 0x8753879298425342327082305397329785a692a695864385a9845374)) = box36647_11_gram60_run32 := by decide +kernel

private def box36647_11_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram60_run32.bind (run row36647Orientation.signs 6 0x875387929842534232708230))).map Grid.toRows)
private def box36647_11_gram60_run40 : Option (Grid 11) := box36647_11_gram60_run40Rows.map Grid.ofRows
private theorem box36647_11_gram60_run40_eq : (box36647_11_gram60_run32.bind (run row36647Orientation.signs 6 0x875387929842534232708230)) = box36647_11_gram60_run40 := by decide +kernel

private theorem box36647_11_gram60_run : box36647_11_gram59_left.bind (run row36647Orientation.signs 46 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a4654265816580658194986485648654725491546154705493826052405195415041) = box36647_11_gram60_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a4654265816580658194986485648654725491546154705493826052405195415041 box36647_11_gram60_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a46542658165806581949864856486547254 box36647_11_gram60_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a465 box36647_11_gram60_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742 box36647_11_gram60_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x8753879298425342327082305397329785a692a695864385a9845374 box36647_11_gram60_run32_eq (box36647_11_gram60_run40_eq)))))

def box36647_11_gram60 : Tree 11 := .close 46 0x8753879298425342327082305397329785a692a695864385a984537498548654725470837492938243828742854232708210539785a682a69586a4654265816580658194986485648654725491546154705493826052405195415041
private theorem box36647_11_gram60_checked : box36647_11_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram60_run (by decide +kernel)

private def box36647_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram59_right.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a9848654725491547492938260525021312085a6a465426521659564865472546154))).map Grid.toRows)
private def box36647_11_gram61_run0 : Option (Grid 11) := box36647_11_gram61_run0Rows.map Grid.ofRows
private theorem box36647_11_gram61_run0_eq : (box36647_11_gram59_right.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a9848654725491547492938260525021312085a6a465426521659564865472546154)) = box36647_11_gram61_run0 := by decide +kernel

private def box36647_11_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run0.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a98486547254915474929382605250213120))).map Grid.toRows)
private def box36647_11_gram61_run8 : Option (Grid 11) := box36647_11_gram61_run8Rows.map Grid.ofRows
private theorem box36647_11_gram61_run8_eq : (box36647_11_gram61_run0.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a98486547254915474929382605250213120)) = box36647_11_gram61_run8 := by decide +kernel

private def box36647_11_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run8.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a984))).map Grid.toRows)
private def box36647_11_gram61_run16 : Option (Grid 11) := box36647_11_gram61_run16Rows.map Grid.ofRows
private theorem box36647_11_gram61_run16_eq : (box36647_11_gram61_run8.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a984)) = box36647_11_gram61_run16 := by decide +kernel

private def box36647_11_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run16.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a672547083827374928065875486547254))).map Grid.toRows)
private def box36647_11_gram61_run24 : Option (Grid 11) := box36647_11_gram61_run24Rows.map Grid.ofRows
private theorem box36647_11_gram61_run24_eq : (box36647_11_gram61_run16.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a672547083827374928065875486547254)) = box36647_11_gram61_run24 := by decide +kernel

private def box36647_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run24.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6))).map Grid.toRows)
private def box36647_11_gram61_run32 : Option (Grid 11) := box36647_11_gram61_run32Rows.map Grid.ofRows
private theorem box36647_11_gram61_run32_eq : (box36647_11_gram61_run24.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6)) = box36647_11_gram61_run32 := by decide +kernel

private def box36647_11_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run32.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654))).map Grid.toRows)
private def box36647_11_gram61_run40 : Option (Grid 11) := box36647_11_gram61_run40Rows.map Grid.ofRows
private theorem box36647_11_gram61_run40_eq : (box36647_11_gram61_run32.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654)) = box36647_11_gram61_run40 := by decide +kernel

private def box36647_11_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run40.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382))).map Grid.toRows)
private def box36647_11_gram61_run48 : Option (Grid 11) := box36647_11_gram61_run48Rows.map Grid.ofRows
private theorem box36647_11_gram61_run48_eq : (box36647_11_gram61_run40.bind (run row36647Orientation.signs 8 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382)) = box36647_11_gram61_run48 := by decide +kernel

private def box36647_11_gram61_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run48.bind (run row36647Orientation.signs 8 0x985498739573857387539372874293415341327031204385))).map Grid.toRows)
private def box36647_11_gram61_run56 : Option (Grid 11) := box36647_11_gram61_run56Rows.map Grid.ofRows
private theorem box36647_11_gram61_run56_eq : (box36647_11_gram61_run48.bind (run row36647Orientation.signs 8 0x985498739573857387539372874293415341327031204385)) = box36647_11_gram61_run56 := by decide +kernel

private def box36647_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram61_run56.bind (run row36647Orientation.signs 4 0x9854987395738573))).map Grid.toRows)
private def box36647_11_gram61_run64 : Option (Grid 11) := box36647_11_gram61_run64Rows.map Grid.ofRows
private theorem box36647_11_gram61_run64_eq : (box36647_11_gram61_run56.bind (run row36647Orientation.signs 4 0x9854987395738573)) = box36647_11_gram61_run64 := by decide +kernel

private theorem box36647_11_gram61_run : box36647_11_gram59_right.bind (run row36647Orientation.signs 68 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a9848654725491547492938260525021312085a6a465426521659564865472546154) = box36647_11_gram61_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a9848654725491547492938260525021312085a6a465426521659564865472546154 box36647_11_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a98486547254915474929382605250213120 box36647_11_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a984 box36647_11_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a672547083827374928065875486547254 box36647_11_gram61_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6 box36647_11_gram61_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654 box36647_11_gram61_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382 box36647_11_gram61_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x985498739573857387539372874293415341327031204385 box36647_11_gram61_run56_eq (box36647_11_gram61_run64_eq))))))))

def box36647_11_gram61 : Tree 11 := .close 68 0x98549873957385738753937287429341534132703120438532845374327472547083827374924382437287428542327043a882a6a3848654725470838273749243728742327085a6725470838273749280658754865472547492605250613210539785a692a6a9848654725491547492938260525021312085a6a465426521659564865472546154
private theorem box36647_11_gram61_checked : box36647_11_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram61_run (by decide +kernel)

def box36647_11_gram59 : Tree 11 := .split 22 0x85a682a695869864865485a6865485a6865485a68654749285a692a6a9848654502185a642a6a465a2652165 4 5 (12231384150709) box36647_11_gram60 box36647_11_gram61
private theorem box36647_11_gram59_checked : box36647_11_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram59_run box36647_11_gram59_left_eq box36647_11_gram59_right_eq box36647_11_gram60_checked box36647_11_gram61_checked

def box36647_11_gram57 : Tree 11 := .split 7 0x85a6865485a6856486a486946194 5 6 (87089276379343) box36647_11_gram58 box36647_11_gram59
private theorem box36647_11_gram57_checked : box36647_11_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram57_run box36647_11_gram57_left_eq box36647_11_gram57_right_eq box36647_11_gram58_checked box36647_11_gram59_checked

private def box36647_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram56_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_11_gram62_run0 : Option (Grid 11) := box36647_11_gram62_run0Rows.map Grid.ofRows
private theorem box36647_11_gram62_run0_eq : (box36647_11_gram56_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_11_gram62_run0 := by decide +kernel

private theorem box36647_11_gram62_run : box36647_11_gram56_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_11_gram62_run0 :=
  box36647_11_gram62_run0_eq

private def box36647_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram62_run0 0 0 5 6 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram62_left : Option (Grid 11) := box36647_11_gram62_leftRows.map Grid.ofRows
private theorem box36647_11_gram62_left_eq : splitChild? row36647Orientation.signs box36647_11_gram62_run0 0 0 5 6 (87089276379343) false = box36647_11_gram62_left := by decide +kernel

private def box36647_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram62_run0 0 0 5 6 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram62_right : Option (Grid 11) := box36647_11_gram62_rightRows.map Grid.ofRows
private theorem box36647_11_gram62_right_eq : splitChild? row36647Orientation.signs box36647_11_gram62_run0 0 0 5 6 (87089276379343) true = box36647_11_gram62_right := by decide +kernel

private def box36647_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram62_left.bind (run row36647Orientation.signs 8 0x82a982a5986492a686a4a984a9645021a465a26542652165856491646152))).map Grid.toRows)
private def box36647_11_gram63_run0 : Option (Grid 11) := box36647_11_gram63_run0Rows.map Grid.ofRows
private theorem box36647_11_gram63_run0_eq : (box36647_11_gram62_left.bind (run row36647Orientation.signs 8 0x82a982a5986492a686a4a984a9645021a465a26542652165856491646152)) = box36647_11_gram63_run0 := by decide +kernel

private def box36647_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram63_run0.bind (run row36647Orientation.signs 7 0x82a982a5986492a686a4a984a964))).map Grid.toRows)
private def box36647_11_gram63_run8 : Option (Grid 11) := box36647_11_gram63_run8Rows.map Grid.ofRows
private theorem box36647_11_gram63_run8_eq : (box36647_11_gram63_run0.bind (run row36647Orientation.signs 7 0x82a982a5986492a686a4a984a964)) = box36647_11_gram63_run8 := by decide +kernel

private theorem box36647_11_gram63_run : box36647_11_gram62_left.bind (run row36647Orientation.signs 15 0x82a982a5986492a686a4a984a9645021a465a26542652165856491646152) = box36647_11_gram63_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x82a982a5986492a686a4a984a9645021a465a26542652165856491646152 box36647_11_gram63_run0_eq (box36647_11_gram63_run8_eq)

private def box36647_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram63_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram63_left : Option (Grid 11) := box36647_11_gram63_leftRows.map Grid.ofRows
private theorem box36647_11_gram63_left_eq : splitChild? row36647Orientation.signs box36647_11_gram63_run8 0 0 4 5 (12231384150709) false = box36647_11_gram63_left := by decide +kernel

private def box36647_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram63_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram63_right : Option (Grid 11) := box36647_11_gram63_rightRows.map Grid.ofRows
private theorem box36647_11_gram63_right_eq : splitChild? row36647Orientation.signs box36647_11_gram63_run8 0 0 4 5 (12231384150709) true = box36647_11_gram63_right := by decide +kernel

private def box36647_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram63_left.bind (run row36647Orientation.signs 8 0x807380927092984287428290725470838792749280929842904182a992a6a984a9647254915482a57495a46542659564856440519541))).map Grid.toRows)
private def box36647_11_gram64_run0 : Option (Grid 11) := box36647_11_gram64_run0Rows.map Grid.ofRows
private theorem box36647_11_gram64_run0_eq : (box36647_11_gram63_left.bind (run row36647Orientation.signs 8 0x807380927092984287428290725470838792749280929842904182a992a6a984a9647254915482a57495a46542659564856440519541)) = box36647_11_gram64_run0 := by decide +kernel

private def box36647_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram64_run0.bind (run row36647Orientation.signs 8 0x807380927092984287428290725470838792749280929842904182a992a6a984a96472549154))).map Grid.toRows)
private def box36647_11_gram64_run8 : Option (Grid 11) := box36647_11_gram64_run8Rows.map Grid.ofRows
private theorem box36647_11_gram64_run8_eq : (box36647_11_gram64_run0.bind (run row36647Orientation.signs 8 0x807380927092984287428290725470838792749280929842904182a992a6a984a96472549154)) = box36647_11_gram64_run8 := by decide +kernel

private def box36647_11_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram64_run8.bind (run row36647Orientation.signs 8 0x80738092709298428742829072547083879274928092))).map Grid.toRows)
private def box36647_11_gram64_run16 : Option (Grid 11) := box36647_11_gram64_run16Rows.map Grid.ofRows
private theorem box36647_11_gram64_run16_eq : (box36647_11_gram64_run8.bind (run row36647Orientation.signs 8 0x80738092709298428742829072547083879274928092)) = box36647_11_gram64_run16 := by decide +kernel

private def box36647_11_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram64_run16.bind (run row36647Orientation.signs 3 0x807380927092))).map Grid.toRows)
private def box36647_11_gram64_run24 : Option (Grid 11) := box36647_11_gram64_run24Rows.map Grid.ofRows
private theorem box36647_11_gram64_run24_eq : (box36647_11_gram64_run16.bind (run row36647Orientation.signs 3 0x807380927092)) = box36647_11_gram64_run24 := by decide +kernel

private theorem box36647_11_gram64_run : box36647_11_gram63_left.bind (run row36647Orientation.signs 27 0x807380927092984287428290725470838792749280929842904182a992a6a984a9647254915482a57495a46542659564856440519541) = box36647_11_gram64_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x807380927092984287428290725470838792749280929842904182a992a6a984a9647254915482a57495a46542659564856440519541 box36647_11_gram64_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x807380927092984287428290725470838792749280929842904182a992a6a984a96472549154 box36647_11_gram64_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x80738092709298428742829072547083879274928092 box36647_11_gram64_run16_eq (box36647_11_gram64_run24_eq)))

def box36647_11_gram64 : Tree 11 := .close 27 0x807380927092984287428290725470838792749280929842904182a992a6a984a9647254915482a57495a46542659564856440519541
private theorem box36647_11_gram64_checked : box36647_11_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram64_run (by decide +kernel)

private def box36647_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram63_right.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021a4654265216595647254615474924251))).map Grid.toRows)
private def box36647_11_gram65_run0 : Option (Grid 11) := box36647_11_gram65_run0Rows.map Grid.ofRows
private theorem box36647_11_gram65_run0_eq : (box36647_11_gram63_right.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021a4654265216595647254615474924251)) = box36647_11_gram65_run0 := by decide +kernel

private def box36647_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram65_run0.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021))).map Grid.toRows)
private def box36647_11_gram65_run8 : Option (Grid 11) := box36647_11_gram65_run8Rows.map Grid.ofRows
private theorem box36647_11_gram65_run8_eq : (box36647_11_gram65_run0.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021)) = box36647_11_gram65_run8 := by decide +kernel

private def box36647_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram65_run8.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a9))).map Grid.toRows)
private def box36647_11_gram65_run16 : Option (Grid 11) := box36647_11_gram65_run16Rows.map Grid.ofRows
private theorem box36647_11_gram65_run16_eq : (box36647_11_gram65_run8.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092984287427254827374928742904182a9)) = box36647_11_gram65_run16 := by decide +kernel

private def box36647_11_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram65_run16.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092))).map Grid.toRows)
private def box36647_11_gram65_run24 : Option (Grid 11) := box36647_11_gram65_run24Rows.map Grid.ofRows
private theorem box36647_11_gram65_run24_eq : (box36647_11_gram65_run16.bind (run row36647Orientation.signs 8 0x5021217021507210509771547083807374928092)) = box36647_11_gram65_run24 := by decide +kernel

private def box36647_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram65_run24.bind (run row36647Orientation.signs 2 0x50212170))).map Grid.toRows)
private def box36647_11_gram65_run32 : Option (Grid 11) := box36647_11_gram65_run32Rows.map Grid.ofRows
private theorem box36647_11_gram65_run32_eq : (box36647_11_gram65_run24.bind (run row36647Orientation.signs 2 0x50212170)) = box36647_11_gram65_run32 := by decide +kernel

private theorem box36647_11_gram65_run : box36647_11_gram63_right.bind (run row36647Orientation.signs 34 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021a4654265216595647254615474924251) = box36647_11_gram65_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021a4654265216595647254615474924251 box36647_11_gram65_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021 box36647_11_gram65_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x5021217021507210509771547083807374928092984287427254827374928742904182a9 box36647_11_gram65_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x5021217021507210509771547083807374928092 box36647_11_gram65_run24_eq (box36647_11_gram65_run32_eq))))

def box36647_11_gram65 : Tree 11 := .close 34 0x5021217021507210509771547083807374928092984287427254827374928742904182a992a6a984725482737492874240515021a4654265216595647254615474924251
private theorem box36647_11_gram65_checked : box36647_11_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram65_run (by decide +kernel)

def box36647_11_gram63 : Tree 11 := .split 15 0x82a982a5986492a686a4a984a9645021a465a26542652165856491646152 4 5 (12231384150709) box36647_11_gram64 box36647_11_gram65
private theorem box36647_11_gram63_checked : box36647_11_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram63_run box36647_11_gram63_left_eq box36647_11_gram63_right_eq box36647_11_gram64_checked box36647_11_gram65_checked

private def box36647_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram62_right.bind (run row36647Orientation.signs 8 0x85a692a682a686a4a98498645021a465a2654265a16521656152))).map Grid.toRows)
private def box36647_11_gram66_run0 : Option (Grid 11) := box36647_11_gram66_run0Rows.map Grid.ofRows
private theorem box36647_11_gram66_run0_eq : (box36647_11_gram62_right.bind (run row36647Orientation.signs 8 0x85a692a682a686a4a98498645021a465a2654265a16521656152)) = box36647_11_gram66_run0 := by decide +kernel

private def box36647_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram66_run0.bind (run row36647Orientation.signs 5 0x85a692a682a686a4a984))).map Grid.toRows)
private def box36647_11_gram66_run8 : Option (Grid 11) := box36647_11_gram66_run8Rows.map Grid.ofRows
private theorem box36647_11_gram66_run8_eq : (box36647_11_gram66_run0.bind (run row36647Orientation.signs 5 0x85a692a682a686a4a984)) = box36647_11_gram66_run8 := by decide +kernel

private theorem box36647_11_gram66_run : box36647_11_gram62_right.bind (run row36647Orientation.signs 13 0x85a692a682a686a4a98498645021a465a2654265a16521656152) = box36647_11_gram66_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a692a682a686a4a98498645021a465a2654265a16521656152 box36647_11_gram66_run0_eq (box36647_11_gram66_run8_eq)

private def box36647_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram66_run8 0 0 4 5 (12231384150709) false).map Grid.toRows)
private def box36647_11_gram66_left : Option (Grid 11) := box36647_11_gram66_leftRows.map Grid.ofRows
private theorem box36647_11_gram66_left_eq : splitChild? row36647Orientation.signs box36647_11_gram66_run8 0 0 4 5 (12231384150709) false = box36647_11_gram66_left := by decide +kernel

private def box36647_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram66_run8 0 0 4 5 (12231384150709) true).map Grid.toRows)
private def box36647_11_gram66_right : Option (Grid 11) := box36647_11_gram66_rightRows.map Grid.ofRows
private theorem box36647_11_gram66_right_eq : splitChild? row36647Orientation.signs box36647_11_gram66_run8 0 0 4 5 (12231384150709) true = box36647_11_gram66_right := by decide +kernel

private def box36647_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram66_left.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265806595648564a0526052405195415041))).map Grid.toRows)
private def box36647_11_gram67_run0 : Option (Grid 11) := box36647_11_gram67_run0Rows.map Grid.ofRows
private theorem box36647_11_gram67_run0_eq : (box36647_11_gram66_left.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265806595648564a0526052405195415041)) = box36647_11_gram67_run0 := by decide +kernel

private def box36647_11_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run0.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265))).map Grid.toRows)
private def box36647_11_gram67_run8 : Option (Grid 11) := box36647_11_gram67_run8Rows.map Grid.ofRows
private theorem box36647_11_gram67_run8_eq : (box36647_11_gram67_run0.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265)) = box36647_11_gram67_run8 := by decide +kernel

private def box36647_11_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run8.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194))).map Grid.toRows)
private def box36647_11_gram67_run16 : Option (Grid 11) := box36647_11_gram67_run16Rows.map Grid.ofRows
private theorem box36647_11_gram67_run16_eq : (box36647_11_gram67_run8.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194)) = box36647_11_gram67_run16 := by decide +kernel

private def box36647_11_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run16.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092))).map Grid.toRows)
private def box36647_11_gram67_run24 : Option (Grid 11) := box36647_11_gram67_run24Rows.map Grid.ofRows
private theorem box36647_11_gram67_run24_eq : (box36647_11_gram67_run16.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092)) = box36647_11_gram67_run24 := by decide +kernel

private def box36647_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run24.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a392809293724372))).map Grid.toRows)
private def box36647_11_gram67_run32 : Option (Grid 11) := box36647_11_gram67_run32Rows.map Grid.ofRows
private theorem box36647_11_gram67_run32_eq : (box36647_11_gram67_run24.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a392809293724372)) = box36647_11_gram67_run32 := by decide +kernel

private def box36647_11_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run32.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a384))).map Grid.toRows)
private def box36647_11_gram67_run40 : Option (Grid 11) := box36647_11_gram67_run40Rows.map Grid.ofRows
private theorem box36647_11_gram67_run40_eq : (box36647_11_gram67_run32.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a384)) = box36647_11_gram67_run40 := by decide +kernel

private def box36647_11_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run40.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a0928092))).map Grid.toRows)
private def box36647_11_gram67_run48 : Option (Grid 11) := box36647_11_gram67_run48Rows.map Grid.ofRows
private theorem box36647_11_gram67_run48_eq : (box36647_11_gram67_run40.bind (run row36647Orientation.signs 8 0x502121a02130a098509732a5a3845374708380737492a392a0928092)) = box36647_11_gram67_run48 := by decide +kernel

private def box36647_11_gram67_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram67_run48.bind (run row36647Orientation.signs 6 0x502121a02130a098509732a5))).map Grid.toRows)
private def box36647_11_gram67_run56 : Option (Grid 11) := box36647_11_gram67_run56Rows.map Grid.ofRows
private theorem box36647_11_gram67_run56_eq : (box36647_11_gram67_run48.bind (run row36647Orientation.signs 6 0x502121a02130a098509732a5)) = box36647_11_gram67_run56 := by decide +kernel

private theorem box36647_11_gram67_run : box36647_11_gram66_left.bind (run row36647Orientation.signs 62 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265806595648564a0526052405195415041) = box36647_11_gram67_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265806595648564a0526052405195415041 box36647_11_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265 box36647_11_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194 box36647_11_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092 box36647_11_gram67_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a392809293724372 box36647_11_gram67_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a384 box36647_11_gram67_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x502121a02130a098509732a5a3845374708380737492a392a0928092 box36647_11_gram67_run48_eq (box36647_11_gram67_run56_eq)))))))

def box36647_11_gram67 : Tree 11 := .close 62 0x502121a02130a098509732a5a3845374708380737492a392a092809293724372907298428742534243a8a3847254708382737492a3928092937243728742327082a998647254708374928092984287428061904182a992a686a48194a984a9647254915482a57495a4654265806595648564a0526052405195415041
private theorem box36647_11_gram67_checked : box36647_11_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram67_run (by decide +kernel)

private def box36647_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram66_right.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a96472547492a465426521657254615474924251))).map Grid.toRows)
private def box36647_11_gram68_run0 : Option (Grid 11) := box36647_11_gram68_run0Rows.map Grid.ofRows
private theorem box36647_11_gram68_run0_eq : (box36647_11_gram66_right.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a96472547492a465426521657254615474924251)) = box36647_11_gram68_run0 := by decide +kernel

private def box36647_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram68_run0.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a9647254))).map Grid.toRows)
private def box36647_11_gram68_run8 : Option (Grid 11) := box36647_11_gram68_run8Rows.map Grid.ofRows
private theorem box36647_11_gram68_run8_eq : (box36647_11_gram68_run0.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a9647254)) = box36647_11_gram68_run8 := by decide +kernel

private def box36647_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram68_run8.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a9))).map Grid.toRows)
private def box36647_11_gram68_run16 : Option (Grid 11) := box36647_11_gram68_run16Rows.map Grid.ofRows
private theorem box36647_11_gram68_run16_eq : (box36647_11_gram68_run8.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a9)) = box36647_11_gram68_run16 := by decide +kernel

private def box36647_11_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram68_run16.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492))).map Grid.toRows)
private def box36647_11_gram68_run24 : Option (Grid 11) := box36647_11_gram68_run24Rows.map Grid.ofRows
private theorem box36647_11_gram68_run24_eq : (box36647_11_gram68_run16.bind (run row36647Orientation.signs 8 0x87428732321082a99286827374929842874231203284725482737492)) = box36647_11_gram68_run24 := by decide +kernel

private def box36647_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram68_run24.bind (run row36647Orientation.signs 6 0x87428732321082a992868273))).map Grid.toRows)
private def box36647_11_gram68_run32 : Option (Grid 11) := box36647_11_gram68_run32Rows.map Grid.ofRows
private theorem box36647_11_gram68_run32_eq : (box36647_11_gram68_run24.bind (run row36647Orientation.signs 6 0x87428732321082a992868273)) = box36647_11_gram68_run32 := by decide +kernel

private theorem box36647_11_gram68_run : box36647_11_gram66_right.bind (run row36647Orientation.signs 38 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a96472547492a465426521657254615474924251) = box36647_11_gram68_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a96472547492a465426521657254615474924251 box36647_11_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a9647254 box36647_11_gram68_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a9 box36647_11_gram68_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x87428732321082a99286827374929842874231203284725482737492 box36647_11_gram68_run24_eq (box36647_11_gram68_run32_eq))))

def box36647_11_gram68 : Tree 11 := .close 38 0x87428732321082a99286827374929842874231203284725482737492437287427254827374928742823082a998647254749292a686a4a984a96472547492a465426521657254615474924251
private theorem box36647_11_gram68_checked : box36647_11_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram68_run (by decide +kernel)

def box36647_11_gram66 : Tree 11 := .split 13 0x85a692a682a686a4a98498645021a465a2654265a16521656152 4 5 (12231384150709) box36647_11_gram67 box36647_11_gram68
private theorem box36647_11_gram66_checked : box36647_11_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram62_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram66_run box36647_11_gram66_left_eq box36647_11_gram66_right_eq box36647_11_gram67_checked box36647_11_gram68_checked

def box36647_11_gram62 : Tree 11 := .split 1 0x6194 5 6 (87089276379343) box36647_11_gram63 box36647_11_gram66
private theorem box36647_11_gram62_checked : box36647_11_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram62_run box36647_11_gram62_left_eq box36647_11_gram62_right_eq box36647_11_gram63_checked box36647_11_gram66_checked

def box36647_11_gram56 : Tree 11 := .split 10 0x43a8a4659154a45221a642656194956491547451 4 6 (-174423483979418) box36647_11_gram57 box36647_11_gram62
theorem box36647_11_gram56_checked : box36647_11_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram56_run box36647_11_gram56_left_eq box36647_11_gram56_right_eq box36647_11_gram57_checked box36647_11_gram62_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
