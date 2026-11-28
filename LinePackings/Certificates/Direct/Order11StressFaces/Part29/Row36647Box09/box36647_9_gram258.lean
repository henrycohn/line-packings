module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram258_run : box36647_9_gram180_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram180_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram180_right

private def box36647_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram180_right 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram258_left : Option (Grid 11) := box36647_9_gram258_leftRows.map Grid.ofRows
private theorem box36647_9_gram258_left_eq : splitChild? row36647Orientation.signs box36647_9_gram180_right 0 0 4 6 (-123071375937893) false = box36647_9_gram258_left := by decide +kernel

private def box36647_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram180_right 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram258_right : Option (Grid 11) := box36647_9_gram258_rightRows.map Grid.ofRows
private theorem box36647_9_gram258_right_eq : splitChild? row36647Orientation.signs box36647_9_gram180_right 0 0 4 6 (-123071375937893) true = box36647_9_gram258_right := by decide +kernel

private def box36647_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram258_left.bind (run row36647Orientation.signs 5 0xa45242656194915442a6))).map Grid.toRows)
private def box36647_9_gram259_run0 : Option (Grid 11) := box36647_9_gram259_run0Rows.map Grid.ofRows
private theorem box36647_9_gram259_run0_eq : (box36647_9_gram258_left.bind (run row36647Orientation.signs 5 0xa45242656194915442a6)) = box36647_9_gram259_run0 := by decide +kernel

private theorem box36647_9_gram259_run : box36647_9_gram258_left.bind (run row36647Orientation.signs 5 0xa45242656194915442a6) = box36647_9_gram259_run0 :=
  box36647_9_gram259_run0_eq

private def box36647_9_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram259_run0 0 0 5 6 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram259_left : Option (Grid 11) := box36647_9_gram259_leftRows.map Grid.ofRows
private theorem box36647_9_gram259_left_eq : splitChild? row36647Orientation.signs box36647_9_gram259_run0 0 0 5 6 (123071375937892) false = box36647_9_gram259_left := by decide +kernel

private def box36647_9_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram259_run0 0 0 5 6 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram259_right : Option (Grid 11) := box36647_9_gram259_rightRows.map Grid.ofRows
private theorem box36647_9_gram259_right_eq : splitChild? row36647Orientation.signs box36647_9_gram259_run0 0 0 5 6 (123071375937892) true = box36647_9_gram259_right := by decide +kernel

private def box36647_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram259_left.bind (run row36647Orientation.signs 8 0x605286a15061321081646052502131202165819461949864916461949154615243a821a6a465a26595646152))).map Grid.toRows)
private def box36647_9_gram260_run0 : Option (Grid 11) := box36647_9_gram260_run0Rows.map Grid.ofRows
private theorem box36647_9_gram260_run0_eq : (box36647_9_gram259_left.bind (run row36647Orientation.signs 8 0x605286a15061321081646052502131202165819461949864916461949154615243a821a6a465a26595646152)) = box36647_9_gram260_run0 := by decide +kernel

private def box36647_9_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram260_run0.bind (run row36647Orientation.signs 8 0x605286a1506132108164605250213120216581946194986491646194))).map Grid.toRows)
private def box36647_9_gram260_run8 : Option (Grid 11) := box36647_9_gram260_run8Rows.map Grid.ofRows
private theorem box36647_9_gram260_run8_eq : (box36647_9_gram260_run0.bind (run row36647Orientation.signs 8 0x605286a1506132108164605250213120216581946194986491646194)) = box36647_9_gram260_run8 := by decide +kernel

private def box36647_9_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram260_run8.bind (run row36647Orientation.signs 6 0x605286a15061321081646052))).map Grid.toRows)
private def box36647_9_gram260_run16 : Option (Grid 11) := box36647_9_gram260_run16Rows.map Grid.ofRows
private theorem box36647_9_gram260_run16_eq : (box36647_9_gram260_run8.bind (run row36647Orientation.signs 6 0x605286a15061321081646052)) = box36647_9_gram260_run16 := by decide +kernel

private theorem box36647_9_gram260_run : box36647_9_gram259_left.bind (run row36647Orientation.signs 22 0x605286a15061321081646052502131202165819461949864916461949154615243a821a6a465a26595646152) = box36647_9_gram260_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x605286a15061321081646052502131202165819461949864916461949154615243a821a6a465a26595646152 box36647_9_gram260_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x605286a1506132108164605250213120216581946194986491646194 box36647_9_gram260_run8_eq (box36647_9_gram260_run16_eq))

private def box36647_9_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram260_run16 0 0 4 5 (20815674192973) false).map Grid.toRows)
private def box36647_9_gram260_left : Option (Grid 11) := box36647_9_gram260_leftRows.map Grid.ofRows
private theorem box36647_9_gram260_left_eq : splitChild? row36647Orientation.signs box36647_9_gram260_run16 0 0 4 5 (20815674192973) false = box36647_9_gram260_left := by decide +kernel

private def box36647_9_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram260_run16 0 0 4 5 (20815674192973) true).map Grid.toRows)
private def box36647_9_gram260_right : Option (Grid 11) := box36647_9_gram260_rightRows.map Grid.ofRows
private theorem box36647_9_gram260_right_eq : splitChild? row36647Orientation.signs box36647_9_gram260_run16 0 0 4 5 (20815674192973) true = box36647_9_gram260_right := by decide +kernel

private def box36647_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram260_left.bind (run row36647Orientation.signs 8 0x90414210a084925480614061a0626052506160414061604182a5a4654265956485644051))).map Grid.toRows)
private def box36647_9_gram261_run0 : Option (Grid 11) := box36647_9_gram261_run0Rows.map Grid.ofRows
private theorem box36647_9_gram261_run0_eq : (box36647_9_gram260_left.bind (run row36647Orientation.signs 8 0x90414210a084925480614061a0626052506160414061604182a5a4654265956485644051)) = box36647_9_gram261_run0 := by decide +kernel

private def box36647_9_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram261_run0.bind (run row36647Orientation.signs 8 0x90414210a084925480614061a062605250616041))).map Grid.toRows)
private def box36647_9_gram261_run8 : Option (Grid 11) := box36647_9_gram261_run8Rows.map Grid.ofRows
private theorem box36647_9_gram261_run8_eq : (box36647_9_gram261_run0.bind (run row36647Orientation.signs 8 0x90414210a084925480614061a062605250616041)) = box36647_9_gram261_run8 := by decide +kernel

private def box36647_9_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram261_run8.bind (run row36647Orientation.signs 2 0x90414210))).map Grid.toRows)
private def box36647_9_gram261_run16 : Option (Grid 11) := box36647_9_gram261_run16Rows.map Grid.ofRows
private theorem box36647_9_gram261_run16_eq : (box36647_9_gram261_run8.bind (run row36647Orientation.signs 2 0x90414210)) = box36647_9_gram261_run16 := by decide +kernel

private theorem box36647_9_gram261_run : box36647_9_gram260_left.bind (run row36647Orientation.signs 18 0x90414210a084925480614061a0626052506160414061604182a5a4654265956485644051) = box36647_9_gram261_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x90414210a084925480614061a0626052506160414061604182a5a4654265956485644051 box36647_9_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x90414210a084925480614061a062605250616041 box36647_9_gram261_run8_eq (box36647_9_gram261_run16_eq))

private def box36647_9_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram261_run16 0 0 4 6 (-135645544046629) false).map Grid.toRows)
private def box36647_9_gram261_left : Option (Grid 11) := box36647_9_gram261_leftRows.map Grid.ofRows
private theorem box36647_9_gram261_left_eq : splitChild? row36647Orientation.signs box36647_9_gram261_run16 0 0 4 6 (-135645544046629) false = box36647_9_gram261_left := by decide +kernel

private def box36647_9_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram261_run16 0 0 4 6 (-135645544046629) true).map Grid.toRows)
private def box36647_9_gram261_right : Option (Grid 11) := box36647_9_gram261_rightRows.map Grid.ofRows
private theorem box36647_9_gram261_right_eq : splitChild? row36647Orientation.signs box36647_9_gram261_run16 0 0 4 6 (-135645544046629) true = box36647_9_gram261_right := by decide +kernel

private def box36647_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram261_left.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465a16561946384a9649864956491648164))).map Grid.toRows)
private def box36647_9_gram262_run0 : Option (Grid 11) := box36647_9_gram262_run0Rows.map Grid.ofRows
private theorem box36647_9_gram262_run0_eq : (box36647_9_gram261_left.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465a16561946384a9649864956491648164)) = box36647_9_gram262_run0 := by decide +kernel

private def box36647_9_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run0.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465))).map Grid.toRows)
private def box36647_9_gram262_run8 : Option (Grid 11) := box36647_9_gram262_run8Rows.map Grid.ofRows
private theorem box36647_9_gram262_run8_eq : (box36647_9_gram262_run0.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465)) = box36647_9_gram262_run8 := by decide +kernel

private def box36647_9_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run8.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041))).map Grid.toRows)
private def box36647_9_gram262_run16 : Option (Grid 11) := box36647_9_gram262_run16Rows.map Grid.ofRows
private theorem box36647_9_gram262_run16_eq : (box36647_9_gram262_run8.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041)) = box36647_9_gram262_run16 := by decide +kernel

private def box36647_9_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run16.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a062))).map Grid.toRows)
private def box36647_9_gram262_run24 : Option (Grid 11) := box36647_9_gram262_run24Rows.map Grid.ofRows
private theorem box36647_9_gram262_run24_eq : (box36647_9_gram262_run16.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a062)) = box36647_9_gram262_run24 := by decide +kernel

private def box36647_9_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run24.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9))).map Grid.toRows)
private def box36647_9_gram262_run32 : Option (Grid 11) := box36647_9_gram262_run32Rows.map Grid.ofRows
private theorem box36647_9_gram262_run32_eq : (box36647_9_gram262_run24.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9)) = box36647_9_gram262_run32 := by decide +kernel

private def box36647_9_gram262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run32.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a1))).map Grid.toRows)
private def box36647_9_gram262_run40 : Option (Grid 11) := box36647_9_gram262_run40Rows.map Grid.ofRows
private theorem box36647_9_gram262_run40_eq : (box36647_9_gram262_run32.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a1)) = box36647_9_gram262_run40 := by decide +kernel

private def box36647_9_gram262_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run40.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075))).map Grid.toRows)
private def box36647_9_gram262_run48 : Option (Grid 11) := box36647_9_gram262_run48Rows.map Grid.ofRows
private theorem box36647_9_gram262_run48_eq : (box36647_9_gram262_run40.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075)) = box36647_9_gram262_run48 := by decide +kernel

private def box36647_9_gram262_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run48.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a098))).map Grid.toRows)
private def box36647_9_gram262_run56 : Option (Grid 11) := box36647_9_gram262_run56Rows.map Grid.ofRows
private theorem box36647_9_gram262_run56_eq : (box36647_9_gram262_run48.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a098)) = box36647_9_gram262_run56 := by decide +kernel

private def box36647_9_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run56.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970))).map Grid.toRows)
private def box36647_9_gram262_run64 : Option (Grid 11) := box36647_9_gram262_run64Rows.map Grid.ofRows
private theorem box36647_9_gram262_run64_eq : (box36647_9_gram262_run56.bind (run row36647Orientation.signs 8 0xa0838073a372a06260528742a381a361a790a970)) = box36647_9_gram262_run64 := by decide +kernel

private def box36647_9_gram262_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram262_run64.bind (run row36647Orientation.signs 2 0xa0838073))).map Grid.toRows)
private def box36647_9_gram262_run72 : Option (Grid 11) := box36647_9_gram262_run72Rows.map Grid.ofRows
private theorem box36647_9_gram262_run72_eq : (box36647_9_gram262_run64.bind (run row36647Orientation.signs 2 0xa0838073)) = box36647_9_gram262_run72 := by decide +kernel

private theorem box36647_9_gram262_run : box36647_9_gram261_left.bind (run row36647Orientation.signs 74 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465a16561946384a9649864956491648164) = box36647_9_gram262_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465a16561946384a9649864956491648164 box36647_9_gram262_run0_eq (run_from_eq row36647Orientation.signs 8 58 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465 box36647_9_gram262_run8_eq (run_from_eq row36647Orientation.signs 8 50 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041 box36647_9_gram262_run16_eq (run_from_eq row36647Orientation.signs 8 42 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a062 box36647_9_gram262_run24_eq (run_from_eq row36647Orientation.signs 8 34 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9 box36647_9_gram262_run32_eq (run_from_eq row36647Orientation.signs 8 26 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a1 box36647_9_gram262_run40_eq (run_from_eq row36647Orientation.signs 8 18 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075 box36647_9_gram262_run48_eq (run_from_eq row36647Orientation.signs 8 10 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a098 box36647_9_gram262_run56_eq (run_from_eq row36647Orientation.signs 8 2 0xa0838073a372a06260528742a381a361a790a970 box36647_9_gram262_run64_eq (box36647_9_gram262_run72_eq)))))))))

def box36647_9_gram262 : Tree 11 := .close 74 0xa0838073a372a06260528742a381a361a790a970a7507450a25082303120321082a9a0983297509742a621a6928660a574959075a96470839382a0625062a452874260a16381829031809570a210421082a980a9a09892a642a6a964986481647083a06250626052874286a15061406190416041a210821082a980a9a09842a67495a465a16561946384a9649864956491648164
private theorem box36647_9_gram262_checked : box36647_9_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram261_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram262_run (by decide +kernel)

private def box36647_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram261_right.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864956491648164a0626052506140616041))).map Grid.toRows)
private def box36647_9_gram263_run0 : Option (Grid 11) := box36647_9_gram263_run0Rows.map Grid.ofRows
private theorem box36647_9_gram263_run0_eq : (box36647_9_gram261_right.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864956491648164a0626052506140616041)) = box36647_9_gram263_run0 := by decide +kernel

private def box36647_9_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram263_run0.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864))).map Grid.toRows)
private def box36647_9_gram263_run8 : Option (Grid 11) := box36647_9_gram263_run8Rows.map Grid.ofRows
private theorem box36647_9_gram263_run8_eq : (box36647_9_gram263_run0.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864)) = box36647_9_gram263_run8 := by decide +kernel

private def box36647_9_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram263_run8.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8))).map Grid.toRows)
private def box36647_9_gram263_run16 : Option (Grid 11) := box36647_9_gram263_run16Rows.map Grid.ofRows
private theorem box36647_9_gram263_run16_eq : (box36647_9_gram263_run8.bind (run row36647Orientation.signs 8 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8)) = box36647_9_gram263_run16 := by decide +kernel

private def box36647_9_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram263_run16.bind (run row36647Orientation.signs 8 0x9750954095105097709590759564708350628742654250614061))).map Grid.toRows)
private def box36647_9_gram263_run24 : Option (Grid 11) := box36647_9_gram263_run24Rows.map Grid.ofRows
private theorem box36647_9_gram263_run24_eq : (box36647_9_gram263_run16.bind (run row36647Orientation.signs 8 0x9750954095105097709590759564708350628742654250614061)) = box36647_9_gram263_run24 := by decide +kernel

private def box36647_9_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram263_run24.bind (run row36647Orientation.signs 5 0x97509540951050977095))).map Grid.toRows)
private def box36647_9_gram263_run32 : Option (Grid 11) := box36647_9_gram263_run32Rows.map Grid.ofRows
private theorem box36647_9_gram263_run32_eq : (box36647_9_gram263_run24.bind (run row36647Orientation.signs 5 0x97509540951050977095)) = box36647_9_gram263_run32 := by decide +kernel

private theorem box36647_9_gram263_run : box36647_9_gram261_right.bind (run row36647Orientation.signs 37 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864956491648164a0626052506140616041) = box36647_9_gram263_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864956491648164a0626052506140616041 box36647_9_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864 box36647_9_gram263_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8 box36647_9_gram263_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x9750954095105097709590759564708350628742654250614061 box36647_9_gram263_run24_eq (box36647_9_gram263_run32_eq))))

def box36647_9_gram263 : Tree 11 := .close 37 0x97509540951050977095907595647083506287426542506140619041604182908210421082a980a990a8a09892a6749542656194a084a9649864956491648164a0626052506140616041
private theorem box36647_9_gram263_checked : box36647_9_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram261_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram263_run (by decide +kernel)

def box36647_9_gram261 : Tree 11 := .split 18 0x90414210a084925480614061a0626052506160414061604182a5a4654265956485644051 4 6 (-135645544046629) box36647_9_gram262 box36647_9_gram263
private theorem box36647_9_gram261_checked : box36647_9_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram260_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram261_run box36647_9_gram261_left_eq box36647_9_gram261_right_eq box36647_9_gram262_checked box36647_9_gram263_checked

private def box36647_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram260_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram264_run0 : Option (Grid 11) := box36647_9_gram264_run0Rows.map Grid.ofRows
private theorem box36647_9_gram264_run0_eq : (box36647_9_gram260_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram264_run0 := by decide +kernel

private theorem box36647_9_gram264_run : box36647_9_gram260_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram264_run0 :=
  box36647_9_gram264_run0_eq

def box36647_9_gram264 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram264_checked : box36647_9_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram260_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram264_run (by decide +kernel)

def box36647_9_gram260 : Tree 11 := .split 22 0x605286a15061321081646052502131202165819461949864916461949154615243a821a6a465a26595646152 4 5 (20815674192973) box36647_9_gram261 box36647_9_gram264
private theorem box36647_9_gram260_checked : box36647_9_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram259_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram260_run box36647_9_gram260_left_eq box36647_9_gram260_right_eq box36647_9_gram261_checked box36647_9_gram264_checked

private def box36647_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram259_right.bind (run row36647Orientation.signs 5 0x615221a5a26542659564))).map Grid.toRows)
private def box36647_9_gram265_run0 : Option (Grid 11) := box36647_9_gram265_run0Rows.map Grid.ofRows
private theorem box36647_9_gram265_run0_eq : (box36647_9_gram259_right.bind (run row36647Orientation.signs 5 0x615221a5a26542659564)) = box36647_9_gram265_run0 := by decide +kernel

private theorem box36647_9_gram265_run : box36647_9_gram259_right.bind (run row36647Orientation.signs 5 0x615221a5a26542659564) = box36647_9_gram265_run0 :=
  box36647_9_gram265_run0_eq

private def box36647_9_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram265_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram265_left : Option (Grid 11) := box36647_9_gram265_leftRows.map Grid.ofRows
private theorem box36647_9_gram265_left_eq : splitChild? row36647Orientation.signs box36647_9_gram265_run0 0 0 4 5 (22478031068008) false = box36647_9_gram265_left := by decide +kernel

private def box36647_9_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram265_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram265_right : Option (Grid 11) := box36647_9_gram265_rightRows.map Grid.ofRows
private theorem box36647_9_gram265_right_eq : splitChild? row36647Orientation.signs box36647_9_gram265_run0 0 0 4 5 (22478031068008) true = box36647_9_gram265_right := by decide +kernel

private def box36647_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram265_left.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a48194619491646152a46521656194915421544251))).map Grid.toRows)
private def box36647_9_gram266_run0 : Option (Grid 11) := box36647_9_gram266_run0Rows.map Grid.ofRows
private theorem box36647_9_gram266_run0_eq : (box36647_9_gram265_left.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a48194619491646152a46521656194915421544251)) = box36647_9_gram266_run0 := by decide +kernel

private def box36647_9_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram266_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a481946194))).map Grid.toRows)
private def box36647_9_gram266_run8 : Option (Grid 11) := box36647_9_gram266_run8Rows.map Grid.ofRows
private theorem box36647_9_gram266_run8_eq : (box36647_9_gram266_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a481946194)) = box36647_9_gram266_run8 := by decide +kernel

private def box36647_9_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram266_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a06260525061604140658164))).map Grid.toRows)
private def box36647_9_gram266_run16 : Option (Grid 11) := box36647_9_gram266_run16Rows.map Grid.ofRows
private theorem box36647_9_gram266_run16_eq : (box36647_9_gram266_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a06260525061604140658164)) = box36647_9_gram266_run16 := by decide +kernel

private def box36647_9_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram266_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a180619041))).map Grid.toRows)
private def box36647_9_gram266_run24 : Option (Grid 11) := box36647_9_gram266_run24Rows.map Grid.ofRows
private theorem box36647_9_gram266_run24_eq : (box36647_9_gram266_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a16521656194a084a96498646452654286a180619041)) = box36647_9_gram266_run24 := by decide +kernel

private def box36647_9_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram266_run24.bind (run row36647Orientation.signs 6 0xa120a210a098a16521656194))).map Grid.toRows)
private def box36647_9_gram266_run32 : Option (Grid 11) := box36647_9_gram266_run32Rows.map Grid.ofRows
private theorem box36647_9_gram266_run32_eq : (box36647_9_gram266_run24.bind (run row36647Orientation.signs 6 0xa120a210a098a16521656194)) = box36647_9_gram266_run32 := by decide +kernel

private theorem box36647_9_gram266_run : box36647_9_gram265_left.bind (run row36647Orientation.signs 38 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a48194619491646152a46521656194915421544251) = box36647_9_gram266_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a48194619491646152a46521656194915421544251 box36647_9_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a481946194 box36647_9_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a06260525061604140658164 box36647_9_gram266_run16_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a210a098a16521656194a084a96498646452654286a180619041 box36647_9_gram266_run24_eq (box36647_9_gram266_run32_eq))))

def box36647_9_gram266 : Tree 11 := .close 38 0xa120a210a098a16521656194a084a96498646452654286a18061904142104061a062605250616041406581646152605250615021216586a48194619491646152a46521656194915421544251
private theorem box36647_9_gram266_checked : box36647_9_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram265_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram266_run (by decide +kernel)

private def box36647_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram265_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram267_run0 : Option (Grid 11) := box36647_9_gram267_run0Rows.map Grid.ofRows
private theorem box36647_9_gram267_run0_eq : (box36647_9_gram265_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram267_run0 := by decide +kernel

private theorem box36647_9_gram267_run : box36647_9_gram265_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram267_run0 :=
  box36647_9_gram267_run0_eq

def box36647_9_gram267 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram267_checked : box36647_9_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram265_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram267_run (by decide +kernel)

def box36647_9_gram265 : Tree 11 := .split 5 0x615221a5a26542659564 4 5 (22478031068008) box36647_9_gram266 box36647_9_gram267
private theorem box36647_9_gram265_checked : box36647_9_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram259_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram265_run box36647_9_gram265_left_eq box36647_9_gram265_right_eq box36647_9_gram266_checked box36647_9_gram267_checked

def box36647_9_gram259 : Tree 11 := .split 5 0xa45242656194915442a6 5 6 (123071375937892) box36647_9_gram260 box36647_9_gram265
private theorem box36647_9_gram259_checked : box36647_9_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram259_run box36647_9_gram259_left_eq box36647_9_gram259_right_eq box36647_9_gram260_checked box36647_9_gram265_checked

private def box36647_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram258_right.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_9_gram268_run0 : Option (Grid 11) := box36647_9_gram268_run0Rows.map Grid.ofRows
private theorem box36647_9_gram268_run0_eq : (box36647_9_gram258_right.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_9_gram268_run0 := by decide +kernel

private theorem box36647_9_gram268_run : box36647_9_gram258_right.bind (run row36647Orientation.signs 2 0x61949154) = box36647_9_gram268_run0 :=
  box36647_9_gram268_run0_eq

private def box36647_9_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram268_run0 0 0 5 6 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram268_left : Option (Grid 11) := box36647_9_gram268_leftRows.map Grid.ofRows
private theorem box36647_9_gram268_left_eq : splitChild? row36647Orientation.signs box36647_9_gram268_run0 0 0 5 6 (123071375937892) false = box36647_9_gram268_left := by decide +kernel

private def box36647_9_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram268_run0 0 0 5 6 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram268_right : Option (Grid 11) := box36647_9_gram268_rightRows.map Grid.ofRows
private theorem box36647_9_gram268_right_eq : splitChild? row36647Orientation.signs box36647_9_gram268_run0 0 0 5 6 (123071375937892) true = box36647_9_gram268_right := by decide +kernel

private def box36647_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram268_left.bind (run row36647Orientation.signs 8 0x6542421042a640655062605254615061604140656194916460525061502191a621656194a9649154615221a6a465a2659564))).map Grid.toRows)
private def box36647_9_gram269_run0 : Option (Grid 11) := box36647_9_gram269_run0Rows.map Grid.ofRows
private theorem box36647_9_gram269_run0_eq : (box36647_9_gram268_left.bind (run row36647Orientation.signs 8 0x6542421042a640655062605254615061604140656194916460525061502191a621656194a9649154615221a6a465a2659564)) = box36647_9_gram269_run0 := by decide +kernel

private def box36647_9_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram269_run0.bind (run row36647Orientation.signs 8 0x6542421042a640655062605254615061604140656194916460525061502191a62165))).map Grid.toRows)
private def box36647_9_gram269_run8 : Option (Grid 11) := box36647_9_gram269_run8Rows.map Grid.ofRows
private theorem box36647_9_gram269_run8_eq : (box36647_9_gram269_run0.bind (run row36647Orientation.signs 8 0x6542421042a640655062605254615061604140656194916460525061502191a62165)) = box36647_9_gram269_run8 := by decide +kernel

private def box36647_9_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram269_run8.bind (run row36647Orientation.signs 8 0x6542421042a6406550626052546150616041))).map Grid.toRows)
private def box36647_9_gram269_run16 : Option (Grid 11) := box36647_9_gram269_run16Rows.map Grid.ofRows
private theorem box36647_9_gram269_run16_eq : (box36647_9_gram269_run8.bind (run row36647Orientation.signs 8 0x6542421042a6406550626052546150616041)) = box36647_9_gram269_run16 := by decide +kernel

private def box36647_9_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram269_run16.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_9_gram269_run24 : Option (Grid 11) := box36647_9_gram269_run24Rows.map Grid.ofRows
private theorem box36647_9_gram269_run24_eq : (box36647_9_gram269_run16.bind (run row36647Orientation.signs 1 0x6542)) = box36647_9_gram269_run24 := by decide +kernel

private theorem box36647_9_gram269_run : box36647_9_gram268_left.bind (run row36647Orientation.signs 25 0x6542421042a640655062605254615061604140656194916460525061502191a621656194a9649154615221a6a465a2659564) = box36647_9_gram269_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x6542421042a640655062605254615061604140656194916460525061502191a621656194a9649154615221a6a465a2659564 box36647_9_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x6542421042a640655062605254615061604140656194916460525061502191a62165 box36647_9_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x6542421042a6406550626052546150616041 box36647_9_gram269_run16_eq (box36647_9_gram269_run24_eq)))

def box36647_9_gram269 : Tree 11 := .close 25 0x6542421042a640655062605254615061604140656194916460525061502191a621656194a9649154615221a6a465a2659564
private theorem box36647_9_gram269_checked : box36647_9_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram268_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram269_run (by decide +kernel)

private def box36647_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram268_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2659564))).map Grid.toRows)
private def box36647_9_gram270_run0 : Option (Grid 11) := box36647_9_gram270_run0Rows.map Grid.ofRows
private theorem box36647_9_gram270_run0_eq : (box36647_9_gram268_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2659564)) = box36647_9_gram270_run0 := by decide +kernel

private theorem box36647_9_gram270_run : box36647_9_gram268_right.bind (run row36647Orientation.signs 5 0x615242a621a6a2659564) = box36647_9_gram270_run0 :=
  box36647_9_gram270_run0_eq

private def box36647_9_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram270_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram270_left : Option (Grid 11) := box36647_9_gram270_leftRows.map Grid.ofRows
private theorem box36647_9_gram270_left_eq : splitChild? row36647Orientation.signs box36647_9_gram270_run0 0 0 4 5 (22478031068008) false = box36647_9_gram270_left := by decide +kernel

private def box36647_9_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram270_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram270_right : Option (Grid 11) := box36647_9_gram270_rightRows.map Grid.ofRows
private theorem box36647_9_gram270_right_eq : splitChild? row36647Orientation.signs box36647_9_gram270_run0 0 0 4 5 (22478031068008) true = box36647_9_gram270_right := by decide +kernel

private def box36647_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram270_left.bind (run row36647Orientation.signs 8 0x60525061604140656152605250424051502142652165619491649154645242515041))).map Grid.toRows)
private def box36647_9_gram271_run0 : Option (Grid 11) := box36647_9_gram271_run0Rows.map Grid.ofRows
private theorem box36647_9_gram271_run0_eq : (box36647_9_gram270_left.bind (run row36647Orientation.signs 8 0x60525061604140656152605250424051502142652165619491649154645242515041)) = box36647_9_gram271_run0 := by decide +kernel

private def box36647_9_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram271_run0.bind (run row36647Orientation.signs 8 0x605250616041406561526052504240515021))).map Grid.toRows)
private def box36647_9_gram271_run8 : Option (Grid 11) := box36647_9_gram271_run8Rows.map Grid.ofRows
private theorem box36647_9_gram271_run8_eq : (box36647_9_gram271_run0.bind (run row36647Orientation.signs 8 0x605250616041406561526052504240515021)) = box36647_9_gram271_run8 := by decide +kernel

private def box36647_9_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram271_run8.bind (run row36647Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36647_9_gram271_run16 : Option (Grid 11) := box36647_9_gram271_run16Rows.map Grid.ofRows
private theorem box36647_9_gram271_run16_eq : (box36647_9_gram271_run8.bind (run row36647Orientation.signs 1 0x6052)) = box36647_9_gram271_run16 := by decide +kernel

private theorem box36647_9_gram271_run : box36647_9_gram270_left.bind (run row36647Orientation.signs 17 0x60525061604140656152605250424051502142652165619491649154645242515041) = box36647_9_gram271_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x60525061604140656152605250424051502142652165619491649154645242515041 box36647_9_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x605250616041406561526052504240515021 box36647_9_gram271_run8_eq (box36647_9_gram271_run16_eq))

def box36647_9_gram271 : Tree 11 := .close 17 0x60525061604140656152605250424051502142652165619491649154645242515041
private theorem box36647_9_gram271_checked : box36647_9_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram270_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram271_run (by decide +kernel)

private def box36647_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram270_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram272_run0 : Option (Grid 11) := box36647_9_gram272_run0Rows.map Grid.ofRows
private theorem box36647_9_gram272_run0_eq : (box36647_9_gram270_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram272_run0 := by decide +kernel

private theorem box36647_9_gram272_run : box36647_9_gram270_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram272_run0 :=
  box36647_9_gram272_run0_eq

def box36647_9_gram272 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram272_checked : box36647_9_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram270_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram272_run (by decide +kernel)

def box36647_9_gram270 : Tree 11 := .split 5 0x615242a621a6a2659564 4 5 (22478031068008) box36647_9_gram271 box36647_9_gram272
private theorem box36647_9_gram270_checked : box36647_9_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram268_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram270_run box36647_9_gram270_left_eq box36647_9_gram270_right_eq box36647_9_gram271_checked box36647_9_gram272_checked

def box36647_9_gram268 : Tree 11 := .split 2 0x61949154 5 6 (123071375937892) box36647_9_gram269 box36647_9_gram270
private theorem box36647_9_gram268_checked : box36647_9_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram268_run box36647_9_gram268_left_eq box36647_9_gram268_right_eq box36647_9_gram269_checked box36647_9_gram270_checked

def box36647_9_gram258 : Tree 11 := .split 0 0x0 4 6 (-123071375937893) box36647_9_gram259 box36647_9_gram268
theorem box36647_9_gram258_checked : box36647_9_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram180_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram258_run box36647_9_gram258_left_eq box36647_9_gram258_right_eq box36647_9_gram259_checked box36647_9_gram268_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
