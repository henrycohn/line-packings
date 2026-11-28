module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram131_left.bind (run row36647Orientation.signs 3 0x86946194a964))).map Grid.toRows)
private def box36647_5_gram132_run0 : Option (Grid 11) := box36647_5_gram132_run0Rows.map Grid.ofRows
private theorem box36647_5_gram132_run0_eq : (box36647_5_gram131_left.bind (run row36647Orientation.signs 3 0x86946194a964)) = box36647_5_gram132_run0 := by decide +kernel

private theorem box36647_5_gram132_run : box36647_5_gram131_left.bind (run row36647Orientation.signs 3 0x86946194a964) = box36647_5_gram132_run0 :=
  box36647_5_gram132_run0_eq

private def box36647_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram132_run0 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram132_left : Option (Grid 11) := box36647_5_gram132_leftRows.map Grid.ofRows
private theorem box36647_5_gram132_left_eq : splitChild? row36647Orientation.signs box36647_5_gram132_run0 0 0 5 6 (171261116067000) false = box36647_5_gram132_left := by decide +kernel

private def box36647_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram132_run0 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram132_right : Option (Grid 11) := box36647_5_gram132_rightRows.map Grid.ofRows
private theorem box36647_5_gram132_right_eq : splitChild? row36647Orientation.signs box36647_5_gram132_run0 0 0 5 6 (171261116067000) true = box36647_5_gram132_right := by decide +kernel

private def box36647_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram132_left.bind (run row36647Orientation.signs 4 0x429692a682a6a265))).map Grid.toRows)
private def box36647_5_gram133_run0 : Option (Grid 11) := box36647_5_gram133_run0Rows.map Grid.ofRows
private theorem box36647_5_gram133_run0_eq : (box36647_5_gram132_left.bind (run row36647Orientation.signs 4 0x429692a682a6a265)) = box36647_5_gram133_run0 := by decide +kernel

private theorem box36647_5_gram133_run : box36647_5_gram132_left.bind (run row36647Orientation.signs 4 0x429692a682a6a265) = box36647_5_gram133_run0 :=
  box36647_5_gram133_run0_eq

private def box36647_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram133_run0 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram133_left : Option (Grid 11) := box36647_5_gram133_leftRows.map Grid.ofRows
private theorem box36647_5_gram133_left_eq : splitChild? row36647Orientation.signs box36647_5_gram133_run0 0 0 4 5 (5278362381397) false = box36647_5_gram133_left := by decide +kernel

private def box36647_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram133_run0 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram133_right : Option (Grid 11) := box36647_5_gram133_rightRows.map Grid.ofRows
private theorem box36647_5_gram133_right_eq : splitChild? row36647Orientation.signs box36647_5_gram133_run0 0 0 4 5 (5278362381397) true = box36647_5_gram133_right := by decide +kernel

private def box36647_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram133_left.bind (run row36647Orientation.signs 7 0x405185a686a45062a46560525041))).map Grid.toRows)
private def box36647_5_gram134_run0 : Option (Grid 11) := box36647_5_gram134_run0Rows.map Grid.ofRows
private theorem box36647_5_gram134_run0_eq : (box36647_5_gram133_left.bind (run row36647Orientation.signs 7 0x405185a686a45062a46560525041)) = box36647_5_gram134_run0 := by decide +kernel

private theorem box36647_5_gram134_run : box36647_5_gram133_left.bind (run row36647Orientation.signs 7 0x405185a686a45062a46560525041) = box36647_5_gram134_run0 :=
  box36647_5_gram134_run0_eq

private def box36647_5_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram134_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram134_left : Option (Grid 11) := box36647_5_gram134_leftRows.map Grid.ofRows
private theorem box36647_5_gram134_left_eq : splitChild? row36647Orientation.signs box36647_5_gram134_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram134_left := by decide +kernel

private def box36647_5_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram134_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram134_right : Option (Grid 11) := box36647_5_gram134_rightRows.map Grid.ofRows
private theorem box36647_5_gram134_right_eq : splitChild? row36647Orientation.signs box36647_5_gram134_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram134_right := by decide +kernel

private def box36647_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram134_left.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054804185a681a6426586a4869495646154))).map Grid.toRows)
private def box36647_5_gram135_run0 : Option (Grid 11) := box36647_5_gram135_run0Rows.map Grid.ofRows
private theorem box36647_5_gram135_run0_eq : (box36647_5_gram134_left.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054804185a681a6426586a4869495646154)) = box36647_5_gram135_run0 := by decide +kernel

private def box36647_5_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram135_run0.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054))).map Grid.toRows)
private def box36647_5_gram135_run8 : Option (Grid 11) := box36647_5_gram135_run8Rows.map Grid.ofRows
private theorem box36647_5_gram135_run8_eq : (box36647_5_gram135_run0.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054)) = box36647_5_gram135_run8 := by decide +kernel

private def box36647_5_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram135_run8.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a650864285508486548254))).map Grid.toRows)
private def box36647_5_gram135_run16 : Option (Grid 11) := box36647_5_gram135_run16Rows.map Grid.ofRows
private theorem box36647_5_gram135_run16_eq : (box36647_5_gram135_run8.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542821085a681a650864285508486548254)) = box36647_5_gram135_run16 := by decide +kernel

private def box36647_5_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram135_run16.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542))).map Grid.toRows)
private def box36647_5_gram135_run24 : Option (Grid 11) := box36647_5_gram135_run24Rows.map Grid.ofRows
private theorem box36647_5_gram135_run24_eq : (box36647_5_gram135_run16.bind (run row36647Orientation.signs 8 0x6085806550848654506286528052605240528542)) = box36647_5_gram135_run24 := by decide +kernel

private def box36647_5_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram135_run24.bind (run row36647Orientation.signs 2 0x60858065))).map Grid.toRows)
private def box36647_5_gram135_run32 : Option (Grid 11) := box36647_5_gram135_run32Rows.map Grid.ofRows
private theorem box36647_5_gram135_run32_eq : (box36647_5_gram135_run24.bind (run row36647Orientation.signs 2 0x60858065)) = box36647_5_gram135_run32 := by decide +kernel

private theorem box36647_5_gram135_run : box36647_5_gram134_left.bind (run row36647Orientation.signs 34 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054804185a681a6426586a4869495646154) = box36647_5_gram135_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054804185a681a6426586a4869495646154 box36647_5_gram135_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054 box36647_5_gram135_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x6085806550848654506286528052605240528542821085a681a650864285508486548254 box36647_5_gram135_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x6085806550848654506286528052605240528542 box36647_5_gram135_run24_eq (box36647_5_gram135_run32_eq))))

def box36647_5_gram135 : Tree 11 := .close 34 0x6085806550848654506286528052605240528542821085a681a6508642855084865482548054821085a681948654915421548054804185a681a6426586a4869495646154
private theorem box36647_5_gram135_checked : box36647_5_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram134_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram135_run (by decide +kernel)

private def box36647_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram134_right.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a681a681948654825491542154805485a6426580656194956486546154))).map Grid.toRows)
private def box36647_5_gram136_run0 : Option (Grid 11) := box36647_5_gram136_run0Rows.map Grid.ofRows
private theorem box36647_5_gram136_run0_eq : (box36647_5_gram134_right.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a681a681948654825491542154805485a6426580656194956486546154)) = box36647_5_gram136_run0 := by decide +kernel

private def box36647_5_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram136_run0.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a681a681948654825491542154))).map Grid.toRows)
private def box36647_5_gram136_run8 : Option (Grid 11) := box36647_5_gram136_run8Rows.map Grid.ofRows
private theorem box36647_5_gram136_run8_eq : (box36647_5_gram136_run0.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a681a681948654825491542154)) = box36647_5_gram136_run8 := by decide +kernel

private def box36647_5_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram136_run8.bind (run row36647Orientation.signs 4 0xa28686a586528542))).map Grid.toRows)
private def box36647_5_gram136_run16 : Option (Grid 11) := box36647_5_gram136_run16Rows.map Grid.ofRows
private theorem box36647_5_gram136_run16_eq : (box36647_5_gram136_run8.bind (run row36647Orientation.signs 4 0xa28686a586528542)) = box36647_5_gram136_run16 := by decide +kernel

private theorem box36647_5_gram136_run : box36647_5_gram134_right.bind (run row36647Orientation.signs 20 0xa28686a586528542821085a681a681948654825491542154805485a6426580656194956486546154) = box36647_5_gram136_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa28686a586528542821085a681a681948654825491542154805485a6426580656194956486546154 box36647_5_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa28686a586528542821085a681a681948654825491542154 box36647_5_gram136_run8_eq (box36647_5_gram136_run16_eq))

def box36647_5_gram136 : Tree 11 := .close 20 0xa28686a586528542821085a681a681948654825491542154805485a6426580656194956486546154
private theorem box36647_5_gram136_checked : box36647_5_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram134_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram136_run (by decide +kernel)

def box36647_5_gram134 : Tree 11 := .split 7 0x405185a686a45062a46560525041 4 6 (-184029020196663) box36647_5_gram135 box36647_5_gram136
private theorem box36647_5_gram134_checked : box36647_5_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram133_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram134_run box36647_5_gram134_left_eq box36647_5_gram134_right_eq box36647_5_gram135_checked box36647_5_gram136_checked

private def box36647_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram133_right.bind (run row36647Orientation.signs 2 0x60525041))).map Grid.toRows)
private def box36647_5_gram137_run0 : Option (Grid 11) := box36647_5_gram137_run0Rows.map Grid.ofRows
private theorem box36647_5_gram137_run0_eq : (box36647_5_gram133_right.bind (run row36647Orientation.signs 2 0x60525041)) = box36647_5_gram137_run0 := by decide +kernel

private theorem box36647_5_gram137_run : box36647_5_gram133_right.bind (run row36647Orientation.signs 2 0x60525041) = box36647_5_gram137_run0 :=
  box36647_5_gram137_run0_eq

private def box36647_5_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram137_run0 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram137_left : Option (Grid 11) := box36647_5_gram137_leftRows.map Grid.ofRows
private theorem box36647_5_gram137_left_eq : splitChild? row36647Orientation.signs box36647_5_gram137_run0 0 0 4 6 (-184029020196663) false = box36647_5_gram137_left := by decide +kernel

private def box36647_5_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram137_run0 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram137_right : Option (Grid 11) := box36647_5_gram137_rightRows.map Grid.ofRows
private theorem box36647_5_gram137_right_eq : splitChild? row36647Orientation.signs box36647_5_gram137_run0 0 0 4 6 (-184029020196663) true = box36647_5_gram137_right := by decide +kernel

private def box36647_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram137_left.bind (run row36647Orientation.signs 8 0x85a6a964a46561949154a49686949564))).map Grid.toRows)
private def box36647_5_gram138_run0 : Option (Grid 11) := box36647_5_gram138_run0Rows.map Grid.ofRows
private theorem box36647_5_gram138_run0_eq : (box36647_5_gram137_left.bind (run row36647Orientation.signs 8 0x85a6a964a46561949154a49686949564)) = box36647_5_gram138_run0 := by decide +kernel

private theorem box36647_5_gram138_run : box36647_5_gram137_left.bind (run row36647Orientation.signs 8 0x85a6a964a46561949154a49686949564) = box36647_5_gram138_run0 :=
  box36647_5_gram138_run0_eq

private def box36647_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram138_run0 0 0 5 6 (158493211937338) false).map Grid.toRows)
private def box36647_5_gram138_left : Option (Grid 11) := box36647_5_gram138_leftRows.map Grid.ofRows
private theorem box36647_5_gram138_left_eq : splitChild? row36647Orientation.signs box36647_5_gram138_run0 0 0 5 6 (158493211937338) false = box36647_5_gram138_left := by decide +kernel

private def box36647_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram138_run0 0 0 5 6 (158493211937338) true).map Grid.toRows)
private def box36647_5_gram138_right : Option (Grid 11) := box36647_5_gram138_rightRows.map Grid.ofRows
private theorem box36647_5_gram138_right_eq : splitChild? row36647Orientation.signs box36647_5_gram138_run0 0 0 5 6 (158493211937338) true = box36647_5_gram138_right := by decide +kernel

private def box36647_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram138_left.bind (run row36647Orientation.signs 8 0x10545042408181208210806550848654825480545062605250614051804185a681a68654867250626152425182a985a621a6a26542659854))).map Grid.toRows)
private def box36647_5_gram139_run0 : Option (Grid 11) := box36647_5_gram139_run0Rows.map Grid.ofRows
private theorem box36647_5_gram139_run0_eq : (box36647_5_gram138_left.bind (run row36647Orientation.signs 8 0x10545042408181208210806550848654825480545062605250614051804185a681a68654867250626152425182a985a621a6a26542659854)) = box36647_5_gram139_run0 := by decide +kernel

private def box36647_5_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram139_run0.bind (run row36647Orientation.signs 8 0x10545042408181208210806550848654825480545062605250614051804185a681a6865486725062))).map Grid.toRows)
private def box36647_5_gram139_run8 : Option (Grid 11) := box36647_5_gram139_run8Rows.map Grid.ofRows
private theorem box36647_5_gram139_run8_eq : (box36647_5_gram139_run0.bind (run row36647Orientation.signs 8 0x10545042408181208210806550848654825480545062605250614051804185a681a6865486725062)) = box36647_5_gram139_run8 := by decide +kernel

private def box36647_5_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram139_run8.bind (run row36647Orientation.signs 8 0x105450424081812082108065508486548254805450626052))).map Grid.toRows)
private def box36647_5_gram139_run16 : Option (Grid 11) := box36647_5_gram139_run16Rows.map Grid.ofRows
private theorem box36647_5_gram139_run16_eq : (box36647_5_gram139_run8.bind (run row36647Orientation.signs 8 0x105450424081812082108065508486548254805450626052)) = box36647_5_gram139_run16 := by decide +kernel

private def box36647_5_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram139_run16.bind (run row36647Orientation.signs 4 0x1054504240818120))).map Grid.toRows)
private def box36647_5_gram139_run24 : Option (Grid 11) := box36647_5_gram139_run24Rows.map Grid.ofRows
private theorem box36647_5_gram139_run24_eq : (box36647_5_gram139_run16.bind (run row36647Orientation.signs 4 0x1054504240818120)) = box36647_5_gram139_run24 := by decide +kernel

private theorem box36647_5_gram139_run : box36647_5_gram138_left.bind (run row36647Orientation.signs 28 0x10545042408181208210806550848654825480545062605250614051804185a681a68654867250626152425182a985a621a6a26542659854) = box36647_5_gram139_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x10545042408181208210806550848654825480545062605250614051804185a681a68654867250626152425182a985a621a6a26542659854 box36647_5_gram139_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x10545042408181208210806550848654825480545062605250614051804185a681a6865486725062 box36647_5_gram139_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x105450424081812082108065508486548254805450626052 box36647_5_gram139_run16_eq (box36647_5_gram139_run24_eq)))

def box36647_5_gram139 : Tree 11 := .close 28 0x10545042408181208210806550848654825480545062605250614051804185a681a68654867250626152425182a985a621a6a26542659854
private theorem box36647_5_gram139_checked : box36647_5_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram138_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram139_run (by decide +kernel)

private def box36647_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram138_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a96491545062405185a686a5a465a26542659564))).map Grid.toRows)
private def box36647_5_gram140_run0 : Option (Grid 11) := box36647_5_gram140_run0Rows.map Grid.ofRows
private theorem box36647_5_gram140_run0_eq : (box36647_5_gram138_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a96491545062405185a686a5a465a26542659564)) = box36647_5_gram140_run0 := by decide +kernel

private def box36647_5_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram140_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a9649154))).map Grid.toRows)
private def box36647_5_gram140_run8 : Option (Grid 11) := box36647_5_gram140_run8Rows.map Grid.ofRows
private theorem box36647_5_gram140_run8_eq : (box36647_5_gram140_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a9649154)) = box36647_5_gram140_run8 := by decide +kernel

private def box36647_5_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram140_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051))).map Grid.toRows)
private def box36647_5_gram140_run16 : Option (Grid 11) := box36647_5_gram140_run16Rows.map Grid.ofRows
private theorem box36647_5_gram140_run16_eq : (box36647_5_gram140_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051)) = box36647_5_gram140_run16 := by decide +kernel

private def box36647_5_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram140_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a9))).map Grid.toRows)
private def box36647_5_gram140_run24 : Option (Grid 11) := box36647_5_gram140_run24Rows.map Grid.ofRows
private theorem box36647_5_gram140_run24_eq : (box36647_5_gram140_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084504240818120821082a9)) = box36647_5_gram140_run24 := by decide +kernel

private def box36647_5_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram140_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_5_gram140_run32 : Option (Grid 11) := box36647_5_gram140_run32Rows.map Grid.ofRows
private theorem box36647_5_gram140_run32_eq : (box36647_5_gram140_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_5_gram140_run32 := by decide +kernel

private theorem box36647_5_gram140_run : box36647_5_gram138_right.bind (run row36647Orientation.signs 33 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a96491545062405185a686a5a465a26542659564) = box36647_5_gram140_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a96491545062405185a686a5a465a26542659564 box36647_5_gram140_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a9649154 box36647_5_gram140_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051 box36647_5_gram140_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a065a0845084504240818120821082a9 box36647_5_gram140_run24_eq (box36647_5_gram140_run32_eq))))

def box36647_5_gram140 : Tree 11 := .close 33 0x40a8a065a0845084504240818120821082a985a681a6985486548054506260524051804185a681a621a686a56194a96491545062405185a686a5a465a26542659564
private theorem box36647_5_gram140_checked : box36647_5_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram138_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram140_run (by decide +kernel)

def box36647_5_gram138 : Tree 11 := .split 8 0x85a6a964a46561949154a49686949564 5 6 (158493211937338) box36647_5_gram139 box36647_5_gram140
private theorem box36647_5_gram138_checked : box36647_5_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram137_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram138_run box36647_5_gram138_left_eq box36647_5_gram138_right_eq box36647_5_gram139_checked box36647_5_gram140_checked

private def box36647_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram137_right.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a621a686a461949154a4659564))).map Grid.toRows)
private def box36647_5_gram141_run0 : Option (Grid 11) := box36647_5_gram141_run0Rows.map Grid.ofRows
private theorem box36647_5_gram141_run0_eq : (box36647_5_gram137_right.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6865485a621a686a461949154a4659564)) = box36647_5_gram141_run0 := by decide +kernel

private def box36647_5_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram141_run0.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_5_gram141_run8 : Option (Grid 11) := box36647_5_gram141_run8Rows.map Grid.ofRows
private theorem box36647_5_gram141_run8_eq : (box36647_5_gram141_run0.bind (run row36647Orientation.signs 8 0x85a68065865485a6865485a6865485a6)) = box36647_5_gram141_run8 := by decide +kernel

private theorem box36647_5_gram141_run : box36647_5_gram137_right.bind (run row36647Orientation.signs 16 0x85a68065865485a6865485a6865485a6865485a621a686a461949154a4659564) = box36647_5_gram141_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x85a68065865485a6865485a6865485a6865485a621a686a461949154a4659564 box36647_5_gram141_run0_eq (box36647_5_gram141_run8_eq)

private def box36647_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram141_run8 0 0 5 6 (158493211937338) false).map Grid.toRows)
private def box36647_5_gram141_left : Option (Grid 11) := box36647_5_gram141_leftRows.map Grid.ofRows
private theorem box36647_5_gram141_left_eq : splitChild? row36647Orientation.signs box36647_5_gram141_run8 0 0 5 6 (158493211937338) false = box36647_5_gram141_left := by decide +kernel

private def box36647_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram141_run8 0 0 5 6 (158493211937338) true).map Grid.toRows)
private def box36647_5_gram141_right : Option (Grid 11) := box36647_5_gram141_rightRows.map Grid.ofRows
private theorem box36647_5_gram141_right_eq : splitChild? row36647Orientation.signs box36647_5_gram141_run8 0 0 5 6 (158493211937338) true = box36647_5_gram141_right := by decide +kernel

private def box36647_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram141_left.bind (run row36647Orientation.signs 8 0x8054504240814251405150218120821085a682a681a6a2654265a1652165806585949564985486546154506261526052))).map Grid.toRows)
private def box36647_5_gram142_run0 : Option (Grid 11) := box36647_5_gram142_run0Rows.map Grid.ofRows
private theorem box36647_5_gram142_run0_eq : (box36647_5_gram141_left.bind (run row36647Orientation.signs 8 0x8054504240814251405150218120821085a682a681a6a2654265a1652165806585949564985486546154506261526052)) = box36647_5_gram142_run0 := by decide +kernel

private def box36647_5_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram142_run0.bind (run row36647Orientation.signs 8 0x8054504240814251405150218120821085a682a681a6a2654265a16521658065))).map Grid.toRows)
private def box36647_5_gram142_run8 : Option (Grid 11) := box36647_5_gram142_run8Rows.map Grid.ofRows
private theorem box36647_5_gram142_run8_eq : (box36647_5_gram142_run0.bind (run row36647Orientation.signs 8 0x8054504240814251405150218120821085a682a681a6a2654265a16521658065)) = box36647_5_gram142_run8 := by decide +kernel

private def box36647_5_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram142_run8.bind (run row36647Orientation.signs 8 0x80545042408142514051502181208210))).map Grid.toRows)
private def box36647_5_gram142_run16 : Option (Grid 11) := box36647_5_gram142_run16Rows.map Grid.ofRows
private theorem box36647_5_gram142_run16_eq : (box36647_5_gram142_run8.bind (run row36647Orientation.signs 8 0x80545042408142514051502181208210)) = box36647_5_gram142_run16 := by decide +kernel

private theorem box36647_5_gram142_run : box36647_5_gram141_left.bind (run row36647Orientation.signs 24 0x8054504240814251405150218120821085a682a681a6a2654265a1652165806585949564985486546154506261526052) = box36647_5_gram142_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x8054504240814251405150218120821085a682a681a6a2654265a1652165806585949564985486546154506261526052 box36647_5_gram142_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x8054504240814251405150218120821085a682a681a6a2654265a16521658065 box36647_5_gram142_run8_eq (box36647_5_gram142_run16_eq))

def box36647_5_gram142 : Tree 11 := .close 24 0x8054504240814251405150218120821085a682a681a6a2654265a1652165806585949564985486546154506261526052
private theorem box36647_5_gram142_checked : box36647_5_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram141_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram142_run (by decide +kernel)

private def box36647_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram141_right.bind (run row36647Orientation.signs 8 0x1054504240818120821081a68254805450626152425185a6426521658654))).map Grid.toRows)
private def box36647_5_gram143_run0 : Option (Grid 11) := box36647_5_gram143_run0Rows.map Grid.ofRows
private theorem box36647_5_gram143_run0_eq : (box36647_5_gram141_right.bind (run row36647Orientation.signs 8 0x1054504240818120821081a68254805450626152425185a6426521658654)) = box36647_5_gram143_run0 := by decide +kernel

private def box36647_5_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram143_run0.bind (run row36647Orientation.signs 7 0x1054504240818120821081a68254))).map Grid.toRows)
private def box36647_5_gram143_run8 : Option (Grid 11) := box36647_5_gram143_run8Rows.map Grid.ofRows
private theorem box36647_5_gram143_run8_eq : (box36647_5_gram143_run0.bind (run row36647Orientation.signs 7 0x1054504240818120821081a68254)) = box36647_5_gram143_run8 := by decide +kernel

private theorem box36647_5_gram143_run : box36647_5_gram141_right.bind (run row36647Orientation.signs 15 0x1054504240818120821081a68254805450626152425185a6426521658654) = box36647_5_gram143_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x1054504240818120821081a68254805450626152425185a6426521658654 box36647_5_gram143_run0_eq (box36647_5_gram143_run8_eq)

def box36647_5_gram143 : Tree 11 := .close 15 0x1054504240818120821081a68254805450626152425185a6426521658654
private theorem box36647_5_gram143_checked : box36647_5_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram141_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram143_run (by decide +kernel)

def box36647_5_gram141 : Tree 11 := .split 16 0x85a68065865485a6865485a6865485a6865485a621a686a461949154a4659564 5 6 (158493211937338) box36647_5_gram142 box36647_5_gram143
private theorem box36647_5_gram141_checked : box36647_5_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram137_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram141_run box36647_5_gram141_left_eq box36647_5_gram141_right_eq box36647_5_gram142_checked box36647_5_gram143_checked

def box36647_5_gram137 : Tree 11 := .split 2 0x60525041 4 6 (-184029020196663) box36647_5_gram138 box36647_5_gram141
private theorem box36647_5_gram137_checked : box36647_5_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram133_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram137_run box36647_5_gram137_left_eq box36647_5_gram137_right_eq box36647_5_gram138_checked box36647_5_gram141_checked

def box36647_5_gram133 : Tree 11 := .split 4 0x429692a682a6a265 4 5 (5278362381397) box36647_5_gram134 box36647_5_gram137
private theorem box36647_5_gram133_checked : box36647_5_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram133_run box36647_5_gram133_left_eq box36647_5_gram133_right_eq box36647_5_gram134_checked box36647_5_gram137_checked

private def box36647_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram132_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_5_gram144_run0 : Option (Grid 11) := box36647_5_gram144_run0Rows.map Grid.ofRows
private theorem box36647_5_gram144_run0_eq : (box36647_5_gram132_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_5_gram144_run0 := by decide +kernel

private theorem box36647_5_gram144_run : box36647_5_gram132_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_5_gram144_run0 :=
  box36647_5_gram144_run0_eq

private def box36647_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram144_run0 0 0 5 6 (184029020196662) false).map Grid.toRows)
private def box36647_5_gram144_left : Option (Grid 11) := box36647_5_gram144_leftRows.map Grid.ofRows
private theorem box36647_5_gram144_left_eq : splitChild? row36647Orientation.signs box36647_5_gram144_run0 0 0 5 6 (184029020196662) false = box36647_5_gram144_left := by decide +kernel

private def box36647_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram144_run0 0 0 5 6 (184029020196662) true).map Grid.toRows)
private def box36647_5_gram144_right : Option (Grid 11) := box36647_5_gram144_rightRows.map Grid.ofRows
private theorem box36647_5_gram144_right_eq : splitChild? row36647Orientation.signs box36647_5_gram144_run0 0 0 5 6 (184029020196662) true = box36647_5_gram144_right := by decide +kernel

private def box36647_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram144_left.bind (run row36647Orientation.signs 8 0x85a686a585a6927686a576a5a75285a692a682a621a5a265))).map Grid.toRows)
private def box36647_5_gram145_run0 : Option (Grid 11) := box36647_5_gram145_run0Rows.map Grid.ofRows
private theorem box36647_5_gram145_run0_eq : (box36647_5_gram144_left.bind (run row36647Orientation.signs 8 0x85a686a585a6927686a576a5a75285a692a682a621a5a265)) = box36647_5_gram145_run0 := by decide +kernel

private def box36647_5_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram145_run0.bind (run row36647Orientation.signs 4 0x85a686a585a69276))).map Grid.toRows)
private def box36647_5_gram145_run8 : Option (Grid 11) := box36647_5_gram145_run8Rows.map Grid.ofRows
private theorem box36647_5_gram145_run8_eq : (box36647_5_gram145_run0.bind (run row36647Orientation.signs 4 0x85a686a585a69276)) = box36647_5_gram145_run8 := by decide +kernel

private theorem box36647_5_gram145_run : box36647_5_gram144_left.bind (run row36647Orientation.signs 12 0x85a686a585a6927686a576a5a75285a692a682a621a5a265) = box36647_5_gram145_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a686a585a6927686a576a5a75285a692a682a621a5a265 box36647_5_gram145_run0_eq (box36647_5_gram145_run8_eq)

private def box36647_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram145_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram145_left : Option (Grid 11) := box36647_5_gram145_leftRows.map Grid.ofRows
private theorem box36647_5_gram145_left_eq : splitChild? row36647Orientation.signs box36647_5_gram145_run8 0 0 4 5 (5278362381397) false = box36647_5_gram145_left := by decide +kernel

private def box36647_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram145_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram145_right : Option (Grid 11) := box36647_5_gram145_rightRows.map Grid.ofRows
private theorem box36647_5_gram145_right_eq : splitChild? row36647Orientation.signs box36647_5_gram145_run8 0 0 4 5 (5278362381397) true = box36647_5_gram145_right := by decide +kernel

private def box36647_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram145_left.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a96498549054405185a686a5a46595646154506260525041))).map Grid.toRows)
private def box36647_5_gram146_run0 : Option (Grid 11) := box36647_5_gram146_run0Rows.map Grid.ofRows
private theorem box36647_5_gram146_run0_eq : (box36647_5_gram145_left.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a96498549054405185a686a5a46595646154506260525041)) = box36647_5_gram146_run0 := by decide +kernel

private def box36647_5_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run0.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a964985490544051))).map Grid.toRows)
private def box36647_5_gram146_run8 : Option (Grid 11) := box36647_5_gram146_run8Rows.map Grid.ofRows
private theorem box36647_5_gram146_run8_eq : (box36647_5_gram146_run0.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a964985490544051)) = box36647_5_gram146_run8 := by decide +kernel

private def box36647_5_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run8.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a5985481548054))).map Grid.toRows)
private def box36647_5_gram146_run16 : Option (Grid 11) := box36647_5_gram146_run16Rows.map Grid.ofRows
private theorem box36647_5_gram146_run16_eq : (box36647_5_gram146_run8.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a5985481548054)) = box36647_5_gram146_run16 := by decide +kernel

private def box36647_5_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run16.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a8))).map Grid.toRows)
private def box36647_5_gram146_run24 : Option (Grid 11) := box36647_5_gram146_run24Rows.map Grid.ofRows
private theorem box36647_5_gram146_run24_eq : (box36647_5_gram146_run16.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a8)) = box36647_5_gram146_run24 := by decide +kernel

private def box36647_5_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run24.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a561949854))).map Grid.toRows)
private def box36647_5_gram146_run32 : Option (Grid 11) := box36647_5_gram146_run32Rows.map Grid.ofRows
private theorem box36647_5_gram146_run32_eq : (box36647_5_gram146_run24.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a561949854)) = box36647_5_gram146_run32 := by decide +kernel

private def box36647_5_gram146_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run32.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542))).map Grid.toRows)
private def box36647_5_gram146_run40 : Option (Grid 11) := box36647_5_gram146_run40Rows.map Grid.ofRows
private theorem box36647_5_gram146_run40_eq : (box36647_5_gram146_run32.bind (run row36647Orientation.signs 8 0xa654a482821042a881a6429686a56194915495628542)) = box36647_5_gram146_run40 := by decide +kernel

private def box36647_5_gram146_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram146_run40.bind (run row36647Orientation.signs 3 0xa654a4828210))).map Grid.toRows)
private def box36647_5_gram146_run48 : Option (Grid 11) := box36647_5_gram146_run48Rows.map Grid.ofRows
private theorem box36647_5_gram146_run48_eq : (box36647_5_gram146_run40.bind (run row36647Orientation.signs 3 0xa654a4828210)) = box36647_5_gram146_run48 := by decide +kernel

private theorem box36647_5_gram146_run : box36647_5_gram145_left.bind (run row36647Orientation.signs 51 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a96498549054405185a686a5a46595646154506260525041) = box36647_5_gram146_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a96498549054405185a686a5a46595646154506260525041 box36647_5_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a964985490544051 box36647_5_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a5985481548054 box36647_5_gram146_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a8 box36647_5_gram146_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a561949854 box36647_5_gram146_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa654a482821042a881a6429686a56194915495628542 box36647_5_gram146_run40_eq (box36647_5_gram146_run48_eq))))))

def box36647_5_gram146 : Tree 11 := .close 51 0xa654a482821042a881a6429686a56194915495628542821082a992a881a6429686a56194985491549562821092a898548154956292a885a686a5821085a686a598548154805485a692a686a58095a96498549054405185a686a5a46595646154506260525041
private theorem box36647_5_gram146_checked : box36647_5_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram145_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram146_run (by decide +kernel)

private def box36647_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram145_right.bind (run row36647Orientation.signs 8 0xa45242969254429692544296925486a585a6429686a5405191545062605295645062605242515041))).map Grid.toRows)
private def box36647_5_gram147_run0 : Option (Grid 11) := box36647_5_gram147_run0Rows.map Grid.ofRows
private theorem box36647_5_gram147_run0_eq : (box36647_5_gram145_right.bind (run row36647Orientation.signs 8 0xa45242969254429692544296925486a585a6429686a5405191545062605295645062605242515041)) = box36647_5_gram147_run0 := by decide +kernel

private def box36647_5_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram147_run0.bind (run row36647Orientation.signs 8 0xa45242969254429692544296925486a585a6429686a54051))).map Grid.toRows)
private def box36647_5_gram147_run8 : Option (Grid 11) := box36647_5_gram147_run8Rows.map Grid.ofRows
private theorem box36647_5_gram147_run8_eq : (box36647_5_gram147_run0.bind (run row36647Orientation.signs 8 0xa45242969254429692544296925486a585a6429686a54051)) = box36647_5_gram147_run8 := by decide +kernel

private def box36647_5_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram147_run8.bind (run row36647Orientation.signs 4 0xa452429692544296))).map Grid.toRows)
private def box36647_5_gram147_run16 : Option (Grid 11) := box36647_5_gram147_run16Rows.map Grid.ofRows
private theorem box36647_5_gram147_run16_eq : (box36647_5_gram147_run8.bind (run row36647Orientation.signs 4 0xa452429692544296)) = box36647_5_gram147_run16 := by decide +kernel

private theorem box36647_5_gram147_run : box36647_5_gram145_right.bind (run row36647Orientation.signs 20 0xa45242969254429692544296925486a585a6429686a5405191545062605295645062605242515041) = box36647_5_gram147_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa45242969254429692544296925486a585a6429686a5405191545062605295645062605242515041 box36647_5_gram147_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa45242969254429692544296925486a585a6429686a54051 box36647_5_gram147_run8_eq (box36647_5_gram147_run16_eq))

private def box36647_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram147_run16 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram147_left : Option (Grid 11) := box36647_5_gram147_leftRows.map Grid.ofRows
private theorem box36647_5_gram147_left_eq : splitChild? row36647Orientation.signs box36647_5_gram147_run16 0 0 4 6 (-184029020196663) false = box36647_5_gram147_left := by decide +kernel

private def box36647_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram147_run16 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram147_right : Option (Grid 11) := box36647_5_gram147_rightRows.map Grid.ofRows
private theorem box36647_5_gram147_right_eq : splitChild? row36647Orientation.signs box36647_5_gram147_run16 0 0 4 6 (-184029020196663) true = box36647_5_gram147_right := by decide +kernel

private def box36647_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram147_left.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a9649854925491548054506260525061804185a681a6a49586946194a96495646154))).map Grid.toRows)
private def box36647_5_gram148_run0 : Option (Grid 11) := box36647_5_gram148_run0Rows.map Grid.ofRows
private theorem box36647_5_gram148_run0_eq : (box36647_5_gram147_left.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a9649854925491548054506260525061804185a681a6a49586946194a96495646154)) = box36647_5_gram148_run0 := by decide +kernel

private def box36647_5_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram148_run0.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a96498549254915480545062605250618041))).map Grid.toRows)
private def box36647_5_gram148_run8 : Option (Grid 11) := box36647_5_gram148_run8Rows.map Grid.ofRows
private theorem box36647_5_gram148_run8_eq : (box36647_5_gram148_run0.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a96498549254915480545062605250618041)) = box36647_5_gram148_run8 := by decide +kernel

private def box36647_5_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram148_run8.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a964))).map Grid.toRows)
private def box36647_5_gram148_run16 : Option (Grid 11) := box36647_5_gram148_run16Rows.map Grid.ofRows
private theorem box36647_5_gram148_run16_eq : (box36647_5_gram148_run8.bind (run row36647Orientation.signs 8 0x408550424081405185418120821082a981a642966194a964)) = box36647_5_gram148_run16 := by decide +kernel

private def box36647_5_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram148_run16.bind (run row36647Orientation.signs 4 0x4085504240814051))).map Grid.toRows)
private def box36647_5_gram148_run24 : Option (Grid 11) := box36647_5_gram148_run24Rows.map Grid.ofRows
private theorem box36647_5_gram148_run24_eq : (box36647_5_gram148_run16.bind (run row36647Orientation.signs 4 0x4085504240814051)) = box36647_5_gram148_run24 := by decide +kernel

private theorem box36647_5_gram148_run : box36647_5_gram147_left.bind (run row36647Orientation.signs 28 0x408550424081405185418120821082a981a642966194a9649854925491548054506260525061804185a681a6a49586946194a96495646154) = box36647_5_gram148_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x408550424081405185418120821082a981a642966194a9649854925491548054506260525061804185a681a6a49586946194a96495646154 box36647_5_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x408550424081405185418120821082a981a642966194a96498549254915480545062605250618041 box36647_5_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x408550424081405185418120821082a981a642966194a964 box36647_5_gram148_run16_eq (box36647_5_gram148_run24_eq)))

def box36647_5_gram148 : Tree 11 := .close 28 0x408550424081405185418120821082a981a642966194a9649854925491548054506260525061804185a681a6a49586946194a96495646154
private theorem box36647_5_gram148_checked : box36647_5_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram148_run (by decide +kernel)

private def box36647_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram147_right.bind (run row36647Orientation.signs 8 0x5084504240818120821082a94296985492548054804185a981a9a96498549154a4659564))).map Grid.toRows)
private def box36647_5_gram149_run0 : Option (Grid 11) := box36647_5_gram149_run0Rows.map Grid.ofRows
private theorem box36647_5_gram149_run0_eq : (box36647_5_gram147_right.bind (run row36647Orientation.signs 8 0x5084504240818120821082a94296985492548054804185a981a9a96498549154a4659564)) = box36647_5_gram149_run0 := by decide +kernel

private def box36647_5_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram149_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a94296985492548054))).map Grid.toRows)
private def box36647_5_gram149_run8 : Option (Grid 11) := box36647_5_gram149_run8Rows.map Grid.ofRows
private theorem box36647_5_gram149_run8_eq : (box36647_5_gram149_run0.bind (run row36647Orientation.signs 8 0x5084504240818120821082a94296985492548054)) = box36647_5_gram149_run8 := by decide +kernel

private def box36647_5_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram149_run8.bind (run row36647Orientation.signs 2 0x50845042))).map Grid.toRows)
private def box36647_5_gram149_run16 : Option (Grid 11) := box36647_5_gram149_run16Rows.map Grid.ofRows
private theorem box36647_5_gram149_run16_eq : (box36647_5_gram149_run8.bind (run row36647Orientation.signs 2 0x50845042)) = box36647_5_gram149_run16 := by decide +kernel

private theorem box36647_5_gram149_run : box36647_5_gram147_right.bind (run row36647Orientation.signs 18 0x5084504240818120821082a94296985492548054804185a981a9a96498549154a4659564) = box36647_5_gram149_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5084504240818120821082a94296985492548054804185a981a9a96498549154a4659564 box36647_5_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5084504240818120821082a94296985492548054 box36647_5_gram149_run8_eq (box36647_5_gram149_run16_eq))

def box36647_5_gram149 : Tree 11 := .close 18 0x5084504240818120821082a94296985492548054804185a981a9a96498549154a4659564
private theorem box36647_5_gram149_checked : box36647_5_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram149_run (by decide +kernel)

def box36647_5_gram147 : Tree 11 := .split 20 0xa45242969254429692544296925486a585a6429686a5405191545062605295645062605242515041 4 6 (-184029020196663) box36647_5_gram148 box36647_5_gram149
private theorem box36647_5_gram147_checked : box36647_5_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram145_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram147_run box36647_5_gram147_left_eq box36647_5_gram147_right_eq box36647_5_gram148_checked box36647_5_gram149_checked

def box36647_5_gram145 : Tree 11 := .split 12 0x85a686a585a6927686a576a5a75285a692a682a621a5a265 4 5 (5278362381397) box36647_5_gram146 box36647_5_gram147
private theorem box36647_5_gram145_checked : box36647_5_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram144_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram145_run box36647_5_gram145_left_eq box36647_5_gram145_right_eq box36647_5_gram146_checked box36647_5_gram147_checked

private def box36647_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram144_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752605285a682a6a765a265716550626052))).map Grid.toRows)
private def box36647_5_gram150_run0 : Option (Grid 11) := box36647_5_gram150_run0Rows.map Grid.ofRows
private theorem box36647_5_gram150_run0_eq : (box36647_5_gram144_right.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752605285a682a6a765a265716550626052)) = box36647_5_gram150_run0 := by decide +kernel

private def box36647_5_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752))).map Grid.toRows)
private def box36647_5_gram150_run8 : Option (Grid 11) := box36647_5_gram150_run8Rows.map Grid.ofRows
private theorem box36647_5_gram150_run8_eq : (box36647_5_gram150_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752)) = box36647_5_gram150_run8 := by decide +kernel

private def box36647_5_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a67496))).map Grid.toRows)
private def box36647_5_gram150_run16 : Option (Grid 11) := box36647_5_gram150_run16Rows.map Grid.ofRows
private theorem box36647_5_gram150_run16_eq : (box36647_5_gram150_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a67496)) = box36647_5_gram150_run16 := by decide +kernel

private def box36647_5_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a6))).map Grid.toRows)
private def box36647_5_gram150_run24 : Option (Grid 11) := box36647_5_gram150_run24Rows.map Grid.ofRows
private theorem box36647_5_gram150_run24_eq : (box36647_5_gram150_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a6)) = box36647_5_gram150_run24 := by decide +kernel

private def box36647_5_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_5_gram150_run32 : Option (Grid 11) := box36647_5_gram150_run32Rows.map Grid.ofRows
private theorem box36647_5_gram150_run32_eq : (box36647_5_gram150_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_5_gram150_run32 := by decide +kernel

private theorem box36647_5_gram150_run : box36647_5_gram144_right.bind (run row36647Orientation.signs 33 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752605285a682a6a765a265716550626052) = box36647_5_gram150_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752605285a682a6a765a265716550626052 box36647_5_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752 box36647_5_gram150_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a67496 box36647_5_gram150_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a686a585a686a585a686a585a686a585a6 box36647_5_gram150_run24_eq (box36647_5_gram150_run32_eq))))

private def box36647_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram150_run32 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram150_left : Option (Grid 11) := box36647_5_gram150_leftRows.map Grid.ofRows
private theorem box36647_5_gram150_left_eq : splitChild? row36647Orientation.signs box36647_5_gram150_run32 0 0 4 5 (5278362381397) false = box36647_5_gram150_left := by decide +kernel

private def box36647_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram150_run32 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram150_right : Option (Grid 11) := box36647_5_gram150_rightRows.map Grid.ofRows
private theorem box36647_5_gram150_right_eq : splitChild? row36647Orientation.signs box36647_5_gram150_run32 0 0 4 5 (5278362381397) true = box36647_5_gram150_right := by decide +kernel

private def box36647_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_left.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a98095426581946194a96495649854915481546154905450626052a45140515041))).map Grid.toRows)
private def box36647_5_gram151_run0 : Option (Grid 11) := box36647_5_gram151_run0Rows.map Grid.ofRows
private theorem box36647_5_gram151_run0_eq : (box36647_5_gram150_left.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a98095426581946194a96495649854915481546154905450626052a45140515041)) = box36647_5_gram151_run0 := by decide +kernel

private def box36647_5_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram151_run0.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a98095426581946194a964956498549154))).map Grid.toRows)
private def box36647_5_gram151_run8 : Option (Grid 11) := box36647_5_gram151_run8Rows.map Grid.ofRows
private theorem box36647_5_gram151_run8_eq : (box36647_5_gram151_run0.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a98095426581946194a964956498549154)) = box36647_5_gram151_run8 := by decide +kernel

private def box36647_5_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram151_run8.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a9))).map Grid.toRows)
private def box36647_5_gram151_run16 : Option (Grid 11) := box36647_5_gram151_run16Rows.map Grid.ofRows
private theorem box36647_5_gram151_run16_eq : (box36647_5_gram151_run8.bind (run row36647Orientation.signs 8 0xa982821092a881a6985492548054506260524051821082a9)) = box36647_5_gram151_run16 := by decide +kernel

private def box36647_5_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram151_run16.bind (run row36647Orientation.signs 4 0xa982821092a881a6))).map Grid.toRows)
private def box36647_5_gram151_run24 : Option (Grid 11) := box36647_5_gram151_run24Rows.map Grid.ofRows
private theorem box36647_5_gram151_run24_eq : (box36647_5_gram151_run16.bind (run row36647Orientation.signs 4 0xa982821092a881a6)) = box36647_5_gram151_run24 := by decide +kernel

private theorem box36647_5_gram151_run : box36647_5_gram150_left.bind (run row36647Orientation.signs 28 0xa982821092a881a6985492548054506260524051821082a98095426581946194a96495649854915481546154905450626052a45140515041) = box36647_5_gram151_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa982821092a881a6985492548054506260524051821082a98095426581946194a96495649854915481546154905450626052a45140515041 box36647_5_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa982821092a881a6985492548054506260524051821082a98095426581946194a964956498549154 box36647_5_gram151_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa982821092a881a6985492548054506260524051821082a9 box36647_5_gram151_run16_eq (box36647_5_gram151_run24_eq)))

def box36647_5_gram151 : Tree 11 := .close 28 0xa982821092a881a6985492548054506260524051821082a98095426581946194a96495649854915481546154905450626052a45140515041
private theorem box36647_5_gram151_checked : box36647_5_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram150_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram151_run (by decide +kernel)

private def box36647_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram150_right.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041))).map Grid.toRows)
private def box36647_5_gram152_run0 : Option (Grid 11) := box36647_5_gram152_run0Rows.map Grid.ofRows
private theorem box36647_5_gram152_run0_eq : (box36647_5_gram150_right.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041)) = box36647_5_gram152_run0 := by decide +kernel

private def box36647_5_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run0.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a475))).map Grid.toRows)
private def box36647_5_gram152_run8 : Option (Grid 11) := box36647_5_gram152_run8Rows.map Grid.ofRows
private theorem box36647_5_gram152_run8_eq : (box36647_5_gram152_run0.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a475)) = box36647_5_gram152_run8 := by decide +kernel

private def box36647_5_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run8.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062))).map Grid.toRows)
private def box36647_5_gram152_run16 : Option (Grid 11) := box36647_5_gram152_run16Rows.map Grid.ofRows
private theorem box36647_5_gram152_run16_eq : (box36647_5_gram152_run8.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062)) = box36647_5_gram152_run16 := by decide +kernel

private def box36647_5_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run16.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a592549562))).map Grid.toRows)
private def box36647_5_gram152_run24 : Option (Grid 11) := box36647_5_gram152_run24Rows.map Grid.ofRows
private theorem box36647_5_gram152_run24_eq : (box36647_5_gram152_run16.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a592549562)) = box36647_5_gram152_run24 := by decide +kernel

private def box36647_5_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run24.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a581959254))).map Grid.toRows)
private def box36647_5_gram152_run32 : Option (Grid 11) := box36647_5_gram152_run32Rows.map Grid.ofRows
private theorem box36647_5_gram152_run32_eq : (box36647_5_gram152_run24.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a581959254)) = box36647_5_gram152_run32 := by decide +kernel

private def box36647_5_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run32.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a64296))).map Grid.toRows)
private def box36647_5_gram152_run40 : Option (Grid 11) := box36647_5_gram152_run40Rows.map Grid.ofRows
private theorem box36647_5_gram152_run40_eq : (box36647_5_gram152_run32.bind (run row36647Orientation.signs 8 0x925495628210429692548054956285a6429686a59254956285a64296)) = box36647_5_gram152_run40 := by decide +kernel

private def box36647_5_gram152_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_run40.bind (run row36647Orientation.signs 6 0x925495628210429692548054))).map Grid.toRows)
private def box36647_5_gram152_run48 : Option (Grid 11) := box36647_5_gram152_run48Rows.map Grid.ofRows
private theorem box36647_5_gram152_run48_eq : (box36647_5_gram152_run40.bind (run row36647Orientation.signs 6 0x925495628210429692548054)) = box36647_5_gram152_run48 := by decide +kernel

private theorem box36647_5_gram152_run : box36647_5_gram150_right.bind (run row36647Orientation.signs 54 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041) = box36647_5_gram152_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041 box36647_5_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a475 box36647_5_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062 box36647_5_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a592549562 box36647_5_gram152_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a581959254 box36647_5_gram152_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x925495628210429692548054956285a6429686a59254956285a64296 box36647_5_gram152_run40_eq (box36647_5_gram152_run48_eq))))))

private def box36647_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram152_run48 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram152_left : Option (Grid 11) := box36647_5_gram152_leftRows.map Grid.ofRows
private theorem box36647_5_gram152_left_eq : splitChild? row36647Orientation.signs box36647_5_gram152_run48 0 0 4 6 (-184029020196663) false = box36647_5_gram152_left := by decide +kernel

private def box36647_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram152_run48 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram152_right : Option (Grid 11) := box36647_5_gram152_rightRows.map Grid.ofRows
private theorem box36647_5_gram152_right_eq : splitChild? row36647Orientation.signs box36647_5_gram152_run48 0 0 4 6 (-184029020196663) true = box36647_5_gram152_right := by decide +kernel

private def box36647_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_left.bind (run row36647Orientation.signs 8 0x508450424081812085a982a981a686946194a9649564))).map Grid.toRows)
private def box36647_5_gram153_run0 : Option (Grid 11) := box36647_5_gram153_run0Rows.map Grid.ofRows
private theorem box36647_5_gram153_run0_eq : (box36647_5_gram152_left.bind (run row36647Orientation.signs 8 0x508450424081812085a982a981a686946194a9649564)) = box36647_5_gram153_run0 := by decide +kernel

private def box36647_5_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram153_run0.bind (run row36647Orientation.signs 3 0x508450424081))).map Grid.toRows)
private def box36647_5_gram153_run8 : Option (Grid 11) := box36647_5_gram153_run8Rows.map Grid.ofRows
private theorem box36647_5_gram153_run8_eq : (box36647_5_gram153_run0.bind (run row36647Orientation.signs 3 0x508450424081)) = box36647_5_gram153_run8 := by decide +kernel

private theorem box36647_5_gram153_run : box36647_5_gram152_left.bind (run row36647Orientation.signs 11 0x508450424081812085a982a981a686946194a9649564) = box36647_5_gram153_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x508450424081812085a982a981a686946194a9649564 box36647_5_gram153_run0_eq (box36647_5_gram153_run8_eq)

def box36647_5_gram153 : Tree 11 := .close 11 0x508450424081812085a982a981a686946194a9649564
private theorem box36647_5_gram153_checked : box36647_5_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram153_run (by decide +kernel)

private def box36647_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram152_right.bind (run row36647Orientation.signs 8 0x508450424081812085a982a981a9a9649564985491549562))).map Grid.toRows)
private def box36647_5_gram154_run0 : Option (Grid 11) := box36647_5_gram154_run0Rows.map Grid.ofRows
private theorem box36647_5_gram154_run0_eq : (box36647_5_gram152_right.bind (run row36647Orientation.signs 8 0x508450424081812085a982a981a9a9649564985491549562)) = box36647_5_gram154_run0 := by decide +kernel

private def box36647_5_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram154_run0.bind (run row36647Orientation.signs 4 0x5084504240818120))).map Grid.toRows)
private def box36647_5_gram154_run8 : Option (Grid 11) := box36647_5_gram154_run8Rows.map Grid.ofRows
private theorem box36647_5_gram154_run8_eq : (box36647_5_gram154_run0.bind (run row36647Orientation.signs 4 0x5084504240818120)) = box36647_5_gram154_run8 := by decide +kernel

private theorem box36647_5_gram154_run : box36647_5_gram152_right.bind (run row36647Orientation.signs 12 0x508450424081812085a982a981a9a9649564985491549562) = box36647_5_gram154_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x508450424081812085a982a981a9a9649564985491549562 box36647_5_gram154_run0_eq (box36647_5_gram154_run8_eq)

def box36647_5_gram154 : Tree 11 := .close 12 0x508450424081812085a982a981a9a9649564985491549562
private theorem box36647_5_gram154_checked : box36647_5_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram154_run (by decide +kernel)

def box36647_5_gram152 : Tree 11 := .split 54 0x925495628210429692548054956285a6429686a59254956285a6429686a59254956285a6429686a58195925491549562405185a6429686a59254956250626052925495625062605292545062605285a6429686a5925442968095a47595649854925490545062605242515041 4 6 (-184029020196663) box36647_5_gram153 box36647_5_gram154
private theorem box36647_5_gram152_checked : box36647_5_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram150_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram152_run box36647_5_gram152_left_eq box36647_5_gram152_right_eq box36647_5_gram153_checked box36647_5_gram154_checked

def box36647_5_gram150 : Tree 11 := .split 33 0x85a686a585a686a585a686a585a686a585a686a585a686a585a6427686a585a674969576927686a576a521a5a1755062a752605285a682a6a765a265716550626052 4 5 (5278362381397) box36647_5_gram151 box36647_5_gram152
private theorem box36647_5_gram150_checked : box36647_5_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram144_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram150_run box36647_5_gram150_left_eq box36647_5_gram150_right_eq box36647_5_gram151_checked box36647_5_gram152_checked

def box36647_5_gram144 : Tree 11 := .split 1 0x4296 5 6 (184029020196662) box36647_5_gram145 box36647_5_gram150
private theorem box36647_5_gram144_checked : box36647_5_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram132_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram144_run box36647_5_gram144_left_eq box36647_5_gram144_right_eq box36647_5_gram145_checked box36647_5_gram150_checked

def box36647_5_gram132 : Tree 11 := .split 3 0x86946194a964 5 6 (171261116067000) box36647_5_gram133 box36647_5_gram144
theorem box36647_5_gram132_checked : box36647_5_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram132_run box36647_5_gram132_left_eq box36647_5_gram132_right_eq box36647_5_gram133_checked box36647_5_gram144_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
