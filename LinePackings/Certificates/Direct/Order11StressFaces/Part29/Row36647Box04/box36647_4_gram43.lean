module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram43_run : box36647_4_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram3_right

private def box36647_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram3_right 0 0 4 6 (-145103347932144) false).map Grid.toRows)
private def box36647_4_gram43_left : Option (Grid 11) := box36647_4_gram43_leftRows.map Grid.ofRows
private theorem box36647_4_gram43_left_eq : splitChild? row36647Orientation.signs box36647_4_gram3_right 0 0 4 6 (-145103347932144) false = box36647_4_gram43_left := by decide +kernel

private def box36647_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram3_right 0 0 4 6 (-145103347932144) true).map Grid.toRows)
private def box36647_4_gram43_right : Option (Grid 11) := box36647_4_gram43_rightRows.map Grid.ofRows
private theorem box36647_4_gram43_right_eq : splitChild? row36647Orientation.signs box36647_4_gram3_right 0 0 4 6 (-145103347932144) true = box36647_4_gram43_right := by decide +kernel

private def box36647_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram43_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_4_gram44_run0 : Option (Grid 11) := box36647_4_gram44_run0Rows.map Grid.ofRows
private theorem box36647_4_gram44_run0_eq : (box36647_4_gram43_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_4_gram44_run0 := by decide +kernel

private theorem box36647_4_gram44_run : box36647_4_gram43_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_4_gram44_run0 :=
  box36647_4_gram44_run0_eq

private def box36647_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram44_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram44_left : Option (Grid 11) := box36647_4_gram44_leftRows.map Grid.ofRows
private theorem box36647_4_gram44_left_eq : splitChild? row36647Orientation.signs box36647_4_gram44_run0 0 0 5 6 (42575925275774) false = box36647_4_gram44_left := by decide +kernel

private def box36647_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram44_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram44_right : Option (Grid 11) := box36647_4_gram44_rightRows.map Grid.ofRows
private theorem box36647_4_gram44_right_eq : splitChild? row36647Orientation.signs box36647_4_gram44_run0 0 0 5 6 (42575925275774) true = box36647_4_gram44_right := by decide +kernel

private def box36647_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram44_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_4_gram45_run0 : Option (Grid 11) := box36647_4_gram45_run0Rows.map Grid.ofRows
private theorem box36647_4_gram45_run0_eq : (box36647_4_gram44_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_4_gram45_run0 := by decide +kernel

private def box36647_4_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram45_run0.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a2a26565a2))).map Grid.toRows)
private def box36647_4_gram45_run8 : Option (Grid 11) := box36647_4_gram45_run8Rows.map Grid.ofRows
private theorem box36647_4_gram45_run8_eq : (box36647_4_gram45_run0.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a2a26565a2)) = box36647_4_gram45_run8 := by decide +kernel

private theorem box36647_4_gram45_run : box36647_4_gram44_left.bind (run row36647Orientation.signs 15 0x65a2a26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564) = box36647_4_gram45_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x65a2a26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564 box36647_4_gram45_run0_eq (box36647_4_gram45_run8_eq)

private def box36647_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram45_run8 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram45_left : Option (Grid 11) := box36647_4_gram45_leftRows.map Grid.ofRows
private theorem box36647_4_gram45_left_eq : splitChild? row36647Orientation.signs box36647_4_gram45_run8 0 0 4 5 (68207780939866) false = box36647_4_gram45_left := by decide +kernel

private def box36647_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram45_run8 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram45_right : Option (Grid 11) := box36647_4_gram45_rightRows.map Grid.ofRows
private theorem box36647_4_gram45_right_eq : splitChild? row36647Orientation.signs box36647_4_gram45_run8 0 0 4 5 (68207780939866) true = box36647_4_gram45_right := by decide +kernel

private def box36647_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram45_left.bind (run row36647Orientation.signs 8 0xa062321031203210605250213120321042652165a45264514251312021a5a1656154))).map Grid.toRows)
private def box36647_4_gram46_run0 : Option (Grid 11) := box36647_4_gram46_run0Rows.map Grid.ofRows
private theorem box36647_4_gram46_run0_eq : (box36647_4_gram45_left.bind (run row36647Orientation.signs 8 0xa062321031203210605250213120321042652165a45264514251312021a5a1656154)) = box36647_4_gram46_run0 := by decide +kernel

private def box36647_4_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram46_run0.bind (run row36647Orientation.signs 8 0xa06232103120321060525021312032104265))).map Grid.toRows)
private def box36647_4_gram46_run8 : Option (Grid 11) := box36647_4_gram46_run8Rows.map Grid.ofRows
private theorem box36647_4_gram46_run8_eq : (box36647_4_gram46_run0.bind (run row36647Orientation.signs 8 0xa06232103120321060525021312032104265)) = box36647_4_gram46_run8 := by decide +kernel

private def box36647_4_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram46_run8.bind (run row36647Orientation.signs 1 0xa062))).map Grid.toRows)
private def box36647_4_gram46_run16 : Option (Grid 11) := box36647_4_gram46_run16Rows.map Grid.ofRows
private theorem box36647_4_gram46_run16_eq : (box36647_4_gram46_run8.bind (run row36647Orientation.signs 1 0xa062)) = box36647_4_gram46_run16 := by decide +kernel

private theorem box36647_4_gram46_run : box36647_4_gram45_left.bind (run row36647Orientation.signs 17 0xa062321031203210605250213120321042652165a45264514251312021a5a1656154) = box36647_4_gram46_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa062321031203210605250213120321042652165a45264514251312021a5a1656154 box36647_4_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa06232103120321060525021312032104265 box36647_4_gram46_run8_eq (box36647_4_gram46_run16_eq))

private def box36647_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram46_run16 0 0 4 6 (-173031768659467) false).map Grid.toRows)
private def box36647_4_gram46_left : Option (Grid 11) := box36647_4_gram46_leftRows.map Grid.ofRows
private theorem box36647_4_gram46_left_eq : splitChild? row36647Orientation.signs box36647_4_gram46_run16 0 0 4 6 (-173031768659467) false = box36647_4_gram46_left := by decide +kernel

private def box36647_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram46_run16 0 0 4 6 (-173031768659467) true).map Grid.toRows)
private def box36647_4_gram46_right : Option (Grid 11) := box36647_4_gram46_rightRows.map Grid.ofRows
private theorem box36647_4_gram46_right_eq : splitChild? row36647Orientation.signs box36647_4_gram46_run16 0 0 4 6 (-173031768659467) true = box36647_4_gram46_right := by decide +kernel

private def box36647_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram46_left.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495a465a1652165869495646154a06260a1))).map Grid.toRows)
private def box36647_4_gram47_run0 : Option (Grid 11) := box36647_4_gram47_run0Rows.map Grid.ofRows
private theorem box36647_4_gram47_run0_eq : (box36647_4_gram46_left.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495a465a1652165869495646154a06260a1)) = box36647_4_gram47_run0 := by decide +kernel

private def box36647_4_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run0.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495))).map Grid.toRows)
private def box36647_4_gram47_run8 : Option (Grid 11) := box36647_4_gram47_run8Rows.map Grid.ofRows
private theorem box36647_4_gram47_run8_eq : (box36647_4_gram47_run0.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495)) = box36647_4_gram47_run8 := by decide +kernel

private def box36647_4_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run8.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4))).map Grid.toRows)
private def box36647_4_gram47_run16 : Option (Grid 11) := box36647_4_gram47_run16Rows.map Grid.ofRows
private theorem box36647_4_gram47_run16_eq : (box36647_4_gram47_run8.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4)) = box36647_4_gram47_run16 := by decide +kernel

private def box36647_4_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run16.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a99864))).map Grid.toRows)
private def box36647_4_gram47_run24 : Option (Grid 11) := box36647_4_gram47_run24Rows.map Grid.ofRows
private theorem box36647_4_gram47_run24_eq : (box36647_4_gram47_run16.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a99864)) = box36647_4_gram47_run24 := by decide +kernel

private def box36647_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a97254))).map Grid.toRows)
private def box36647_4_gram47_run32 : Option (Grid 11) := box36647_4_gram47_run32Rows.map Grid.ofRows
private theorem box36647_4_gram47_run32_eq : (box36647_4_gram47_run24.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a97254)) = box36647_4_gram47_run32 := by decide +kernel

private def box36647_4_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run32.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a0628742))).map Grid.toRows)
private def box36647_4_gram47_run40 : Option (Grid 11) := box36647_4_gram47_run40Rows.map Grid.ofRows
private theorem box36647_4_gram47_run40_eq : (box36647_4_gram47_run32.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a0628742)) = box36647_4_gram47_run40 := by decide +kernel

private def box36647_4_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run40.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a0628742))).map Grid.toRows)
private def box36647_4_gram47_run48 : Option (Grid 11) := box36647_4_gram47_run48Rows.map Grid.ofRows
private theorem box36647_4_gram47_run48_eq : (box36647_4_gram47_run40.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a0628742)) = box36647_4_gram47_run48 := by decide +kernel

private def box36647_4_gram47_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run48.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062))).map Grid.toRows)
private def box36647_4_gram47_run56 : Option (Grid 11) := box36647_4_gram47_run56Rows.map Grid.ofRows
private theorem box36647_4_gram47_run56_eq : (box36647_4_gram47_run48.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062)) = box36647_4_gram47_run56 := by decide +kernel

private def box36647_4_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run56.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9))).map Grid.toRows)
private def box36647_4_gram47_run64 : Option (Grid 11) := box36647_4_gram47_run64Rows.map Grid.ofRows
private theorem box36647_4_gram47_run64_eq : (box36647_4_gram47_run56.bind (run row36647Orientation.signs 8 0x65949574749274517120725470837492874270a1a751712080a9)) = box36647_4_gram47_run64 := by decide +kernel

private def box36647_4_gram47_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram47_run64.bind (run row36647Orientation.signs 5 0x65949574749274517120))).map Grid.toRows)
private def box36647_4_gram47_run72 : Option (Grid 11) := box36647_4_gram47_run72Rows.map Grid.ofRows
private theorem box36647_4_gram47_run72_eq : (box36647_4_gram47_run64.bind (run row36647Orientation.signs 5 0x65949574749274517120)) = box36647_4_gram47_run72 := by decide +kernel

private theorem box36647_4_gram47_run : box36647_4_gram46_left.bind (run row36647Orientation.signs 77 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495a465a1652165869495646154a06260a1) = box36647_4_gram47_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495a465a1652165869495646154a06260a1 box36647_4_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495 box36647_4_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4 box36647_4_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a99864 box36647_4_gram47_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a97254 box36647_4_gram47_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a0628742 box36647_4_gram47_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a0628742 box36647_4_gram47_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062 box36647_4_gram47_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x65949574749274517120725470837492874270a1a751712080a9 box36647_4_gram47_run64_eq (box36647_4_gram47_run72_eq)))))))))

def box36647_4_gram47 : Tree 11 := .close 77 0x65949574749274517120725470837492874270a1a751712080a9a765765472547154708382739072a062874260a180a9708382739072a062874260a180a97083827374929072a06287427254708382737492874260a180a9725482737492a062874290a160a182a9986472547492a06260a1904192a682a686a4a9649154a062605260a1405150217495a465a1652165869495646154a06260a1
private theorem box36647_4_gram47_checked : box36647_4_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram47_run (by decide +kernel)

private def box36647_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram46_right.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8a46542652165916491546154a4625461))).map Grid.toRows)
private def box36647_4_gram48_run0 : Option (Grid 11) := box36647_4_gram48_run0Rows.map Grid.ofRows
private theorem box36647_4_gram48_run0_eq : (box36647_4_gram46_right.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8a46542652165916491546154a4625461)) = box36647_4_gram48_run0 := by decide +kernel

private def box36647_4_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram48_run0.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8))).map Grid.toRows)
private def box36647_4_gram48_run8 : Option (Grid 11) := box36647_4_gram48_run8Rows.map Grid.ofRows
private theorem box36647_4_gram48_run8_eq : (box36647_4_gram48_run0.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8)) = box36647_4_gram48_run8 := by decide +kernel

private def box36647_4_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram48_run8.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a75476547254715474924392))).map Grid.toRows)
private def box36647_4_gram48_run16 : Option (Grid 11) := box36647_4_gram48_run16Rows.map Grid.ofRows
private theorem box36647_4_gram48_run16_eq : (box36647_4_gram48_run8.bind (run row36647Orientation.signs 8 0x3120321031a7a765a3843274a75476547254715474924392)) = box36647_4_gram48_run16 := by decide +kernel

private def box36647_4_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram48_run16.bind (run row36647Orientation.signs 4 0x3120321031a7a765))).map Grid.toRows)
private def box36647_4_gram48_run24 : Option (Grid 11) := box36647_4_gram48_run24Rows.map Grid.ofRows
private theorem box36647_4_gram48_run24_eq : (box36647_4_gram48_run16.bind (run row36647Orientation.signs 4 0x3120321031a7a765)) = box36647_4_gram48_run24 := by decide +kernel

private theorem box36647_4_gram48_run : box36647_4_gram46_right.bind (run row36647Orientation.signs 28 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8a46542652165916491546154a4625461) = box36647_4_gram48_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8a46542652165916491546154a4625461 box36647_4_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8 box36647_4_gram48_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x3120321031a7a765a3843274a75476547254715474924392 box36647_4_gram48_run16_eq (box36647_4_gram48_run24_eq)))

def box36647_4_gram48 : Tree 11 := .close 28 0x3120321031a7a765a3843274a754765472547154749243929372a4615461645192514251954143a8a46542652165916491546154a4625461
private theorem box36647_4_gram48_checked : box36647_4_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram48_run (by decide +kernel)

def box36647_4_gram46 : Tree 11 := .split 17 0xa062321031203210605250213120321042652165a45264514251312021a5a1656154 4 6 (-173031768659467) box36647_4_gram47 box36647_4_gram48
private theorem box36647_4_gram46_checked : box36647_4_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram46_run box36647_4_gram46_left_eq box36647_4_gram46_right_eq box36647_4_gram47_checked box36647_4_gram48_checked

private def box36647_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram45_right.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a96164514251502121a5a965a165956491546154))).map Grid.toRows)
private def box36647_4_gram49_run0 : Option (Grid 11) := box36647_4_gram49_run0Rows.map Grid.ofRows
private theorem box36647_4_gram49_run0_eq : (box36647_4_gram45_right.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a96164514251502121a5a965a165956491546154)) = box36647_4_gram49_run0 := by decide +kernel

private def box36647_4_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run0.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a9616451))).map Grid.toRows)
private def box36647_4_gram49_run8 : Option (Grid 11) := box36647_4_gram49_run8Rows.map Grid.ofRows
private theorem box36647_4_gram49_run8_eq : (box36647_4_gram49_run0.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a9616451)) = box36647_4_gram49_run8 := by decide +kernel

private def box36647_4_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run8.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864))).map Grid.toRows)
private def box36647_4_gram49_run16 : Option (Grid 11) := box36647_4_gram49_run16Rows.map Grid.ofRows
private theorem box36647_4_gram49_run16_eq : (box36647_4_gram49_run8.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864)) = box36647_4_gram49_run16 := by decide +kernel

private def box36647_4_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run16.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a96190515021))).map Grid.toRows)
private def box36647_4_gram49_run24 : Option (Grid 11) := box36647_4_gram49_run24Rows.map Grid.ofRows
private theorem box36647_4_gram49_run24_eq : (box36647_4_gram49_run16.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a96190515021)) = box36647_4_gram49_run24 := by decide +kernel

private def box36647_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run24.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a062))).map Grid.toRows)
private def box36647_4_gram49_run32 : Option (Grid 11) := box36647_4_gram49_run32Rows.map Grid.ofRows
private theorem box36647_4_gram49_run32_eq : (box36647_4_gram49_run24.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a062)) = box36647_4_gram49_run32 := by decide +kernel

private def box36647_4_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run32.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051))).map Grid.toRows)
private def box36647_4_gram49_run40 : Option (Grid 11) := box36647_4_gram49_run40Rows.map Grid.ofRows
private theorem box36647_4_gram49_run40_eq : (box36647_4_gram49_run32.bind (run row36647Orientation.signs 8 0x942090a840a892a6a4658073a0629842874260a1a9614051)) = box36647_4_gram49_run40 := by decide +kernel

private def box36647_4_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram49_run40.bind (run row36647Orientation.signs 4 0x942090a840a892a6))).map Grid.toRows)
private def box36647_4_gram49_run48 : Option (Grid 11) := box36647_4_gram49_run48Rows.map Grid.ofRows
private theorem box36647_4_gram49_run48_eq : (box36647_4_gram49_run40.bind (run row36647Orientation.signs 4 0x942090a840a892a6)) = box36647_4_gram49_run48 := by decide +kernel

private theorem box36647_4_gram49_run : box36647_4_gram45_right.bind (run row36647Orientation.signs 52 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a96164514251502121a5a965a165956491546154) = box36647_4_gram49_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a96164514251502121a5a965a165956491546154 box36647_4_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a9616451 box36647_4_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864 box36647_4_gram49_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a96190515021 box36647_4_gram49_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a062 box36647_4_gram49_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x942090a840a892a6a4658073a0629842874260a1a9614051 box36647_4_gram49_run40_eq (box36647_4_gram49_run48_eq))))))

def box36647_4_gram49 : Tree 11 := .close 52 0x942090a840a892a6a4658073a0629842874260a1a9614051702182a980a992a6915471547492a0626052984290a160a150a1a9619051502182a992a682a64265a165216586949864956491546154a062a4526052a96164514251502121a5a965a165956491546154
private theorem box36647_4_gram49_checked : box36647_4_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram49_run (by decide +kernel)

def box36647_4_gram45 : Tree 11 := .split 15 0x65a2a26565a2a26565a2a26565a221a6a2656194915465a261a5a2659564 4 5 (68207780939866) box36647_4_gram46 box36647_4_gram49
private theorem box36647_4_gram45_checked : box36647_4_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram45_run box36647_4_gram45_left_eq box36647_4_gram45_right_eq box36647_4_gram46_checked box36647_4_gram49_checked

private theorem box36647_4_gram50_run : box36647_4_gram44_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram44_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram44_right

private def box36647_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram44_right 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram50_left : Option (Grid 11) := box36647_4_gram50_leftRows.map Grid.ofRows
private theorem box36647_4_gram50_left_eq : splitChild? row36647Orientation.signs box36647_4_gram44_right 0 0 4 5 (68207780939866) false = box36647_4_gram50_left := by decide +kernel

private def box36647_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram44_right 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram50_right : Option (Grid 11) := box36647_4_gram50_rightRows.map Grid.ofRows
private theorem box36647_4_gram50_right_eq : splitChild? row36647Orientation.signs box36647_4_gram44_right 0 0 4 5 (68207780939866) true = box36647_4_gram50_right := by decide +kernel

private def box36647_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram50_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_4_gram51_run0 : Option (Grid 11) := box36647_4_gram51_run0Rows.map Grid.ofRows
private theorem box36647_4_gram51_run0_eq : (box36647_4_gram50_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_4_gram51_run0 := by decide +kernel

private theorem box36647_4_gram51_run : box36647_4_gram50_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_4_gram51_run0 :=
  box36647_4_gram51_run0_eq

private def box36647_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram51_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram51_left : Option (Grid 11) := box36647_4_gram51_leftRows.map Grid.ofRows
private theorem box36647_4_gram51_left_eq : splitChild? row36647Orientation.signs box36647_4_gram51_run0 0 0 5 6 (68207780939866) false = box36647_4_gram51_left := by decide +kernel

private def box36647_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram51_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram51_right : Option (Grid 11) := box36647_4_gram51_rightRows.map Grid.ofRows
private theorem box36647_4_gram51_right_eq : splitChild? row36647Orientation.signs box36647_4_gram51_run0 0 0 5 6 (68207780939866) true = box36647_4_gram51_right := by decide +kernel

private def box36647_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram51_left.bind (run row36647Orientation.signs 8 0x31203210a45231203210426542513120216561546152216561949154615221a6a26595646152))).map Grid.toRows)
private def box36647_4_gram52_run0 : Option (Grid 11) := box36647_4_gram52_run0Rows.map Grid.ofRows
private theorem box36647_4_gram52_run0_eq : (box36647_4_gram51_left.bind (run row36647Orientation.signs 8 0x31203210a45231203210426542513120216561546152216561949154615221a6a26595646152)) = box36647_4_gram52_run0 := by decide +kernel

private def box36647_4_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram52_run0.bind (run row36647Orientation.signs 8 0x31203210a45231203210426542513120216561546152))).map Grid.toRows)
private def box36647_4_gram52_run8 : Option (Grid 11) := box36647_4_gram52_run8Rows.map Grid.ofRows
private theorem box36647_4_gram52_run8_eq : (box36647_4_gram52_run0.bind (run row36647Orientation.signs 8 0x31203210a45231203210426542513120216561546152)) = box36647_4_gram52_run8 := by decide +kernel

private def box36647_4_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram52_run8.bind (run row36647Orientation.signs 3 0x31203210a452))).map Grid.toRows)
private def box36647_4_gram52_run16 : Option (Grid 11) := box36647_4_gram52_run16Rows.map Grid.ofRows
private theorem box36647_4_gram52_run16_eq : (box36647_4_gram52_run8.bind (run row36647Orientation.signs 3 0x31203210a452)) = box36647_4_gram52_run16 := by decide +kernel

private theorem box36647_4_gram52_run : box36647_4_gram51_left.bind (run row36647Orientation.signs 19 0x31203210a45231203210426542513120216561546152216561949154615221a6a26595646152) = box36647_4_gram52_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x31203210a45231203210426542513120216561546152216561949154615221a6a26595646152 box36647_4_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x31203210a45231203210426542513120216561546152 box36647_4_gram52_run8_eq (box36647_4_gram52_run16_eq))

private def box36647_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram52_run16 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram52_left : Option (Grid 11) := box36647_4_gram52_leftRows.map Grid.ofRows
private theorem box36647_4_gram52_left_eq : splitChild? row36647Orientation.signs box36647_4_gram52_run16 0 0 4 6 (-170735203596236) false = box36647_4_gram52_left := by decide +kernel

private def box36647_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram52_run16 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram52_right : Option (Grid 11) := box36647_4_gram52_rightRows.map Grid.ofRows
private theorem box36647_4_gram52_right_eq : splitChild? row36647Orientation.signs box36647_4_gram52_run16 0 0 4 6 (-170735203596236) true = box36647_4_gram52_right := by decide +kernel

private def box36647_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram52_left.bind (run row36647Orientation.signs 6 0x92a6a96482a6a46586943210))).map Grid.toRows)
private def box36647_4_gram53_run0 : Option (Grid 11) := box36647_4_gram53_run0Rows.map Grid.ofRows
private theorem box36647_4_gram53_run0_eq : (box36647_4_gram52_left.bind (run row36647Orientation.signs 6 0x92a6a96482a6a46586943210)) = box36647_4_gram53_run0 := by decide +kernel

private theorem box36647_4_gram53_run : box36647_4_gram52_left.bind (run row36647Orientation.signs 6 0x92a6a96482a6a46586943210) = box36647_4_gram53_run0 :=
  box36647_4_gram53_run0_eq

private def box36647_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram53_run0 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram53_left : Option (Grid 11) := box36647_4_gram53_leftRows.map Grid.ofRows
private theorem box36647_4_gram53_left_eq : splitChild? row36647Orientation.signs box36647_4_gram53_run0 0 0 4 5 (55391853107820) false = box36647_4_gram53_left := by decide +kernel

private def box36647_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram53_run0 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram53_right : Option (Grid 11) := box36647_4_gram53_rightRows.map Grid.ofRows
private theorem box36647_4_gram53_right_eq : splitChild? row36647Orientation.signs box36647_4_gram53_run0 0 0 4 5 (55391853107820) true = box36647_4_gram53_right := by decide +kernel

private def box36647_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram53_left.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254749243a87495a4654265956461544251))).map Grid.toRows)
private def box36647_4_gram54_run0 : Option (Grid 11) := box36647_4_gram54_run0Rows.map Grid.ofRows
private theorem box36647_4_gram54_run0_eq : (box36647_4_gram53_left.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254749243a87495a4654265956461544251)) = box36647_4_gram54_run0 := by decide +kernel

private def box36647_4_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram54_run0.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254))).map Grid.toRows)
private def box36647_4_gram54_run8 : Option (Grid 11) := box36647_4_gram54_run8Rows.map Grid.ofRows
private theorem box36647_4_gram54_run8_eq : (box36647_4_gram54_run0.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254)) = box36647_4_gram54_run8 := by decide +kernel

private def box36647_4_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram54_run8.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a384318472548273749243728742))).map Grid.toRows)
private def box36647_4_gram54_run16 : Option (Grid 11) := box36647_4_gram54_run16Rows.map Grid.ofRows
private theorem box36647_4_gram54_run16_eq : (box36647_4_gram54_run8.bind (run row36647Orientation.signs 8 0x82a585738273874374924382437287425342321043a8a384318472548273749243728742)) = box36647_4_gram54_run16 := by decide +kernel

private def box36647_4_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram54_run16.bind (run row36647Orientation.signs 8 0x82a5857382738743749243824372874253423210))).map Grid.toRows)
private def box36647_4_gram54_run24 : Option (Grid 11) := box36647_4_gram54_run24Rows.map Grid.ofRows
private theorem box36647_4_gram54_run24_eq : (box36647_4_gram54_run16.bind (run row36647Orientation.signs 8 0x82a5857382738743749243824372874253423210)) = box36647_4_gram54_run24 := by decide +kernel

private def box36647_4_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram54_run24.bind (run row36647Orientation.signs 2 0x82a58573))).map Grid.toRows)
private def box36647_4_gram54_run32 : Option (Grid 11) := box36647_4_gram54_run32Rows.map Grid.ofRows
private theorem box36647_4_gram54_run32_eq : (box36647_4_gram54_run24.bind (run row36647Orientation.signs 2 0x82a58573)) = box36647_4_gram54_run32 := by decide +kernel

private theorem box36647_4_gram54_run : box36647_4_gram53_left.bind (run row36647Orientation.signs 34 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254749243a87495a4654265956461544251) = box36647_4_gram54_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254749243a87495a4654265956461544251 box36647_4_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254 box36647_4_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x82a585738273874374924382437287425342321043a8a384318472548273749243728742 box36647_4_gram54_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x82a5857382738743749243824372874253423210 box36647_4_gram54_run24_eq (box36647_4_gram54_run32_eq))))

def box36647_4_gram54 : Tree 11 := .close 34 0x82a585738273874374924382437287425342321043a8a3843184725482737492437287427254749285a682a681a686a492547254749243a87495a4654265956461544251
private theorem box36647_4_gram54_checked : box36647_4_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram54_run (by decide +kernel)

private def box36647_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram53_right.bind (run row36647Orientation.signs 8 0x321032843184827343728742321031844372725474927254749292547254749281a674954265956461544251))).map Grid.toRows)
private def box36647_4_gram55_run0 : Option (Grid 11) := box36647_4_gram55_run0Rows.map Grid.ofRows
private theorem box36647_4_gram55_run0_eq : (box36647_4_gram53_right.bind (run row36647Orientation.signs 8 0x321032843184827343728742321031844372725474927254749292547254749281a674954265956461544251)) = box36647_4_gram55_run0 := by decide +kernel

private def box36647_4_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram55_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874232103184437272547492725474929254))).map Grid.toRows)
private def box36647_4_gram55_run8 : Option (Grid 11) := box36647_4_gram55_run8Rows.map Grid.ofRows
private theorem box36647_4_gram55_run8_eq : (box36647_4_gram55_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874232103184437272547492725474929254)) = box36647_4_gram55_run8 := by decide +kernel

private def box36647_4_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram55_run8.bind (run row36647Orientation.signs 6 0x321032843184827343728742))).map Grid.toRows)
private def box36647_4_gram55_run16 : Option (Grid 11) := box36647_4_gram55_run16Rows.map Grid.ofRows
private theorem box36647_4_gram55_run16_eq : (box36647_4_gram55_run8.bind (run row36647Orientation.signs 6 0x321032843184827343728742)) = box36647_4_gram55_run16 := by decide +kernel

private theorem box36647_4_gram55_run : box36647_4_gram53_right.bind (run row36647Orientation.signs 22 0x321032843184827343728742321031844372725474927254749292547254749281a674954265956461544251) = box36647_4_gram55_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x321032843184827343728742321031844372725474927254749292547254749281a674954265956461544251 box36647_4_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x32103284318482734372874232103184437272547492725474929254 box36647_4_gram55_run8_eq (box36647_4_gram55_run16_eq))

def box36647_4_gram55 : Tree 11 := .close 22 0x321032843184827343728742321031844372725474927254749292547254749281a674954265956461544251
private theorem box36647_4_gram55_checked : box36647_4_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram55_run (by decide +kernel)

def box36647_4_gram53 : Tree 11 := .split 6 0x92a6a96482a6a46586943210 4 5 (55391853107820) box36647_4_gram54 box36647_4_gram55
private theorem box36647_4_gram53_checked : box36647_4_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram53_run box36647_4_gram53_left_eq box36647_4_gram53_right_eq box36647_4_gram54_checked box36647_4_gram55_checked

private def box36647_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram52_right.bind (run row36647Orientation.signs 5 0x52414265215454626541))).map Grid.toRows)
private def box36647_4_gram56_run0 : Option (Grid 11) := box36647_4_gram56_run0Rows.map Grid.ofRows
private theorem box36647_4_gram56_run0_eq : (box36647_4_gram52_right.bind (run row36647Orientation.signs 5 0x52414265215454626541)) = box36647_4_gram56_run0 := by decide +kernel

private theorem box36647_4_gram56_run : box36647_4_gram52_right.bind (run row36647Orientation.signs 5 0x52414265215454626541) = box36647_4_gram56_run0 :=
  box36647_4_gram56_run0_eq

def box36647_4_gram56 : Tree 11 := .close 5 0x52414265215454626541
private theorem box36647_4_gram56_checked : box36647_4_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram56_run (by decide +kernel)

def box36647_4_gram52 : Tree 11 := .split 19 0x31203210a45231203210426542513120216561546152216561949154615221a6a26595646152 4 6 (-170735203596236) box36647_4_gram53 box36647_4_gram56
private theorem box36647_4_gram52_checked : box36647_4_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram52_run box36647_4_gram52_left_eq box36647_4_gram52_right_eq box36647_4_gram53_checked box36647_4_gram56_checked

private def box36647_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram51_right.bind (run row36647Orientation.signs 8 0x2154a452426542a6a45242a6a452425142a621a6a2656152))).map Grid.toRows)
private def box36647_4_gram57_run0 : Option (Grid 11) := box36647_4_gram57_run0Rows.map Grid.ofRows
private theorem box36647_4_gram57_run0_eq : (box36647_4_gram51_right.bind (run row36647Orientation.signs 8 0x2154a452426542a6a45242a6a452425142a621a6a2656152)) = box36647_4_gram57_run0 := by decide +kernel

private def box36647_4_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram57_run0.bind (run row36647Orientation.signs 4 0x2154a452426542a6))).map Grid.toRows)
private def box36647_4_gram57_run8 : Option (Grid 11) := box36647_4_gram57_run8Rows.map Grid.ofRows
private theorem box36647_4_gram57_run8_eq : (box36647_4_gram57_run0.bind (run row36647Orientation.signs 4 0x2154a452426542a6)) = box36647_4_gram57_run8 := by decide +kernel

private theorem box36647_4_gram57_run : box36647_4_gram51_right.bind (run row36647Orientation.signs 12 0x2154a452426542a6a45242a6a452425142a621a6a2656152) = box36647_4_gram57_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x2154a452426542a6a45242a6a452425142a621a6a2656152 box36647_4_gram57_run0_eq (box36647_4_gram57_run8_eq)

private def box36647_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram57_run8 0 0 4 6 (-177108612493699) false).map Grid.toRows)
private def box36647_4_gram57_left : Option (Grid 11) := box36647_4_gram57_leftRows.map Grid.ofRows
private theorem box36647_4_gram57_left_eq : splitChild? row36647Orientation.signs box36647_4_gram57_run8 0 0 4 6 (-177108612493699) false = box36647_4_gram57_left := by decide +kernel

private def box36647_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram57_run8 0 0 4 6 (-177108612493699) true).map Grid.toRows)
private def box36647_4_gram57_right : Option (Grid 11) := box36647_4_gram57_rightRows.map Grid.ofRows
private theorem box36647_4_gram57_right_eq : splitChild? row36647Orientation.signs box36647_4_gram57_run8 0 0 4 6 (-177108612493699) true = box36647_4_gram57_right := by decide +kernel

private def box36647_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram57_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_4_gram58_run0 : Option (Grid 11) := box36647_4_gram58_run0Rows.map Grid.ofRows
private theorem box36647_4_gram58_run0_eq : (box36647_4_gram57_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_4_gram58_run0 := by decide +kernel

private theorem box36647_4_gram58_run : box36647_4_gram57_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_4_gram58_run0 :=
  box36647_4_gram58_run0_eq

private def box36647_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram58_run0 0 0 5 6 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram58_left : Option (Grid 11) := box36647_4_gram58_leftRows.map Grid.ofRows
private theorem box36647_4_gram58_left_eq : splitChild? row36647Orientation.signs box36647_4_gram58_run0 0 0 5 6 (81023708771912) false = box36647_4_gram58_left := by decide +kernel

private def box36647_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram58_run0 0 0 5 6 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram58_right : Option (Grid 11) := box36647_4_gram58_rightRows.map Grid.ofRows
private theorem box36647_4_gram58_right_eq : splitChild? row36647Orientation.signs box36647_4_gram58_run0 0 0 5 6 (81023708771912) true = box36647_4_gram58_right := by decide +kernel

private def box36647_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram58_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654804185a686a44051502181a6a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_4_gram59_run0 : Option (Grid 11) := box36647_4_gram59_run0Rows.map Grid.ofRows
private theorem box36647_4_gram59_run0_eq : (box36647_4_gram58_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654804185a686a44051502181a6a465a265a1652165956461546152)) = box36647_4_gram59_run0 := by decide +kernel

private def box36647_4_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram59_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654804185a686a440515021))).map Grid.toRows)
private def box36647_4_gram59_run8 : Option (Grid 11) := box36647_4_gram59_run8Rows.map Grid.ofRows
private theorem box36647_4_gram59_run8_eq : (box36647_4_gram59_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a68654804185a686a440515021)) = box36647_4_gram59_run8 := by decide +kernel

private def box36647_4_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram59_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_4_gram59_run16 : Option (Grid 11) := box36647_4_gram59_run16Rows.map Grid.ofRows
private theorem box36647_4_gram59_run16_eq : (box36647_4_gram59_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_4_gram59_run16 := by decide +kernel

private theorem box36647_4_gram59_run : box36647_4_gram58_left.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a68654804185a686a44051502181a6a465a265a1652165956461546152) = box36647_4_gram59_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a68654804185a686a44051502181a6a465a265a1652165956461546152 box36647_4_gram59_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a68654804185a686a440515021 box36647_4_gram59_run8_eq (box36647_4_gram59_run16_eq))

private def box36647_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram59_run16 0 0 4 5 (55391853107820) false).map Grid.toRows)
private def box36647_4_gram59_left : Option (Grid 11) := box36647_4_gram59_leftRows.map Grid.ofRows
private theorem box36647_4_gram59_left_eq : splitChild? row36647Orientation.signs box36647_4_gram59_run16 0 0 4 5 (55391853107820) false = box36647_4_gram59_left := by decide +kernel

private def box36647_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram59_run16 0 0 4 5 (55391853107820) true).map Grid.toRows)
private def box36647_4_gram59_right : Option (Grid 11) := box36647_4_gram59_rightRows.map Grid.ofRows
private theorem box36647_4_gram59_right_eq : splitChild? row36647Orientation.signs box36647_4_gram59_run16 0 0 4 5 (55391853107820) true = box36647_4_gram59_right := by decide +kernel

private def box36647_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram59_left.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a16581949184986491648654915481546154805442514051))).map Grid.toRows)
private def box36647_4_gram60_run0 : Option (Grid 11) := box36647_4_gram60_run0Rows.map Grid.ofRows
private theorem box36647_4_gram60_run0_eq : (box36647_4_gram59_left.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a16581949184986491648654915481546154805442514051)) = box36647_4_gram60_run0 := by decide +kernel

private def box36647_4_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram60_run0.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a165819491849864))).map Grid.toRows)
private def box36647_4_gram60_run8 : Option (Grid 11) := box36647_4_gram60_run8Rows.map Grid.ofRows
private theorem box36647_4_gram60_run8_eq : (box36647_4_gram60_run0.bind (run row36647Orientation.signs 8 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a165819491849864)) = box36647_4_gram60_run8 := by decide +kernel

private def box36647_4_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram60_run8.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274929842925140519541804150218210))).map Grid.toRows)
private def box36647_4_gram60_run16 : Option (Grid 11) := box36647_4_gram60_run16Rows.map Grid.ofRows
private theorem box36647_4_gram60_run16_eq : (box36647_4_gram60_run8.bind (run row36647Orientation.signs 8 0x7210716576547254715470547083879274929842925140519541804150218210)) = box36647_4_gram60_run16 := by decide +kernel

private def box36647_4_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram60_run16.bind (run row36647Orientation.signs 8 0x72107165765472547154705470838792))).map Grid.toRows)
private def box36647_4_gram60_run24 : Option (Grid 11) := box36647_4_gram60_run24Rows.map Grid.ofRows
private theorem box36647_4_gram60_run24_eq : (box36647_4_gram60_run16.bind (run row36647Orientation.signs 8 0x72107165765472547154705470838792)) = box36647_4_gram60_run24 := by decide +kernel

private theorem box36647_4_gram60_run : box36647_4_gram59_left.bind (run row36647Orientation.signs 32 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a16581949184986491648654915481546154805442514051) = box36647_4_gram60_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a16581949184986491648654915481546154805442514051 box36647_4_gram60_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a165819491849864 box36647_4_gram60_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x7210716576547254715470547083879274929842925140519541804150218210 box36647_4_gram60_run16_eq (box36647_4_gram60_run24_eq)))

def box36647_4_gram60 : Tree 11 := .close 32 0x721071657654725471547054708387927492984292514051954180415021821082a681a621a64265a16581949184986491648654915481546154805442514051
private theorem box36647_4_gram60_checked : box36647_4_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram60_run (by decide +kernel)

private def box36647_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram59_right.bind (run row36647Orientation.signs 7 0x5421426521656154546242516541))).map Grid.toRows)
private def box36647_4_gram61_run0 : Option (Grid 11) := box36647_4_gram61_run0Rows.map Grid.ofRows
private theorem box36647_4_gram61_run0_eq : (box36647_4_gram59_right.bind (run row36647Orientation.signs 7 0x5421426521656154546242516541)) = box36647_4_gram61_run0 := by decide +kernel

private theorem box36647_4_gram61_run : box36647_4_gram59_right.bind (run row36647Orientation.signs 7 0x5421426521656154546242516541) = box36647_4_gram61_run0 :=
  box36647_4_gram61_run0_eq

def box36647_4_gram61 : Tree 11 := .close 7 0x5421426521656154546242516541
private theorem box36647_4_gram61_checked : box36647_4_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram61_run (by decide +kernel)

def box36647_4_gram59 : Tree 11 := .split 19 0x85a6865485a6865485a68654804185a686a44051502181a6a465a265a1652165956461546152 4 5 (55391853107820) box36647_4_gram60 box36647_4_gram61
private theorem box36647_4_gram59_checked : box36647_4_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram59_run box36647_4_gram59_left_eq box36647_4_gram59_right_eq box36647_4_gram60_checked box36647_4_gram61_checked

private def box36647_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram58_right.bind (run row36647Orientation.signs 8 0x654161526541615265416154546161546152))).map Grid.toRows)
private def box36647_4_gram62_run0 : Option (Grid 11) := box36647_4_gram62_run0Rows.map Grid.ofRows
private theorem box36647_4_gram62_run0_eq : (box36647_4_gram58_right.bind (run row36647Orientation.signs 8 0x654161526541615265416154546161546152)) = box36647_4_gram62_run0 := by decide +kernel

private def box36647_4_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram62_run0.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_4_gram62_run8 : Option (Grid 11) := box36647_4_gram62_run8Rows.map Grid.ofRows
private theorem box36647_4_gram62_run8_eq : (box36647_4_gram62_run0.bind (run row36647Orientation.signs 1 0x6541)) = box36647_4_gram62_run8 := by decide +kernel

private theorem box36647_4_gram62_run : box36647_4_gram58_right.bind (run row36647Orientation.signs 9 0x654161526541615265416154546161546152) = box36647_4_gram62_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654161526541615265416154546161546152 box36647_4_gram62_run0_eq (box36647_4_gram62_run8_eq)

def box36647_4_gram62 : Tree 11 := .close 9 0x654161526541615265416154546161546152
private theorem box36647_4_gram62_checked : box36647_4_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram62_run (by decide +kernel)

def box36647_4_gram58 : Tree 11 := .split 1 0x8694 5 6 (81023708771912) box36647_4_gram59 box36647_4_gram62
private theorem box36647_4_gram58_checked : box36647_4_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram58_run box36647_4_gram58_left_eq box36647_4_gram58_right_eq box36647_4_gram59_checked box36647_4_gram62_checked

private def box36647_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram57_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_4_gram63_run0 : Option (Grid 11) := box36647_4_gram63_run0Rows.map Grid.ofRows
private theorem box36647_4_gram63_run0_eq : (box36647_4_gram57_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_4_gram63_run0 := by decide +kernel

private theorem box36647_4_gram63_run : box36647_4_gram57_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_4_gram63_run0 :=
  box36647_4_gram63_run0_eq

def box36647_4_gram63 : Tree 11 := .close 1 0x5462
private theorem box36647_4_gram63_checked : box36647_4_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram63_run (by decide +kernel)

def box36647_4_gram57 : Tree 11 := .split 12 0x2154a452426542a6a45242a6a452425142a621a6a2656152 4 6 (-177108612493699) box36647_4_gram58 box36647_4_gram63
private theorem box36647_4_gram57_checked : box36647_4_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram51_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram57_run box36647_4_gram57_left_eq box36647_4_gram57_right_eq box36647_4_gram58_checked box36647_4_gram63_checked

def box36647_4_gram51 : Tree 11 := .split 4 0x21a6619491549564 5 6 (68207780939866) box36647_4_gram52 box36647_4_gram57
private theorem box36647_4_gram51_checked : box36647_4_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram51_run box36647_4_gram51_left_eq box36647_4_gram51_right_eq box36647_4_gram52_checked box36647_4_gram57_checked

private def box36647_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram50_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_4_gram64_run0 : Option (Grid 11) := box36647_4_gram64_run0Rows.map Grid.ofRows
private theorem box36647_4_gram64_run0_eq : (box36647_4_gram50_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_4_gram64_run0 := by decide +kernel

private theorem box36647_4_gram64_run : box36647_4_gram50_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_4_gram64_run0 :=
  box36647_4_gram64_run0_eq

private def box36647_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram64_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram64_left : Option (Grid 11) := box36647_4_gram64_leftRows.map Grid.ofRows
private theorem box36647_4_gram64_left_eq : splitChild? row36647Orientation.signs box36647_4_gram64_run0 0 0 5 6 (68207780939866) false = box36647_4_gram64_left := by decide +kernel

private def box36647_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram64_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram64_right : Option (Grid 11) := box36647_4_gram64_rightRows.map Grid.ofRows
private theorem box36647_4_gram64_right_eq : splitChild? row36647Orientation.signs box36647_4_gram64_run0 0 0 5 6 (68207780939866) true = box36647_4_gram64_right := by decide +kernel

private def box36647_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram64_left.bind (run row36647Orientation.signs 8 0x615221a6615221a661949154a2659564))).map Grid.toRows)
private def box36647_4_gram65_run0 : Option (Grid 11) := box36647_4_gram65_run0Rows.map Grid.ofRows
private theorem box36647_4_gram65_run0_eq : (box36647_4_gram64_left.bind (run row36647Orientation.signs 8 0x615221a6615221a661949154a2659564)) = box36647_4_gram65_run0 := by decide +kernel

private theorem box36647_4_gram65_run : box36647_4_gram64_left.bind (run row36647Orientation.signs 8 0x615221a6615221a661949154a2659564) = box36647_4_gram65_run0 :=
  box36647_4_gram65_run0_eq

private def box36647_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram65_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram65_left : Option (Grid 11) := box36647_4_gram65_leftRows.map Grid.ofRows
private theorem box36647_4_gram65_left_eq : splitChild? row36647Orientation.signs box36647_4_gram65_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram65_left := by decide +kernel

private def box36647_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram65_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram65_right : Option (Grid 11) := box36647_4_gram65_rightRows.map Grid.ofRows
private theorem box36647_4_gram65_right_eq : splitChild? row36647Orientation.signs box36647_4_gram65_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram65_right := by decide +kernel

private def box36647_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram65_left.bind (run row36647Orientation.signs 5 0xa96482a642a6a4968694))).map Grid.toRows)
private def box36647_4_gram66_run0 : Option (Grid 11) := box36647_4_gram66_run0Rows.map Grid.ofRows
private theorem box36647_4_gram66_run0_eq : (box36647_4_gram65_left.bind (run row36647Orientation.signs 5 0xa96482a642a6a4968694)) = box36647_4_gram66_run0 := by decide +kernel

private theorem box36647_4_gram66_run : box36647_4_gram65_left.bind (run row36647Orientation.signs 5 0xa96482a642a6a4968694) = box36647_4_gram66_run0 :=
  box36647_4_gram66_run0_eq

private def box36647_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram66_run0 0 0 4 5 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram66_left : Option (Grid 11) := box36647_4_gram66_leftRows.map Grid.ofRows
private theorem box36647_4_gram66_left_eq : splitChild? row36647Orientation.signs box36647_4_gram66_run0 0 0 4 5 (81023708771912) false = box36647_4_gram66_left := by decide +kernel

private def box36647_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram66_run0 0 0 4 5 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram66_right : Option (Grid 11) := box36647_4_gram66_rightRows.map Grid.ofRows
private theorem box36647_4_gram66_right_eq : splitChild? row36647Orientation.signs box36647_4_gram66_run0 0 0 4 5 (81023708771912) true = box36647_4_gram66_right := by decide +kernel

private def box36647_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram66_left.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961854181a6749542659564915461544251))).map Grid.toRows)
private def box36647_4_gram67_run0 : Option (Grid 11) := box36647_4_gram67_run0Rows.map Grid.ofRows
private theorem box36647_4_gram67_run0_eq : (box36647_4_gram66_left.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961854181a6749542659564915461544251)) = box36647_4_gram67_run0 := by decide +kernel

private def box36647_4_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram67_run0.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961))).map Grid.toRows)
private def box36647_4_gram67_run8 : Option (Grid 11) := box36647_4_gram67_run8Rows.map Grid.ofRows
private theorem box36647_4_gram67_run8_eq : (box36647_4_gram67_run0.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961)) = box36647_4_gram67_run8 := by decide +kernel

private def box36647_4_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram67_run8.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021))).map Grid.toRows)
private def box36647_4_gram67_run16 : Option (Grid 11) := box36647_4_gram67_run16Rows.map Grid.ofRows
private theorem box36647_4_gram67_run16_eq : (box36647_4_gram67_run8.bind (run row36647Orientation.signs 8 0x827387428273874282738742827387423270749240517021)) = box36647_4_gram67_run16 := by decide +kernel

private def box36647_4_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram67_run16.bind (run row36647Orientation.signs 4 0x8273874282738742))).map Grid.toRows)
private def box36647_4_gram67_run24 : Option (Grid 11) := box36647_4_gram67_run24Rows.map Grid.ofRows
private theorem box36647_4_gram67_run24_eq : (box36647_4_gram67_run16.bind (run row36647Orientation.signs 4 0x8273874282738742)) = box36647_4_gram67_run24 := by decide +kernel

private theorem box36647_4_gram67_run : box36647_4_gram66_left.bind (run row36647Orientation.signs 28 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961854181a6749542659564915461544251) = box36647_4_gram67_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961854181a6749542659564915461544251 box36647_4_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961 box36647_4_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x827387428273874282738742827387423270749240517021 box36647_4_gram67_run16_eq (box36647_4_gram67_run24_eq)))

private def box36647_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram67_run24 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram67_left : Option (Grid 11) := box36647_4_gram67_leftRows.map Grid.ofRows
private theorem box36647_4_gram67_left_eq : splitChild? row36647Orientation.signs box36647_4_gram67_run24 0 0 4 6 (-183551131428282) false = box36647_4_gram67_left := by decide +kernel

private def box36647_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram67_run24 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram67_right : Option (Grid 11) := box36647_4_gram67_rightRows.map Grid.ofRows
private theorem box36647_4_gram67_right_eq : splitChild? row36647Orientation.signs box36647_4_gram67_run24 0 0 4 6 (-183551131428282) true = box36647_4_gram67_right := by decide +kernel

private def box36647_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram67_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210708387428041702182a681a621658694615482738742))).map Grid.toRows)
private def box36647_4_gram68_run0 : Option (Grid 11) := box36647_4_gram68_run0Rows.map Grid.ofRows
private theorem box36647_4_gram68_run0_eq : (box36647_4_gram67_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210708387428041702182a681a621658694615482738742)) = box36647_4_gram68_run0 := by decide +kernel

private def box36647_4_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram68_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210708387428041))).map Grid.toRows)
private def box36647_4_gram68_run8 : Option (Grid 11) := box36647_4_gram68_run8Rows.map Grid.ofRows
private theorem box36647_4_gram68_run8_eq : (box36647_4_gram68_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210708387428041)) = box36647_4_gram68_run8 := by decide +kernel

private def box36647_4_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram68_run8.bind (run row36647Orientation.signs 1 0x2071))).map Grid.toRows)
private def box36647_4_gram68_run16 : Option (Grid 11) := box36647_4_gram68_run16Rows.map Grid.ofRows
private theorem box36647_4_gram68_run16_eq : (box36647_4_gram68_run8.bind (run row36647Orientation.signs 1 0x2071)) = box36647_4_gram68_run16 := by decide +kernel

private theorem box36647_4_gram68_run : box36647_4_gram67_left.bind (run row36647Orientation.signs 17 0x207172517021217071207210708387428041702182a681a621658694615482738742) = box36647_4_gram68_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x207172517021217071207210708387428041702182a681a621658694615482738742 box36647_4_gram68_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x207172517021217071207210708387428041 box36647_4_gram68_run8_eq (box36647_4_gram68_run16_eq))

def box36647_4_gram68 : Tree 11 := .close 17 0x207172517021217071207210708387428041702182a681a621658694615482738742
private theorem box36647_4_gram68_checked : box36647_4_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram68_run (by decide +kernel)

private def box36647_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram67_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_4_gram69_run0 : Option (Grid 11) := box36647_4_gram69_run0Rows.map Grid.ofRows
private theorem box36647_4_gram69_run0_eq : (box36647_4_gram67_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_4_gram69_run0 := by decide +kernel

private theorem box36647_4_gram69_run : box36647_4_gram67_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_4_gram69_run0 :=
  box36647_4_gram69_run0_eq

def box36647_4_gram69 : Tree 11 := .close 1 0x6541
private theorem box36647_4_gram69_checked : box36647_4_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram69_run (by decide +kernel)

def box36647_4_gram67 : Tree 11 := .split 28 0x827387428273874282738742827387423270749240517021725471547492502192a682542154a961854181a6749542659564915461544251 4 6 (-183551131428282) box36647_4_gram68 box36647_4_gram69
private theorem box36647_4_gram67_checked : box36647_4_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram67_run box36647_4_gram67_left_eq box36647_4_gram67_right_eq box36647_4_gram68_checked box36647_4_gram69_checked

private def box36647_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram66_right.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961854181a6749542659564915461544251))).map Grid.toRows)
private def box36647_4_gram70_run0 : Option (Grid 11) := box36647_4_gram70_run0Rows.map Grid.ofRows
private theorem box36647_4_gram70_run0_eq : (box36647_4_gram66_right.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961854181a6749542659564915461544251)) = box36647_4_gram70_run0 := by decide +kernel

private def box36647_4_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run0.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961))).map Grid.toRows)
private def box36647_4_gram70_run8 : Option (Grid 11) := box36647_4_gram70_run8Rows.map Grid.ofRows
private theorem box36647_4_gram70_run8_eq : (box36647_4_gram70_run0.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961)) = box36647_4_gram70_run8 := by decide +kernel

private def box36647_4_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run8.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a265))).map Grid.toRows)
private def box36647_4_gram70_run16 : Option (Grid 11) := box36647_4_gram70_run16Rows.map Grid.ofRows
private theorem box36647_4_gram70_run16_eq : (box36647_4_gram70_run8.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a265)) = box36647_4_gram70_run16 := by decide +kernel

private def box36647_4_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run16.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a452))).map Grid.toRows)
private def box36647_4_gram70_run24 : Option (Grid 11) := box36647_4_gram70_run24Rows.map Grid.ofRows
private theorem box36647_4_gram70_run24_eq : (box36647_4_gram70_run16.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a452)) = box36647_4_gram70_run24 := by decide +kernel

private def box36647_4_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run24.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451))).map Grid.toRows)
private def box36647_4_gram70_run32 : Option (Grid 11) := box36647_4_gram70_run32Rows.map Grid.ofRows
private theorem box36647_4_gram70_run32_eq : (box36647_4_gram70_run24.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451)) = box36647_4_gram70_run32 := by decide +kernel

private def box36647_4_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run32.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a08498648073))).map Grid.toRows)
private def box36647_4_gram70_run40 : Option (Grid 11) := box36647_4_gram70_run40Rows.map Grid.ofRows
private theorem box36647_4_gram70_run40_eq : (box36647_4_gram70_run32.bind (run row36647Orientation.signs 8 0x804181a940a88073a0628742704260a1a475a4654265a08498648073)) = box36647_4_gram70_run40 := by decide +kernel

private def box36647_4_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram70_run40.bind (run row36647Orientation.signs 6 0x804181a940a88073a0628742))).map Grid.toRows)
private def box36647_4_gram70_run48 : Option (Grid 11) := box36647_4_gram70_run48Rows.map Grid.ofRows
private theorem box36647_4_gram70_run48_eq : (box36647_4_gram70_run40.bind (run row36647Orientation.signs 6 0x804181a940a88073a0628742)) = box36647_4_gram70_run48 := by decide +kernel

private theorem box36647_4_gram70_run : box36647_4_gram66_right.bind (run row36647Orientation.signs 54 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961854181a6749542659564915461544251) = box36647_4_gram70_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961854181a6749542659564915461544251 box36647_4_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961 box36647_4_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a265 box36647_4_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a452 box36647_4_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451 box36647_4_gram70_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x804181a940a88073a0628742704260a1a475a4654265a08498648073 box36647_4_gram70_run40_eq (box36647_4_gram70_run48_eq))))))

def box36647_4_gram70 : Tree 11 := .close 54 0x804181a940a88073a0628742704260a1a475a4654265a084986480737492a0526052874265427042a7916451405192a6a465a265715461547492a45265425042a96164514051502192a6a2654265a16521658254615461526542a961854181a6749542659564915461544251
private theorem box36647_4_gram70_checked : box36647_4_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram70_run (by decide +kernel)

def box36647_4_gram66 : Tree 11 := .split 5 0xa96482a642a6a4968694 4 5 (81023708771912) box36647_4_gram67 box36647_4_gram70
private theorem box36647_4_gram66_checked : box36647_4_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram66_run box36647_4_gram66_left_eq box36647_4_gram66_right_eq box36647_4_gram67_checked box36647_4_gram70_checked

private def box36647_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram65_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_4_gram71_run0 : Option (Grid 11) := box36647_4_gram71_run0Rows.map Grid.ofRows
private theorem box36647_4_gram71_run0_eq : (box36647_4_gram65_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_4_gram71_run0 := by decide +kernel

private theorem box36647_4_gram71_run : box36647_4_gram65_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_4_gram71_run0 :=
  box36647_4_gram71_run0_eq

def box36647_4_gram71 : Tree 11 := .close 2 0x65416154
private theorem box36647_4_gram71_checked : box36647_4_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram71_run (by decide +kernel)

def box36647_4_gram65 : Tree 11 := .split 8 0x615221a6615221a661949154a2659564 4 6 (-170735203596236) box36647_4_gram66 box36647_4_gram71
private theorem box36647_4_gram65_checked : box36647_4_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram65_run box36647_4_gram65_left_eq box36647_4_gram65_right_eq box36647_4_gram66_checked box36647_4_gram71_checked

private def box36647_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram64_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_4_gram72_run0 : Option (Grid 11) := box36647_4_gram72_run0Rows.map Grid.ofRows
private theorem box36647_4_gram72_run0_eq : (box36647_4_gram64_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_4_gram72_run0 := by decide +kernel

private theorem box36647_4_gram72_run : box36647_4_gram64_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_4_gram72_run0 :=
  box36647_4_gram72_run0_eq

private def box36647_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram72_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram72_left : Option (Grid 11) := box36647_4_gram72_leftRows.map Grid.ofRows
private theorem box36647_4_gram72_left_eq : splitChild? row36647Orientation.signs box36647_4_gram72_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram72_left := by decide +kernel

private def box36647_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram72_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram72_right : Option (Grid 11) := box36647_4_gram72_rightRows.map Grid.ofRows
private theorem box36647_4_gram72_right_eq : splitChild? row36647Orientation.signs box36647_4_gram72_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram72_right := by decide +kernel

private def box36647_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram72_left.bind (run row36647Orientation.signs 8 0x42a6a452425142a621a6a46561949154a4969564))).map Grid.toRows)
private def box36647_4_gram73_run0 : Option (Grid 11) := box36647_4_gram73_run0Rows.map Grid.ofRows
private theorem box36647_4_gram73_run0_eq : (box36647_4_gram72_left.bind (run row36647Orientation.signs 8 0x42a6a452425142a621a6a46561949154a4969564)) = box36647_4_gram73_run0 := by decide +kernel

private def box36647_4_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram73_run0.bind (run row36647Orientation.signs 2 0x42a6a452))).map Grid.toRows)
private def box36647_4_gram73_run8 : Option (Grid 11) := box36647_4_gram73_run8Rows.map Grid.ofRows
private theorem box36647_4_gram73_run8_eq : (box36647_4_gram73_run0.bind (run row36647Orientation.signs 2 0x42a6a452)) = box36647_4_gram73_run8 := by decide +kernel

private theorem box36647_4_gram73_run : box36647_4_gram72_left.bind (run row36647Orientation.signs 10 0x42a6a452425142a621a6a46561949154a4969564) = box36647_4_gram73_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x42a6a452425142a621a6a46561949154a4969564 box36647_4_gram73_run0_eq (box36647_4_gram73_run8_eq)

private def box36647_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram73_run8 0 0 4 5 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram73_left : Option (Grid 11) := box36647_4_gram73_leftRows.map Grid.ofRows
private theorem box36647_4_gram73_left_eq : splitChild? row36647Orientation.signs box36647_4_gram73_run8 0 0 4 5 (81023708771912) false = box36647_4_gram73_left := by decide +kernel

private def box36647_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram73_run8 0 0 4 5 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram73_right : Option (Grid 11) := box36647_4_gram73_rightRows.map Grid.ofRows
private theorem box36647_4_gram73_right_eq : splitChild? row36647Orientation.signs box36647_4_gram73_run8 0 0 4 5 (81023708771912) true = box36647_4_gram73_right := by decide +kernel

private def box36647_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram73_left.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_4_gram74_run0 : Option (Grid 11) := box36647_4_gram74_run0Rows.map Grid.ofRows
private theorem box36647_4_gram74_run0_eq : (box36647_4_gram73_left.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_4_gram74_run0 := by decide +kernel

private theorem box36647_4_gram74_run : box36647_4_gram73_left.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_4_gram74_run0 :=
  box36647_4_gram74_run0_eq

def box36647_4_gram74 : Tree 11 := .close 3 0x546265424251
private theorem box36647_4_gram74_checked : box36647_4_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram74_run (by decide +kernel)

private def box36647_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram73_right.bind (run row36647Orientation.signs 8 0x542142a621a6a465a265a16561546452615265424251))).map Grid.toRows)
private def box36647_4_gram75_run0 : Option (Grid 11) := box36647_4_gram75_run0Rows.map Grid.ofRows
private theorem box36647_4_gram75_run0_eq : (box36647_4_gram73_right.bind (run row36647Orientation.signs 8 0x542142a621a6a465a265a16561546452615265424251)) = box36647_4_gram75_run0 := by decide +kernel

private def box36647_4_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram75_run0.bind (run row36647Orientation.signs 3 0x542142a621a6))).map Grid.toRows)
private def box36647_4_gram75_run8 : Option (Grid 11) := box36647_4_gram75_run8Rows.map Grid.ofRows
private theorem box36647_4_gram75_run8_eq : (box36647_4_gram75_run0.bind (run row36647Orientation.signs 3 0x542142a621a6)) = box36647_4_gram75_run8 := by decide +kernel

private theorem box36647_4_gram75_run : box36647_4_gram73_right.bind (run row36647Orientation.signs 11 0x542142a621a6a465a265a16561546452615265424251) = box36647_4_gram75_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x542142a621a6a465a265a16561546452615265424251 box36647_4_gram75_run0_eq (box36647_4_gram75_run8_eq)

def box36647_4_gram75 : Tree 11 := .close 11 0x542142a621a6a465a265a16561546452615265424251
private theorem box36647_4_gram75_checked : box36647_4_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram73_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram75_run (by decide +kernel)

def box36647_4_gram73 : Tree 11 := .split 10 0x42a6a452425142a621a6a46561949154a4969564 4 5 (81023708771912) box36647_4_gram74 box36647_4_gram75
private theorem box36647_4_gram73_checked : box36647_4_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram73_run box36647_4_gram73_left_eq box36647_4_gram73_right_eq box36647_4_gram74_checked box36647_4_gram75_checked

private def box36647_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram72_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a6a4656194))).map Grid.toRows)
private def box36647_4_gram76_run0 : Option (Grid 11) := box36647_4_gram76_run0Rows.map Grid.ofRows
private theorem box36647_4_gram76_run0_eq : (box36647_4_gram72_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a6a4656194)) = box36647_4_gram76_run0 := by decide +kernel

private theorem box36647_4_gram76_run : box36647_4_gram72_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a6a4656194) = box36647_4_gram76_run0 :=
  box36647_4_gram76_run0_eq

def box36647_4_gram76 : Tree 11 := .close 7 0x54626542425142a621a6a4656194
private theorem box36647_4_gram76_checked : box36647_4_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram76_run (by decide +kernel)

def box36647_4_gram72 : Tree 11 := .split 1 0xa265 4 6 (-170735203596236) box36647_4_gram73 box36647_4_gram76
private theorem box36647_4_gram72_checked : box36647_4_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram72_run box36647_4_gram72_left_eq box36647_4_gram72_right_eq box36647_4_gram73_checked box36647_4_gram76_checked

def box36647_4_gram64 : Tree 11 := .split 2 0x91549564 5 6 (68207780939866) box36647_4_gram65 box36647_4_gram72
private theorem box36647_4_gram64_checked : box36647_4_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram64_run box36647_4_gram64_left_eq box36647_4_gram64_right_eq box36647_4_gram65_checked box36647_4_gram72_checked

def box36647_4_gram50 : Tree 11 := .split 0 0x0 4 5 (68207780939866) box36647_4_gram51 box36647_4_gram64
private theorem box36647_4_gram50_checked : box36647_4_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram50_run box36647_4_gram50_left_eq box36647_4_gram50_right_eq box36647_4_gram51_checked box36647_4_gram64_checked

def box36647_4_gram44 : Tree 11 := .split 2 0xa4968694 5 6 (42575925275774) box36647_4_gram45 box36647_4_gram50
private theorem box36647_4_gram44_checked : box36647_4_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram44_run box36647_4_gram44_left_eq box36647_4_gram44_right_eq box36647_4_gram45_checked box36647_4_gram50_checked

private def box36647_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram43_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_4_gram77_run0 : Option (Grid 11) := box36647_4_gram77_run0Rows.map Grid.ofRows
private theorem box36647_4_gram77_run0_eq : (box36647_4_gram43_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_4_gram77_run0 := by decide +kernel

private theorem box36647_4_gram77_run : box36647_4_gram43_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_4_gram77_run0 :=
  box36647_4_gram77_run0_eq

private def box36647_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram77_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram77_left : Option (Grid 11) := box36647_4_gram77_leftRows.map Grid.ofRows
private theorem box36647_4_gram77_left_eq : splitChild? row36647Orientation.signs box36647_4_gram77_run0 0 0 5 6 (42575925275774) false = box36647_4_gram77_left := by decide +kernel

private def box36647_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram77_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram77_right : Option (Grid 11) := box36647_4_gram77_rightRows.map Grid.ofRows
private theorem box36647_4_gram77_right_eq : splitChild? row36647Orientation.signs box36647_4_gram77_run0 0 0 5 6 (42575925275774) true = box36647_4_gram77_right := by decide +kernel

private def box36647_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram77_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564))).map Grid.toRows)
private def box36647_4_gram78_run0 : Option (Grid 11) := box36647_4_gram78_run0Rows.map Grid.ofRows
private theorem box36647_4_gram78_run0_eq : (box36647_4_gram77_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564)) = box36647_4_gram78_run0 := by decide +kernel

private theorem box36647_4_gram78_run : box36647_4_gram77_left.bind (run row36647Orientation.signs 7 0x65416194915465a261a5a2659564) = box36647_4_gram78_run0 :=
  box36647_4_gram78_run0_eq

def box36647_4_gram78 : Tree 11 := .close 7 0x65416194915465a261a5a2659564
private theorem box36647_4_gram78_checked : box36647_4_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram78_run (by decide +kernel)

private theorem box36647_4_gram79_run : box36647_4_gram77_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram77_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram77_right

private def box36647_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram77_right 0 0 4 5 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram79_left : Option (Grid 11) := box36647_4_gram79_leftRows.map Grid.ofRows
private theorem box36647_4_gram79_left_eq : splitChild? row36647Orientation.signs box36647_4_gram77_right 0 0 4 5 (68207780939866) false = box36647_4_gram79_left := by decide +kernel

private def box36647_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram77_right 0 0 4 5 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram79_right : Option (Grid 11) := box36647_4_gram79_rightRows.map Grid.ofRows
private theorem box36647_4_gram79_right_eq : splitChild? row36647Orientation.signs box36647_4_gram77_right 0 0 4 5 (68207780939866) true = box36647_4_gram79_right := by decide +kernel

private def box36647_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram79_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_4_gram80_run0 : Option (Grid 11) := box36647_4_gram80_run0Rows.map Grid.ofRows
private theorem box36647_4_gram80_run0_eq : (box36647_4_gram79_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_4_gram80_run0 := by decide +kernel

private theorem box36647_4_gram80_run : box36647_4_gram79_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_4_gram80_run0 :=
  box36647_4_gram80_run0_eq

def box36647_4_gram80 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_4_gram80_checked : box36647_4_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram80_run (by decide +kernel)

private def box36647_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram79_right.bind (run row36647Orientation.signs 6 0x54626542425121a661949154))).map Grid.toRows)
private def box36647_4_gram81_run0 : Option (Grid 11) := box36647_4_gram81_run0Rows.map Grid.ofRows
private theorem box36647_4_gram81_run0_eq : (box36647_4_gram79_right.bind (run row36647Orientation.signs 6 0x54626542425121a661949154)) = box36647_4_gram81_run0 := by decide +kernel

private theorem box36647_4_gram81_run : box36647_4_gram79_right.bind (run row36647Orientation.signs 6 0x54626542425121a661949154) = box36647_4_gram81_run0 :=
  box36647_4_gram81_run0_eq

def box36647_4_gram81 : Tree 11 := .close 6 0x54626542425121a661949154
private theorem box36647_4_gram81_checked : box36647_4_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram81_run (by decide +kernel)

def box36647_4_gram79 : Tree 11 := .split 0 0x0 4 5 (68207780939866) box36647_4_gram80 box36647_4_gram81
private theorem box36647_4_gram79_checked : box36647_4_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram79_run box36647_4_gram79_left_eq box36647_4_gram79_right_eq box36647_4_gram80_checked box36647_4_gram81_checked

def box36647_4_gram77 : Tree 11 := .split 2 0x42a69564 5 6 (42575925275774) box36647_4_gram78 box36647_4_gram79
private theorem box36647_4_gram77_checked : box36647_4_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram77_run box36647_4_gram77_left_eq box36647_4_gram77_right_eq box36647_4_gram78_checked box36647_4_gram79_checked

def box36647_4_gram43 : Tree 11 := .split 0 0x0 4 6 (-145103347932144) box36647_4_gram44 box36647_4_gram77
theorem box36647_4_gram43_checked : box36647_4_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram43_run box36647_4_gram43_left_eq box36647_4_gram43_right_eq box36647_4_gram44_checked box36647_4_gram77_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
