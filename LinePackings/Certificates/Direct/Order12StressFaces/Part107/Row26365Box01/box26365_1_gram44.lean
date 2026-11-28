module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.Bounds

/-! # Gram checks for row 26365 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_1_gram44_run : box26365_1_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram0_right

private def box26365_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram0_right 0 0 2 4 (-111230461202243) false).map Grid.toRows)
private def box26365_1_gram44_left : Option (Grid 12) := box26365_1_gram44_leftRows.map Grid.ofRows
private theorem box26365_1_gram44_left_eq : splitChild? row26365Orientation.signs box26365_1_gram0_right 0 0 2 4 (-111230461202243) false = box26365_1_gram44_left := by decide +kernel

private def box26365_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram0_right 0 0 2 4 (-111230461202243) true).map Grid.toRows)
private def box26365_1_gram44_right : Option (Grid 12) := box26365_1_gram44_rightRows.map Grid.ofRows
private theorem box26365_1_gram44_right_eq : splitChild? row26365Orientation.signs box26365_1_gram0_right 0 0 2 4 (-111230461202243) true = box26365_1_gram44_right := by decide +kernel

private def box26365_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram44_left.bind (run row26365Orientation.signs 23 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a8219240a165904190429132423132402140))).map Grid.toRows)
private def box26365_1_gram45_run0 : Option (Grid 12) := box26365_1_gram45_run0Rows.map Grid.ofRows
private theorem box26365_1_gram45_run0_eq : (box26365_1_gram44_left.bind (run row26365Orientation.signs 23 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a8219240a165904190429132423132402140)) = box26365_1_gram45_run0 := by decide +kernel

private theorem box26365_1_gram45_run : box26365_1_gram44_left.bind (run row26365Orientation.signs 23 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a8219240a165904190429132423132402140) = box26365_1_gram45_run0 :=
  box26365_1_gram45_run0_eq

private def box26365_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram45_run0 0 0 2 9 (-67310767219174) false).map Grid.toRows)
private def box26365_1_gram45_left : Option (Grid 12) := box26365_1_gram45_leftRows.map Grid.ofRows
private theorem box26365_1_gram45_left_eq : splitChild? row26365Orientation.signs box26365_1_gram45_run0 0 0 2 9 (-67310767219174) false = box26365_1_gram45_left := by decide +kernel

private def box26365_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram45_run0 0 0 2 9 (-67310767219174) true).map Grid.toRows)
private def box26365_1_gram45_right : Option (Grid 12) := box26365_1_gram45_rightRows.map Grid.ofRows
private theorem box26365_1_gram45_right_eq : splitChild? row26365Orientation.signs box26365_1_gram45_run0 0 0 2 9 (-67310767219174) true = box26365_1_gram45_right := by decide +kernel

private def box26365_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram45_left.bind (run row26365Orientation.signs 32 0xa195a96296429132a251423196403210a18621a55293609296428132a2514231a8213210a18621a5a165529365a1a251a821321021a5a251a186a821a251a1865293a8213290))).map Grid.toRows)
private def box26365_1_gram46_run0 : Option (Grid 12) := box26365_1_gram46_run0Rows.map Grid.ofRows
private theorem box26365_1_gram46_run0_eq : (box26365_1_gram45_left.bind (run row26365Orientation.signs 32 0xa195a96296429132a251423196403210a18621a55293609296428132a2514231a8213210a18621a5a165529365a1a251a821321021a5a251a186a821a251a1865293a8213290)) = box26365_1_gram46_run0 := by decide +kernel

private def box26365_1_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram46_run0.bind (run row26365Orientation.signs 3 0xa195a9629642))).map Grid.toRows)
private def box26365_1_gram46_run32 : Option (Grid 12) := box26365_1_gram46_run32Rows.map Grid.ofRows
private theorem box26365_1_gram46_run32_eq : (box26365_1_gram46_run0.bind (run row26365Orientation.signs 3 0xa195a9629642)) = box26365_1_gram46_run32 := by decide +kernel

private theorem box26365_1_gram46_run : box26365_1_gram45_left.bind (run row26365Orientation.signs 35 0xa195a96296429132a251423196403210a18621a55293609296428132a2514231a8213210a18621a5a165529365a1a251a821321021a5a251a186a821a251a1865293a8213290) = box26365_1_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa195a96296429132a251423196403210a18621a55293609296428132a2514231a8213210a18621a5a165529365a1a251a821321021a5a251a186a821a251a1865293a8213290 box26365_1_gram46_run0_eq (box26365_1_gram46_run32_eq)

def box26365_1_gram46 : Tree 12 := .close 35 0xa195a96296429132a251423196403210a18621a55293609296428132a2514231a8213210a18621a5a165529365a1a251a821321021a5a251a186a821a251a1865293a8213290
private theorem box26365_1_gram46_checked : box26365_1_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram46_run (by decide +kernel)

private def box26365_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram45_right.bind (run row26365Orientation.signs 22 0x21a5a2935293a3629342a95142903290934063409140a386a186a165639260929642904265a1a82142903290))).map Grid.toRows)
private def box26365_1_gram47_run0 : Option (Grid 12) := box26365_1_gram47_run0Rows.map Grid.ofRows
private theorem box26365_1_gram47_run0_eq : (box26365_1_gram45_right.bind (run row26365Orientation.signs 22 0x21a5a2935293a3629342a95142903290934063409140a386a186a165639260929642904265a1a82142903290)) = box26365_1_gram47_run0 := by decide +kernel

private theorem box26365_1_gram47_run : box26365_1_gram45_right.bind (run row26365Orientation.signs 22 0x21a5a2935293a3629342a95142903290934063409140a386a186a165639260929642904265a1a82142903290) = box26365_1_gram47_run0 :=
  box26365_1_gram47_run0_eq

def box26365_1_gram47 : Tree 12 := .close 22 0x21a5a2935293a3629342a95142903290934063409140a386a186a165639260929642904265a1a82142903290
private theorem box26365_1_gram47_checked : box26365_1_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram47_run (by decide +kernel)

def box26365_1_gram45 : Tree 12 := .split 23 0xa16565a1a261a186a821a16565a1a261a186a821a16565a1a261a186a8219240a165904190429132423132402140 2 9 (-67310767219174) box26365_1_gram46 box26365_1_gram47
private theorem box26365_1_gram45_checked : box26365_1_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram45_run box26365_1_gram45_left_eq box26365_1_gram45_right_eq box26365_1_gram46_checked box26365_1_gram47_checked

private def box26365_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram44_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462))).map Grid.toRows)
private def box26365_1_gram48_run0 : Option (Grid 12) := box26365_1_gram48_run0Rows.map Grid.ofRows
private theorem box26365_1_gram48_run0_eq : (box26365_1_gram44_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462)) = box26365_1_gram48_run0 := by decide +kernel

private theorem box26365_1_gram48_run : box26365_1_gram44_right.bind (run row26365Orientation.signs 6 0xa186a165a842328080438462) = box26365_1_gram48_run0 :=
  box26365_1_gram48_run0_eq

private def box26365_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram48_run0 0 0 2 9 (-62142239410325) false).map Grid.toRows)
private def box26365_1_gram48_left : Option (Grid 12) := box26365_1_gram48_leftRows.map Grid.ofRows
private theorem box26365_1_gram48_left_eq : splitChild? row26365Orientation.signs box26365_1_gram48_run0 0 0 2 9 (-62142239410325) false = box26365_1_gram48_left := by decide +kernel

private def box26365_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram48_run0 0 0 2 9 (-62142239410325) true).map Grid.toRows)
private def box26365_1_gram48_right : Option (Grid 12) := box26365_1_gram48_rightRows.map Grid.ofRows
private theorem box26365_1_gram48_right_eq : splitChild? row26365Orientation.signs box26365_1_gram48_run0 0 0 2 9 (-62142239410325) true = box26365_1_gram48_right := by decide +kernel

private theorem box26365_1_gram49_run : box26365_1_gram48_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram48_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram48_left

private def box26365_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram48_left 0 0 2 4 (-65357015975149) false).map Grid.toRows)
private def box26365_1_gram49_left : Option (Grid 12) := box26365_1_gram49_leftRows.map Grid.ofRows
private theorem box26365_1_gram49_left_eq : splitChild? row26365Orientation.signs box26365_1_gram48_left 0 0 2 4 (-65357015975149) false = box26365_1_gram49_left := by decide +kernel

private def box26365_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram48_left 0 0 2 4 (-65357015975149) true).map Grid.toRows)
private def box26365_1_gram49_right : Option (Grid 12) := box26365_1_gram49_rightRows.map Grid.ofRows
private theorem box26365_1_gram49_right_eq : splitChild? row26365Orientation.signs box26365_1_gram48_left 0 0 2 4 (-65357015975149) true = box26365_1_gram49_right := by decide +kernel

private def box26365_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram49_left.bind (run row26365Orientation.signs 10 0xa16565a121609640a18660928462a84296429042))).map Grid.toRows)
private def box26365_1_gram50_run0 : Option (Grid 12) := box26365_1_gram50_run0Rows.map Grid.ofRows
private theorem box26365_1_gram50_run0_eq : (box26365_1_gram49_left.bind (run row26365Orientation.signs 10 0xa16565a121609640a18660928462a84296429042)) = box26365_1_gram50_run0 := by decide +kernel

private theorem box26365_1_gram50_run : box26365_1_gram49_left.bind (run row26365Orientation.signs 10 0xa16565a121609640a18660928462a84296429042) = box26365_1_gram50_run0 :=
  box26365_1_gram50_run0_eq

private def box26365_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram50_run0 0 0 2 9 (-85872992000668) false).map Grid.toRows)
private def box26365_1_gram50_left : Option (Grid 12) := box26365_1_gram50_leftRows.map Grid.ofRows
private theorem box26365_1_gram50_left_eq : splitChild? row26365Orientation.signs box26365_1_gram50_run0 0 0 2 9 (-85872992000668) false = box26365_1_gram50_left := by decide +kernel

private def box26365_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram50_run0 0 0 2 9 (-85872992000668) true).map Grid.toRows)
private def box26365_1_gram50_right : Option (Grid 12) := box26365_1_gram50_rightRows.map Grid.ofRows
private theorem box26365_1_gram50_right_eq : splitChild? row26365Orientation.signs box26365_1_gram50_run0 0 0 2 9 (-85872992000668) true = box26365_1_gram50_right := by decide +kernel

private def box26365_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram50_left.bind (run row26365Orientation.signs 9 0x209770929072709670647692749260929042))).map Grid.toRows)
private def box26365_1_gram51_run0 : Option (Grid 12) := box26365_1_gram51_run0Rows.map Grid.ofRows
private theorem box26365_1_gram51_run0_eq : (box26365_1_gram50_left.bind (run row26365Orientation.signs 9 0x209770929072709670647692749260929042)) = box26365_1_gram51_run0 := by decide +kernel

private theorem box26365_1_gram51_run : box26365_1_gram50_left.bind (run row26365Orientation.signs 9 0x209770929072709670647692749260929042) = box26365_1_gram51_run0 :=
  box26365_1_gram51_run0_eq

def box26365_1_gram51 : Tree 12 := .close 9 0x209770929072709670647692749260929042
private theorem box26365_1_gram51_checked : box26365_1_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram51_run (by decide +kernel)

private def box26365_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram50_right.bind (run row26365Orientation.signs 31 0x953252a1a25153213290934021402130a186a1655293814321439072a842843265a132406140321021947094706476927492609290629642904291323290))).map Grid.toRows)
private def box26365_1_gram52_run0 : Option (Grid 12) := box26365_1_gram52_run0Rows.map Grid.ofRows
private theorem box26365_1_gram52_run0_eq : (box26365_1_gram50_right.bind (run row26365Orientation.signs 31 0x953252a1a25153213290934021402130a186a1655293814321439072a842843265a132406140321021947094706476927492609290629642904291323290)) = box26365_1_gram52_run0 := by decide +kernel

private theorem box26365_1_gram52_run : box26365_1_gram50_right.bind (run row26365Orientation.signs 31 0x953252a1a25153213290934021402130a186a1655293814321439072a842843265a132406140321021947094706476927492609290629642904291323290) = box26365_1_gram52_run0 :=
  box26365_1_gram52_run0_eq

def box26365_1_gram52 : Tree 12 := .close 31 0x953252a1a25153213290934021402130a186a1655293814321439072a842843265a132406140321021947094706476927492609290629642904291323290
private theorem box26365_1_gram52_checked : box26365_1_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram52_run (by decide +kernel)

def box26365_1_gram50 : Tree 12 := .split 10 0xa16565a121609640a18660928462a84296429042 2 9 (-85872992000668) box26365_1_gram51 box26365_1_gram52
private theorem box26365_1_gram50_checked : box26365_1_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram50_run box26365_1_gram50_left_eq box26365_1_gram50_right_eq box26365_1_gram51_checked box26365_1_gram52_checked

private def box26365_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram49_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_1_gram53_run0 : Option (Grid 12) := box26365_1_gram53_run0Rows.map Grid.ofRows
private theorem box26365_1_gram53_run0_eq : (box26365_1_gram49_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_1_gram53_run0 := by decide +kernel

private theorem box26365_1_gram53_run : box26365_1_gram49_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_1_gram53_run0 :=
  box26365_1_gram53_run0_eq

def box26365_1_gram53 : Tree 12 := .close 3 0x846284323240
private theorem box26365_1_gram53_checked : box26365_1_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram53_run (by decide +kernel)

def box26365_1_gram49 : Tree 12 := .split 0 0x0 2 4 (-65357015975149) box26365_1_gram50 box26365_1_gram53
private theorem box26365_1_gram49_checked : box26365_1_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram49_run box26365_1_gram49_left_eq box26365_1_gram49_right_eq box26365_1_gram50_checked box26365_1_gram53_checked

private def box26365_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram48_right.bind (run row26365Orientation.signs 32 0x52a3a2935293a953a32132402140213042103210a386a1862194a84284329132a2514231634032402130631032102194849260929682983291323290529398729062))).map Grid.toRows)
private def box26365_1_gram54_run0 : Option (Grid 12) := box26365_1_gram54_run0Rows.map Grid.ofRows
private theorem box26365_1_gram54_run0_eq : (box26365_1_gram48_right.bind (run row26365Orientation.signs 32 0x52a3a2935293a953a32132402140213042103210a386a1862194a84284329132a2514231634032402130631032102194849260929682983291323290529398729062)) = box26365_1_gram54_run0 := by decide +kernel

private def box26365_1_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram54_run0.bind (run row26365Orientation.signs 1 0x52a3))).map Grid.toRows)
private def box26365_1_gram54_run32 : Option (Grid 12) := box26365_1_gram54_run32Rows.map Grid.ofRows
private theorem box26365_1_gram54_run32_eq : (box26365_1_gram54_run0.bind (run row26365Orientation.signs 1 0x52a3)) = box26365_1_gram54_run32 := by decide +kernel

private theorem box26365_1_gram54_run : box26365_1_gram48_right.bind (run row26365Orientation.signs 33 0x52a3a2935293a953a32132402140213042103210a386a1862194a84284329132a2514231634032402130631032102194849260929682983291323290529398729062) = box26365_1_gram54_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0x52a3a2935293a953a32132402140213042103210a386a1862194a84284329132a2514231634032402130631032102194849260929682983291323290529398729062 box26365_1_gram54_run0_eq (box26365_1_gram54_run32_eq)

def box26365_1_gram54 : Tree 12 := .close 33 0x52a3a2935293a953a32132402140213042103210a386a1862194a84284329132a2514231634032402130631032102194849260929682983291323290529398729062
private theorem box26365_1_gram54_checked : box26365_1_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram54_run (by decide +kernel)

def box26365_1_gram48 : Tree 12 := .split 6 0xa186a165a842328080438462 2 9 (-62142239410325) box26365_1_gram49 box26365_1_gram54
private theorem box26365_1_gram48_checked : box26365_1_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram48_run box26365_1_gram48_left_eq box26365_1_gram48_right_eq box26365_1_gram49_checked box26365_1_gram54_checked

def box26365_1_gram44 : Tree 12 := .split 0 0x0 2 4 (-111230461202243) box26365_1_gram45 box26365_1_gram48
theorem box26365_1_gram44_checked : box26365_1_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram44_run box26365_1_gram44_left_eq box26365_1_gram44_right_eq box26365_1_gram45_checked box26365_1_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
