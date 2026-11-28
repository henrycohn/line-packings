module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1710_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_20_gram1776_run0 : Option (Grid 12) := box27686_20_gram1776_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1776_run0_eq : (box27686_20_gram1710_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_20_gram1776_run0 := by decide +kernel

private theorem box27686_20_gram1776_run : box27686_20_gram1710_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_20_gram1776_run0 :=
  box27686_20_gram1776_run0_eq

private def box27686_20_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1776_run0 0 0 1 7 (-83330993421929) false).map Grid.toRows)
private def box27686_20_gram1776_left : Option (Grid 12) := box27686_20_gram1776_leftRows.map Grid.ofRows
private theorem box27686_20_gram1776_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1776_run0 0 0 1 7 (-83330993421929) false = box27686_20_gram1776_left := by decide +kernel

private def box27686_20_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1776_run0 0 0 1 7 (-83330993421929) true).map Grid.toRows)
private def box27686_20_gram1776_right : Option (Grid 12) := box27686_20_gram1776_rightRows.map Grid.ofRows
private theorem box27686_20_gram1776_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1776_run0 0 0 1 7 (-83330993421929) true = box27686_20_gram1776_right := by decide +kernel

private def box27686_20_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1776_left.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_20_gram1777_run0 : Option (Grid 12) := box27686_20_gram1777_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1777_run0_eq : (box27686_20_gram1776_left.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_20_gram1777_run0 := by decide +kernel

private theorem box27686_20_gram1777_run : box27686_20_gram1776_left.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_20_gram1777_run0 :=
  box27686_20_gram1777_run0_eq

def box27686_20_gram1777 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_20_gram1777_checked : box27686_20_gram1777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1776_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1777_run (by decide +kernel)

private theorem box27686_20_gram1778_run : box27686_20_gram1776_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1776_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1776_right

private def box27686_20_gram1778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1776_right 0 0 3 7 (160147013345163) false).map Grid.toRows)
private def box27686_20_gram1778_left : Option (Grid 12) := box27686_20_gram1778_leftRows.map Grid.ofRows
private theorem box27686_20_gram1778_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1776_right 0 0 3 7 (160147013345163) false = box27686_20_gram1778_left := by decide +kernel

private def box27686_20_gram1778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1776_right 0 0 3 7 (160147013345163) true).map Grid.toRows)
private def box27686_20_gram1778_right : Option (Grid 12) := box27686_20_gram1778_rightRows.map Grid.ofRows
private theorem box27686_20_gram1778_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1776_right 0 0 3 7 (160147013345163) true = box27686_20_gram1778_right := by decide +kernel

private def box27686_20_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1778_left.bind (run row27686Orientation.signs 3 0x3210213032a7))).map Grid.toRows)
private def box27686_20_gram1779_run0 : Option (Grid 12) := box27686_20_gram1779_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1779_run0_eq : (box27686_20_gram1778_left.bind (run row27686Orientation.signs 3 0x3210213032a7)) = box27686_20_gram1779_run0 := by decide +kernel

private theorem box27686_20_gram1779_run : box27686_20_gram1778_left.bind (run row27686Orientation.signs 3 0x3210213032a7) = box27686_20_gram1779_run0 :=
  box27686_20_gram1779_run0_eq

private def box27686_20_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1779_run0 0 0 1 10 (161851649837042) false).map Grid.toRows)
private def box27686_20_gram1779_left : Option (Grid 12) := box27686_20_gram1779_leftRows.map Grid.ofRows
private theorem box27686_20_gram1779_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1779_run0 0 0 1 10 (161851649837042) false = box27686_20_gram1779_left := by decide +kernel

private def box27686_20_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1779_run0 0 0 1 10 (161851649837042) true).map Grid.toRows)
private def box27686_20_gram1779_right : Option (Grid 12) := box27686_20_gram1779_rightRows.map Grid.ofRows
private theorem box27686_20_gram1779_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1779_run0 0 0 1 10 (161851649837042) true = box27686_20_gram1779_right := by decide +kernel

private def box27686_20_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1779_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_20_gram1780_run0 : Option (Grid 12) := box27686_20_gram1780_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1780_run0_eq : (box27686_20_gram1779_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_20_gram1780_run0 := by decide +kernel

private theorem box27686_20_gram1780_run : box27686_20_gram1779_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_20_gram1780_run0 :=
  box27686_20_gram1780_run0_eq

private def box27686_20_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1780_run0 0 0 1 7 (-53868356143090) false).map Grid.toRows)
private def box27686_20_gram1780_left : Option (Grid 12) := box27686_20_gram1780_leftRows.map Grid.ofRows
private theorem box27686_20_gram1780_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1780_run0 0 0 1 7 (-53868356143090) false = box27686_20_gram1780_left := by decide +kernel

private def box27686_20_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1780_run0 0 0 1 7 (-53868356143090) true).map Grid.toRows)
private def box27686_20_gram1780_right : Option (Grid 12) := box27686_20_gram1780_rightRows.map Grid.ofRows
private theorem box27686_20_gram1780_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1780_run0 0 0 1 7 (-53868356143090) true = box27686_20_gram1780_right := by decide +kernel

private def box27686_20_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1780_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_20_gram1781_run0 : Option (Grid 12) := box27686_20_gram1781_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1781_run0_eq : (box27686_20_gram1780_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_20_gram1781_run0 := by decide +kernel

private theorem box27686_20_gram1781_run : box27686_20_gram1780_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_20_gram1781_run0 :=
  box27686_20_gram1781_run0_eq

def box27686_20_gram1781 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_20_gram1781_checked : box27686_20_gram1781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1780_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1781_run (by decide +kernel)

private def box27686_20_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1780_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_20_gram1782_run0 : Option (Grid 12) := box27686_20_gram1782_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1782_run0_eq : (box27686_20_gram1780_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_20_gram1782_run0 := by decide +kernel

private theorem box27686_20_gram1782_run : box27686_20_gram1780_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_20_gram1782_run0 :=
  box27686_20_gram1782_run0_eq

private def box27686_20_gram1782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1782_run0 0 0 3 7 (136387039937091) false).map Grid.toRows)
private def box27686_20_gram1782_left : Option (Grid 12) := box27686_20_gram1782_leftRows.map Grid.ofRows
private theorem box27686_20_gram1782_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1782_run0 0 0 3 7 (136387039937091) false = box27686_20_gram1782_left := by decide +kernel

private def box27686_20_gram1782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1782_run0 0 0 3 7 (136387039937091) true).map Grid.toRows)
private def box27686_20_gram1782_right : Option (Grid 12) := box27686_20_gram1782_rightRows.map Grid.ofRows
private theorem box27686_20_gram1782_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1782_run0 0 0 3 7 (136387039937091) true = box27686_20_gram1782_right := by decide +kernel

private def box27686_20_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1782_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371))).map Grid.toRows)
private def box27686_20_gram1783_run0 : Option (Grid 12) := box27686_20_gram1783_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1783_run0_eq : (box27686_20_gram1782_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371)) = box27686_20_gram1783_run0 := by decide +kernel

private theorem box27686_20_gram1783_run : box27686_20_gram1782_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371) = box27686_20_gram1783_run0 :=
  box27686_20_gram1783_run0_eq

private def box27686_20_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1783_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram1783_left : Option (Grid 12) := box27686_20_gram1783_leftRows.map Grid.ofRows
private theorem box27686_20_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1783_run0 0 0 1 10 (138943994674910) false = box27686_20_gram1783_left := by decide +kernel

private def box27686_20_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1783_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram1783_right : Option (Grid 12) := box27686_20_gram1783_rightRows.map Grid.ofRows
private theorem box27686_20_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1783_run0 0 0 1 10 (138943994674910) true = box27686_20_gram1783_right := by decide +kernel

private theorem box27686_20_gram1784_run : box27686_20_gram1783_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1783_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1783_left

private def box27686_20_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1783_left 0 0 1 7 (-39137037503670) false).map Grid.toRows)
private def box27686_20_gram1784_left : Option (Grid 12) := box27686_20_gram1784_leftRows.map Grid.ofRows
private theorem box27686_20_gram1784_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1783_left 0 0 1 7 (-39137037503670) false = box27686_20_gram1784_left := by decide +kernel

private def box27686_20_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1783_left 0 0 1 7 (-39137037503670) true).map Grid.toRows)
private def box27686_20_gram1784_right : Option (Grid 12) := box27686_20_gram1784_rightRows.map Grid.ofRows
private theorem box27686_20_gram1784_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1783_left 0 0 1 7 (-39137037503670) true = box27686_20_gram1784_right := by decide +kernel

private def box27686_20_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1784_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731))).map Grid.toRows)
private def box27686_20_gram1785_run0 : Option (Grid 12) := box27686_20_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1785_run0_eq : (box27686_20_gram1784_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731)) = box27686_20_gram1785_run0 := by decide +kernel

private theorem box27686_20_gram1785_run : box27686_20_gram1784_left.bind (run row27686Orientation.signs 5 0x84a7504375a1a4718731) = box27686_20_gram1785_run0 :=
  box27686_20_gram1785_run0_eq

private def box27686_20_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1785_run0 0 0 3 7 (124507053233055) false).map Grid.toRows)
private def box27686_20_gram1785_left : Option (Grid 12) := box27686_20_gram1785_leftRows.map Grid.ofRows
private theorem box27686_20_gram1785_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1785_run0 0 0 3 7 (124507053233055) false = box27686_20_gram1785_left := by decide +kernel

private def box27686_20_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1785_run0 0 0 3 7 (124507053233055) true).map Grid.toRows)
private def box27686_20_gram1785_right : Option (Grid 12) := box27686_20_gram1785_rightRows.map Grid.ofRows
private theorem box27686_20_gram1785_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1785_run0 0 0 3 7 (124507053233055) true = box27686_20_gram1785_right := by decide +kernel

private def box27686_20_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1785_left.bind (run row27686Orientation.signs 12 0x2130321021303210213032105031213032a7a37153717031))).map Grid.toRows)
private def box27686_20_gram1786_run0 : Option (Grid 12) := box27686_20_gram1786_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1786_run0_eq : (box27686_20_gram1785_left.bind (run row27686Orientation.signs 12 0x2130321021303210213032105031213032a7a37153717031)) = box27686_20_gram1786_run0 := by decide +kernel

private theorem box27686_20_gram1786_run : box27686_20_gram1785_left.bind (run row27686Orientation.signs 12 0x2130321021303210213032105031213032a7a37153717031) = box27686_20_gram1786_run0 :=
  box27686_20_gram1786_run0_eq

private def box27686_20_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1786_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1786_left : Option (Grid 12) := box27686_20_gram1786_leftRows.map Grid.ofRows
private theorem box27686_20_gram1786_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1786_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1786_left := by decide +kernel

private def box27686_20_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1786_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1786_right : Option (Grid 12) := box27686_20_gram1786_rightRows.map Grid.ofRows
private theorem box27686_20_gram1786_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1786_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1786_right := by decide +kernel

private def box27686_20_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1786_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a58493975391434351a051405195415031a62198a084a03270a94061a58073914354715371705140515431a62143a787a3615275a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_20_gram1787_run0 : Option (Grid 12) := box27686_20_gram1787_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1787_run0_eq : (box27686_20_gram1786_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a58493975391434351a051405195415031a62198a084a03270a94061a58073914354715371705140515431a62143a787a3615275a154a152a1a471a371a271a051)) = box27686_20_gram1787_run0 := by decide +kernel

private def box27686_20_gram1787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1787_run0.bind (run row27686Orientation.signs 24 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a5))).map Grid.toRows)
private def box27686_20_gram1787_run32 : Option (Grid 12) := box27686_20_gram1787_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1787_run32_eq : (box27686_20_gram1787_run0.bind (run row27686Orientation.signs 24 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a5)) = box27686_20_gram1787_run32 := by decide +kernel

private theorem box27686_20_gram1787_run : box27686_20_gram1786_left.bind (run row27686Orientation.signs 56 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a58493975391434351a051405195415031a62198a084a03270a94061a58073914354715371705140515431a62143a787a3615275a154a152a1a471a371a271a051) = box27686_20_gram1787_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a58493975391434351a051405195415031a62198a084a03270a94061a58073914354715371705140515431a62143a787a3615275a154a152a1a471a371a271a051 box27686_20_gram1787_run0_eq (box27686_20_gram1787_run32_eq)

def box27686_20_gram1787 : Tree 12 := .close 56 0x86b996b898b686a5857387a2a671967187618261762182a0984086b99675617580439571a271762184a09840213061a58493975391434351a051405195415031a62198a084a03270a94061a58073914354715371705140515431a62143a787a3615275a154a152a1a471a371a271a051
private theorem box27686_20_gram1787_checked : box27686_20_gram1787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1786_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1787_run (by decide +kernel)

private def box27686_20_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1786_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_20_gram1788_run0 : Option (Grid 12) := box27686_20_gram1788_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1788_run0_eq : (box27686_20_gram1786_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_20_gram1788_run0 := by decide +kernel

private theorem box27686_20_gram1788_run : box27686_20_gram1786_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_20_gram1788_run0 :=
  box27686_20_gram1788_run0_eq

def box27686_20_gram1788 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_20_gram1788_checked : box27686_20_gram1788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1786_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1788_run (by decide +kernel)

def box27686_20_gram1786 : Tree 12 := .split 12 0x2130321021303210213032105031213032a7a37153717031 1 10 (127490167093844) box27686_20_gram1787 box27686_20_gram1788
private theorem box27686_20_gram1786_checked : box27686_20_gram1786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1785_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1786_run box27686_20_gram1786_left_eq box27686_20_gram1786_right_eq box27686_20_gram1787_checked box27686_20_gram1788_checked

private def box27686_20_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1785_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5a1757531))).map Grid.toRows)
private def box27686_20_gram1789_run0 : Option (Grid 12) := box27686_20_gram1789_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1789_run0_eq : (box27686_20_gram1785_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5a1757531)) = box27686_20_gram1789_run0 := by decide +kernel

private theorem box27686_20_gram1789_run : box27686_20_gram1785_right.bind (run row27686Orientation.signs 7 0x753171a575a1753171a5a1757531) = box27686_20_gram1789_run0 :=
  box27686_20_gram1789_run0_eq

def box27686_20_gram1789 : Tree 12 := .close 7 0x753171a575a1753171a5a1757531
private theorem box27686_20_gram1789_checked : box27686_20_gram1789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1785_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1789_run (by decide +kernel)

def box27686_20_gram1785 : Tree 12 := .split 5 0x84a7504375a1a4718731 3 7 (124507053233055) box27686_20_gram1786 box27686_20_gram1789
private theorem box27686_20_gram1785_checked : box27686_20_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1784_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1785_run box27686_20_gram1785_left_eq box27686_20_gram1785_right_eq box27686_20_gram1786_checked box27686_20_gram1789_checked

private def box27686_20_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1784_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_20_gram1790_run0 : Option (Grid 12) := box27686_20_gram1790_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1790_run0_eq : (box27686_20_gram1784_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_20_gram1790_run0 := by decide +kernel

private theorem box27686_20_gram1790_run : box27686_20_gram1784_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_20_gram1790_run0 :=
  box27686_20_gram1790_run0_eq

def box27686_20_gram1790 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_20_gram1790_checked : box27686_20_gram1790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1784_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1790_run (by decide +kernel)

def box27686_20_gram1784 : Tree 12 := .split 0 0x0 1 7 (-39137037503670) box27686_20_gram1785 box27686_20_gram1790
private theorem box27686_20_gram1784_checked : box27686_20_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1783_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1784_run box27686_20_gram1784_left_eq box27686_20_gram1784_right_eq box27686_20_gram1785_checked box27686_20_gram1790_checked

private def box27686_20_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1783_right.bind (run row27686Orientation.signs 32 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130321042a732a752a1a2714231a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a75043a35143515341213032a754a1a471a351))).map Grid.toRows)
private def box27686_20_gram1791_run0 : Option (Grid 12) := box27686_20_gram1791_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1791_run0_eq : (box27686_20_gram1783_right.bind (run row27686Orientation.signs 32 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130321042a732a752a1a2714231a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a75043a35143515341213032a754a1a471a351)) = box27686_20_gram1791_run0 := by decide +kernel

private def box27686_20_gram1791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1791_run0.bind (run row27686Orientation.signs 32 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130))).map Grid.toRows)
private def box27686_20_gram1791_run32 : Option (Grid 12) := box27686_20_gram1791_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1791_run32_eq : (box27686_20_gram1791_run0.bind (run row27686Orientation.signs 32 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130)) = box27686_20_gram1791_run32 := by decide +kernel

private def box27686_20_gram1791_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1791_run32.bind (run row27686Orientation.signs 12 0xa5415431a4214321423021304320321042a732a721a7a273))).map Grid.toRows)
private def box27686_20_gram1791_run64 : Option (Grid 12) := box27686_20_gram1791_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1791_run64_eq : (box27686_20_gram1791_run32.bind (run row27686Orientation.signs 12 0xa5415431a4214321423021304320321042a732a721a7a273)) = box27686_20_gram1791_run64 := by decide +kernel

private theorem box27686_20_gram1791_run : box27686_20_gram1783_right.bind (run row27686Orientation.signs 76 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130321042a732a752a1a2714231a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a75043a35143515341213032a754a1a471a351) = box27686_20_gram1791_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130321042a732a752a1a2714231a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a75043a35143515341213032a754a1a471a351 box27686_20_gram1791_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130 box27686_20_gram1791_run32_eq (box27686_20_gram1791_run64_eq))

def box27686_20_gram1791 : Tree 12 := .close 76 0xa5415431a4214321423021304320321042a732a721a7a273a372a45140515431a321432142302130321042a732a721a7a273a372a271a45140515431a321432142302130321042a732a7a27150314031a321532143212130321042a732a752a1a2714231a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a75043a35143515341213032a754a1a471a351
private theorem box27686_20_gram1791_checked : box27686_20_gram1791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1791_run (by decide +kernel)

def box27686_20_gram1783 : Tree 12 := .split 7 0xa273321021303210213032a7a371 1 10 (138943994674910) box27686_20_gram1784 box27686_20_gram1791
private theorem box27686_20_gram1783_checked : box27686_20_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1782_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1783_run box27686_20_gram1783_left_eq box27686_20_gram1783_right_eq box27686_20_gram1784_checked box27686_20_gram1791_checked

private def box27686_20_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1782_right.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a79043a372a271a45154314031a32143902130321043a732a7a372a2714031a321439021303210a271a451543190312130321032a7a27391732173a37143713271))).map Grid.toRows)
private def box27686_20_gram1792_run0 : Option (Grid 12) := box27686_20_gram1792_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1792_run0_eq : (box27686_20_gram1782_right.bind (run row27686Orientation.signs 32 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a79043a372a271a45154314031a32143902130321043a732a7a372a2714031a321439021303210a271a451543190312130321032a7a27391732173a37143713271)) = box27686_20_gram1792_run0 := by decide +kernel

private def box27686_20_gram1792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1792_run0.bind (run row27686Orientation.signs 26 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a7))).map Grid.toRows)
private def box27686_20_gram1792_run32 : Option (Grid 12) := box27686_20_gram1792_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1792_run32_eq : (box27686_20_gram1792_run0.bind (run row27686Orientation.signs 26 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a7)) = box27686_20_gram1792_run32 := by decide +kernel

private theorem box27686_20_gram1792_run : box27686_20_gram1782_right.bind (run row27686Orientation.signs 58 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a79043a372a271a45154314031a32143902130321043a732a7a372a2714031a321439021303210a271a451543190312130321032a7a27391732173a37143713271) = box27686_20_gram1792_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a79043a372a271a45154314031a32143902130321043a732a7a372a2714031a321439021303210a271a451543190312130321032a7a27391732173a37143713271 box27686_20_gram1792_run0_eq (box27686_20_gram1792_run32_eq)

def box27686_20_gram1792 : Tree 12 := .close 58 0x90329241923142314321439042302130321043a742a732a7a2739043a372a271a451924154314031a32143902130321043a732a79043a372a271a45154314031a32143902130321043a732a7a372a2714031a321439021303210a271a451543190312130321032a7a27391732173a37143713271
private theorem box27686_20_gram1792_checked : box27686_20_gram1792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1782_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1792_run (by decide +kernel)

def box27686_20_gram1782 : Tree 12 := .split 1 0x4371 3 7 (136387039937091) box27686_20_gram1783 box27686_20_gram1792
private theorem box27686_20_gram1782_checked : box27686_20_gram1782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1780_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1782_run box27686_20_gram1782_left_eq box27686_20_gram1782_right_eq box27686_20_gram1783_checked box27686_20_gram1792_checked

def box27686_20_gram1780 : Tree 12 := .split 1 0x54a1 1 7 (-53868356143090) box27686_20_gram1781 box27686_20_gram1782
private theorem box27686_20_gram1780_checked : box27686_20_gram1780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1779_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1780_run box27686_20_gram1780_left_eq box27686_20_gram1780_right_eq box27686_20_gram1781_checked box27686_20_gram1782_checked

private def box27686_20_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1779_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_20_gram1793_run0 : Option (Grid 12) := box27686_20_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1793_run0_eq : (box27686_20_gram1779_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_20_gram1793_run0 := by decide +kernel

private theorem box27686_20_gram1793_run : box27686_20_gram1779_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_20_gram1793_run0 :=
  box27686_20_gram1793_run0_eq

def box27686_20_gram1793 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_20_gram1793_checked : box27686_20_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1779_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1793_run (by decide +kernel)

def box27686_20_gram1779 : Tree 12 := .split 3 0x3210213032a7 1 10 (161851649837042) box27686_20_gram1780 box27686_20_gram1793
private theorem box27686_20_gram1779_checked : box27686_20_gram1779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1778_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1779_run box27686_20_gram1779_left_eq box27686_20_gram1779_right_eq box27686_20_gram1780_checked box27686_20_gram1793_checked

private def box27686_20_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1778_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_20_gram1794_run0 : Option (Grid 12) := box27686_20_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1794_run0_eq : (box27686_20_gram1778_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_20_gram1794_run0 := by decide +kernel

private theorem box27686_20_gram1794_run : box27686_20_gram1778_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_20_gram1794_run0 :=
  box27686_20_gram1794_run0_eq

def box27686_20_gram1794 : Tree 12 := .close 1 0x7043
private theorem box27686_20_gram1794_checked : box27686_20_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1778_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1794_run (by decide +kernel)

def box27686_20_gram1778 : Tree 12 := .split 0 0x0 3 7 (160147013345163) box27686_20_gram1779 box27686_20_gram1794
private theorem box27686_20_gram1778_checked : box27686_20_gram1778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1776_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1778_run box27686_20_gram1778_left_eq box27686_20_gram1778_right_eq box27686_20_gram1779_checked box27686_20_gram1794_checked

def box27686_20_gram1776 : Tree 12 := .split 1 0xa351 1 7 (-83330993421929) box27686_20_gram1777 box27686_20_gram1778
theorem box27686_20_gram1776_checked : box27686_20_gram1776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1710_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1776_run box27686_20_gram1776_left_eq box27686_20_gram1776_right_eq box27686_20_gram1777_checked box27686_20_gram1778_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
