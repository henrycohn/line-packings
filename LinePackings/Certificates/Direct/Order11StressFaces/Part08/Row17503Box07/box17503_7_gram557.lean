module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram531_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431))).map Grid.toRows)
private def box17503_7_gram557_run0 : Option (Grid 11) := box17503_7_gram557_run0Rows.map Grid.ofRows
private theorem box17503_7_gram557_run0_eq : (box17503_7_gram531_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431)) = box17503_7_gram557_run0 := by decide +kernel

private theorem box17503_7_gram557_run : box17503_7_gram531_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431) = box17503_7_gram557_run0 :=
  box17503_7_gram557_run0_eq

private def box17503_7_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram557_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram557_left : Option (Grid 11) := box17503_7_gram557_leftRows.map Grid.ofRows
private theorem box17503_7_gram557_left_eq : splitChild? row17503Orientation.signs box17503_7_gram557_run0 0 0 1 10 (121628468289456) false = box17503_7_gram557_left := by decide +kernel

private def box17503_7_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram557_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram557_right : Option (Grid 11) := box17503_7_gram557_rightRows.map Grid.ofRows
private theorem box17503_7_gram557_right_eq : splitChild? row17503Orientation.signs box17503_7_gram557_run0 0 0 1 10 (121628468289456) true = box17503_7_gram557_right := by decide +kernel

private def box17503_7_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram557_left.bind (run row17503Orientation.signs 3 0x84a190a1a941))).map Grid.toRows)
private def box17503_7_gram558_run0 : Option (Grid 11) := box17503_7_gram558_run0Rows.map Grid.ofRows
private theorem box17503_7_gram558_run0_eq : (box17503_7_gram557_left.bind (run row17503Orientation.signs 3 0x84a190a1a941)) = box17503_7_gram558_run0 := by decide +kernel

private theorem box17503_7_gram558_run : box17503_7_gram557_left.bind (run row17503Orientation.signs 3 0x84a190a1a941) = box17503_7_gram558_run0 :=
  box17503_7_gram558_run0_eq

private def box17503_7_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram558_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram558_left : Option (Grid 11) := box17503_7_gram558_leftRows.map Grid.ofRows
private theorem box17503_7_gram558_left_eq : splitChild? row17503Orientation.signs box17503_7_gram558_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram558_left := by decide +kernel

private def box17503_7_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram558_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram558_right : Option (Grid 11) := box17503_7_gram558_rightRows.map Grid.ofRows
private theorem box17503_7_gram558_right_eq : splitChild? row17503Orientation.signs box17503_7_gram558_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram558_right := by decide +kernel

private def box17503_7_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram558_left.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_7_gram559_run0 : Option (Grid 11) := box17503_7_gram559_run0Rows.map Grid.ofRows
private theorem box17503_7_gram559_run0_eq : (box17503_7_gram558_left.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_7_gram559_run0 := by decide +kernel

private theorem box17503_7_gram559_run : box17503_7_gram558_left.bind (run row17503Orientation.signs 1 0x41a8) = box17503_7_gram559_run0 :=
  box17503_7_gram559_run0_eq

def box17503_7_gram559 : Tree 11 := .close 1 0x41a8
private theorem box17503_7_gram559_checked : box17503_7_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram558_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram559_run (by decide +kernel)

private theorem box17503_7_gram560_run : box17503_7_gram558_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram558_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram558_right

private def box17503_7_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram558_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram560_left : Option (Grid 11) := box17503_7_gram560_leftRows.map Grid.ofRows
private theorem box17503_7_gram560_left_eq : splitChild? row17503Orientation.signs box17503_7_gram558_right 0 0 1 8 (173097215861337) false = box17503_7_gram560_left := by decide +kernel

private def box17503_7_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram558_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram560_right : Option (Grid 11) := box17503_7_gram560_rightRows.map Grid.ofRows
private theorem box17503_7_gram560_right_eq : splitChild? row17503Orientation.signs box17503_7_gram558_right 0 0 1 8 (173097215861337) true = box17503_7_gram560_right := by decide +kernel

private def box17503_7_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram560_left.bind (run row17503Orientation.signs 8 0x4381a37140317483718387a184a193814381a08190818031))).map Grid.toRows)
private def box17503_7_gram561_run0 : Option (Grid 11) := box17503_7_gram561_run0Rows.map Grid.ofRows
private theorem box17503_7_gram561_run0_eq : (box17503_7_gram560_left.bind (run row17503Orientation.signs 8 0x4381a37140317483718387a184a193814381a08190818031)) = box17503_7_gram561_run0 := by decide +kernel

private def box17503_7_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram561_run0.bind (run row17503Orientation.signs 4 0x4381a37140317483))).map Grid.toRows)
private def box17503_7_gram561_run8 : Option (Grid 11) := box17503_7_gram561_run8Rows.map Grid.ofRows
private theorem box17503_7_gram561_run8_eq : (box17503_7_gram561_run0.bind (run row17503Orientation.signs 4 0x4381a37140317483)) = box17503_7_gram561_run8 := by decide +kernel

private theorem box17503_7_gram561_run : box17503_7_gram560_left.bind (run row17503Orientation.signs 12 0x4381a37140317483718387a184a193814381a08190818031) = box17503_7_gram561_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4381a37140317483718387a184a193814381a08190818031 box17503_7_gram561_run0_eq (box17503_7_gram561_run8_eq)

private def box17503_7_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram561_run8 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram561_left : Option (Grid 11) := box17503_7_gram561_leftRows.map Grid.ofRows
private theorem box17503_7_gram561_left_eq : splitChild? row17503Orientation.signs box17503_7_gram561_run8 0 0 8 10 (-159642561373887) false = box17503_7_gram561_left := by decide +kernel

private def box17503_7_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram561_run8 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram561_right : Option (Grid 11) := box17503_7_gram561_rightRows.map Grid.ofRows
private theorem box17503_7_gram561_right_eq : splitChild? row17503Orientation.signs box17503_7_gram561_run8 0 0 8 10 (-159642561373887) true = box17503_7_gram561_right := by decide +kernel

private def box17503_7_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram561_left.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a851a8718387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram562_run0 : Option (Grid 11) := box17503_7_gram562_run0Rows.map Grid.ofRows
private theorem box17503_7_gram562_run0_eq : (box17503_7_gram561_left.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a851a8718387a184a170a140a1a381a081)) = box17503_7_gram562_run0 := by decide +kernel

private def box17503_7_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram562_run0.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a8))).map Grid.toRows)
private def box17503_7_gram562_run8 : Option (Grid 11) := box17503_7_gram562_run8Rows.map Grid.ofRows
private theorem box17503_7_gram562_run8_eq : (box17503_7_gram562_run0.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a8)) = box17503_7_gram562_run8 := by decide +kernel

private def box17503_7_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram562_run8.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a697))).map Grid.toRows)
private def box17503_7_gram562_run16 : Option (Grid 11) := box17503_7_gram562_run16Rows.map Grid.ofRows
private theorem box17503_7_gram562_run16_eq : (box17503_7_gram562_run8.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a697)) = box17503_7_gram562_run16 := by decide +kernel

private def box17503_7_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram562_run16.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a6718671657161945043))).map Grid.toRows)
private def box17503_7_gram562_run24 : Option (Grid 11) := box17503_7_gram562_run24Rows.map Grid.ofRows
private theorem box17503_7_gram562_run24_eq : (box17503_7_gram562_run16.bind (run row17503Orientation.signs 8 0x968086408630631061a9907660846052a6718671657161945043)) = box17503_7_gram562_run24 := by decide +kernel

private def box17503_7_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram562_run24.bind (run row17503Orientation.signs 5 0x968086408630631061a9))).map Grid.toRows)
private def box17503_7_gram562_run32 : Option (Grid 11) := box17503_7_gram562_run32Rows.map Grid.ofRows
private theorem box17503_7_gram562_run32_eq : (box17503_7_gram562_run24.bind (run row17503Orientation.signs 5 0x968086408630631061a9)) = box17503_7_gram562_run32 := by decide +kernel

private theorem box17503_7_gram562_run : box17503_7_gram561_left.bind (run row17503Orientation.signs 37 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a851a8718387a184a170a140a1a381a081) = box17503_7_gram562_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a851a8718387a184a170a140a1a381a081 box17503_7_gram562_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a8 box17503_7_gram562_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a697 box17503_7_gram562_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x968086408630631061a9907660846052a6718671657161945043 box17503_7_gram562_run24_eq (box17503_7_gram562_run32_eq))))

def box17503_7_gram562 : Tree 11 := .close 37 0x968086408630631061a9907660846052a671867165716194504354a1403164a961a953a8a3985198a69795a397a193814381a94175a853a891a851a8718387a184a170a140a1a381a081
private theorem box17503_7_gram562_checked : box17503_7_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram561_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram562_run (by decide +kernel)

private def box17503_7_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram561_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8))).map Grid.toRows)
private def box17503_7_gram563_run0 : Option (Grid 11) := box17503_7_gram563_run0Rows.map Grid.ofRows
private theorem box17503_7_gram563_run0_eq : (box17503_7_gram561_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8)) = box17503_7_gram563_run0 := by decide +kernel

private theorem box17503_7_gram563_run : box17503_7_gram561_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8) = box17503_7_gram563_run0 :=
  box17503_7_gram563_run0_eq

private def box17503_7_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram563_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram563_left : Option (Grid 11) := box17503_7_gram563_leftRows.map Grid.ofRows
private theorem box17503_7_gram563_left_eq : splitChild? row17503Orientation.signs box17503_7_gram563_run0 0 0 1 10 (108957103927980) false = box17503_7_gram563_left := by decide +kernel

private def box17503_7_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram563_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram563_right : Option (Grid 11) := box17503_7_gram563_rightRows.map Grid.ofRows
private theorem box17503_7_gram563_right_eq : splitChild? row17503Orientation.signs box17503_7_gram563_run0 0 0 1 10 (108957103927980) true = box17503_7_gram563_right := by decide +kernel

private def box17503_7_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram563_left.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183954387a184a174a154a140a1a371a941))).map Grid.toRows)
private def box17503_7_gram564_run0 : Option (Grid 11) := box17503_7_gram564_run0Rows.map Grid.ofRows
private theorem box17503_7_gram564_run0_eq : (box17503_7_gram563_left.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183954387a184a174a154a140a1a371a941)) = box17503_7_gram564_run0 := by decide +kernel

private def box17503_7_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run0.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183))).map Grid.toRows)
private def box17503_7_gram564_run8 : Option (Grid 11) := box17503_7_gram564_run8Rows.map Grid.ofRows
private theorem box17503_7_gram564_run8_eq : (box17503_7_gram564_run0.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183)) = box17503_7_gram564_run8 := by decide +kernel

private def box17503_7_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run8.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381))).map Grid.toRows)
private def box17503_7_gram564_run16 : Option (Grid 11) := box17503_7_gram564_run16Rows.map Grid.ofRows
private theorem box17503_7_gram564_run16_eq : (box17503_7_gram564_run8.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381)) = box17503_7_gram564_run16 := by decide +kernel

private def box17503_7_gram564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run16.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a85198))).map Grid.toRows)
private def box17503_7_gram564_run24 : Option (Grid 11) := box17503_7_gram564_run24Rows.map Grid.ofRows
private theorem box17503_7_gram564_run24_eq : (box17503_7_gram564_run16.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a85198)) = box17503_7_gram564_run24 := by decide +kernel

private def box17503_7_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run24.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697))).map Grid.toRows)
private def box17503_7_gram564_run32 : Option (Grid 11) := box17503_7_gram564_run32Rows.map Grid.ofRows
private theorem box17503_7_gram564_run32_eq : (box17503_7_gram564_run24.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697)) = box17503_7_gram564_run32 := by decide +kernel

private def box17503_7_gram564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run32.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a1))).map Grid.toRows)
private def box17503_7_gram564_run40 : Option (Grid 11) := box17503_7_gram564_run40Rows.map Grid.ofRows
private theorem box17503_7_gram564_run40_eq : (box17503_7_gram564_run32.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a1)) = box17503_7_gram564_run40 := by decide +kernel

private def box17503_7_gram564_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run40.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a164806120))).map Grid.toRows)
private def box17503_7_gram564_run48 : Option (Grid 11) := box17503_7_gram564_run48Rows.map Grid.ofRows
private theorem box17503_7_gram564_run48_eq : (box17503_7_gram564_run40.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a164806120)) = box17503_7_gram564_run48 := by decide +kernel

private def box17503_7_gram564_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run48.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052))).map Grid.toRows)
private def box17503_7_gram564_run56 : Option (Grid 11) := box17503_7_gram564_run56Rows.map Grid.ofRows
private theorem box17503_7_gram564_run56_eq : (box17503_7_gram564_run48.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052)) = box17503_7_gram564_run56 := by decide +kernel

private def box17503_7_gram564_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run56.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a671657164806120))).map Grid.toRows)
private def box17503_7_gram564_run64 : Option (Grid 11) := box17503_7_gram564_run64Rows.map Grid.ofRows
private theorem box17503_7_gram564_run64_eq : (box17503_7_gram564_run56.bind (run row17503Orientation.signs 8 0x4096907670a5a08550435062605275a160a140a1a671657164806120)) = box17503_7_gram564_run64 := by decide +kernel

private def box17503_7_gram564_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram564_run64.bind (run row17503Orientation.signs 6 0x4096907670a5a08550435062))).map Grid.toRows)
private def box17503_7_gram564_run72 : Option (Grid 11) := box17503_7_gram564_run72Rows.map Grid.ofRows
private theorem box17503_7_gram564_run72_eq : (box17503_7_gram564_run64.bind (run row17503Orientation.signs 6 0x4096907670a5a08550435062)) = box17503_7_gram564_run72 := by decide +kernel

private theorem box17503_7_gram564_run : box17503_7_gram563_left.bind (run row17503Orientation.signs 78 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183954387a184a174a154a140a1a371a941) = box17503_7_gram564_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183954387a184a174a154a140a1a371a941 box17503_7_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183 box17503_7_gram564_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381 box17503_7_gram564_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a85198 box17503_7_gram564_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697 box17503_7_gram564_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a1 box17503_7_gram564_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a164806120 box17503_7_gram564_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052 box17503_7_gram564_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x4096907670a5a08550435062605275a160a140a1a671657164806120 box17503_7_gram564_run64_eq (box17503_7_gram564_run72_eq)))))))))

def box17503_7_gram564 : Tree 11 := .close 78 0x4096907670a5a08550435062605275a160a140a1a67165716480612061a9519897a6a0969076954350436052a67186716571619475a154a16480612051986052867165719543504375a154a153a85198a385954354a153a85198a697a385954354a1a371a041403153a8519861947183954397a187a154a170a14381a37164a961a953a851a8519871a47183954387a184a174a154a140a1a371a941
private theorem box17503_7_gram564_checked : box17503_7_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram563_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram564_run (by decide +kernel)

private def box17503_7_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram563_right.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3718387a184a170a140a1a381a081a941))).map Grid.toRows)
private def box17503_7_gram565_run0 : Option (Grid 11) := box17503_7_gram565_run0Rows.map Grid.ofRows
private theorem box17503_7_gram565_run0_eq : (box17503_7_gram563_right.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3718387a184a170a140a1a381a081a941)) = box17503_7_gram565_run0 := by decide +kernel

private def box17503_7_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram565_run0.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3))).map Grid.toRows)
private def box17503_7_gram565_run8 : Option (Grid 11) := box17503_7_gram565_run8Rows.map Grid.ofRows
private theorem box17503_7_gram565_run8_eq : (box17503_7_gram565_run0.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3)) = box17503_7_gram565_run8 := by decide +kernel

private def box17503_7_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram565_run8.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081))).map Grid.toRows)
private def box17503_7_gram565_run16 : Option (Grid 11) := box17503_7_gram565_run16Rows.map Grid.ofRows
private theorem box17503_7_gram565_run16_eq : (box17503_7_gram565_run8.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081)) = box17503_7_gram565_run16 := by decide +kernel

private def box17503_7_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram565_run16.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9))).map Grid.toRows)
private def box17503_7_gram565_run24 : Option (Grid 11) := box17503_7_gram565_run24Rows.map Grid.ofRows
private theorem box17503_7_gram565_run24_eq : (box17503_7_gram565_run16.bind (run row17503Orientation.signs 8 0x84608630631060a9907661946052a6716571403164a9)) = box17503_7_gram565_run24 := by decide +kernel

private def box17503_7_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram565_run24.bind (run row17503Orientation.signs 3 0x846086306310))).map Grid.toRows)
private def box17503_7_gram565_run32 : Option (Grid 11) := box17503_7_gram565_run32Rows.map Grid.ofRows
private theorem box17503_7_gram565_run32_eq : (box17503_7_gram565_run24.bind (run row17503Orientation.signs 3 0x846086306310)) = box17503_7_gram565_run32 := by decide +kernel

private theorem box17503_7_gram565_run : box17503_7_gram563_right.bind (run row17503Orientation.signs 35 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3718387a184a170a140a1a381a081a941) = box17503_7_gram565_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3718387a184a170a140a1a381a081a941 box17503_7_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3 box17503_7_gram565_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081 box17503_7_gram565_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x84608630631060a9907661946052a6716571403164a9 box17503_7_gram565_run24_eq (box17503_7_gram565_run32_eq))))

def box17503_7_gram565 : Tree 11 := .close 35 0x84608630631060a9907661946052a6716571403164a9a6976194508497a175a154a143819081a94164a961a991a851a8519891a495a3718387a184a170a140a1a381a081a941
private theorem box17503_7_gram565_checked : box17503_7_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram563_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram565_run (by decide +kernel)

def box17503_7_gram563 : Tree 11 := .split 4 0x53a8a38553a851a8 1 10 (108957103927980) box17503_7_gram564 box17503_7_gram565
private theorem box17503_7_gram563_checked : box17503_7_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram561_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram563_run box17503_7_gram563_left_eq box17503_7_gram563_right_eq box17503_7_gram564_checked box17503_7_gram565_checked

def box17503_7_gram561 : Tree 11 := .split 12 0x4381a37140317483718387a184a193814381a08190818031 8 10 (-159642561373887) box17503_7_gram562 box17503_7_gram563
private theorem box17503_7_gram561_checked : box17503_7_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram560_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram561_run box17503_7_gram561_left_eq box17503_7_gram561_right_eq box17503_7_gram562_checked box17503_7_gram563_checked

private def box17503_7_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram560_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_7_gram566_run0 : Option (Grid 11) := box17503_7_gram566_run0Rows.map Grid.ofRows
private theorem box17503_7_gram566_run0_eq : (box17503_7_gram560_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_7_gram566_run0 := by decide +kernel

private theorem box17503_7_gram566_run : box17503_7_gram560_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_7_gram566_run0 :=
  box17503_7_gram566_run0_eq

def box17503_7_gram566 : Tree 11 := .close 2 0x41a88431
private theorem box17503_7_gram566_checked : box17503_7_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram560_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram566_run (by decide +kernel)

def box17503_7_gram560 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram561 box17503_7_gram566
private theorem box17503_7_gram560_checked : box17503_7_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram558_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram560_run box17503_7_gram560_left_eq box17503_7_gram560_right_eq box17503_7_gram561_checked box17503_7_gram566_checked

def box17503_7_gram558 : Tree 11 := .split 3 0x84a190a1a941 8 10 (-172313925735363) box17503_7_gram559 box17503_7_gram560
private theorem box17503_7_gram558_checked : box17503_7_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram557_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram558_run box17503_7_gram558_left_eq box17503_7_gram558_right_eq box17503_7_gram559_checked box17503_7_gram560_checked

private def box17503_7_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram557_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_7_gram567_run0 : Option (Grid 11) := box17503_7_gram567_run0Rows.map Grid.ofRows
private theorem box17503_7_gram567_run0_eq : (box17503_7_gram557_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_7_gram567_run0 := by decide +kernel

private theorem box17503_7_gram567_run : box17503_7_gram557_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_7_gram567_run0 :=
  box17503_7_gram567_run0_eq

def box17503_7_gram567 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_7_gram567_checked : box17503_7_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram557_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram567_run (by decide +kernel)

def box17503_7_gram557 : Tree 11 := .split 4 0x903191a8a0818431 1 10 (121628468289456) box17503_7_gram558 box17503_7_gram567
theorem box17503_7_gram557_checked : box17503_7_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram531_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram557_run box17503_7_gram557_left_eq box17503_7_gram557_right_eq box17503_7_gram558_checked box17503_7_gram567_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
