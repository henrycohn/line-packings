module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram711_run : box17503_11_gram710_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram710_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram710_left

private def box17503_11_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram710_left 0 0 8 10 (-124518222493662) false).map Grid.toRows)
private def box17503_11_gram711_left : Option (Grid 11) := box17503_11_gram711_leftRows.map Grid.ofRows
private theorem box17503_11_gram711_left_eq : splitChild? row17503Orientation.signs box17503_11_gram710_left 0 0 8 10 (-124518222493662) false = box17503_11_gram711_left := by decide +kernel

private def box17503_11_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram710_left 0 0 8 10 (-124518222493662) true).map Grid.toRows)
private def box17503_11_gram711_right : Option (Grid 11) := box17503_11_gram711_rightRows.map Grid.ofRows
private theorem box17503_11_gram711_right_eq : splitChild? row17503Orientation.signs box17503_11_gram710_left 0 0 8 10 (-124518222493662) true = box17503_11_gram711_right := by decide +kernel

private def box17503_11_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram711_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1))).map Grid.toRows)
private def box17503_11_gram712_run0 : Option (Grid 11) := box17503_11_gram712_run0Rows.map Grid.ofRows
private theorem box17503_11_gram712_run0_eq : (box17503_11_gram711_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1)) = box17503_11_gram712_run0 := by decide +kernel

private theorem box17503_11_gram712_run : box17503_11_gram711_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1) = box17503_11_gram712_run0 :=
  box17503_11_gram712_run0_eq

private def box17503_11_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram712_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram712_left : Option (Grid 11) := box17503_11_gram712_leftRows.map Grid.ofRows
private theorem box17503_11_gram712_left_eq : splitChild? row17503Orientation.signs box17503_11_gram712_run0 0 0 1 8 (78286765506018) false = box17503_11_gram712_left := by decide +kernel

private def box17503_11_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram712_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram712_right : Option (Grid 11) := box17503_11_gram712_rightRows.map Grid.ofRows
private theorem box17503_11_gram712_right_eq : splitChild? row17503Orientation.signs box17503_11_gram712_run0 0 0 1 8 (78286765506018) true = box17503_11_gram712_right := by decide +kernel

private def box17503_11_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram712_left.bind (run row17503Orientation.signs 8 0xa2858254428042818490a98042a190814081421091a4a980218084a1708140818031))).map Grid.toRows)
private def box17503_11_gram713_run0 : Option (Grid 11) := box17503_11_gram713_run0Rows.map Grid.ofRows
private theorem box17503_11_gram713_run0_eq : (box17503_11_gram712_left.bind (run row17503Orientation.signs 8 0xa2858254428042818490a98042a190814081421091a4a980218084a1708140818031)) = box17503_11_gram713_run0 := by decide +kernel

private def box17503_11_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram713_run0.bind (run row17503Orientation.signs 8 0xa2858254428042818490a98042a190814081))).map Grid.toRows)
private def box17503_11_gram713_run8 : Option (Grid 11) := box17503_11_gram713_run8Rows.map Grid.ofRows
private theorem box17503_11_gram713_run8_eq : (box17503_11_gram713_run0.bind (run row17503Orientation.signs 8 0xa2858254428042818490a98042a190814081)) = box17503_11_gram713_run8 := by decide +kernel

private def box17503_11_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram713_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram713_run16 : Option (Grid 11) := box17503_11_gram713_run16Rows.map Grid.ofRows
private theorem box17503_11_gram713_run16_eq : (box17503_11_gram713_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram713_run16 := by decide +kernel

private theorem box17503_11_gram713_run : box17503_11_gram712_left.bind (run row17503Orientation.signs 17 0xa2858254428042818490a98042a190814081421091a4a980218084a1708140818031) = box17503_11_gram713_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa2858254428042818490a98042a190814081421091a4a980218084a1708140818031 box17503_11_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858254428042818490a98042a190814081 box17503_11_gram713_run8_eq (box17503_11_gram713_run16_eq))

private def box17503_11_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram713_run16 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram713_left : Option (Grid 11) := box17503_11_gram713_leftRows.map Grid.ofRows
private theorem box17503_11_gram713_left_eq : splitChild? row17503Orientation.signs box17503_11_gram713_run16 0 0 1 10 (161947168607978) false = box17503_11_gram713_left := by decide +kernel

private def box17503_11_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram713_run16 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram713_right : Option (Grid 11) := box17503_11_gram713_rightRows.map Grid.ofRows
private theorem box17503_11_gram713_right_eq : splitChild? row17503Orientation.signs box17503_11_gram713_run16 0 0 1 10 (161947168607978) true = box17503_11_gram713_right := by decide +kernel

private def box17503_11_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram713_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a0a28582a0958050a8a081a041))).map Grid.toRows)
private def box17503_11_gram714_run0 : Option (Grid 11) := box17503_11_gram714_run0Rows.map Grid.ofRows
private theorem box17503_11_gram714_run0_eq : (box17503_11_gram713_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408184a0a28582a0958050a8a081a041)) = box17503_11_gram714_run0 := by decide +kernel

private def box17503_11_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram714_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_11_gram714_run8 : Option (Grid 11) := box17503_11_gram714_run8Rows.map Grid.ofRows
private theorem box17503_11_gram714_run8_eq : (box17503_11_gram714_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_11_gram714_run8 := by decide +kernel

private theorem box17503_11_gram714_run : box17503_11_gram713_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1408184a0a28582a0958050a8a081a041) = box17503_11_gram714_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1408184a0a28582a0958050a8a081a041 box17503_11_gram714_run0_eq (box17503_11_gram714_run8_eq)

def box17503_11_gram714 : Tree 11 := .close 12 0x809490a2905292a1408184a0a28582a0958050a8a081a041
private theorem box17503_11_gram714_checked : box17503_11_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram714_run (by decide +kernel)

private def box17503_11_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram713_right.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a460529081408184a082a0a98050a891a4a081a071a041))).map Grid.toRows)
private def box17503_11_gram715_run0 : Option (Grid 11) := box17503_11_gram715_run0Rows.map Grid.ofRows
private theorem box17503_11_gram715_run0_eq : (box17503_11_gram713_right.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a460529081408184a082a0a98050a891a4a081a071a041)) = box17503_11_gram715_run0 := by decide +kernel

private def box17503_11_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram715_run0.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a4605290814081))).map Grid.toRows)
private def box17503_11_gram715_run8 : Option (Grid 11) := box17503_11_gram715_run8Rows.map Grid.ofRows
private theorem box17503_11_gram715_run8_eq : (box17503_11_gram715_run0.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a4605290814081)) = box17503_11_gram715_run8 := by decide +kernel

private def box17503_11_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram715_run8.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0))).map Grid.toRows)
private def box17503_11_gram715_run16 : Option (Grid 11) := box17503_11_gram715_run16Rows.map Grid.ofRows
private theorem box17503_11_gram715_run16_eq : (box17503_11_gram715_run8.bind (run row17503Orientation.signs 8 0x429642a16490648090a28692905292a1408184a082a0)) = box17503_11_gram715_run16 := by decide +kernel

private def box17503_11_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram715_run16.bind (run row17503Orientation.signs 3 0x429642a16490))).map Grid.toRows)
private def box17503_11_gram715_run24 : Option (Grid 11) := box17503_11_gram715_run24Rows.map Grid.ofRows
private theorem box17503_11_gram715_run24_eq : (box17503_11_gram715_run16.bind (run row17503Orientation.signs 3 0x429642a16490)) = box17503_11_gram715_run24 := by decide +kernel

private theorem box17503_11_gram715_run : box17503_11_gram713_right.bind (run row17503Orientation.signs 27 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a460529081408184a082a0a98050a891a4a081a071a041) = box17503_11_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a460529081408184a082a0a98050a891a4a081a071a041 box17503_11_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a4605290814081 box17503_11_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x429642a16490648090a28692905292a1408184a082a0 box17503_11_gram715_run16_eq (box17503_11_gram715_run24_eq)))

def box17503_11_gram715 : Tree 11 := .close 27 0x429642a16490648090a28692905292a1408184a082a0a98095802180a28591a460529081408184a082a0a98050a891a4a081a071a041
private theorem box17503_11_gram715_checked : box17503_11_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram713_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram715_run (by decide +kernel)

def box17503_11_gram713 : Tree 11 := .split 17 0xa2858254428042818490a98042a190814081421091a4a980218084a1708140818031 1 10 (161947168607978) box17503_11_gram714 box17503_11_gram715
private theorem box17503_11_gram713_checked : box17503_11_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram712_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram713_run box17503_11_gram713_left_eq box17503_11_gram713_right_eq box17503_11_gram714_checked box17503_11_gram715_checked

private def box17503_11_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram712_right.bind (run row17503Orientation.signs 2 0x91a88031))).map Grid.toRows)
private def box17503_11_gram716_run0 : Option (Grid 11) := box17503_11_gram716_run0Rows.map Grid.ofRows
private theorem box17503_11_gram716_run0_eq : (box17503_11_gram712_right.bind (run row17503Orientation.signs 2 0x91a88031)) = box17503_11_gram716_run0 := by decide +kernel

private theorem box17503_11_gram716_run : box17503_11_gram712_right.bind (run row17503Orientation.signs 2 0x91a88031) = box17503_11_gram716_run0 :=
  box17503_11_gram716_run0_eq

private def box17503_11_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram716_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram716_left : Option (Grid 11) := box17503_11_gram716_leftRows.map Grid.ofRows
private theorem box17503_11_gram716_left_eq : splitChild? row17503Orientation.signs box17503_11_gram716_run0 0 0 1 10 (161947168607978) false = box17503_11_gram716_left := by decide +kernel

private def box17503_11_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram716_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram716_right : Option (Grid 11) := box17503_11_gram716_rightRows.map Grid.ofRows
private theorem box17503_11_gram716_right_eq : splitChild? row17503Orientation.signs box17503_11_gram716_run0 0 0 1 10 (161947168607978) true = box17503_11_gram716_right := by decide +kernel

private def box17503_11_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram716_left.bind (run row17503Orientation.signs 5 0x9081a04191a44081a980))).map Grid.toRows)
private def box17503_11_gram717_run0 : Option (Grid 11) := box17503_11_gram717_run0Rows.map Grid.ofRows
private theorem box17503_11_gram717_run0_eq : (box17503_11_gram716_left.bind (run row17503Orientation.signs 5 0x9081a04191a44081a980)) = box17503_11_gram717_run0 := by decide +kernel

private theorem box17503_11_gram717_run : box17503_11_gram716_left.bind (run row17503Orientation.signs 5 0x9081a04191a44081a980) = box17503_11_gram717_run0 :=
  box17503_11_gram717_run0_eq

private def box17503_11_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram717_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram717_left : Option (Grid 11) := box17503_11_gram717_leftRows.map Grid.ofRows
private theorem box17503_11_gram717_left_eq : splitChild? row17503Orientation.signs box17503_11_gram717_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram717_left := by decide +kernel

private def box17503_11_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram717_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram717_right : Option (Grid 11) := box17503_11_gram717_rightRows.map Grid.ofRows
private theorem box17503_11_gram717_right_eq : splitChild? row17503Orientation.signs box17503_11_gram717_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram717_right := by decide +kernel

private def box17503_11_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram717_left.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a891a890a882a591a484a1a381a081a980))).map Grid.toRows)
private def box17503_11_gram718_run0 : Option (Grid 11) := box17503_11_gram718_run0Rows.map Grid.ofRows
private theorem box17503_11_gram718_run0_eq : (box17503_11_gram717_left.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a891a890a882a591a484a1a381a081a980)) = box17503_11_gram718_run0 := by decide +kernel

private def box17503_11_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run0.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a8))).map Grid.toRows)
private def box17503_11_gram718_run8 : Option (Grid 11) := box17503_11_gram718_run8Rows.map Grid.ofRows
private theorem box17503_11_gram718_run8_eq : (box17503_11_gram718_run0.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a8)) = box17503_11_gram718_run8 := by decide +kernel

private def box17503_11_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run8.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210))).map Grid.toRows)
private def box17503_11_gram718_run16 : Option (Grid 11) := box17503_11_gram718_run16Rows.map Grid.ofRows
private theorem box17503_11_gram718_run16_eq : (box17503_11_gram718_run8.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210)) = box17503_11_gram718_run16 := by decide +kernel

private def box17503_11_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run16.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a4))).map Grid.toRows)
private def box17503_11_gram718_run24 : Option (Grid 11) := box17503_11_gram718_run24Rows.map Grid.ofRows
private theorem box17503_11_gram718_run24_eq : (box17503_11_gram718_run16.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a4)) = box17503_11_gram718_run24 := by decide +kernel

private def box17503_11_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run24.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a1))).map Grid.toRows)
private def box17503_11_gram718_run32 : Option (Grid 11) := box17503_11_gram718_run32Rows.map Grid.ofRows
private theorem box17503_11_gram718_run32_eq : (box17503_11_gram718_run24.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a1)) = box17503_11_gram718_run32 := by decide +kernel

private def box17503_11_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run32.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180))).map Grid.toRows)
private def box17503_11_gram718_run40 : Option (Grid 11) := box17503_11_gram718_run40Rows.map Grid.ofRows
private theorem box17503_11_gram718_run40_eq : (box17503_11_gram718_run32.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180)) = box17503_11_gram718_run40 := by decide +kernel

private def box17503_11_gram718_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run40.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a25365926452))).map Grid.toRows)
private def box17503_11_gram718_run48 : Option (Grid 11) := box17503_11_gram718_run48Rows.map Grid.ofRows
private theorem box17503_11_gram718_run48_eq : (box17503_11_gram718_run40.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a25365926452)) = box17503_11_gram718_run48 := by decide +kernel

private def box17503_11_gram718_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run48.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296))).map Grid.toRows)
private def box17503_11_gram718_run56 : Option (Grid 11) := box17503_11_gram718_run56Rows.map Grid.ofRows
private theorem box17503_11_gram718_run56_eq : (box17503_11_gram718_run48.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296)) = box17503_11_gram718_run56 := by decide +kernel

private def box17503_11_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run56.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261))).map Grid.toRows)
private def box17503_11_gram718_run64 : Option (Grid 11) := box17503_11_gram718_run64Rows.map Grid.ofRows
private theorem box17503_11_gram718_run64_eq : (box17503_11_gram718_run56.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261)) = box17503_11_gram718_run64 := by decide +kernel

private def box17503_11_gram718_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run64.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a285))).map Grid.toRows)
private def box17503_11_gram718_run72 : Option (Grid 11) := box17503_11_gram718_run72Rows.map Grid.ofRows
private theorem box17503_11_gram718_run72_eq : (box17503_11_gram718_run64.bind (run row17503Orientation.signs 8 0x82919281918021808240842021a94296a285)) = box17503_11_gram718_run72 := by decide +kernel

private def box17503_11_gram718_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram718_run72.bind (run row17503Orientation.signs 1 0x8291))).map Grid.toRows)
private def box17503_11_gram718_run80 : Option (Grid 11) := box17503_11_gram718_run80Rows.map Grid.ofRows
private theorem box17503_11_gram718_run80_eq : (box17503_11_gram718_run72.bind (run row17503Orientation.signs 1 0x8291)) = box17503_11_gram718_run80 := by decide +kernel

private theorem box17503_11_gram718_run : box17503_11_gram717_left.bind (run row17503Orientation.signs 81 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a891a890a882a591a484a1a381a081a980) = box17503_11_gram718_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a891a890a882a591a484a1a381a081a980 box17503_11_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a8 box17503_11_gram718_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210 box17503_11_gram718_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a4 box17503_11_gram718_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a1 box17503_11_gram718_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180 box17503_11_gram718_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a25365926452 box17503_11_gram718_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296 box17503_11_gram718_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261 box17503_11_gram718_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x82919281918021808240842021a94296a285 box17503_11_gram718_run72_eq (box17503_11_gram718_run80_eq))))))))))

def box17503_11_gram718 : Tree 11 := .close 81 0x82919281918021808240842021a94296a28591a46452905254a192a1408182717261a941849042809180218051a851987296429691a46194825495a3a253659264526152905292a1a941a321849042809180321053a895a354a3a2536592905254a192a190814081a321218050a8a28591a451a4825495a3a0418490a98042804210321093814381908140818490218053a891a890a882a591a484a1a381a081a980
private theorem box17503_11_gram718_checked : box17503_11_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram718_run (by decide +kernel)

private def box17503_11_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram717_right.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a98095802180a28582a021a0a285908182a050a891a4a081a980))).map Grid.toRows)
private def box17503_11_gram719_run0 : Option (Grid 11) := box17503_11_gram719_run0Rows.map Grid.ofRows
private theorem box17503_11_gram719_run0_eq : (box17503_11_gram717_right.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a98095802180a28582a021a0a285908182a050a891a4a081a980)) = box17503_11_gram719_run0 := by decide +kernel

private def box17503_11_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram719_run0.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a98095802180a28582a0))).map Grid.toRows)
private def box17503_11_gram719_run8 : Option (Grid 11) := box17503_11_gram719_run8Rows.map Grid.ofRows
private theorem box17503_11_gram719_run8_eq : (box17503_11_gram719_run0.bind (run row17503Orientation.signs 8 0xa92090a2a092905292a1a98095802180a28582a0)) = box17503_11_gram719_run8 := by decide +kernel

private def box17503_11_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram719_run8.bind (run row17503Orientation.signs 2 0xa92090a2))).map Grid.toRows)
private def box17503_11_gram719_run16 : Option (Grid 11) := box17503_11_gram719_run16Rows.map Grid.ofRows
private theorem box17503_11_gram719_run16_eq : (box17503_11_gram719_run8.bind (run row17503Orientation.signs 2 0xa92090a2)) = box17503_11_gram719_run16 := by decide +kernel

private theorem box17503_11_gram719_run : box17503_11_gram717_right.bind (run row17503Orientation.signs 18 0xa92090a2a092905292a1a98095802180a28582a021a0a285908182a050a891a4a081a980) = box17503_11_gram719_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa92090a2a092905292a1a98095802180a28582a021a0a285908182a050a891a4a081a980 box17503_11_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa92090a2a092905292a1a98095802180a28582a0 box17503_11_gram719_run8_eq (box17503_11_gram719_run16_eq))

def box17503_11_gram719 : Tree 11 := .close 18 0xa92090a2a092905292a1a98095802180a28582a021a0a285908182a050a891a4a081a980
private theorem box17503_11_gram719_checked : box17503_11_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram719_run (by decide +kernel)

def box17503_11_gram717 : Tree 11 := .split 5 0x9081a04191a44081a980 8 10 (-136994537865101) box17503_11_gram718 box17503_11_gram719
private theorem box17503_11_gram717_checked : box17503_11_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram716_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram717_run box17503_11_gram717_left_eq box17503_11_gram717_right_eq box17503_11_gram718_checked box17503_11_gram719_checked

private def box17503_11_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram716_right.bind (run row17503Orientation.signs 8 0x90814081849091a4504354a143819081a98053a891a851a484a1a381a081))).map Grid.toRows)
private def box17503_11_gram720_run0 : Option (Grid 11) := box17503_11_gram720_run0Rows.map Grid.ofRows
private theorem box17503_11_gram720_run0_eq : (box17503_11_gram716_right.bind (run row17503Orientation.signs 8 0x90814081849091a4504354a143819081a98053a891a851a484a1a381a081)) = box17503_11_gram720_run0 := by decide +kernel

private def box17503_11_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram720_run0.bind (run row17503Orientation.signs 7 0x90814081849091a4504354a14381))).map Grid.toRows)
private def box17503_11_gram720_run8 : Option (Grid 11) := box17503_11_gram720_run8Rows.map Grid.ofRows
private theorem box17503_11_gram720_run8_eq : (box17503_11_gram720_run0.bind (run row17503Orientation.signs 7 0x90814081849091a4504354a14381)) = box17503_11_gram720_run8 := by decide +kernel

private theorem box17503_11_gram720_run : box17503_11_gram716_right.bind (run row17503Orientation.signs 15 0x90814081849091a4504354a143819081a98053a891a851a484a1a381a081) = box17503_11_gram720_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90814081849091a4504354a143819081a98053a891a851a484a1a381a081 box17503_11_gram720_run0_eq (box17503_11_gram720_run8_eq)

private def box17503_11_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram720_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram720_left : Option (Grid 11) := box17503_11_gram720_leftRows.map Grid.ofRows
private theorem box17503_11_gram720_left_eq : splitChild? row17503Orientation.signs box17503_11_gram720_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram720_left := by decide +kernel

private def box17503_11_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram720_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram720_right : Option (Grid 11) := box17503_11_gram720_rightRows.map Grid.ofRows
private theorem box17503_11_gram720_right_eq : splitChild? row17503Orientation.signs box17503_11_gram720_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram720_right := by decide +kernel

private def box17503_11_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram720_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a49281428140814251a94184906480218091a851a886a782a591a454a387a184a1a981a381))).map Grid.toRows)
private def box17503_11_gram721_run0 : Option (Grid 11) := box17503_11_gram721_run0Rows.map Grid.ofRows
private theorem box17503_11_gram721_run0_eq : (box17503_11_gram720_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a49281428140814251a94184906480218091a851a886a782a591a454a387a184a1a981a381)) = box17503_11_gram721_run0 := by decide +kernel

private def box17503_11_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram721_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a49281428140814251a94184906480218091a851a8))).map Grid.toRows)
private def box17503_11_gram721_run8 : Option (Grid 11) := box17503_11_gram721_run8Rows.map Grid.ofRows
private theorem box17503_11_gram721_run8_eq : (box17503_11_gram721_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a49281428140814251a94184906480218091a851a8)) = box17503_11_gram721_run8 := by decide +kernel

private def box17503_11_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram721_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a492814281))).map Grid.toRows)
private def box17503_11_gram721_run16 : Option (Grid 11) := box17503_11_gram721_run16Rows.map Grid.ofRows
private theorem box17503_11_gram721_run16_eq : (box17503_11_gram721_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a492814281)) = box17503_11_gram721_run16 := by decide +kernel

private def box17503_11_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram721_run16.bind (run row17503Orientation.signs 1 0x8291))).map Grid.toRows)
private def box17503_11_gram721_run24 : Option (Grid 11) := box17503_11_gram721_run24Rows.map Grid.ofRows
private theorem box17503_11_gram721_run24_eq : (box17503_11_gram721_run16.bind (run row17503Orientation.signs 1 0x8291)) = box17503_11_gram721_run24 := by decide +kernel

private theorem box17503_11_gram721_run : box17503_11_gram720_left.bind (run row17503Orientation.signs 25 0x82919281218082408420429691a49281428140814251a94184906480218091a851a886a782a591a454a387a184a1a981a381) = box17503_11_gram721_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x82919281218082408420429691a49281428140814251a94184906480218091a851a886a782a591a454a387a184a1a981a381 box17503_11_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x82919281218082408420429691a49281428140814251a94184906480218091a851a8 box17503_11_gram721_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x82919281218082408420429691a492814281 box17503_11_gram721_run16_eq (box17503_11_gram721_run24_eq)))

def box17503_11_gram721 : Tree 11 := .close 25 0x82919281218082408420429691a49281428140814251a94184906480218091a851a886a782a591a454a387a184a1a981a381
private theorem box17503_11_gram721_checked : box17503_11_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram720_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram721_run (by decide +kernel)

private def box17503_11_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram720_right.bind (run row17503Orientation.signs 8 0x605250a8a04140818490908191a4a980))).map Grid.toRows)
private def box17503_11_gram722_run0 : Option (Grid 11) := box17503_11_gram722_run0Rows.map Grid.ofRows
private theorem box17503_11_gram722_run0_eq : (box17503_11_gram720_right.bind (run row17503Orientation.signs 8 0x605250a8a04140818490908191a4a980)) = box17503_11_gram722_run0 := by decide +kernel

private theorem box17503_11_gram722_run : box17503_11_gram720_right.bind (run row17503Orientation.signs 8 0x605250a8a04140818490908191a4a980) = box17503_11_gram722_run0 :=
  box17503_11_gram722_run0_eq

private def box17503_11_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram722_run0 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram722_left : Option (Grid 11) := box17503_11_gram722_leftRows.map Grid.ofRows
private theorem box17503_11_gram722_left_eq : splitChild? row17503Orientation.signs box17503_11_gram722_run0 0 0 1 8 (90395700427646) false = box17503_11_gram722_left := by decide +kernel

private def box17503_11_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram722_run0 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram722_right : Option (Grid 11) := box17503_11_gram722_rightRows.map Grid.ofRows
private theorem box17503_11_gram722_right_eq : splitChild? row17503Orientation.signs box17503_11_gram722_run0 0 0 1 8 (90395700427646) true = box17503_11_gram722_right := by decide +kernel

private def box17503_11_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram722_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180a25050a892a1a0819081408180312180))).map Grid.toRows)
private def box17503_11_gram723_run0 : Option (Grid 11) := box17503_11_gram723_run0Rows.map Grid.ofRows
private theorem box17503_11_gram723_run0_eq : (box17503_11_gram722_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180a25050a892a1a0819081408180312180)) = box17503_11_gram723_run0 := by decide +kernel

private def box17503_11_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram723_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180))).map Grid.toRows)
private def box17503_11_gram723_run8 : Option (Grid 11) := box17503_11_gram723_run8Rows.map Grid.ofRows
private theorem box17503_11_gram723_run8_eq : (box17503_11_gram723_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180)) = box17503_11_gram723_run8 := by decide +kernel

private def box17503_11_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram723_run8.bind (run row17503Orientation.signs 7 0xa92191802180a940a920821021a9))).map Grid.toRows)
private def box17503_11_gram723_run16 : Option (Grid 11) := box17503_11_gram723_run16Rows.map Grid.ofRows
private theorem box17503_11_gram723_run16_eq : (box17503_11_gram723_run8.bind (run row17503Orientation.signs 7 0xa92191802180a940a920821021a9)) = box17503_11_gram723_run16 := by decide +kernel

private theorem box17503_11_gram723_run : box17503_11_gram722_left.bind (run row17503Orientation.signs 23 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180a25050a892a1a0819081408180312180) = box17503_11_gram723_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180a25050a892a1a0819081408180312180 box17503_11_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180 box17503_11_gram723_run8_eq (box17503_11_gram723_run16_eq))

def box17503_11_gram723 : Tree 11 := .close 23 0xa92191802180a940a920821021a9a28591a49052928182a0a98095802180a25050a892a1a0819081408180312180
private theorem box17503_11_gram723_checked : box17503_11_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram722_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram723_run (by decide +kernel)

private def box17503_11_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram722_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a285928142814081923182a042a084906480218093a886a787a184a19381a081908140818031))).map Grid.toRows)
private def box17503_11_gram724_run0 : Option (Grid 11) := box17503_11_gram724_run0Rows.map Grid.ofRows
private theorem box17503_11_gram724_run0_eq : (box17503_11_gram722_right.bind (run row17503Orientation.signs 8 0xa2412180824084204296a285928142814081923182a042a084906480218093a886a787a184a19381a081908140818031)) = box17503_11_gram724_run0 := by decide +kernel

private def box17503_11_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram724_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a285928142814081923182a042a084906480218093a8))).map Grid.toRows)
private def box17503_11_gram724_run8 : Option (Grid 11) := box17503_11_gram724_run8Rows.map Grid.ofRows
private theorem box17503_11_gram724_run8_eq : (box17503_11_gram724_run0.bind (run row17503Orientation.signs 8 0xa2412180824084204296a285928142814081923182a042a084906480218093a8)) = box17503_11_gram724_run8 := by decide +kernel

private def box17503_11_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram724_run8.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281))).map Grid.toRows)
private def box17503_11_gram724_run16 : Option (Grid 11) := box17503_11_gram724_run16Rows.map Grid.ofRows
private theorem box17503_11_gram724_run16_eq : (box17503_11_gram724_run8.bind (run row17503Orientation.signs 8 0xa2412180824084204296a28592814281)) = box17503_11_gram724_run16 := by decide +kernel

private theorem box17503_11_gram724_run : box17503_11_gram722_right.bind (run row17503Orientation.signs 24 0xa2412180824084204296a285928142814081923182a042a084906480218093a886a787a184a19381a081908140818031) = box17503_11_gram724_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa2412180824084204296a285928142814081923182a042a084906480218093a886a787a184a19381a081908140818031 box17503_11_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa2412180824084204296a285928142814081923182a042a084906480218093a8 box17503_11_gram724_run8_eq (box17503_11_gram724_run16_eq))

def box17503_11_gram724 : Tree 11 := .close 24 0xa2412180824084204296a285928142814081923182a042a084906480218093a886a787a184a19381a081908140818031
private theorem box17503_11_gram724_checked : box17503_11_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram724_run (by decide +kernel)

def box17503_11_gram722 : Tree 11 := .split 8 0x605250a8a04140818490908191a4a980 1 8 (90395700427646) box17503_11_gram723 box17503_11_gram724
private theorem box17503_11_gram722_checked : box17503_11_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram720_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram722_run box17503_11_gram722_left_eq box17503_11_gram722_right_eq box17503_11_gram723_checked box17503_11_gram724_checked

def box17503_11_gram720 : Tree 11 := .split 15 0x90814081849091a4504354a143819081a98053a891a851a484a1a381a081 8 10 (-136994537865101) box17503_11_gram721 box17503_11_gram722
private theorem box17503_11_gram720_checked : box17503_11_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram716_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram720_run box17503_11_gram720_left_eq box17503_11_gram720_right_eq box17503_11_gram721_checked box17503_11_gram722_checked

def box17503_11_gram716 : Tree 11 := .split 2 0x91a88031 1 10 (161947168607978) box17503_11_gram717 box17503_11_gram720
private theorem box17503_11_gram716_checked : box17503_11_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram712_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram716_run box17503_11_gram716_left_eq box17503_11_gram716_right_eq box17503_11_gram717_checked box17503_11_gram720_checked

def box17503_11_gram712 : Tree 11 := .split 7 0x904191a4a981408182a5a28584a1 1 8 (78286765506018) box17503_11_gram713 box17503_11_gram716
private theorem box17503_11_gram712_checked : box17503_11_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram711_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram712_run box17503_11_gram712_left_eq box17503_11_gram712_right_eq box17503_11_gram713_checked box17503_11_gram716_checked

private theorem box17503_11_gram725_run : box17503_11_gram711_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram711_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram711_right

private def box17503_11_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram711_right 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram725_left : Option (Grid 11) := box17503_11_gram725_leftRows.map Grid.ofRows
private theorem box17503_11_gram725_left_eq : splitChild? row17503Orientation.signs box17503_11_gram711_right 0 0 1 8 (78286765506018) false = box17503_11_gram725_left := by decide +kernel

private def box17503_11_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram711_right 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram725_right : Option (Grid 11) := box17503_11_gram725_rightRows.map Grid.ofRows
private theorem box17503_11_gram725_right_eq : splitChild? row17503Orientation.signs box17503_11_gram711_right 0 0 1 8 (78286765506018) true = box17503_11_gram725_right := by decide +kernel

private def box17503_11_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram725_left.bind (run row17503Orientation.signs 8 0xa0814081a071904191a484a17081408187318031))).map Grid.toRows)
private def box17503_11_gram726_run0 : Option (Grid 11) := box17503_11_gram726_run0Rows.map Grid.ofRows
private theorem box17503_11_gram726_run0_eq : (box17503_11_gram725_left.bind (run row17503Orientation.signs 8 0xa0814081a071904191a484a17081408187318031)) = box17503_11_gram726_run0 := by decide +kernel

private def box17503_11_gram726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram726_run0.bind (run row17503Orientation.signs 2 0xa0814081))).map Grid.toRows)
private def box17503_11_gram726_run8 : Option (Grid 11) := box17503_11_gram726_run8Rows.map Grid.ofRows
private theorem box17503_11_gram726_run8_eq : (box17503_11_gram726_run0.bind (run row17503Orientation.signs 2 0xa0814081)) = box17503_11_gram726_run8 := by decide +kernel

private theorem box17503_11_gram726_run : box17503_11_gram725_left.bind (run row17503Orientation.signs 10 0xa0814081a071904191a484a17081408187318031) = box17503_11_gram726_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0814081a071904191a484a17081408187318031 box17503_11_gram726_run0_eq (box17503_11_gram726_run8_eq)

private def box17503_11_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram726_run8 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram726_left : Option (Grid 11) := box17503_11_gram726_leftRows.map Grid.ofRows
private theorem box17503_11_gram726_left_eq : splitChild? row17503Orientation.signs box17503_11_gram726_run8 0 0 8 10 (-112041907122223) false = box17503_11_gram726_left := by decide +kernel

private def box17503_11_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram726_run8 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram726_right : Option (Grid 11) := box17503_11_gram726_rightRows.map Grid.ofRows
private theorem box17503_11_gram726_right_eq : splitChild? row17503Orientation.signs box17503_11_gram726_run8 0 0 8 10 (-112041907122223) true = box17503_11_gram726_right := by decide +kernel

private def box17503_11_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram726_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0a98050a882a5a28591849084408184a0))).map Grid.toRows)
private def box17503_11_gram727_run0 : Option (Grid 11) := box17503_11_gram727_run0Rows.map Grid.ofRows
private theorem box17503_11_gram727_run0_eq : (box17503_11_gram726_left.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0a98050a882a5a28591849084408184a0)) = box17503_11_gram727_run0 := by decide +kernel

private def box17503_11_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram727_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0))).map Grid.toRows)
private def box17503_11_gram727_run8 : Option (Grid 11) := box17503_11_gram727_run8Rows.map Grid.ofRows
private theorem box17503_11_gram727_run8_eq : (box17503_11_gram727_run0.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0)) = box17503_11_gram727_run8 := by decide +kernel

private def box17503_11_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram727_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a9))).map Grid.toRows)
private def box17503_11_gram727_run16 : Option (Grid 11) := box17503_11_gram727_run16Rows.map Grid.ofRows
private theorem box17503_11_gram727_run16_eq : (box17503_11_gram727_run8.bind (run row17503Orientation.signs 8 0x50a2a09250929582905292819081923182a095802180a9402130321021a9)) = box17503_11_gram727_run16 := by decide +kernel

private def box17503_11_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram727_run16.bind (run row17503Orientation.signs 7 0x50a2a09250929582905292819081))).map Grid.toRows)
private def box17503_11_gram727_run24 : Option (Grid 11) := box17503_11_gram727_run24Rows.map Grid.ofRows
private theorem box17503_11_gram727_run24_eq : (box17503_11_gram727_run16.bind (run row17503Orientation.signs 7 0x50a2a09250929582905292819081)) = box17503_11_gram727_run24 := by decide +kernel

private theorem box17503_11_gram727_run : box17503_11_gram726_left.bind (run row17503Orientation.signs 31 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0a98050a882a5a28591849084408184a0) = box17503_11_gram727_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0a98050a882a5a28591849084408184a0 box17503_11_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0 box17503_11_gram727_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x50a2a09250929582905292819081923182a095802180a9402130321021a9 box17503_11_gram727_run16_eq (box17503_11_gram727_run24_eq)))

def box17503_11_gram727 : Tree 11 := .close 31 0x50a2a09250929582905292819081923182a095802180a9402130321021a99076a285918460529781938184a082a0a98050a882a5a28591849084408184a0
private theorem box17503_11_gram727_checked : box17503_11_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram726_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram727_run (by decide +kernel)

private def box17503_11_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram726_right.bind (run row17503Orientation.signs 8 0x9052908192a09580a9409076a2859184908460529781408184a082a0a980a25050a89184a081408184a0))).map Grid.toRows)
private def box17503_11_gram728_run0 : Option (Grid 11) := box17503_11_gram728_run0Rows.map Grid.ofRows
private theorem box17503_11_gram728_run0_eq : (box17503_11_gram726_right.bind (run row17503Orientation.signs 8 0x9052908192a09580a9409076a2859184908460529781408184a082a0a980a25050a89184a081408184a0)) = box17503_11_gram728_run0 := by decide +kernel

private def box17503_11_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram728_run0.bind (run row17503Orientation.signs 8 0x9052908192a09580a9409076a2859184908460529781408184a0))).map Grid.toRows)
private def box17503_11_gram728_run8 : Option (Grid 11) := box17503_11_gram728_run8Rows.map Grid.ofRows
private theorem box17503_11_gram728_run8_eq : (box17503_11_gram728_run0.bind (run row17503Orientation.signs 8 0x9052908192a09580a9409076a2859184908460529781408184a0)) = box17503_11_gram728_run8 := by decide +kernel

private def box17503_11_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram728_run8.bind (run row17503Orientation.signs 5 0x9052908192a09580a940))).map Grid.toRows)
private def box17503_11_gram728_run16 : Option (Grid 11) := box17503_11_gram728_run16Rows.map Grid.ofRows
private theorem box17503_11_gram728_run16_eq : (box17503_11_gram728_run8.bind (run row17503Orientation.signs 5 0x9052908192a09580a940)) = box17503_11_gram728_run16 := by decide +kernel

private theorem box17503_11_gram728_run : box17503_11_gram726_right.bind (run row17503Orientation.signs 21 0x9052908192a09580a9409076a2859184908460529781408184a082a0a980a25050a89184a081408184a0) = box17503_11_gram728_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9052908192a09580a9409076a2859184908460529781408184a082a0a980a25050a89184a081408184a0 box17503_11_gram728_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9052908192a09580a9409076a2859184908460529781408184a0 box17503_11_gram728_run8_eq (box17503_11_gram728_run16_eq))

def box17503_11_gram728 : Tree 11 := .close 21 0x9052908192a09580a9409076a2859184908460529781408184a082a0a980a25050a89184a081408184a0
private theorem box17503_11_gram728_checked : box17503_11_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram726_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram728_run (by decide +kernel)

def box17503_11_gram726 : Tree 11 := .split 10 0xa0814081a071904191a484a17081408187318031 8 10 (-112041907122223) box17503_11_gram727 box17503_11_gram728
private theorem box17503_11_gram726_checked : box17503_11_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram725_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram726_run box17503_11_gram726_left_eq box17503_11_gram726_right_eq box17503_11_gram727_checked box17503_11_gram728_checked

private def box17503_11_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram725_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031))).map Grid.toRows)
private def box17503_11_gram729_run0 : Option (Grid 11) := box17503_11_gram729_run0Rows.map Grid.ofRows
private theorem box17503_11_gram729_run0_eq : (box17503_11_gram725_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031)) = box17503_11_gram729_run0 := by decide +kernel

private theorem box17503_11_gram729_run : box17503_11_gram725_right.bind (run row17503Orientation.signs 8 0x904191a451a4a981408191a484a18031) = box17503_11_gram729_run0 :=
  box17503_11_gram729_run0_eq

private def box17503_11_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram729_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram729_left : Option (Grid 11) := box17503_11_gram729_leftRows.map Grid.ofRows
private theorem box17503_11_gram729_left_eq : splitChild? row17503Orientation.signs box17503_11_gram729_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram729_left := by decide +kernel

private def box17503_11_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram729_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram729_right : Option (Grid 11) := box17503_11_gram729_rightRows.map Grid.ofRows
private theorem box17503_11_gram729_right_eq : splitChild? row17503Orientation.signs box17503_11_gram729_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram729_right := by decide +kernel

private def box17503_11_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram729_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_11_gram730_run0 : Option (Grid 11) := box17503_11_gram730_run0Rows.map Grid.ofRows
private theorem box17503_11_gram730_run0_eq : (box17503_11_gram729_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram730_run0 := by decide +kernel

private theorem box17503_11_gram730_run : box17503_11_gram729_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_11_gram730_run0 :=
  box17503_11_gram730_run0_eq

private def box17503_11_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram730_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram730_left : Option (Grid 11) := box17503_11_gram730_leftRows.map Grid.ofRows
private theorem box17503_11_gram730_left_eq : splitChild? row17503Orientation.signs box17503_11_gram730_run0 0 0 1 10 (161947168607978) false = box17503_11_gram730_left := by decide +kernel

private def box17503_11_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram730_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram730_right : Option (Grid 11) := box17503_11_gram730_rightRows.map Grid.ofRows
private theorem box17503_11_gram730_right_eq : splitChild? row17503Orientation.signs box17503_11_gram730_run0 0 0 1 10 (161947168607978) true = box17503_11_gram730_right := by decide +kernel

private def box17503_11_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram730_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_11_gram731_run0 : Option (Grid 11) := box17503_11_gram731_run0Rows.map Grid.ofRows
private theorem box17503_11_gram731_run0_eq : (box17503_11_gram730_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram731_run0 := by decide +kernel

private theorem box17503_11_gram731_run : box17503_11_gram730_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram731_run0 :=
  box17503_11_gram731_run0_eq

private def box17503_11_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram731_run0 0 0 1 8 (90395700427646) false).map Grid.toRows)
private def box17503_11_gram731_left : Option (Grid 11) := box17503_11_gram731_leftRows.map Grid.ofRows
private theorem box17503_11_gram731_left_eq : splitChild? row17503Orientation.signs box17503_11_gram731_run0 0 0 1 8 (90395700427646) false = box17503_11_gram731_left := by decide +kernel

private def box17503_11_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram731_run0 0 0 1 8 (90395700427646) true).map Grid.toRows)
private def box17503_11_gram731_right : Option (Grid 11) := box17503_11_gram731_rightRows.map Grid.ofRows
private theorem box17503_11_gram731_right_eq : splitChild? row17503Orientation.signs box17503_11_gram731_run0 0 0 1 8 (90395700427646) true = box17503_11_gram731_right := by decide +kernel

private def box17503_11_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram731_left.bind (run row17503Orientation.signs 8 0xa9212180821021a9a285918484a082a0a9802180a250215051a850a8908484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram732_run0 : Option (Grid 11) := box17503_11_gram732_run0Rows.map Grid.ofRows
private theorem box17503_11_gram732_run0_eq : (box17503_11_gram731_left.bind (run row17503Orientation.signs 8 0xa9212180821021a9a285918484a082a0a9802180a250215051a850a8908484a1a08140818031)) = box17503_11_gram732_run0 := by decide +kernel

private def box17503_11_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram732_run0.bind (run row17503Orientation.signs 8 0xa9212180821021a9a285918484a082a0a9802180a250))).map Grid.toRows)
private def box17503_11_gram732_run8 : Option (Grid 11) := box17503_11_gram732_run8Rows.map Grid.ofRows
private theorem box17503_11_gram732_run8_eq : (box17503_11_gram732_run0.bind (run row17503Orientation.signs 8 0xa9212180821021a9a285918484a082a0a9802180a250)) = box17503_11_gram732_run8 := by decide +kernel

private def box17503_11_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram732_run8.bind (run row17503Orientation.signs 3 0xa92121808210))).map Grid.toRows)
private def box17503_11_gram732_run16 : Option (Grid 11) := box17503_11_gram732_run16Rows.map Grid.ofRows
private theorem box17503_11_gram732_run16_eq : (box17503_11_gram732_run8.bind (run row17503Orientation.signs 3 0xa92121808210)) = box17503_11_gram732_run16 := by decide +kernel

private theorem box17503_11_gram732_run : box17503_11_gram731_left.bind (run row17503Orientation.signs 19 0xa9212180821021a9a285918484a082a0a9802180a250215051a850a8908484a1a08140818031) = box17503_11_gram732_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa9212180821021a9a285918484a082a0a9802180a250215051a850a8908484a1a08140818031 box17503_11_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa9212180821021a9a285918484a082a0a9802180a250 box17503_11_gram732_run8_eq (box17503_11_gram732_run16_eq))

def box17503_11_gram732 : Tree 11 := .close 19 0xa9212180821021a9a285918484a082a0a9802180a250215051a850a8908484a1a08140818031
private theorem box17503_11_gram732_checked : box17503_11_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram732_run (by decide +kernel)

private def box17503_11_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram731_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a285918484a082a0a98095802180a250215051a850a8a08190818031))).map Grid.toRows)
private def box17503_11_gram733_run0 : Option (Grid 11) := box17503_11_gram733_run0Rows.map Grid.ofRows
private theorem box17503_11_gram733_run0_eq : (box17503_11_gram731_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a285918484a082a0a98095802180a250215051a850a8a08190818031)) = box17503_11_gram733_run0 := by decide +kernel

private def box17503_11_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram733_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a285918484a082a0a9809580))).map Grid.toRows)
private def box17503_11_gram733_run8 : Option (Grid 11) := box17503_11_gram733_run8Rows.map Grid.ofRows
private theorem box17503_11_gram733_run8_eq : (box17503_11_gram733_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a285918484a082a0a9809580)) = box17503_11_gram733_run8 := by decide +kernel

private def box17503_11_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram733_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052))).map Grid.toRows)
private def box17503_11_gram733_run16 : Option (Grid 11) := box17503_11_gram733_run16Rows.map Grid.ofRows
private theorem box17503_11_gram733_run16_eq : (box17503_11_gram733_run8.bind (run row17503Orientation.signs 3 0x90a2a0929052)) = box17503_11_gram733_run16 := by decide +kernel

private theorem box17503_11_gram733_run : box17503_11_gram731_right.bind (run row17503Orientation.signs 19 0x90a2a092905292a19081a285918484a082a0a98095802180a250215051a850a8a08190818031) = box17503_11_gram733_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2a092905292a19081a285918484a082a0a98095802180a250215051a850a8a08190818031 box17503_11_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2a092905292a19081a285918484a082a0a9809580 box17503_11_gram733_run8_eq (box17503_11_gram733_run16_eq))

def box17503_11_gram733 : Tree 11 := .close 19 0x90a2a092905292a19081a285918484a082a0a98095802180a250215051a850a8a08190818031
private theorem box17503_11_gram733_checked : box17503_11_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram731_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram733_run (by decide +kernel)

def box17503_11_gram731 : Tree 11 := .split 1 0x84a1 1 8 (90395700427646) box17503_11_gram732 box17503_11_gram733
private theorem box17503_11_gram731_checked : box17503_11_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram730_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram731_run box17503_11_gram731_left_eq box17503_11_gram731_right_eq box17503_11_gram732_checked box17503_11_gram733_checked

private def box17503_11_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram730_right.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0a28591a482a0a98050a8a081a041a031))).map Grid.toRows)
private def box17503_11_gram734_run0 : Option (Grid 11) := box17503_11_gram734_run0Rows.map Grid.ofRows
private theorem box17503_11_gram734_run0_eq : (box17503_11_gram730_right.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0a28591a482a0a98050a8a081a041a031)) = box17503_11_gram734_run0 := by decide +kernel

private def box17503_11_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram734_run0.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0))).map Grid.toRows)
private def box17503_11_gram734_run8 : Option (Grid 11) := box17503_11_gram734_run8Rows.map Grid.ofRows
private theorem box17503_11_gram734_run8_eq : (box17503_11_gram734_run0.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0)) = box17503_11_gram734_run8 := by decide +kernel

private def box17503_11_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram734_run8.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580))).map Grid.toRows)
private def box17503_11_gram734_run16 : Option (Grid 11) := box17503_11_gram734_run16Rows.map Grid.ofRows
private theorem box17503_11_gram734_run16_eq : (box17503_11_gram734_run8.bind (run row17503Orientation.signs 8 0xa940a92090a2a092905292a190819580)) = box17503_11_gram734_run16 := by decide +kernel

private theorem box17503_11_gram734_run : box17503_11_gram730_right.bind (run row17503Orientation.signs 24 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0a28591a482a0a98050a8a081a041a031) = box17503_11_gram734_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0a28591a482a0a98050a8a081a041a031 box17503_11_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0 box17503_11_gram734_run8_eq (box17503_11_gram734_run16_eq))

def box17503_11_gram734 : Tree 11 := .close 24 0xa940a92090a2a092905292a190819580218091a491a221a0a980a285908182a0a28591a482a0a98050a8a081a041a031
private theorem box17503_11_gram734_checked : box17503_11_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram730_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram734_run (by decide +kernel)

def box17503_11_gram730 : Tree 11 := .split 2 0x82a5a285 1 10 (161947168607978) box17503_11_gram731 box17503_11_gram734
private theorem box17503_11_gram730_checked : box17503_11_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram729_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram730_run box17503_11_gram730_left_eq box17503_11_gram730_right_eq box17503_11_gram731_checked box17503_11_gram734_checked

private def box17503_11_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram729_right.bind (run row17503Orientation.signs 6 0xa081a041a9809081408184a1))).map Grid.toRows)
private def box17503_11_gram735_run0 : Option (Grid 11) := box17503_11_gram735_run0Rows.map Grid.ofRows
private theorem box17503_11_gram735_run0_eq : (box17503_11_gram729_right.bind (run row17503Orientation.signs 6 0xa081a041a9809081408184a1)) = box17503_11_gram735_run0 := by decide +kernel

private theorem box17503_11_gram735_run : box17503_11_gram729_right.bind (run row17503Orientation.signs 6 0xa081a041a9809081408184a1) = box17503_11_gram735_run0 :=
  box17503_11_gram735_run0_eq

private def box17503_11_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram735_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram735_left : Option (Grid 11) := box17503_11_gram735_leftRows.map Grid.ofRows
private theorem box17503_11_gram735_left_eq : splitChild? row17503Orientation.signs box17503_11_gram735_run0 0 0 1 10 (161947168607978) false = box17503_11_gram735_left := by decide +kernel

private def box17503_11_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram735_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram735_right : Option (Grid 11) := box17503_11_gram735_rightRows.map Grid.ofRows
private theorem box17503_11_gram735_right_eq : splitChild? row17503Orientation.signs box17503_11_gram735_run0 0 0 1 10 (161947168607978) true = box17503_11_gram735_right := by decide +kernel

private def box17503_11_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram735_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25151a850a8a081))).map Grid.toRows)
private def box17503_11_gram736_run0 : Option (Grid 11) := box17503_11_gram736_run0Rows.map Grid.ofRows
private theorem box17503_11_gram736_run0_eq : (box17503_11_gram735_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25151a850a8a081)) = box17503_11_gram736_run0 := by decide +kernel

private def box17503_11_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram736_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859184))).map Grid.toRows)
private def box17503_11_gram736_run8 : Option (Grid 11) := box17503_11_gram736_run8Rows.map Grid.ofRows
private theorem box17503_11_gram736_run8_eq : (box17503_11_gram736_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a182a021a0a9809580a2859184)) = box17503_11_gram736_run8 := by decide +kernel

private def box17503_11_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram736_run8.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_11_gram736_run16 : Option (Grid 11) := box17503_11_gram736_run16Rows.map Grid.ofRows
private theorem box17503_11_gram736_run16_eq : (box17503_11_gram736_run8.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_11_gram736_run16 := by decide +kernel

private theorem box17503_11_gram736_run : box17503_11_gram735_left.bind (run row17503Orientation.signs 19 0xa940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25151a850a8a081) = box17503_11_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25151a850a8a081 box17503_11_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285905292a182a021a0a9809580a2859184 box17503_11_gram736_run8_eq (box17503_11_gram736_run16_eq))

def box17503_11_gram736 : Tree 11 := .close 19 0xa940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25151a850a8a081
private theorem box17503_11_gram736_checked : box17503_11_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram735_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram736_run (by decide +kernel)

private def box17503_11_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram735_right.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a28560529081408184a082a0a25050a891a4a041))).map Grid.toRows)
private def box17503_11_gram737_run0 : Option (Grid 11) := box17503_11_gram737_run0Rows.map Grid.ofRows
private theorem box17503_11_gram737_run0_eq : (box17503_11_gram735_right.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a28560529081408184a082a0a25050a891a4a041)) = box17503_11_gram737_run0 := by decide +kernel

private def box17503_11_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram737_run0.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a2856052))).map Grid.toRows)
private def box17503_11_gram737_run8 : Option (Grid 11) := box17503_11_gram737_run8Rows.map Grid.ofRows
private theorem box17503_11_gram737_run8_eq : (box17503_11_gram737_run0.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a2856052)) = box17503_11_gram737_run8 := by decide +kernel

private def box17503_11_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram737_run8.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a285))).map Grid.toRows)
private def box17503_11_gram737_run16 : Option (Grid 11) := box17503_11_gram737_run16Rows.map Grid.ofRows
private theorem box17503_11_gram737_run16_eq : (box17503_11_gram737_run8.bind (run row17503Orientation.signs 8 0xa921a940a92091a491a2905292a121a0a980a920a285)) = box17503_11_gram737_run16 := by decide +kernel

private def box17503_11_gram737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram737_run16.bind (run row17503Orientation.signs 3 0xa921a940a920))).map Grid.toRows)
private def box17503_11_gram737_run24 : Option (Grid 11) := box17503_11_gram737_run24Rows.map Grid.ofRows
private theorem box17503_11_gram737_run24_eq : (box17503_11_gram737_run16.bind (run row17503Orientation.signs 3 0xa921a940a920)) = box17503_11_gram737_run24 := by decide +kernel

private theorem box17503_11_gram737_run : box17503_11_gram735_right.bind (run row17503Orientation.signs 27 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a28560529081408184a082a0a25050a891a4a041) = box17503_11_gram737_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a28560529081408184a082a0a25050a891a4a041 box17503_11_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a2856052 box17503_11_gram737_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa921a940a92091a491a2905292a121a0a980a920a285 box17503_11_gram737_run16_eq (box17503_11_gram737_run24_eq)))

def box17503_11_gram737 : Tree 11 := .close 27 0xa921a940a92091a491a2905292a121a0a980a920a2859285906292a182a021a09580a28560529081408184a082a0a25050a891a4a041
private theorem box17503_11_gram737_checked : box17503_11_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram735_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram737_run (by decide +kernel)

def box17503_11_gram735 : Tree 11 := .split 6 0xa081a041a9809081408184a1 1 10 (161947168607978) box17503_11_gram736 box17503_11_gram737
private theorem box17503_11_gram735_checked : box17503_11_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram729_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram735_run box17503_11_gram735_left_eq box17503_11_gram735_right_eq box17503_11_gram736_checked box17503_11_gram737_checked

def box17503_11_gram729 : Tree 11 := .split 8 0x904191a451a4a981408191a484a18031 8 10 (-112041907122223) box17503_11_gram730 box17503_11_gram735
private theorem box17503_11_gram729_checked : box17503_11_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram729_run box17503_11_gram729_left_eq box17503_11_gram729_right_eq box17503_11_gram730_checked box17503_11_gram735_checked

def box17503_11_gram725 : Tree 11 := .split 0 0x0 1 8 (78286765506018) box17503_11_gram726 box17503_11_gram729
private theorem box17503_11_gram725_checked : box17503_11_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram711_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram725_run box17503_11_gram725_left_eq box17503_11_gram725_right_eq box17503_11_gram726_checked box17503_11_gram729_checked

def box17503_11_gram711 : Tree 11 := .split 0 0x0 8 10 (-124518222493662) box17503_11_gram712 box17503_11_gram725
theorem box17503_11_gram711_checked : box17503_11_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram710_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram711_run box17503_11_gram711_left_eq box17503_11_gram711_right_eq box17503_11_gram712_checked box17503_11_gram725_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
