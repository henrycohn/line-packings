module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram705_left.bind (run row17503Orientation.signs 7 0x9031938191a4a98182a5a28591a4))).map Grid.toRows)
private def box17503_6_gram706_run0 : Option (Grid 11) := box17503_6_gram706_run0Rows.map Grid.ofRows
private theorem box17503_6_gram706_run0_eq : (box17503_6_gram705_left.bind (run row17503Orientation.signs 7 0x9031938191a4a98182a5a28591a4)) = box17503_6_gram706_run0 := by decide +kernel

private theorem box17503_6_gram706_run : box17503_6_gram705_left.bind (run row17503Orientation.signs 7 0x9031938191a4a98182a5a28591a4) = box17503_6_gram706_run0 :=
  box17503_6_gram706_run0_eq

private def box17503_6_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram706_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram706_left : Option (Grid 11) := box17503_6_gram706_leftRows.map Grid.ofRows
private theorem box17503_6_gram706_left_eq : splitChild? row17503Orientation.signs box17503_6_gram706_run0 0 0 1 8 (123295766157314) false = box17503_6_gram706_left := by decide +kernel

private def box17503_6_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram706_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram706_right : Option (Grid 11) := box17503_6_gram706_rightRows.map Grid.ofRows
private theorem box17503_6_gram706_right_eq : splitChild? row17503Orientation.signs box17503_6_gram706_run0 0 0 1 8 (123295766157314) true = box17503_6_gram706_right := by decide +kernel

private def box17503_6_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram706_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_6_gram707_run0 : Option (Grid 11) := box17503_6_gram707_run0Rows.map Grid.ofRows
private theorem box17503_6_gram707_run0_eq : (box17503_6_gram706_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_6_gram707_run0 := by decide +kernel

private theorem box17503_6_gram707_run : box17503_6_gram706_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_6_gram707_run0 :=
  box17503_6_gram707_run0_eq

private def box17503_6_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram707_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram707_left : Option (Grid 11) := box17503_6_gram707_leftRows.map Grid.ofRows
private theorem box17503_6_gram707_left_eq : splitChild? row17503Orientation.signs box17503_6_gram707_run0 0 0 1 10 (159067640473903) false = box17503_6_gram707_left := by decide +kernel

private def box17503_6_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram707_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram707_right : Option (Grid 11) := box17503_6_gram707_rightRows.map Grid.ofRows
private theorem box17503_6_gram707_right_eq : splitChild? row17503Orientation.signs box17503_6_gram707_run0 0 0 1 10 (159067640473903) true = box17503_6_gram707_right := by decide +kernel

private def box17503_6_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram707_left.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_6_gram708_run0 : Option (Grid 11) := box17503_6_gram708_run0Rows.map Grid.ofRows
private theorem box17503_6_gram708_run0_eq : (box17503_6_gram707_left.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_6_gram708_run0 := by decide +kernel

private theorem box17503_6_gram708_run : box17503_6_gram707_left.bind (run row17503Orientation.signs 2 0x91a4a981) = box17503_6_gram708_run0 :=
  box17503_6_gram708_run0_eq

private def box17503_6_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram708_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram708_left : Option (Grid 11) := box17503_6_gram708_leftRows.map Grid.ofRows
private theorem box17503_6_gram708_left_eq : splitChild? row17503Orientation.signs box17503_6_gram708_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram708_left := by decide +kernel

private def box17503_6_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram708_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram708_right : Option (Grid 11) := box17503_6_gram708_rightRows.map Grid.ofRows
private theorem box17503_6_gram708_right_eq : splitChild? row17503Orientation.signs box17503_6_gram708_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram708_right := by decide +kernel

private def box17503_6_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram708_left.bind (run row17503Orientation.signs 8 0xa932a921a3212130321032a921a9a2859381a9418231321091a4a371a941218091a882a5718387a1))).map Grid.toRows)
private def box17503_6_gram709_run0 : Option (Grid 11) := box17503_6_gram709_run0Rows.map Grid.ofRows
private theorem box17503_6_gram709_run0_eq : (box17503_6_gram708_left.bind (run row17503Orientation.signs 8 0xa932a921a3212130321032a921a9a2859381a9418231321091a4a371a941218091a882a5718387a1)) = box17503_6_gram709_run0 := by decide +kernel

private def box17503_6_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram709_run0.bind (run row17503Orientation.signs 8 0xa932a921a3212130321032a921a9a2859381a94182313210))).map Grid.toRows)
private def box17503_6_gram709_run8 : Option (Grid 11) := box17503_6_gram709_run8Rows.map Grid.ofRows
private theorem box17503_6_gram709_run8_eq : (box17503_6_gram709_run0.bind (run row17503Orientation.signs 8 0xa932a921a3212130321032a921a9a2859381a94182313210)) = box17503_6_gram709_run8 := by decide +kernel

private def box17503_6_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram709_run8.bind (run row17503Orientation.signs 4 0xa932a921a3212130))).map Grid.toRows)
private def box17503_6_gram709_run16 : Option (Grid 11) := box17503_6_gram709_run16Rows.map Grid.ofRows
private theorem box17503_6_gram709_run16_eq : (box17503_6_gram709_run8.bind (run row17503Orientation.signs 4 0xa932a921a3212130)) = box17503_6_gram709_run16 := by decide +kernel

private theorem box17503_6_gram709_run : box17503_6_gram708_left.bind (run row17503Orientation.signs 20 0xa932a921a3212130321032a921a9a2859381a9418231321091a4a371a941218091a882a5718387a1) = box17503_6_gram709_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa932a921a3212130321032a921a9a2859381a9418231321091a4a371a941218091a882a5718387a1 box17503_6_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a921a3212130321032a921a9a2859381a94182313210 box17503_6_gram709_run8_eq (box17503_6_gram709_run16_eq))

def box17503_6_gram709 : Tree 11 := .close 20 0xa932a921a3212130321032a921a9a2859381a9418231321091a4a371a941218091a882a5718387a1
private theorem box17503_6_gram709_checked : box17503_6_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram709_run (by decide +kernel)

private def box17503_6_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram708_right.bind (run row17503Orientation.signs 2 0x53a891a8))).map Grid.toRows)
private def box17503_6_gram710_run0 : Option (Grid 11) := box17503_6_gram710_run0Rows.map Grid.ofRows
private theorem box17503_6_gram710_run0_eq : (box17503_6_gram708_right.bind (run row17503Orientation.signs 2 0x53a891a8)) = box17503_6_gram710_run0 := by decide +kernel

private theorem box17503_6_gram710_run : box17503_6_gram708_right.bind (run row17503Orientation.signs 2 0x53a891a8) = box17503_6_gram710_run0 :=
  box17503_6_gram710_run0_eq

private def box17503_6_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram710_run0 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram710_left : Option (Grid 11) := box17503_6_gram710_leftRows.map Grid.ofRows
private theorem box17503_6_gram710_left_eq : splitChild? row17503Orientation.signs box17503_6_gram710_run0 0 0 1 8 (110973928951480) false = box17503_6_gram710_left := by decide +kernel

private def box17503_6_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram710_run0 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram710_right : Option (Grid 11) := box17503_6_gram710_rightRows.map Grid.ofRows
private theorem box17503_6_gram710_right_eq : splitChild? row17503Orientation.signs box17503_6_gram710_run0 0 0 1 8 (110973928951480) true = box17503_6_gram710_right := by decide +kernel

private def box17503_6_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram710_left.bind (run row17503Orientation.signs 8 0x312032a92198a285a94343819281923182a02180a25050a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram711_run0 : Option (Grid 11) := box17503_6_gram711_run0Rows.map Grid.ofRows
private theorem box17503_6_gram711_run0_eq : (box17503_6_gram710_left.bind (run row17503Orientation.signs 8 0x312032a92198a285a94343819281923182a02180a25050a884a1a3819381a0818031)) = box17503_6_gram711_run0 := by decide +kernel

private def box17503_6_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram711_run0.bind (run row17503Orientation.signs 8 0x312032a92198a285a94343819281923182a0))).map Grid.toRows)
private def box17503_6_gram711_run8 : Option (Grid 11) := box17503_6_gram711_run8Rows.map Grid.ofRows
private theorem box17503_6_gram711_run8_eq : (box17503_6_gram711_run0.bind (run row17503Orientation.signs 8 0x312032a92198a285a94343819281923182a0)) = box17503_6_gram711_run8 := by decide +kernel

private def box17503_6_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram711_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_6_gram711_run16 : Option (Grid 11) := box17503_6_gram711_run16Rows.map Grid.ofRows
private theorem box17503_6_gram711_run16_eq : (box17503_6_gram711_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_6_gram711_run16 := by decide +kernel

private theorem box17503_6_gram711_run : box17503_6_gram710_left.bind (run row17503Orientation.signs 17 0x312032a92198a285a94343819281923182a02180a25050a884a1a3819381a0818031) = box17503_6_gram711_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a92198a285a94343819281923182a02180a25050a884a1a3819381a0818031 box17503_6_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a92198a285a94343819281923182a0 box17503_6_gram711_run8_eq (box17503_6_gram711_run16_eq))

def box17503_6_gram711 : Tree 11 := .close 17 0x312032a92198a285a94343819281923182a02180a25050a884a1a3819381a0818031
private theorem box17503_6_gram711_checked : box17503_6_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram710_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram711_run (by decide +kernel)

private def box17503_6_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram710_right.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a8519895a3718387a184a1a981a38193818031))).map Grid.toRows)
private def box17503_6_gram712_run0 : Option (Grid 11) := box17503_6_gram712_run0Rows.map Grid.ofRows
private theorem box17503_6_gram712_run0_eq : (box17503_6_gram710_right.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a8519895a3718387a184a1a981a38193818031)) = box17503_6_gram712_run0 := by decide +kernel

private def box17503_6_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram712_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a85198))).map Grid.toRows)
private def box17503_6_gram712_run8 : Option (Grid 11) := box17503_6_gram712_run8Rows.map Grid.ofRows
private theorem box17503_6_gram712_run8_eq : (box17503_6_gram712_run0.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a85198)) = box17503_6_gram712_run8 := by decide +kernel

private def box17503_6_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram712_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a1))).map Grid.toRows)
private def box17503_6_gram712_run16 : Option (Grid 11) := box17503_6_gram712_run16Rows.map Grid.ofRows
private theorem box17503_6_gram712_run16_eq : (box17503_6_gram712_run8.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a1)) = box17503_6_gram712_run16 := by decide +kernel

private def box17503_6_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram712_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a1))).map Grid.toRows)
private def box17503_6_gram712_run24 : Option (Grid 11) := box17503_6_gram712_run24Rows.map Grid.ofRows
private theorem box17503_6_gram712_run24_eq : (box17503_6_gram712_run16.bind (run row17503Orientation.signs 8 0x321032a92176a285619472518231648061203210605275a1)) = box17503_6_gram712_run24 := by decide +kernel

private def box17503_6_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram712_run24.bind (run row17503Orientation.signs 4 0x321032a92176a285))).map Grid.toRows)
private def box17503_6_gram712_run32 : Option (Grid 11) := box17503_6_gram712_run32Rows.map Grid.ofRows
private theorem box17503_6_gram712_run32_eq : (box17503_6_gram712_run24.bind (run row17503Orientation.signs 4 0x321032a92176a285)) = box17503_6_gram712_run32 := by decide +kernel

private theorem box17503_6_gram712_run : box17503_6_gram710_right.bind (run row17503Orientation.signs 36 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a8519895a3718387a184a1a981a38193818031) = box17503_6_gram712_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a8519895a3718387a184a1a981a38193818031 box17503_6_gram712_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a85198 box17503_6_gram712_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a1 box17503_6_gram712_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a92176a285619472518231648061203210605275a1 box17503_6_gram712_run24_eq (box17503_6_gram712_run32_eq))))

def box17503_6_gram712 : Tree 11 := .close 36 0x321032a92176a285619472518231648061203210605275a121802150519891a4a9439543504354a193814381408175a853a891a851a8519895a3718387a184a1a981a38193818031
private theorem box17503_6_gram712_checked : box17503_6_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram710_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram712_run (by decide +kernel)

def box17503_6_gram710 : Tree 11 := .split 2 0x53a891a8 1 8 (110973928951480) box17503_6_gram711 box17503_6_gram712
private theorem box17503_6_gram710_checked : box17503_6_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram708_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram710_run box17503_6_gram710_left_eq box17503_6_gram710_right_eq box17503_6_gram711_checked box17503_6_gram712_checked

def box17503_6_gram708 : Tree 11 := .split 2 0x91a4a981 8 10 (-133628207861628) box17503_6_gram709 box17503_6_gram710
private theorem box17503_6_gram708_checked : box17503_6_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram707_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram708_run box17503_6_gram708_left_eq box17503_6_gram708_right_eq box17503_6_gram709_checked box17503_6_gram710_checked

private def box17503_6_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram707_right.bind (run row17503Orientation.signs 8 0x519895a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram713_run0 : Option (Grid 11) := box17503_6_gram713_run0Rows.map Grid.ofRows
private theorem box17503_6_gram713_run0_eq : (box17503_6_gram707_right.bind (run row17503Orientation.signs 8 0x519895a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081)) = box17503_6_gram713_run0 := by decide +kernel

private def box17503_6_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram713_run0.bind (run row17503Orientation.signs 8 0x519895a3504354a193814381a371a94153a891a8))).map Grid.toRows)
private def box17503_6_gram713_run8 : Option (Grid 11) := box17503_6_gram713_run8Rows.map Grid.ofRows
private theorem box17503_6_gram713_run8_eq : (box17503_6_gram713_run0.bind (run row17503Orientation.signs 8 0x519895a3504354a193814381a371a94153a891a8)) = box17503_6_gram713_run8 := by decide +kernel

private def box17503_6_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram713_run8.bind (run row17503Orientation.signs 2 0x519895a3))).map Grid.toRows)
private def box17503_6_gram713_run16 : Option (Grid 11) := box17503_6_gram713_run16Rows.map Grid.ofRows
private theorem box17503_6_gram713_run16_eq : (box17503_6_gram713_run8.bind (run row17503Orientation.signs 2 0x519895a3)) = box17503_6_gram713_run16 := by decide +kernel

private theorem box17503_6_gram713_run : box17503_6_gram707_right.bind (run row17503Orientation.signs 18 0x519895a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081) = box17503_6_gram713_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x519895a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081 box17503_6_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x519895a3504354a193814381a371a94153a891a8 box17503_6_gram713_run8_eq (box17503_6_gram713_run16_eq))

private def box17503_6_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram713_run16 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram713_left : Option (Grid 11) := box17503_6_gram713_leftRows.map Grid.ofRows
private theorem box17503_6_gram713_left_eq : splitChild? row17503Orientation.signs box17503_6_gram713_run16 0 0 8 10 (-133628207861628) false = box17503_6_gram713_left := by decide +kernel

private def box17503_6_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram713_run16 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram713_right : Option (Grid 11) := box17503_6_gram713_rightRows.map Grid.ofRows
private theorem box17503_6_gram713_right_eq : splitChild? row17503Orientation.signs box17503_6_gram713_run16 0 0 8 10 (-133628207861628) true = box17503_6_gram713_right := by decide +kernel

private def box17503_6_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram713_left.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a891a4a2539381a371a941218053a891a882a5a28591a4718387a1a981a381))).map Grid.toRows)
private def box17503_6_gram714_run0 : Option (Grid 11) := box17503_6_gram714_run0Rows.map Grid.ofRows
private theorem box17503_6_gram714_run0_eq : (box17503_6_gram713_left.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a891a4a2539381a371a941218053a891a882a5a28591a4718387a1a981a381)) = box17503_6_gram714_run0 := by decide +kernel

private def box17503_6_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram714_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a891a4a2539381a371a941218053a8))).map Grid.toRows)
private def box17503_6_gram714_run8 : Option (Grid 11) := box17503_6_gram714_run8Rows.map Grid.ofRows
private theorem box17503_6_gram714_run8_eq : (box17503_6_gram714_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a891a4a2539381a371a941218053a8)) = box17503_6_gram714_run8 := by decide +kernel

private def box17503_6_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram714_run8.bind (run row17503Orientation.signs 5 0x93212130321032a921a9))).map Grid.toRows)
private def box17503_6_gram714_run16 : Option (Grid 11) := box17503_6_gram714_run16Rows.map Grid.ofRows
private theorem box17503_6_gram714_run16_eq : (box17503_6_gram714_run8.bind (run row17503Orientation.signs 5 0x93212130321032a921a9)) = box17503_6_gram714_run16 := by decide +kernel

private theorem box17503_6_gram714_run : box17503_6_gram713_left.bind (run row17503Orientation.signs 21 0x93212130321032a921a993a891a4a2539381a371a941218053a891a882a5a28591a4718387a1a981a381) = box17503_6_gram714_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93212130321032a921a993a891a4a2539381a371a941218053a891a882a5a28591a4718387a1a981a381 box17503_6_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321032a921a993a891a4a2539381a371a941218053a8 box17503_6_gram714_run8_eq (box17503_6_gram714_run16_eq))

def box17503_6_gram714 : Tree 11 := .close 21 0x93212130321032a921a993a891a4a2539381a371a941218053a891a882a5a28591a4718387a1a981a381
private theorem box17503_6_gram714_checked : box17503_6_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram714_run (by decide +kernel)

private def box17503_6_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram713_right.bind (run row17503Orientation.signs 8 0x619495a84251a941519891a4605254a1a94153a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram715_run0 : Option (Grid 11) := box17503_6_gram715_run0Rows.map Grid.ofRows
private theorem box17503_6_gram715_run0_eq : (box17503_6_gram713_right.bind (run row17503Orientation.signs 8 0x619495a84251a941519891a4605254a1a94153a891a851a850a8)) = box17503_6_gram715_run0 := by decide +kernel

private def box17503_6_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram715_run0.bind (run row17503Orientation.signs 5 0x619495a84251a9415198))).map Grid.toRows)
private def box17503_6_gram715_run8 : Option (Grid 11) := box17503_6_gram715_run8Rows.map Grid.ofRows
private theorem box17503_6_gram715_run8_eq : (box17503_6_gram715_run0.bind (run row17503Orientation.signs 5 0x619495a84251a9415198)) = box17503_6_gram715_run8 := by decide +kernel

private theorem box17503_6_gram715_run : box17503_6_gram713_right.bind (run row17503Orientation.signs 13 0x619495a84251a941519891a4605254a1a94153a891a851a850a8) = box17503_6_gram715_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x619495a84251a941519891a4605254a1a94153a891a851a850a8 box17503_6_gram715_run0_eq (box17503_6_gram715_run8_eq)

private def box17503_6_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram715_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram715_left : Option (Grid 11) := box17503_6_gram715_leftRows.map Grid.ofRows
private theorem box17503_6_gram715_left_eq : splitChild? row17503Orientation.signs box17503_6_gram715_run8 0 0 1 8 (110973928951480) false = box17503_6_gram715_left := by decide +kernel

private def box17503_6_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram715_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram715_right : Option (Grid 11) := box17503_6_gram715_rightRows.map Grid.ofRows
private theorem box17503_6_gram715_right_eq : splitChild? row17503Orientation.signs box17503_6_gram715_run8 0 0 1 8 (110973928951480) true = box17503_6_gram715_right := by decide +kernel

private def box17503_6_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram715_left.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a4425384a1a9814381a0819081408186718031))).map Grid.toRows)
private def box17503_6_gram716_run0 : Option (Grid 11) := box17503_6_gram716_run0Rows.map Grid.ofRows
private theorem box17503_6_gram716_run0_eq : (box17503_6_gram715_left.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a4425384a1a9814381a0819081408186718031)) = box17503_6_gram716_run0 := by decide +kernel

private def box17503_6_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram716_run0.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a44253))).map Grid.toRows)
private def box17503_6_gram716_run8 : Option (Grid 11) := box17503_6_gram716_run8Rows.map Grid.ofRows
private theorem box17503_6_gram716_run8_eq : (box17503_6_gram716_run0.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a44253)) = box17503_6_gram716_run8 := by decide +kernel

private def box17503_6_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram716_run8.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a25182516480))).map Grid.toRows)
private def box17503_6_gram716_run16 : Option (Grid 11) := box17503_6_gram716_run16Rows.map Grid.ofRows
private theorem box17503_6_gram716_run16_eq : (box17503_6_gram716_run8.bind (run row17503Orientation.signs 8 0x9280925082409520842042965092905292a1a981a25182516480)) = box17503_6_gram716_run16 := by decide +kernel

private def box17503_6_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram716_run16.bind (run row17503Orientation.signs 5 0x92809250824095208420))).map Grid.toRows)
private def box17503_6_gram716_run24 : Option (Grid 11) := box17503_6_gram716_run24Rows.map Grid.ofRows
private theorem box17503_6_gram716_run24_eq : (box17503_6_gram716_run16.bind (run row17503Orientation.signs 5 0x92809250824095208420)) = box17503_6_gram716_run24 := by decide +kernel

private theorem box17503_6_gram716_run : box17503_6_gram715_left.bind (run row17503Orientation.signs 29 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a4425384a1a9814381a0819081408186718031) = box17503_6_gram716_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a4425384a1a9814381a0819081408186718031 box17503_6_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a44253 box17503_6_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9280925082409520842042965092905292a1a981a25182516480 box17503_6_gram716_run16_eq (box17503_6_gram716_run24_eq)))

def box17503_6_gram716 : Tree 11 := .close 29 0x9280925082409520842042965092905292a1a981a251825164804280218051a850a85198a09891a4425384a1a9814381a0819081408186718031
private theorem box17503_6_gram716_checked : box17503_6_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram715_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram716_run (by decide +kernel)

private def box17503_6_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram715_right.bind (run row17503Orientation.signs 8 0x312032a921a991a4a253a94153a891a8a3819381))).map Grid.toRows)
private def box17503_6_gram717_run0 : Option (Grid 11) := box17503_6_gram717_run0Rows.map Grid.ofRows
private theorem box17503_6_gram717_run0_eq : (box17503_6_gram715_right.bind (run row17503Orientation.signs 8 0x312032a921a991a4a253a94153a891a8a3819381)) = box17503_6_gram717_run0 := by decide +kernel

private def box17503_6_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram717_run0.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_6_gram717_run8 : Option (Grid 11) := box17503_6_gram717_run8Rows.map Grid.ofRows
private theorem box17503_6_gram717_run8_eq : (box17503_6_gram717_run0.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_6_gram717_run8 := by decide +kernel

private theorem box17503_6_gram717_run : box17503_6_gram715_right.bind (run row17503Orientation.signs 10 0x312032a921a991a4a253a94153a891a8a3819381) = box17503_6_gram717_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312032a921a991a4a253a94153a891a8a3819381 box17503_6_gram717_run0_eq (box17503_6_gram717_run8_eq)

def box17503_6_gram717 : Tree 11 := .close 10 0x312032a921a991a4a253a94153a891a8a3819381
private theorem box17503_6_gram717_checked : box17503_6_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram715_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram717_run (by decide +kernel)

def box17503_6_gram715 : Tree 11 := .split 13 0x619495a84251a941519891a4605254a1a94153a891a851a850a8 1 8 (110973928951480) box17503_6_gram716 box17503_6_gram717
private theorem box17503_6_gram715_checked : box17503_6_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram713_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram715_run box17503_6_gram715_left_eq box17503_6_gram715_right_eq box17503_6_gram716_checked box17503_6_gram717_checked

def box17503_6_gram713 : Tree 11 := .split 18 0x519895a3504354a193814381a371a94153a891a891a451a4718387a184a1a981a381a081 8 10 (-133628207861628) box17503_6_gram714 box17503_6_gram715
private theorem box17503_6_gram713_checked : box17503_6_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram707_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram713_run box17503_6_gram713_left_eq box17503_6_gram713_right_eq box17503_6_gram714_checked box17503_6_gram715_checked

def box17503_6_gram707 : Tree 11 := .split 2 0x40818031 1 10 (159067640473903) box17503_6_gram708 box17503_6_gram713
private theorem box17503_6_gram707_checked : box17503_6_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram706_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram707_run box17503_6_gram707_left_eq box17503_6_gram707_right_eq box17503_6_gram708_checked box17503_6_gram713_checked

private def box17503_6_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram706_right.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a4718387a184a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram718_run0 : Option (Grid 11) := box17503_6_gram718_run0Rows.map Grid.ofRows
private theorem box17503_6_gram718_run0_eq : (box17503_6_gram706_right.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a4718387a184a140a1a981a3819381a0818031)) = box17503_6_gram718_run0 := by decide +kernel

private def box17503_6_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run0.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a47183))).map Grid.toRows)
private def box17503_6_gram718_run8 : Option (Grid 11) := box17503_6_gram718_run8Rows.map Grid.ofRows
private theorem box17503_6_gram718_run8_eq : (box17503_6_gram718_run0.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a47183)) = box17503_6_gram718_run8 := by decide +kernel

private def box17503_6_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run8.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a4))).map Grid.toRows)
private def box17503_6_gram718_run16 : Option (Grid 11) := box17503_6_gram718_run16Rows.map Grid.ofRows
private theorem box17503_6_gram718_run16_eq : (box17503_6_gram718_run8.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a4)) = box17503_6_gram718_run16 := by decide +kernel

private def box17503_6_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run16.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a4))).map Grid.toRows)
private def box17503_6_gram718_run24 : Option (Grid 11) := box17503_6_gram718_run24Rows.map Grid.ofRows
private theorem box17503_6_gram718_run24_eq : (box17503_6_gram718_run16.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a4)) = box17503_6_gram718_run24 := by decide +kernel

private def box17503_6_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run24.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a393818671))).map Grid.toRows)
private def box17503_6_gram718_run32 : Option (Grid 11) := box17503_6_gram718_run32Rows.map Grid.ofRows
private theorem box17503_6_gram718_run32_eq : (box17503_6_gram718_run24.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a393818671)) = box17503_6_gram718_run32 := by decide +kernel

private def box17503_6_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run32.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194867164806194867164806194867164806194438186716480))).map Grid.toRows)
private def box17503_6_gram718_run40 : Option (Grid 11) := box17503_6_gram718_run40Rows.map Grid.ofRows
private theorem box17503_6_gram718_run40_eq : (box17503_6_gram718_run32.bind (run row17503Orientation.signs 8 0x6194867164806194867164806194867164806194867164806194867164806194438186716480)) = box17503_6_gram718_run40 := by decide +kernel

private def box17503_6_gram718_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run40.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671))).map Grid.toRows)
private def box17503_6_gram718_run48 : Option (Grid 11) := box17503_6_gram718_run48Rows.map Grid.ofRows
private theorem box17503_6_gram718_run48_eq : (box17503_6_gram718_run40.bind (run row17503Orientation.signs 8 0x61948671648061948671648061948671648061948671)) = box17503_6_gram718_run48 := by decide +kernel

private def box17503_6_gram718_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_run48.bind (run row17503Orientation.signs 3 0x619486716480))).map Grid.toRows)
private def box17503_6_gram718_run56 : Option (Grid 11) := box17503_6_gram718_run56Rows.map Grid.ofRows
private theorem box17503_6_gram718_run56_eq : (box17503_6_gram718_run48.bind (run row17503Orientation.signs 3 0x619486716480)) = box17503_6_gram718_run56 := by decide +kernel

private theorem box17503_6_gram718_run : box17503_6_gram706_right.bind (run row17503Orientation.signs 59 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a4718387a184a140a1a981a3819381a0818031) = box17503_6_gram718_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a4718387a184a140a1a981a3819381a0818031 box17503_6_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a47183 box17503_6_gram718_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a4 box17503_6_gram718_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a4 box17503_6_gram718_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a393818671 box17503_6_gram718_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x6194867164806194867164806194867164806194867164806194867164806194438186716480 box17503_6_gram718_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x61948671648061948671648061948671648061948671 box17503_6_gram718_run48_eq (box17503_6_gram718_run56_eq)))))))

private def box17503_6_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram718_run56 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram718_left : Option (Grid 11) := box17503_6_gram718_leftRows.map Grid.ofRows
private theorem box17503_6_gram718_left_eq : splitChild? row17503Orientation.signs box17503_6_gram718_run56 0 0 1 10 (159067640473903) false = box17503_6_gram718_left := by decide +kernel

private def box17503_6_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram718_run56 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram718_right : Option (Grid 11) := box17503_6_gram718_rightRows.map Grid.ofRows
private theorem box17503_6_gram718_right_eq : splitChild? row17503Orientation.signs box17503_6_gram718_run56 0 0 1 10 (159067640473903) true = box17503_6_gram718_right := by decide +kernel

private def box17503_6_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_left.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a175a184a154a140a18671a371a9416480))).map Grid.toRows)
private def box17503_6_gram719_run0 : Option (Grid 11) := box17503_6_gram719_run0Rows.map Grid.ofRows
private theorem box17503_6_gram719_run0_eq : (box17503_6_gram718_left.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a175a184a154a140a18671a371a9416480)) = box17503_6_gram719_run0 := by decide +kernel

private def box17503_6_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram719_run0.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a1))).map Grid.toRows)
private def box17503_6_gram719_run8 : Option (Grid 11) := box17503_6_gram719_run8Rows.map Grid.ofRows
private theorem box17503_6_gram719_run8_eq : (box17503_6_gram719_run0.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a1)) = box17503_6_gram719_run8 := by decide +kernel

private def box17503_6_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram719_run8.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8))).map Grid.toRows)
private def box17503_6_gram719_run16 : Option (Grid 11) := box17503_6_gram719_run16Rows.map Grid.ofRows
private theorem box17503_6_gram719_run16_eq : (box17503_6_gram719_run8.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8)) = box17503_6_gram719_run16 := by decide +kernel

private def box17503_6_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram719_run16.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a251648021506120509861946084))).map Grid.toRows)
private def box17503_6_gram719_run24 : Option (Grid 11) := box17503_6_gram719_run24Rows.map Grid.ofRows
private theorem box17503_6_gram719_run24_eq : (box17503_6_gram719_run16.bind (run row17503Orientation.signs 8 0x609440939062605292a19381438190816571a251648021506120509861946084)) = box17503_6_gram719_run24 := by decide +kernel

private def box17503_6_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram719_run24.bind (run row17503Orientation.signs 8 0x609440939062605292a1938143819081))).map Grid.toRows)
private def box17503_6_gram719_run32 : Option (Grid 11) := box17503_6_gram719_run32Rows.map Grid.ofRows
private theorem box17503_6_gram719_run32_eq : (box17503_6_gram719_run24.bind (run row17503Orientation.signs 8 0x609440939062605292a1938143819081)) = box17503_6_gram719_run32 := by decide +kernel

private theorem box17503_6_gram719_run : box17503_6_gram718_left.bind (run row17503Orientation.signs 40 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a175a184a154a140a18671a371a9416480) = box17503_6_gram719_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a175a184a154a140a18671a371a9416480 box17503_6_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a1 box17503_6_gram719_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8 box17503_6_gram719_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x609440939062605292a19381438190816571a251648021506120509861946084 box17503_6_gram719_run24_eq (box17503_6_gram719_run32_eq))))

def box17503_6_gram719 : Tree 11 := .close 40 0x609440939062605292a19381438190816571a2516480215061205098619460849062605275a1867165716480612095a8519891a46194608492a37183504387a175a184a154a140a18671a371a9416480
private theorem box17503_6_gram719_checked : box17503_6_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram718_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram719_run (by decide +kernel)

private def box17503_6_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram718_right.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a397837183867387a184a140a1a981a3716371a0316480))).map Grid.toRows)
private def box17503_6_gram720_run0 : Option (Grid 11) := box17503_6_gram720_run0Rows.map Grid.ofRows
private theorem box17503_6_gram720_run0_eq : (box17503_6_gram718_right.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a397837183867387a184a140a1a981a3716371a0316480)) = box17503_6_gram720_run0 := by decide +kernel

private def box17503_6_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram720_run0.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a3978371838673))).map Grid.toRows)
private def box17503_6_gram720_run8 : Option (Grid 11) := box17503_6_gram720_run8Rows.map Grid.ofRows
private theorem box17503_6_gram720_run8_eq : (box17503_6_gram720_run0.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a3978371838673)) = box17503_6_gram720_run8 := by decide +kernel

private def box17503_6_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram720_run8.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a4))).map Grid.toRows)
private def box17503_6_gram720_run16 : Option (Grid 11) := box17503_6_gram720_run16Rows.map Grid.ofRows
private theorem box17503_6_gram720_run16_eq : (box17503_6_gram720_run8.bind (run row17503Orientation.signs 8 0x906260526571927172519031215061a975a893a891a8519891a4)) = box17503_6_gram720_run16 := by decide +kernel

private def box17503_6_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram720_run16.bind (run row17503Orientation.signs 5 0x90626052657192717251))).map Grid.toRows)
private def box17503_6_gram720_run24 : Option (Grid 11) := box17503_6_gram720_run24Rows.map Grid.ofRows
private theorem box17503_6_gram720_run24_eq : (box17503_6_gram720_run16.bind (run row17503Orientation.signs 5 0x90626052657192717251)) = box17503_6_gram720_run24 := by decide +kernel

private theorem box17503_6_gram720_run : box17503_6_gram718_right.bind (run row17503Orientation.signs 29 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a397837183867387a184a140a1a981a3716371a0316480) = box17503_6_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a397837183867387a184a140a1a981a3716371a0316480 box17503_6_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a3978371838673 box17503_6_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x906260526571927172519031215061a975a893a891a8519891a4 box17503_6_gram720_run16_eq (box17503_6_gram720_run24_eq)))

def box17503_6_gram720 : Tree 11 := .close 29 0x906260526571927172519031215061a975a893a891a8519891a461946084508454a392a397837183867387a184a140a1a981a3716371a0316480
private theorem box17503_6_gram720_checked : box17503_6_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram718_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram720_run (by decide +kernel)

def box17503_6_gram718 : Tree 11 := .split 59 0x61948671648061948671648061948671648061948671648061948671648061944381867164806194867164805198619495a3938186716480619460528491867164a950a891a46194a9419031503164a953a8519891a495a3a371a94175a853a891a891a4718387a184a140a1a981a3819381a0818031 1 10 (159067640473903) box17503_6_gram719 box17503_6_gram720
private theorem box17503_6_gram718_checked : box17503_6_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram718_run box17503_6_gram718_left_eq box17503_6_gram718_right_eq box17503_6_gram719_checked box17503_6_gram720_checked

def box17503_6_gram706 : Tree 11 := .split 7 0x9031938191a4a98182a5a28591a4 1 8 (123295766157314) box17503_6_gram707 box17503_6_gram718
theorem box17503_6_gram706_checked : box17503_6_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram705_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram706_run box17503_6_gram706_left_eq box17503_6_gram706_right_eq box17503_6_gram707_checked box17503_6_gram718_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
