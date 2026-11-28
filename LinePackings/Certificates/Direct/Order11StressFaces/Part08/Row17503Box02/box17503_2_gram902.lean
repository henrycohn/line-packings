module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram902_run : box17503_2_gram901_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram901_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram901_left

private def box17503_2_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram901_left 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram902_left : Option (Grid 11) := box17503_2_gram902_leftRows.map Grid.ofRows
private theorem box17503_2_gram902_left_eq : splitChild? row17503Orientation.signs box17503_2_gram901_left 0 0 8 10 (-66392500394355) false = box17503_2_gram902_left := by decide +kernel

private def box17503_2_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram901_left 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram902_right : Option (Grid 11) := box17503_2_gram902_rightRows.map Grid.ofRows
private theorem box17503_2_gram902_right_eq : splitChild? row17503Orientation.signs box17503_2_gram901_left 0 0 8 10 (-66392500394355) true = box17503_2_gram902_right := by decide +kernel

private def box17503_2_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram902_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_2_gram903_run0 : Option (Grid 11) := box17503_2_gram903_run0Rows.map Grid.ofRows
private theorem box17503_2_gram903_run0_eq : (box17503_2_gram902_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_2_gram903_run0 := by decide +kernel

private theorem box17503_2_gram903_run : box17503_2_gram902_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_2_gram903_run0 :=
  box17503_2_gram903_run0_eq

private def box17503_2_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram903_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram903_left : Option (Grid 11) := box17503_2_gram903_leftRows.map Grid.ofRows
private theorem box17503_2_gram903_left_eq : splitChild? row17503Orientation.signs box17503_2_gram903_run0 0 0 1 8 (170531361739392) false = box17503_2_gram903_left := by decide +kernel

private def box17503_2_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram903_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram903_right : Option (Grid 11) := box17503_2_gram903_rightRows.map Grid.ofRows
private theorem box17503_2_gram903_right_eq : splitChild? row17503Orientation.signs box17503_2_gram903_run0 0 0 1 8 (170531361739392) true = box17503_2_gram903_right := by decide +kernel

private def box17503_2_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram903_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram904_run0 : Option (Grid 11) := box17503_2_gram904_run0Rows.map Grid.ofRows
private theorem box17503_2_gram904_run0_eq : (box17503_2_gram903_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram904_run0 := by decide +kernel

private theorem box17503_2_gram904_run : box17503_2_gram903_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram904_run0 :=
  box17503_2_gram904_run0_eq

private def box17503_2_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram904_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram904_left : Option (Grid 11) := box17503_2_gram904_leftRows.map Grid.ofRows
private theorem box17503_2_gram904_left_eq : splitChild? row17503Orientation.signs box17503_2_gram904_run0 0 0 1 10 (156772880508141) false = box17503_2_gram904_left := by decide +kernel

private def box17503_2_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram904_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram904_right : Option (Grid 11) := box17503_2_gram904_rightRows.map Grid.ofRows
private theorem box17503_2_gram904_right_eq : splitChild? row17503Orientation.signs box17503_2_gram904_run0 0 0 1 10 (156772880508141) true = box17503_2_gram904_right := by decide +kernel

private def box17503_2_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram904_left.bind (run row17503Orientation.signs 8 0x51a454a1438151a891a484a140a1a371))).map Grid.toRows)
private def box17503_2_gram905_run0 : Option (Grid 11) := box17503_2_gram905_run0Rows.map Grid.ofRows
private theorem box17503_2_gram905_run0_eq : (box17503_2_gram904_left.bind (run row17503Orientation.signs 8 0x51a454a1438151a891a484a140a1a371)) = box17503_2_gram905_run0 := by decide +kernel

private theorem box17503_2_gram905_run : box17503_2_gram904_left.bind (run row17503Orientation.signs 8 0x51a454a1438151a891a484a140a1a371) = box17503_2_gram905_run0 :=
  box17503_2_gram905_run0_eq

private def box17503_2_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram905_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram905_left : Option (Grid 11) := box17503_2_gram905_leftRows.map Grid.ofRows
private theorem box17503_2_gram905_left_eq : splitChild? row17503Orientation.signs box17503_2_gram905_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram905_left := by decide +kernel

private def box17503_2_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram905_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram905_right : Option (Grid 11) := box17503_2_gram905_rightRows.map Grid.ofRows
private theorem box17503_2_gram905_right_eq : splitChild? row17503Orientation.signs box17503_2_gram905_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram905_right := by decide +kernel

private def box17503_2_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram905_left.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram906_run0 : Option (Grid 11) := box17503_2_gram906_run0Rows.map Grid.ofRows
private theorem box17503_2_gram906_run0_eq : (box17503_2_gram905_left.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a981a381a081)) = box17503_2_gram906_run0 := by decide +kernel

private def box17503_2_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram906_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a941))).map Grid.toRows)
private def box17503_2_gram906_run8 : Option (Grid 11) := box17503_2_gram906_run8Rows.map Grid.ofRows
private theorem box17503_2_gram906_run8_eq : (box17503_2_gram906_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a941)) = box17503_2_gram906_run8 := by decide +kernel

private def box17503_2_gram906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram906_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a985))).map Grid.toRows)
private def box17503_2_gram906_run16 : Option (Grid 11) := box17503_2_gram906_run16Rows.map Grid.ofRows
private theorem box17503_2_gram906_run16_eq : (box17503_2_gram906_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a985)) = box17503_2_gram906_run16 := by decide +kernel

private def box17503_2_gram906_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram906_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a8))).map Grid.toRows)
private def box17503_2_gram906_run24 : Option (Grid 11) := box17503_2_gram906_run24Rows.map Grid.ofRows
private theorem box17503_2_gram906_run24_eq : (box17503_2_gram906_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a941903195a8)) = box17503_2_gram906_run24 := by decide +kernel

private def box17503_2_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram906_run24.bind (run row17503Orientation.signs 3 0x9130931093a8))).map Grid.toRows)
private def box17503_2_gram906_run32 : Option (Grid 11) := box17503_2_gram906_run32Rows.map Grid.ofRows
private theorem box17503_2_gram906_run32_eq : (box17503_2_gram906_run24.bind (run row17503Orientation.signs 3 0x9130931093a8)) = box17503_2_gram906_run32 := by decide +kernel

private theorem box17503_2_gram906_run : box17503_2_gram905_left.bind (run row17503Orientation.signs 35 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a981a381a081) = box17503_2_gram906_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a981a381a081 box17503_2_gram906_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a941 box17503_2_gram906_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a985 box17503_2_gram906_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9130931093a891a4905292a1a391a251a941903195a8 box17503_2_gram906_run24_eq (box17503_2_gram906_run32_eq))))

def box17503_2_gram906 : Tree 11 := .close 35 0x9130931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a850a8a98591a451a49543504354a193814381a94153a891a851a891a484a1a981a381a081
private theorem box17503_2_gram906_checked : box17503_2_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram905_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram906_run (by decide +kernel)

private def box17503_2_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram905_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8))).map Grid.toRows)
private def box17503_2_gram907_run0 : Option (Grid 11) := box17503_2_gram907_run0Rows.map Grid.ofRows
private theorem box17503_2_gram907_run0_eq : (box17503_2_gram905_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8)) = box17503_2_gram907_run0 := by decide +kernel

private theorem box17503_2_gram907_run : box17503_2_gram905_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a251a94153a891a851a8) = box17503_2_gram907_run0 :=
  box17503_2_gram907_run0_eq

private def box17503_2_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram907_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram907_left : Option (Grid 11) := box17503_2_gram907_leftRows.map Grid.ofRows
private theorem box17503_2_gram907_left_eq : splitChild? row17503Orientation.signs box17503_2_gram907_run0 0 0 1 8 (158043378044919) false = box17503_2_gram907_left := by decide +kernel

private def box17503_2_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram907_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram907_right : Option (Grid 11) := box17503_2_gram907_rightRows.map Grid.ofRows
private theorem box17503_2_gram907_right_eq : splitChild? row17503Orientation.signs box17503_2_gram907_run0 0 0 1 8 (158043378044919) true = box17503_2_gram907_right := by decide +kernel

private def box17503_2_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram907_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943438182a0a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram908_run0 : Option (Grid 11) := box17503_2_gram908_run0Rows.map Grid.ofRows
private theorem box17503_2_gram908_run0_eq : (box17503_2_gram907_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943438182a0a985954384a1a38193814381a0818031)) = box17503_2_gram908_run0 := by decide +kernel

private def box17503_2_gram908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram908_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943438182a0))).map Grid.toRows)
private def box17503_2_gram908_run8 : Option (Grid 11) := box17503_2_gram908_run8Rows.map Grid.ofRows
private theorem box17503_2_gram908_run8_eq : (box17503_2_gram908_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a943438182a0)) = box17503_2_gram908_run8 := by decide +kernel

private def box17503_2_gram908_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram908_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_2_gram908_run16 : Option (Grid 11) := box17503_2_gram908_run16Rows.map Grid.ofRows
private theorem box17503_2_gram908_run16_eq : (box17503_2_gram908_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_2_gram908_run16 := by decide +kernel

private theorem box17503_2_gram908_run : box17503_2_gram907_left.bind (run row17503Orientation.signs 17 0x312032a921a993a8a28591a4a943438182a0a985954384a1a38193814381a0818031) = box17503_2_gram908_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a921a993a8a28591a4a943438182a0a985954384a1a38193814381a0818031 box17503_2_gram908_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a993a8a28591a4a943438182a0 box17503_2_gram908_run8_eq (box17503_2_gram908_run16_eq))

def box17503_2_gram908 : Tree 11 := .close 17 0x312032a921a993a8a28591a4a943438182a0a985954384a1a38193814381a0818031
private theorem box17503_2_gram908_checked : box17503_2_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram907_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram908_run (by decide +kernel)

private def box17503_2_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram907_right.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985a9439543a38193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram909_run0 : Option (Grid 11) := box17503_2_gram909_run0Rows.map Grid.ofRows
private theorem box17503_2_gram909_run0_eq : (box17503_2_gram907_right.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985a9439543a38193814381a08184318031)) = box17503_2_gram909_run0 := by decide +kernel

private def box17503_2_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram909_run0.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985))).map Grid.toRows)
private def box17503_2_gram909_run8 : Option (Grid 11) := box17503_2_gram909_run8Rows.map Grid.ofRows
private theorem box17503_2_gram909_run8_eq : (box17503_2_gram909_run0.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985)) = box17503_2_gram909_run8 := by decide +kernel

private def box17503_2_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram909_run8.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251))).map Grid.toRows)
private def box17503_2_gram909_run16 : Option (Grid 11) := box17503_2_gram909_run16Rows.map Grid.ofRows
private theorem box17503_2_gram909_run16_eq : (box17503_2_gram909_run8.bind (run row17503Orientation.signs 8 0x98319180931091a4905292a19081a251)) = box17503_2_gram909_run16 := by decide +kernel

private theorem box17503_2_gram909_run : box17503_2_gram907_right.bind (run row17503Orientation.signs 24 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985a9439543a38193814381a08184318031) = box17503_2_gram909_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985a9439543a38193814381a08184318031 box17503_2_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985 box17503_2_gram909_run8_eq (box17503_2_gram909_run16_eq))

def box17503_2_gram909 : Tree 11 := .close 24 0x98319180931091a4905292a19081a251a9419031215095a891a851a850a8a985a9439543a38193814381a08184318031
private theorem box17503_2_gram909_checked : box17503_2_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram907_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram909_run (by decide +kernel)

def box17503_2_gram907 : Tree 11 := .split 8 0x91a4504354a1a251a94153a891a851a8 1 8 (158043378044919) box17503_2_gram908 box17503_2_gram909
private theorem box17503_2_gram907_checked : box17503_2_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram905_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram907_run box17503_2_gram907_left_eq box17503_2_gram907_right_eq box17503_2_gram908_checked box17503_2_gram909_checked

def box17503_2_gram905 : Tree 11 := .split 8 0x51a454a1438151a891a484a140a1a371 8 10 (-79303983267753) box17503_2_gram906 box17503_2_gram907
private theorem box17503_2_gram905_checked : box17503_2_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram905_run box17503_2_gram905_left_eq box17503_2_gram905_right_eq box17503_2_gram906_checked box17503_2_gram907_checked

private def box17503_2_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram904_right.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371))).map Grid.toRows)
private def box17503_2_gram910_run0 : Option (Grid 11) := box17503_2_gram910_run0Rows.map Grid.ofRows
private theorem box17503_2_gram910_run0_eq : (box17503_2_gram904_right.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371)) = box17503_2_gram910_run0 := by decide +kernel

private def box17503_2_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram910_run0.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_2_gram910_run8 : Option (Grid 11) := box17503_2_gram910_run8Rows.map Grid.ofRows
private theorem box17503_2_gram910_run8_eq : (box17503_2_gram910_run0.bind (run row17503Orientation.signs 8 0x51a4504354a193814381a94153a891a8)) = box17503_2_gram910_run8 := by decide +kernel

private theorem box17503_2_gram910_run : box17503_2_gram904_right.bind (run row17503Orientation.signs 16 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371) = box17503_2_gram910_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371 box17503_2_gram910_run0_eq (box17503_2_gram910_run8_eq)

private def box17503_2_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram910_run8 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram910_left : Option (Grid 11) := box17503_2_gram910_leftRows.map Grid.ofRows
private theorem box17503_2_gram910_left_eq : splitChild? row17503Orientation.signs box17503_2_gram910_run8 0 0 8 10 (-79303983267753) false = box17503_2_gram910_left := by decide +kernel

private def box17503_2_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram910_run8 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram910_right : Option (Grid 11) := box17503_2_gram910_rightRows.map Grid.ofRows
private theorem box17503_2_gram910_right_eq : splitChild? row17503Orientation.signs box17503_2_gram910_run8 0 0 8 10 (-79303983267753) true = box17503_2_gram910_right := by decide +kernel

private def box17503_2_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram910_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a891a4))).map Grid.toRows)
private def box17503_2_gram911_run0 : Option (Grid 11) := box17503_2_gram911_run0Rows.map Grid.ofRows
private theorem box17503_2_gram911_run0_eq : (box17503_2_gram910_left.bind (run row17503Orientation.signs 8 0xa19491a8a985954354a1938153a891a851a891a4)) = box17503_2_gram911_run0 := by decide +kernel

private def box17503_2_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram911_run0.bind (run row17503Orientation.signs 2 0xa19491a8))).map Grid.toRows)
private def box17503_2_gram911_run8 : Option (Grid 11) := box17503_2_gram911_run8Rows.map Grid.ofRows
private theorem box17503_2_gram911_run8_eq : (box17503_2_gram911_run0.bind (run row17503Orientation.signs 2 0xa19491a8)) = box17503_2_gram911_run8 := by decide +kernel

private theorem box17503_2_gram911_run : box17503_2_gram910_left.bind (run row17503Orientation.signs 10 0xa19491a8a985954354a1938153a891a851a891a4) = box17503_2_gram911_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa19491a8a985954354a1938153a891a851a891a4 box17503_2_gram911_run0_eq (box17503_2_gram911_run8_eq)

def box17503_2_gram911 : Tree 11 := .close 10 0xa19491a8a985954354a1938153a891a851a891a4
private theorem box17503_2_gram911_checked : box17503_2_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram910_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram911_run (by decide +kernel)

private def box17503_2_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram910_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4954354a1a94193a853a891a851a850a8))).map Grid.toRows)
private def box17503_2_gram912_run0 : Option (Grid 11) := box17503_2_gram912_run0Rows.map Grid.ofRows
private theorem box17503_2_gram912_run0_eq : (box17503_2_gram910_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4954354a1a94193a853a891a851a850a8)) = box17503_2_gram912_run0 := by decide +kernel

private def box17503_2_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram912_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_2_gram912_run8 : Option (Grid 11) := box17503_2_gram912_run8Rows.map Grid.ofRows
private theorem box17503_2_gram912_run8_eq : (box17503_2_gram912_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4)) = box17503_2_gram912_run8 := by decide +kernel

private def box17503_2_gram912_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram912_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a8))).map Grid.toRows)
private def box17503_2_gram912_run16 : Option (Grid 11) := box17503_2_gram912_run16Rows.map Grid.ofRows
private theorem box17503_2_gram912_run16_eq : (box17503_2_gram912_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a8)) = box17503_2_gram912_run16 := by decide +kernel

private def box17503_2_gram912_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram912_run16.bind (run row17503Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box17503_2_gram912_run24 : Option (Grid 11) := box17503_2_gram912_run24Rows.map Grid.ofRows
private theorem box17503_2_gram912_run24_eq : (box17503_2_gram912_run16.bind (run row17503Orientation.signs 2 0x931093a8)) = box17503_2_gram912_run24 := by decide +kernel

private theorem box17503_2_gram912_run : box17503_2_gram910_right.bind (run row17503Orientation.signs 26 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4954354a1a94193a853a891a851a850a8) = box17503_2_gram912_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4954354a1a94193a853a891a851a850a8 box17503_2_gram912_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4 box17503_2_gram912_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x931093a891a4905292a1a391a251a941903195a8 box17503_2_gram912_run16_eq (box17503_2_gram912_run24_eq)))

def box17503_2_gram912 : Tree 11 := .close 26 0x931093a891a4905292a1a391a251a941903195a891a8a98591a4a94195a891a8a98591a4954354a1a94193a853a891a851a850a8
private theorem box17503_2_gram912_checked : box17503_2_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram910_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram912_run (by decide +kernel)

def box17503_2_gram910 : Tree 11 := .split 16 0x51a4504354a193814381a94153a891a851a891a451a484a140a1a981a081a371 8 10 (-79303983267753) box17503_2_gram911 box17503_2_gram912
private theorem box17503_2_gram910_checked : box17503_2_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram904_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram910_run box17503_2_gram910_left_eq box17503_2_gram910_right_eq box17503_2_gram911_checked box17503_2_gram912_checked

def box17503_2_gram904 : Tree 11 := .split 1 0x8031 1 10 (156772880508141) box17503_2_gram905 box17503_2_gram910
private theorem box17503_2_gram904_checked : box17503_2_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram903_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram904_run box17503_2_gram904_left_eq box17503_2_gram904_right_eq box17503_2_gram905_checked box17503_2_gram910_checked

private def box17503_2_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram903_right.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a0818431))).map Grid.toRows)
private def box17503_2_gram913_run0 : Option (Grid 11) := box17503_2_gram913_run0Rows.map Grid.ofRows
private theorem box17503_2_gram913_run0_eq : (box17503_2_gram903_right.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a0818431)) = box17503_2_gram913_run0 := by decide +kernel

private def box17503_2_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram913_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a1))).map Grid.toRows)
private def box17503_2_gram913_run8 : Option (Grid 11) := box17503_2_gram913_run8Rows.map Grid.ofRows
private theorem box17503_2_gram913_run8_eq : (box17503_2_gram913_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a1)) = box17503_2_gram913_run8 := by decide +kernel

private def box17503_2_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram913_run8.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a1))).map Grid.toRows)
private def box17503_2_gram913_run16 : Option (Grid 11) := box17503_2_gram913_run16Rows.map Grid.ofRows
private theorem box17503_2_gram913_run16_eq : (box17503_2_gram913_run8.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a1)) = box17503_2_gram913_run16 := by decide +kernel

private def box17503_2_gram913_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram913_run16.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a941))).map Grid.toRows)
private def box17503_2_gram913_run24 : Option (Grid 11) := box17503_2_gram913_run24Rows.map Grid.ofRows
private theorem box17503_2_gram913_run24_eq : (box17503_2_gram913_run16.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8a19891a49381a941)) = box17503_2_gram913_run24 := by decide +kernel

private def box17503_2_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram913_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_2_gram913_run32 : Option (Grid 11) := box17503_2_gram913_run32Rows.map Grid.ofRows
private theorem box17503_2_gram913_run32_eq : (box17503_2_gram913_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_2_gram913_run32 := by decide +kernel

private theorem box17503_2_gram913_run : box17503_2_gram903_right.bind (run row17503Orientation.signs 33 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a0818431) = box17503_2_gram913_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a0818431 box17503_2_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a1 box17503_2_gram913_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a1 box17503_2_gram913_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a251903195a8a19891a49381a941 box17503_2_gram913_run24_eq (box17503_2_gram913_run32_eq))))

def box17503_2_gram913 : Tree 11 := .close 33 0x905292a1a251903195a8a19891a49381a94191a8a98591a495a850a8a985954354a19381a941503153a8519891a451a454a14381a941a31091a851a884a1a0818431
private theorem box17503_2_gram913_checked : box17503_2_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram903_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram913_run (by decide +kernel)

def box17503_2_gram903 : Tree 11 := .split 1 0x51a4 1 8 (170531361739392) box17503_2_gram904 box17503_2_gram913
private theorem box17503_2_gram903_checked : box17503_2_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram902_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram903_run box17503_2_gram903_left_eq box17503_2_gram903_right_eq box17503_2_gram904_checked box17503_2_gram913_checked

private theorem box17503_2_gram914_run : box17503_2_gram902_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram902_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram902_right

private def box17503_2_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram902_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram914_left : Option (Grid 11) := box17503_2_gram914_leftRows.map Grid.ofRows
private theorem box17503_2_gram914_left_eq : splitChild? row17503Orientation.signs box17503_2_gram902_right 0 0 1 8 (170531361739392) false = box17503_2_gram914_left := by decide +kernel

private def box17503_2_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram902_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram914_right : Option (Grid 11) := box17503_2_gram914_rightRows.map Grid.ofRows
private theorem box17503_2_gram914_right_eq : splitChild? row17503Orientation.signs box17503_2_gram902_right 0 0 1 8 (170531361739392) true = box17503_2_gram914_right := by decide +kernel

private def box17503_2_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram914_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram915_run0 : Option (Grid 11) := box17503_2_gram915_run0Rows.map Grid.ofRows
private theorem box17503_2_gram915_run0_eq : (box17503_2_gram914_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram915_run0 := by decide +kernel

private theorem box17503_2_gram915_run : box17503_2_gram914_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram915_run0 :=
  box17503_2_gram915_run0_eq

private def box17503_2_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram915_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram915_left : Option (Grid 11) := box17503_2_gram915_leftRows.map Grid.ofRows
private theorem box17503_2_gram915_left_eq : splitChild? row17503Orientation.signs box17503_2_gram915_run0 0 0 1 10 (156772880508141) false = box17503_2_gram915_left := by decide +kernel

private def box17503_2_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram915_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram915_right : Option (Grid 11) := box17503_2_gram915_rightRows.map Grid.ofRows
private theorem box17503_2_gram915_right_eq : splitChild? row17503Orientation.signs box17503_2_gram915_run0 0 0 1 10 (156772880508141) true = box17503_2_gram915_right := by decide +kernel

private def box17503_2_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram915_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4))).map Grid.toRows)
private def box17503_2_gram916_run0 : Option (Grid 11) := box17503_2_gram916_run0Rows.map Grid.ofRows
private theorem box17503_2_gram916_run0_eq : (box17503_2_gram915_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4)) = box17503_2_gram916_run0 := by decide +kernel

private theorem box17503_2_gram916_run : box17503_2_gram915_left.bind (run row17503Orientation.signs 7 0x91a491839381a94191a4918351a4) = box17503_2_gram916_run0 :=
  box17503_2_gram916_run0_eq

private def box17503_2_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram916_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram916_left : Option (Grid 11) := box17503_2_gram916_leftRows.map Grid.ofRows
private theorem box17503_2_gram916_left_eq : splitChild? row17503Orientation.signs box17503_2_gram916_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram916_left := by decide +kernel

private def box17503_2_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram916_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram916_right : Option (Grid 11) := box17503_2_gram916_rightRows.map Grid.ofRows
private theorem box17503_2_gram916_right_eq : splitChild? row17503Orientation.signs box17503_2_gram916_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram916_right := by decide +kernel

private def box17503_2_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381))).map Grid.toRows)
private def box17503_2_gram917_run0 : Option (Grid 11) := box17503_2_gram917_run0Rows.map Grid.ofRows
private theorem box17503_2_gram917_run0_eq : (box17503_2_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381)) = box17503_2_gram917_run0 := by decide +kernel

private theorem box17503_2_gram917_run : box17503_2_gram916_left.bind (run row17503Orientation.signs 6 0x54a1a25153a851a884a1a381) = box17503_2_gram917_run0 :=
  box17503_2_gram917_run0_eq

private def box17503_2_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram917_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram917_left : Option (Grid 11) := box17503_2_gram917_leftRows.map Grid.ofRows
private theorem box17503_2_gram917_left_eq : splitChild? row17503Orientation.signs box17503_2_gram917_run0 0 0 1 8 (158043378044919) false = box17503_2_gram917_left := by decide +kernel

private def box17503_2_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram917_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram917_right : Option (Grid 11) := box17503_2_gram917_rightRows.map Grid.ofRows
private theorem box17503_2_gram917_right_eq : splitChild? row17503Orientation.signs box17503_2_gram917_run0 0 0 1 8 (158043378044919) true = box17503_2_gram917_right := by decide +kernel

private def box17503_2_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram917_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a9859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram918_run0 : Option (Grid 11) := box17503_2_gram918_run0Rows.map Grid.ofRows
private theorem box17503_2_gram918_run0_eq : (box17503_2_gram917_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a9859184954384a1a38193814381a0818031)) = box17503_2_gram918_run0 := by decide +kernel

private def box17503_2_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram918_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a985))).map Grid.toRows)
private def box17503_2_gram918_run8 : Option (Grid 11) := box17503_2_gram918_run8Rows.map Grid.ofRows
private theorem box17503_2_gram918_run8_eq : (box17503_2_gram918_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a985)) = box17503_2_gram918_run8 := by decide +kernel

private def box17503_2_gram918_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram918_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a985a2859285))).map Grid.toRows)
private def box17503_2_gram918_run16 : Option (Grid 11) := box17503_2_gram918_run16Rows.map Grid.ofRows
private theorem box17503_2_gram918_run16_eq : (box17503_2_gram918_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a985a2859285)) = box17503_2_gram918_run16 := by decide +kernel

private theorem box17503_2_gram918_run : box17503_2_gram917_left.bind (run row17503Orientation.signs 23 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a9859184954384a1a38193814381a0818031) = box17503_2_gram918_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a9859184954384a1a38193814381a0818031 box17503_2_gram918_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a985 box17503_2_gram918_run8_eq (box17503_2_gram918_run16_eq))

def box17503_2_gram918 : Tree 11 := .close 23 0x312032a921a993a8a985a285928591a4a9439543a9819381438182a0a9859184954384a1a38193814381a0818031
private theorem box17503_2_gram918_checked : box17503_2_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram917_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram918_run (by decide +kernel)

private def box17503_2_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram917_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram919_run0 : Option (Grid 11) := box17503_2_gram919_run0Rows.map Grid.ofRows
private theorem box17503_2_gram919_run0_eq : (box17503_2_gram917_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943954384a1a981a38193814381a0818031)) = box17503_2_gram919_run0 := by decide +kernel

private def box17503_2_gram919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram919_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943))).map Grid.toRows)
private def box17503_2_gram919_run8 : Option (Grid 11) := box17503_2_gram919_run8Rows.map Grid.ofRows
private theorem box17503_2_gram919_run8_eq : (box17503_2_gram919_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943)) = box17503_2_gram919_run8 := by decide +kernel

private def box17503_2_gram919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram919_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a2859285))).map Grid.toRows)
private def box17503_2_gram919_run16 : Option (Grid 11) := box17503_2_gram919_run16Rows.map Grid.ofRows
private theorem box17503_2_gram919_run16_eq : (box17503_2_gram919_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a2859285)) = box17503_2_gram919_run16 := by decide +kernel

private theorem box17503_2_gram919_run : box17503_2_gram917_right.bind (run row17503Orientation.signs 22 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943954384a1a981a38193814381a0818031) = box17503_2_gram919_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943954384a1a981a38193814381a0818031 box17503_2_gram919_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943 box17503_2_gram919_run8_eq (box17503_2_gram919_run16_eq))

def box17503_2_gram919 : Tree 11 := .close 22 0x312032a921a993a8a285928591a4a943438182a093a8a9859183a943954384a1a981a38193814381a0818031
private theorem box17503_2_gram919_checked : box17503_2_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram917_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram919_run (by decide +kernel)

def box17503_2_gram917 : Tree 11 := .split 6 0x54a1a25153a851a884a1a381 1 8 (158043378044919) box17503_2_gram918 box17503_2_gram919
private theorem box17503_2_gram917_checked : box17503_2_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram916_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram917_run box17503_2_gram917_left_eq box17503_2_gram917_right_eq box17503_2_gram918_checked box17503_2_gram919_checked

private def box17503_2_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram916_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_2_gram920_run0 : Option (Grid 11) := box17503_2_gram920_run0Rows.map Grid.ofRows
private theorem box17503_2_gram920_run0_eq : (box17503_2_gram916_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_2_gram920_run0 := by decide +kernel

private theorem box17503_2_gram920_run : box17503_2_gram916_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_2_gram920_run0 :=
  box17503_2_gram920_run0_eq

private def box17503_2_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram920_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram920_left : Option (Grid 11) := box17503_2_gram920_leftRows.map Grid.ofRows
private theorem box17503_2_gram920_left_eq : splitChild? row17503Orientation.signs box17503_2_gram920_run0 0 0 1 8 (158043378044919) false = box17503_2_gram920_left := by decide +kernel

private def box17503_2_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram920_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram920_right : Option (Grid 11) := box17503_2_gram920_rightRows.map Grid.ofRows
private theorem box17503_2_gram920_right_eq : splitChild? row17503Orientation.signs box17503_2_gram920_run0 0 0 1 8 (158043378044919) true = box17503_2_gram920_right := by decide +kernel

private def box17503_2_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram920_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram921_run0 : Option (Grid 11) := box17503_2_gram921_run0Rows.map Grid.ofRows
private theorem box17503_2_gram921_run0_eq : (box17503_2_gram920_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a8918484a1a381a0818031)) = box17503_2_gram921_run0 := by decide +kernel

private def box17503_2_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram921_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381))).map Grid.toRows)
private def box17503_2_gram921_run8 : Option (Grid 11) := box17503_2_gram921_run8Rows.map Grid.ofRows
private theorem box17503_2_gram921_run8_eq : (box17503_2_gram921_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a985a2859285a943954354a193814381)) = box17503_2_gram921_run8 := by decide +kernel

private def box17503_2_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram921_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a298))).map Grid.toRows)
private def box17503_2_gram921_run16 : Option (Grid 11) := box17503_2_gram921_run16Rows.map Grid.ofRows
private theorem box17503_2_gram921_run16_eq : (box17503_2_gram921_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a298)) = box17503_2_gram921_run16 := by decide +kernel

private theorem box17503_2_gram921_run : box17503_2_gram920_left.bind (run row17503Orientation.signs 21 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a8918484a1a381a0818031) = box17503_2_gram921_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a8918484a1a381a0818031 box17503_2_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a8a298a985a2859285a943954354a193814381 box17503_2_gram921_run8_eq (box17503_2_gram921_run16_eq))

def box17503_2_gram921 : Tree 11 := .close 21 0x312032a921a993a8a298a985a2859285a943954354a193814381a94182a053a8918484a1a381a0818031
private theorem box17503_2_gram921_checked : box17503_2_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram920_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram921_run (by decide +kernel)

private def box17503_2_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram920_right.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram922_run0 : Option (Grid 11) := box17503_2_gram922_run0Rows.map Grid.ofRows
private theorem box17503_2_gram922_run0_eq : (box17503_2_gram920_right.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a851a89184918384a1a3819381a0818031)) = box17503_2_gram922_run0 := by decide +kernel

private def box17503_2_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram922_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a8))).map Grid.toRows)
private def box17503_2_gram922_run8 : Option (Grid 11) := box17503_2_gram922_run8Rows.map Grid.ofRows
private theorem box17503_2_gram922_run8_eq : (box17503_2_gram922_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a8)) = box17503_2_gram922_run8 := by decide +kernel

private def box17503_2_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram922_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943))).map Grid.toRows)
private def box17503_2_gram922_run16 : Option (Grid 11) := box17503_2_gram922_run16Rows.map Grid.ofRows
private theorem box17503_2_gram922_run16_eq : (box17503_2_gram922_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943)) = box17503_2_gram922_run16 := by decide +kernel

private def box17503_2_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram922_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a9))).map Grid.toRows)
private def box17503_2_gram922_run24 : Option (Grid 11) := box17503_2_gram922_run24Rows.map Grid.ofRows
private theorem box17503_2_gram922_run24_eq : (box17503_2_gram922_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a1a2912130321032a9)) = box17503_2_gram922_run24 := by decide +kernel

private theorem box17503_2_gram922_run : box17503_2_gram920_right.bind (run row17503Orientation.signs 32 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a851a89184918384a1a3819381a0818031) = box17503_2_gram922_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a851a89184918384a1a3819381a0818031 box17503_2_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a8 box17503_2_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943 box17503_2_gram922_run16_eq (box17503_2_gram922_run24_eq)))

def box17503_2_gram922 : Tree 11 := .close 32 0x4392934292a142a1a2912130321032a921a993a8a2984298a985a2859285a943954354a193814381a94182a021a053a851a89184918384a1a3819381a0818031
private theorem box17503_2_gram922_checked : box17503_2_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram920_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram922_run (by decide +kernel)

def box17503_2_gram920 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (158043378044919) box17503_2_gram921 box17503_2_gram922
private theorem box17503_2_gram920_checked : box17503_2_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram916_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram920_run box17503_2_gram920_left_eq box17503_2_gram920_right_eq box17503_2_gram921_checked box17503_2_gram922_checked

def box17503_2_gram916 : Tree 11 := .split 7 0x91a491839381a94191a4918351a4 8 10 (-53481017520957) box17503_2_gram917 box17503_2_gram920
private theorem box17503_2_gram916_checked : box17503_2_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram915_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram916_run box17503_2_gram916_left_eq box17503_2_gram916_right_eq box17503_2_gram917_checked box17503_2_gram920_checked

private def box17503_2_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram915_right.bind (run row17503Orientation.signs 8 0x903184a591a454a19381a94191a451a4918354a151a851a4a371))).map Grid.toRows)
private def box17503_2_gram923_run0 : Option (Grid 11) := box17503_2_gram923_run0Rows.map Grid.ofRows
private theorem box17503_2_gram923_run0_eq : (box17503_2_gram915_right.bind (run row17503Orientation.signs 8 0x903184a591a454a19381a94191a451a4918354a151a851a4a371)) = box17503_2_gram923_run0 := by decide +kernel

private def box17503_2_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram923_run0.bind (run row17503Orientation.signs 5 0x903184a591a454a19381))).map Grid.toRows)
private def box17503_2_gram923_run8 : Option (Grid 11) := box17503_2_gram923_run8Rows.map Grid.ofRows
private theorem box17503_2_gram923_run8_eq : (box17503_2_gram923_run0.bind (run row17503Orientation.signs 5 0x903184a591a454a19381)) = box17503_2_gram923_run8 := by decide +kernel

private theorem box17503_2_gram923_run : box17503_2_gram915_right.bind (run row17503Orientation.signs 13 0x903184a591a454a19381a94191a451a4918354a151a851a4a371) = box17503_2_gram923_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x903184a591a454a19381a94191a451a4918354a151a851a4a371 box17503_2_gram923_run0_eq (box17503_2_gram923_run8_eq)

private def box17503_2_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram923_run8 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram923_left : Option (Grid 11) := box17503_2_gram923_leftRows.map Grid.ofRows
private theorem box17503_2_gram923_left_eq : splitChild? row17503Orientation.signs box17503_2_gram923_run8 0 0 8 10 (-53481017520957) false = box17503_2_gram923_left := by decide +kernel

private def box17503_2_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram923_run8 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram923_right : Option (Grid 11) := box17503_2_gram923_rightRows.map Grid.ofRows
private theorem box17503_2_gram923_right_eq : splitChild? row17503Orientation.signs box17503_2_gram923_run8 0 0 8 10 (-53481017520957) true = box17503_2_gram923_right := by decide +kernel

private def box17503_2_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram923_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081))).map Grid.toRows)
private def box17503_2_gram924_run0 : Option (Grid 11) := box17503_2_gram924_run0Rows.map Grid.ofRows
private theorem box17503_2_gram924_run0_eq : (box17503_2_gram923_left.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081)) = box17503_2_gram924_run0 := by decide +kernel

private def box17503_2_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a941))).map Grid.toRows)
private def box17503_2_gram924_run8 : Option (Grid 11) := box17503_2_gram924_run8Rows.map Grid.ofRows
private theorem box17503_2_gram924_run8_eq : (box17503_2_gram924_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a941)) = box17503_2_gram924_run8 := by decide +kernel

private def box17503_2_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a45043))).map Grid.toRows)
private def box17503_2_gram924_run16 : Option (Grid 11) := box17503_2_gram924_run16Rows.map Grid.ofRows
private theorem box17503_2_gram924_run16_eq : (box17503_2_gram924_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a45043)) = box17503_2_gram924_run16 := by decide +kernel

private def box17503_2_gram924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a9859543))).map Grid.toRows)
private def box17503_2_gram924_run24 : Option (Grid 11) := box17503_2_gram924_run24Rows.map Grid.ofRows
private theorem box17503_2_gram924_run24_eq : (box17503_2_gram924_run16.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a9859543)) = box17503_2_gram924_run24 := by decide +kernel

private def box17503_2_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381))).map Grid.toRows)
private def box17503_2_gram924_run32 : Option (Grid 11) := box17503_2_gram924_run32Rows.map Grid.ofRows
private theorem box17503_2_gram924_run32_eq : (box17503_2_gram924_run24.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381)) = box17503_2_gram924_run32 := by decide +kernel

private def box17503_2_gram924_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run32.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_2_gram924_run40 : Option (Grid 11) := box17503_2_gram924_run40Rows.map Grid.ofRows
private theorem box17503_2_gram924_run40_eq : (box17503_2_gram924_run32.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a4)) = box17503_2_gram924_run40 := by decide +kernel

private def box17503_2_gram924_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run40.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a8))).map Grid.toRows)
private def box17503_2_gram924_run48 : Option (Grid 11) := box17503_2_gram924_run48Rows.map Grid.ofRows
private theorem box17503_2_gram924_run48_eq : (box17503_2_gram924_run40.bind (run row17503Orientation.signs 8 0x31909130931093a891a49052a391a9419231903195a893a8)) = box17503_2_gram924_run48 := by decide +kernel

private def box17503_2_gram924_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram924_run48.bind (run row17503Orientation.signs 4 0x31909130931093a8))).map Grid.toRows)
private def box17503_2_gram924_run56 : Option (Grid 11) := box17503_2_gram924_run56Rows.map Grid.ofRows
private theorem box17503_2_gram924_run56_eq : (box17503_2_gram924_run48.bind (run row17503Orientation.signs 4 0x31909130931093a8)) = box17503_2_gram924_run56 := by decide +kernel

private theorem box17503_2_gram924_run : box17503_2_gram923_left.bind (run row17503Orientation.signs 60 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081) = box17503_2_gram924_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081 box17503_2_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a941 box17503_2_gram924_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a45043 box17503_2_gram924_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a9859543 box17503_2_gram924_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381 box17503_2_gram924_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a4 box17503_2_gram924_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x31909130931093a891a49052a391a9419231903195a893a8 box17503_2_gram924_run48_eq (box17503_2_gram924_run56_eq)))))))

def box17503_2_gram924 : Tree 11 := .close 60 0x31909130931093a891a49052a391a9419231903195a893a891a8a98591a4a94195a891a8a98591a495439381a94191a8a98591a495439381a94191a8a98591a495434381a985954384a154a1438193a850a884a551a4504354a14381a94184a591a451a454a1a94153a891a851a891a484a140a1a981a081
private theorem box17503_2_gram924_checked : box17503_2_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram923_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram924_run (by decide +kernel)

private def box17503_2_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram923_right.bind (run row17503Orientation.signs 3 0xa25151a884a1))).map Grid.toRows)
private def box17503_2_gram925_run0 : Option (Grid 11) := box17503_2_gram925_run0Rows.map Grid.ofRows
private theorem box17503_2_gram925_run0_eq : (box17503_2_gram923_right.bind (run row17503Orientation.signs 3 0xa25151a884a1)) = box17503_2_gram925_run0 := by decide +kernel

private theorem box17503_2_gram925_run : box17503_2_gram923_right.bind (run row17503Orientation.signs 3 0xa25151a884a1) = box17503_2_gram925_run0 :=
  box17503_2_gram925_run0_eq

private def box17503_2_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram925_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram925_left : Option (Grid 11) := box17503_2_gram925_leftRows.map Grid.ofRows
private theorem box17503_2_gram925_left_eq : splitChild? row17503Orientation.signs box17503_2_gram925_run0 0 0 1 8 (158043378044919) false = box17503_2_gram925_left := by decide +kernel

private def box17503_2_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram925_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram925_right : Option (Grid 11) := box17503_2_gram925_rightRows.map Grid.ofRows
private theorem box17503_2_gram925_right_eq : splitChild? row17503Orientation.signs box17503_2_gram925_run0 0 0 1 8 (158043378044919) true = box17503_2_gram925_right := by decide +kernel

private def box17503_2_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram925_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a891849084918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram926_run0 : Option (Grid 11) := box17503_2_gram926_run0Rows.map Grid.ofRows
private theorem box17503_2_gram926_run0_eq : (box17503_2_gram925_left.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a891849084918384a140a1a381a0818031)) = box17503_2_gram926_run0 := by decide +kernel

private def box17503_2_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram926_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a8))).map Grid.toRows)
private def box17503_2_gram926_run8 : Option (Grid 11) := box17503_2_gram926_run8Rows.map Grid.ofRows
private theorem box17503_2_gram926_run8_eq : (box17503_2_gram926_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a8)) = box17503_2_gram926_run8 := by decide +kernel

private def box17503_2_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram926_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a9439543))).map Grid.toRows)
private def box17503_2_gram926_run16 : Option (Grid 11) := box17503_2_gram926_run16Rows.map Grid.ofRows
private theorem box17503_2_gram926_run16_eq : (box17503_2_gram926_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a9439543)) = box17503_2_gram926_run16 := by decide +kernel

private theorem box17503_2_gram926_run : box17503_2_gram925_left.bind (run row17503Orientation.signs 24 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a891849084918384a140a1a381a0818031) = box17503_2_gram926_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a891849084918384a140a1a381a0818031 box17503_2_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a8 box17503_2_gram926_run8_eq (box17503_2_gram926_run16_eq))

def box17503_2_gram926 : Tree 11 := .close 24 0x80944093905295a893a89285a943954354a193814381a94182a053a851a850a891849084918384a140a1a381a0818031
private theorem box17503_2_gram926_checked : box17503_2_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram926_run (by decide +kernel)

private def box17503_2_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram925_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a150a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram927_run0 : Option (Grid 11) := box17503_2_gram927_run0Rows.map Grid.ofRows
private theorem box17503_2_gram927_run0_eq : (box17503_2_gram925_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a150a140a1a981a38193814381a0818031)) = box17503_2_gram927_run0 := by decide +kernel

private def box17503_2_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram927_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a1))).map Grid.toRows)
private def box17503_2_gram927_run8 : Option (Grid 11) := box17503_2_gram927_run8Rows.map Grid.ofRows
private theorem box17503_2_gram927_run8_eq : (box17503_2_gram927_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a1)) = box17503_2_gram927_run8 := by decide +kernel

private def box17503_2_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram927_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a943))).map Grid.toRows)
private def box17503_2_gram927_run16 : Option (Grid 11) := box17503_2_gram927_run16Rows.map Grid.ofRows
private theorem box17503_2_gram927_run16_eq : (box17503_2_gram927_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a251213032a995a893a8a285a943)) = box17503_2_gram927_run16 := by decide +kernel

private def box17503_2_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram927_run16.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_2_gram927_run24 : Option (Grid 11) := box17503_2_gram927_run24Rows.map Grid.ofRows
private theorem box17503_2_gram927_run24_eq : (box17503_2_gram927_run16.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_2_gram927_run24 := by decide +kernel

private theorem box17503_2_gram927_run : box17503_2_gram925_right.bind (run row17503Orientation.signs 27 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a150a140a1a981a38193814381a0818031) = box17503_2_gram927_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a150a140a1a981a38193814381a0818031 box17503_2_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a1 box17503_2_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a1a251213032a995a893a8a285a943 box17503_2_gram927_run16_eq (box17503_2_gram927_run24_eq)))

def box17503_2_gram927 : Tree 11 := .close 27 0x80944093905292a1a251213032a995a893a8a285a9439543438182a093a853a850a8a94384a150a140a1a981a38193814381a0818031
private theorem box17503_2_gram927_checked : box17503_2_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram925_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram927_run (by decide +kernel)

def box17503_2_gram925 : Tree 11 := .split 3 0xa25151a884a1 1 8 (158043378044919) box17503_2_gram926 box17503_2_gram927
private theorem box17503_2_gram925_checked : box17503_2_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram923_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram925_run box17503_2_gram925_left_eq box17503_2_gram925_right_eq box17503_2_gram926_checked box17503_2_gram927_checked

def box17503_2_gram923 : Tree 11 := .split 13 0x903184a591a454a19381a94191a451a4918354a151a851a4a371 8 10 (-53481017520957) box17503_2_gram924 box17503_2_gram925
private theorem box17503_2_gram923_checked : box17503_2_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram915_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram923_run box17503_2_gram923_left_eq box17503_2_gram923_right_eq box17503_2_gram924_checked box17503_2_gram925_checked

def box17503_2_gram915 : Tree 11 := .split 1 0x8031 1 10 (156772880508141) box17503_2_gram916 box17503_2_gram923
private theorem box17503_2_gram915_checked : box17503_2_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram914_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram915_run box17503_2_gram915_left_eq box17503_2_gram915_right_eq box17503_2_gram916_checked box17503_2_gram923_checked

private def box17503_2_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram914_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031))).map Grid.toRows)
private def box17503_2_gram928_run0 : Option (Grid 11) := box17503_2_gram928_run0Rows.map Grid.ofRows
private theorem box17503_2_gram928_run0_eq : (box17503_2_gram914_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031)) = box17503_2_gram928_run0 := by decide +kernel

private theorem box17503_2_gram928_run : box17503_2_gram914_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031) = box17503_2_gram928_run0 :=
  box17503_2_gram928_run0_eq

private def box17503_2_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram928_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram928_left : Option (Grid 11) := box17503_2_gram928_leftRows.map Grid.ofRows
private theorem box17503_2_gram928_left_eq : splitChild? row17503Orientation.signs box17503_2_gram928_run0 0 0 1 10 (156772880508141) false = box17503_2_gram928_left := by decide +kernel

private def box17503_2_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram928_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram928_right : Option (Grid 11) := box17503_2_gram928_rightRows.map Grid.ofRows
private theorem box17503_2_gram928_right_eq : splitChild? row17503Orientation.signs box17503_2_gram928_run0 0 0 1 10 (156772880508141) true = box17503_2_gram928_right := by decide +kernel

private def box17503_2_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram928_left.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1a94151a891a451a484a140a1a371a941))).map Grid.toRows)
private def box17503_2_gram929_run0 : Option (Grid 11) := box17503_2_gram929_run0Rows.map Grid.ofRows
private theorem box17503_2_gram929_run0_eq : (box17503_2_gram928_left.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1a94151a891a451a484a140a1a371a941)) = box17503_2_gram929_run0 := by decide +kernel

private def box17503_2_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram929_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1))).map Grid.toRows)
private def box17503_2_gram929_run8 : Option (Grid 11) := box17503_2_gram929_run8Rows.map Grid.ofRows
private theorem box17503_2_gram929_run8_eq : (box17503_2_gram929_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1)) = box17503_2_gram929_run8 := by decide +kernel

private def box17503_2_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram929_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a49183))).map Grid.toRows)
private def box17503_2_gram929_run16 : Option (Grid 11) := box17503_2_gram929_run16Rows.map Grid.ofRows
private theorem box17503_2_gram929_run16_eq : (box17503_2_gram929_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a49183)) = box17503_2_gram929_run16 := by decide +kernel

private def box17503_2_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram929_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a941))).map Grid.toRows)
private def box17503_2_gram929_run24 : Option (Grid 11) := box17503_2_gram929_run24Rows.map Grid.ofRows
private theorem box17503_2_gram929_run24_eq : (box17503_2_gram929_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a941)) = box17503_2_gram929_run24 := by decide +kernel

private theorem box17503_2_gram929_run : box17503_2_gram928_left.bind (run row17503Orientation.signs 32 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1a94151a891a451a484a140a1a371a941) = box17503_2_gram929_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1a94151a891a451a484a140a1a371a941 box17503_2_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1 box17503_2_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a49183 box17503_2_gram929_run16_eq (box17503_2_gram929_run24_eq)))

private def box17503_2_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram929_run24 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram929_left : Option (Grid 11) := box17503_2_gram929_leftRows.map Grid.ofRows
private theorem box17503_2_gram929_left_eq : splitChild? row17503Orientation.signs box17503_2_gram929_run24 0 0 8 10 (-53481017520957) false = box17503_2_gram929_left := by decide +kernel

private def box17503_2_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram929_run24 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram929_right : Option (Grid 11) := box17503_2_gram929_rightRows.map Grid.ofRows
private theorem box17503_2_gram929_right_eq : splitChild? row17503Orientation.signs box17503_2_gram929_run24 0 0 8 10 (-53481017520957) true = box17503_2_gram929_right := by decide +kernel

private def box17503_2_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram929_left.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4954354a14381a941503153a891a851a8))).map Grid.toRows)
private def box17503_2_gram930_run0 : Option (Grid 11) := box17503_2_gram930_run0Rows.map Grid.ofRows
private theorem box17503_2_gram930_run0_eq : (box17503_2_gram929_left.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4954354a14381a941503153a891a851a8)) = box17503_2_gram930_run0 := by decide +kernel

private def box17503_2_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram930_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4))).map Grid.toRows)
private def box17503_2_gram930_run8 : Option (Grid 11) := box17503_2_gram930_run8Rows.map Grid.ofRows
private theorem box17503_2_gram930_run8_eq : (box17503_2_gram930_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4)) = box17503_2_gram930_run8 := by decide +kernel

private def box17503_2_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram930_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1))).map Grid.toRows)
private def box17503_2_gram930_run16 : Option (Grid 11) := box17503_2_gram930_run16Rows.map Grid.ofRows
private theorem box17503_2_gram930_run16_eq : (box17503_2_gram930_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a941903195a893a8509891a451a4905292a1)) = box17503_2_gram930_run16 := by decide +kernel

private def box17503_2_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram930_run16.bind (run row17503Orientation.signs 4 0x905292a1a251a941))).map Grid.toRows)
private def box17503_2_gram930_run24 : Option (Grid 11) := box17503_2_gram930_run24Rows.map Grid.ofRows
private theorem box17503_2_gram930_run24_eq : (box17503_2_gram930_run16.bind (run row17503Orientation.signs 4 0x905292a1a251a941)) = box17503_2_gram930_run24 := by decide +kernel

private theorem box17503_2_gram930_run : box17503_2_gram929_left.bind (run row17503Orientation.signs 28 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4954354a14381a941503153a891a851a8) = box17503_2_gram930_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4954354a14381a941503153a891a851a8 box17503_2_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4 box17503_2_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a251a941903195a893a8509891a451a4905292a1 box17503_2_gram930_run16_eq (box17503_2_gram930_run24_eq)))

def box17503_2_gram930 : Tree 11 := .close 28 0x905292a1a251a941903195a893a8509891a451a4905292a1a251a941903195a891a850a8a98591a4954354a14381a941503153a891a851a8
private theorem box17503_2_gram930_checked : box17503_2_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram929_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram930_run (by decide +kernel)

private def box17503_2_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram929_right.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381a94193a853a851a884a591a49183a941))).map Grid.toRows)
private def box17503_2_gram931_run0 : Option (Grid 11) := box17503_2_gram931_run0Rows.map Grid.ofRows
private theorem box17503_2_gram931_run0_eq : (box17503_2_gram929_right.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381a94193a853a851a884a591a49183a941)) = box17503_2_gram931_run0 := by decide +kernel

private def box17503_2_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run0.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381))).map Grid.toRows)
private def box17503_2_gram931_run8 : Option (Grid 11) := box17503_2_gram931_run8Rows.map Grid.ofRows
private theorem box17503_2_gram931_run8_eq : (box17503_2_gram931_run0.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381)) = box17503_2_gram931_run8 := by decide +kernel

private def box17503_2_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run8.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a8))).map Grid.toRows)
private def box17503_2_gram931_run16 : Option (Grid 11) := box17503_2_gram931_run16Rows.map Grid.ofRows
private theorem box17503_2_gram931_run16_eq : (box17503_2_gram931_run8.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a8)) = box17503_2_gram931_run16 := by decide +kernel

private def box17503_2_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run16.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8))).map Grid.toRows)
private def box17503_2_gram931_run24 : Option (Grid 11) := box17503_2_gram931_run24Rows.map Grid.ofRows
private theorem box17503_2_gram931_run24_eq : (box17503_2_gram931_run16.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8)) = box17503_2_gram931_run24 := by decide +kernel

private def box17503_2_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run24.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a49052))).map Grid.toRows)
private def box17503_2_gram931_run32 : Option (Grid 11) := box17503_2_gram931_run32Rows.map Grid.ofRows
private theorem box17503_2_gram931_run32_eq : (box17503_2_gram931_run24.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a49052)) = box17503_2_gram931_run32 := by decide +kernel

private def box17503_2_gram931_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run32.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251))).map Grid.toRows)
private def box17503_2_gram931_run40 : Option (Grid 11) := box17503_2_gram931_run40Rows.map Grid.ofRows
private theorem box17503_2_gram931_run40_eq : (box17503_2_gram931_run32.bind (run row17503Orientation.signs 8 0x9052925192313290215093a85098905292a1a391a251)) = box17503_2_gram931_run40 := by decide +kernel

private def box17503_2_gram931_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram931_run40.bind (run row17503Orientation.signs 3 0x905292519231))).map Grid.toRows)
private def box17503_2_gram931_run48 : Option (Grid 11) := box17503_2_gram931_run48Rows.map Grid.ofRows
private theorem box17503_2_gram931_run48_eq : (box17503_2_gram931_run40.bind (run row17503Orientation.signs 3 0x905292519231)) = box17503_2_gram931_run48 := by decide +kernel

private theorem box17503_2_gram931_run : box17503_2_gram929_right.bind (run row17503Orientation.signs 51 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381a94193a853a851a884a591a49183a941) = box17503_2_gram931_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381a94193a853a851a884a591a49183a941 box17503_2_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381 box17503_2_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a8 box17503_2_gram931_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8 box17503_2_gram931_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a49052 box17503_2_gram931_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x9052925192313290215093a85098905292a1a391a251 box17503_2_gram931_run40_eq (box17503_2_gram931_run48_eq))))))

def box17503_2_gram931 : Tree 11 := .close 51 0x9052925192313290215093a85098905292a1a391a251a941903195a893a8509891a451a4905254a192a1a391a251a941903195a891a8a98591a451a4504354a14381a94195a884a5a98591a451a49183954354a14381a94193a853a851a884a591a49183a941
private theorem box17503_2_gram931_checked : box17503_2_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram929_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram931_run (by decide +kernel)

def box17503_2_gram929 : Tree 11 := .split 32 0x93a891a49183a94193a891a49183a94193a89183a94193a891a4a94191a4918393a8a94191a4918354a193a851a454a1a94151a891a451a484a140a1a371a941 8 10 (-53481017520957) box17503_2_gram930 box17503_2_gram931
private theorem box17503_2_gram929_checked : box17503_2_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram928_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram929_run box17503_2_gram929_left_eq box17503_2_gram929_right_eq box17503_2_gram930_checked box17503_2_gram931_checked

private def box17503_2_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram928_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941a31091a851a891a451a484a1a081a941))).map Grid.toRows)
private def box17503_2_gram932_run0 : Option (Grid 11) := box17503_2_gram932_run0Rows.map Grid.ofRows
private theorem box17503_2_gram932_run0_eq : (box17503_2_gram928_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941a31091a851a891a451a484a1a081a941)) = box17503_2_gram932_run0 := by decide +kernel

private def box17503_2_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941))).map Grid.toRows)
private def box17503_2_gram932_run8 : Option (Grid 11) := box17503_2_gram932_run8Rows.map Grid.ofRows
private theorem box17503_2_gram932_run8_eq : (box17503_2_gram932_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941)) = box17503_2_gram932_run8 := by decide +kernel

private def box17503_2_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4))).map Grid.toRows)
private def box17503_2_gram932_run16 : Option (Grid 11) := box17503_2_gram932_run16Rows.map Grid.ofRows
private theorem box17503_2_gram932_run16_eq : (box17503_2_gram932_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4)) = box17503_2_gram932_run16 := by decide +kernel

private def box17503_2_gram932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941))).map Grid.toRows)
private def box17503_2_gram932_run24 : Option (Grid 11) := box17503_2_gram932_run24Rows.map Grid.ofRows
private theorem box17503_2_gram932_run24_eq : (box17503_2_gram932_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941)) = box17503_2_gram932_run24 := by decide +kernel

private def box17503_2_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a4))).map Grid.toRows)
private def box17503_2_gram932_run32 : Option (Grid 11) := box17503_2_gram932_run32Rows.map Grid.ofRows
private theorem box17503_2_gram932_run32_eq : (box17503_2_gram932_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a4)) = box17503_2_gram932_run32 := by decide +kernel

private def box17503_2_gram932_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run32.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391))).map Grid.toRows)
private def box17503_2_gram932_run40 : Option (Grid 11) := box17503_2_gram932_run40Rows.map Grid.ofRows
private theorem box17503_2_gram932_run40_eq : (box17503_2_gram932_run32.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391)) = box17503_2_gram932_run40 := by decide +kernel

private def box17503_2_gram932_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run40.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031))).map Grid.toRows)
private def box17503_2_gram932_run48 : Option (Grid 11) := box17503_2_gram932_run48Rows.map Grid.ofRows
private theorem box17503_2_gram932_run48_eq : (box17503_2_gram932_run40.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a9419031)) = box17503_2_gram932_run48 := by decide +kernel

private def box17503_2_gram932_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram932_run48.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_2_gram932_run56 : Option (Grid 11) := box17503_2_gram932_run56Rows.map Grid.ofRows
private theorem box17503_2_gram932_run56_eq : (box17503_2_gram932_run48.bind (run row17503Orientation.signs 1 0x9310)) = box17503_2_gram932_run56 := by decide +kernel

private theorem box17503_2_gram932_run : box17503_2_gram928_right.bind (run row17503Orientation.signs 57 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941a31091a851a891a451a484a1a081a941) = box17503_2_gram932_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941a31091a851a891a451a484a1a081a941 box17503_2_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941 box17503_2_gram932_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4 box17503_2_gram932_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941 box17503_2_gram932_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a4 box17503_2_gram932_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391 box17503_2_gram932_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a891a4905292a1a391a251a9419031 box17503_2_gram932_run48_eq (box17503_2_gram932_run56_eq)))))))

def box17503_2_gram932 : Tree 11 := .close 57 0x931093a891a4905292a1a391a251a94190312150913095a893a85098905292a1a391a251a941903195a893a850a8509891a451a4905254a192a150a1a391a251a941903195a891a451a4a94191a8a98591a4954354a193a853a851a454a14381a941a31091a851a891a451a484a1a081a941
private theorem box17503_2_gram932_checked : box17503_2_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram932_run (by decide +kernel)

def box17503_2_gram928 : Tree 11 := .split 5 0x938191a8a08184318031 1 10 (156772880508141) box17503_2_gram929 box17503_2_gram932
private theorem box17503_2_gram928_checked : box17503_2_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram914_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram928_run box17503_2_gram928_left_eq box17503_2_gram928_right_eq box17503_2_gram929_checked box17503_2_gram932_checked

def box17503_2_gram914 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram915 box17503_2_gram928
private theorem box17503_2_gram914_checked : box17503_2_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram902_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram914_run box17503_2_gram914_left_eq box17503_2_gram914_right_eq box17503_2_gram915_checked box17503_2_gram928_checked

def box17503_2_gram902 : Tree 11 := .split 0 0x0 8 10 (-66392500394355) box17503_2_gram903 box17503_2_gram914
theorem box17503_2_gram902_checked : box17503_2_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram901_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram902_run box17503_2_gram902_left_eq box17503_2_gram902_right_eq box17503_2_gram903_checked box17503_2_gram914_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
