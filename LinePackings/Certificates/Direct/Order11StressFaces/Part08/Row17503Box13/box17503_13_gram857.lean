module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram856_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_13_gram857_run0 : Option (Grid 11) := box17503_13_gram857_run0Rows.map Grid.ofRows
private theorem box17503_13_gram857_run0_eq : (box17503_13_gram856_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_13_gram857_run0 := by decide +kernel

private theorem box17503_13_gram857_run : box17503_13_gram856_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_13_gram857_run0 :=
  box17503_13_gram857_run0_eq

private def box17503_13_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram857_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram857_left : Option (Grid 11) := box17503_13_gram857_leftRows.map Grid.ofRows
private theorem box17503_13_gram857_left_eq : splitChild? row17503Orientation.signs box17503_13_gram857_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram857_left := by decide +kernel

private def box17503_13_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram857_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram857_right : Option (Grid 11) := box17503_13_gram857_rightRows.map Grid.ofRows
private theorem box17503_13_gram857_right_eq : splitChild? row17503Orientation.signs box17503_13_gram857_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram857_right := by decide +kernel

private def box17503_13_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram857_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1))).map Grid.toRows)
private def box17503_13_gram858_run0 : Option (Grid 11) := box17503_13_gram858_run0Rows.map Grid.ofRows
private theorem box17503_13_gram858_run0_eq : (box17503_13_gram857_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1)) = box17503_13_gram858_run0 := by decide +kernel

private theorem box17503_13_gram858_run : box17503_13_gram857_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1) = box17503_13_gram858_run0 :=
  box17503_13_gram858_run0_eq

private def box17503_13_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram858_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram858_left : Option (Grid 11) := box17503_13_gram858_leftRows.map Grid.ofRows
private theorem box17503_13_gram858_left_eq : splitChild? row17503Orientation.signs box17503_13_gram858_run0 0 0 1 8 (128102879811978) false = box17503_13_gram858_left := by decide +kernel

private def box17503_13_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram858_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram858_right : Option (Grid 11) := box17503_13_gram858_rightRows.map Grid.ofRows
private theorem box17503_13_gram858_right_eq : splitChild? row17503Orientation.signs box17503_13_gram858_run0 0 0 1 8 (128102879811978) true = box17503_13_gram858_right := by decide +kernel

private def box17503_13_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram858_left.bind (run row17503Orientation.signs 8 0x64a96194a98064a9a098a980a098a980a398a0989381a081908140818031))).map Grid.toRows)
private def box17503_13_gram859_run0 : Option (Grid 11) := box17503_13_gram859_run0Rows.map Grid.ofRows
private theorem box17503_13_gram859_run0_eq : (box17503_13_gram858_left.bind (run row17503Orientation.signs 8 0x64a96194a98064a9a098a980a098a980a398a0989381a081908140818031)) = box17503_13_gram859_run0 := by decide +kernel

private def box17503_13_gram859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram859_run0.bind (run row17503Orientation.signs 7 0x64a96194a98064a9a098a980a098))).map Grid.toRows)
private def box17503_13_gram859_run8 : Option (Grid 11) := box17503_13_gram859_run8Rows.map Grid.ofRows
private theorem box17503_13_gram859_run8_eq : (box17503_13_gram859_run0.bind (run row17503Orientation.signs 7 0x64a96194a98064a9a098a980a098)) = box17503_13_gram859_run8 := by decide +kernel

private theorem box17503_13_gram859_run : box17503_13_gram858_left.bind (run row17503Orientation.signs 15 0x64a96194a98064a9a098a980a098a980a398a0989381a081908140818031) = box17503_13_gram859_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x64a96194a98064a9a098a980a098a980a398a0989381a081908140818031 box17503_13_gram859_run0_eq (box17503_13_gram859_run8_eq)

private def box17503_13_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram859_run8 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram859_left : Option (Grid 11) := box17503_13_gram859_leftRows.map Grid.ofRows
private theorem box17503_13_gram859_left_eq : splitChild? row17503Orientation.signs box17503_13_gram859_run8 0 0 1 10 (113591201807175) false = box17503_13_gram859_left := by decide +kernel

private def box17503_13_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram859_run8 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram859_right : Option (Grid 11) := box17503_13_gram859_rightRows.map Grid.ofRows
private theorem box17503_13_gram859_right_eq : splitChild? row17503Orientation.signs box17503_13_gram859_run8 0 0 1 10 (113591201807175) true = box17503_13_gram859_right := by decide +kernel

private def box17503_13_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram859_left.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671a980218061a9a69797a184a1a04121a0))).map Grid.toRows)
private def box17503_13_gram860_run0 : Option (Grid 11) := box17503_13_gram860_run0Rows.map Grid.ofRows
private theorem box17503_13_gram860_run0_eq : (box17503_13_gram859_left.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671a980218061a9a69797a184a1a04121a0)) = box17503_13_gram860_run0 := by decide +kernel

private def box17503_13_gram860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram860_run0.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671))).map Grid.toRows)
private def box17503_13_gram860_run8 : Option (Grid 11) := box17503_13_gram860_run8Rows.map Grid.ofRows
private theorem box17503_13_gram860_run8_eq : (box17503_13_gram860_run0.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671)) = box17503_13_gram860_run8 := by decide +kernel

private def box17503_13_gram860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram860_run8.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a271726121808240))).map Grid.toRows)
private def box17503_13_gram860_run16 : Option (Grid 11) := box17503_13_gram860_run16Rows.map Grid.ofRows
private theorem box17503_13_gram860_run16_eq : (box17503_13_gram860_run8.bind (run row17503Orientation.signs 8 0x21a7218782a5a28582434281a271726121808240)) = box17503_13_gram860_run16 := by decide +kernel

private def box17503_13_gram860_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram860_run16.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_13_gram860_run24 : Option (Grid 11) := box17503_13_gram860_run24Rows.map Grid.ofRows
private theorem box17503_13_gram860_run24_eq : (box17503_13_gram860_run16.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_13_gram860_run24 := by decide +kernel

private theorem box17503_13_gram860_run : box17503_13_gram859_left.bind (run row17503Orientation.signs 26 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671a980218061a9a69797a184a1a04121a0) = box17503_13_gram860_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671a980218061a9a69797a184a1a04121a0 box17503_13_gram860_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671 box17503_13_gram860_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a7218782a5a28582434281a271726121808240 box17503_13_gram860_run16_eq (box17503_13_gram860_run24_eq)))

def box17503_13_gram860 : Tree 11 := .close 26 0x21a7218782a5a28582434281a2717261218082404210321061a97296429692a14381a671a980218061a9a69797a184a1a04121a0
private theorem box17503_13_gram860_checked : box17503_13_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram859_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram860_run (by decide +kernel)

private def box17503_13_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram859_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a075a853a891a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram861_run0 : Option (Grid 11) := box17503_13_gram861_run0Rows.map Grid.ofRows
private theorem box17503_13_gram861_run0_eq : (box17503_13_gram859_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a075a853a891a891a4718387a184a1a081)) = box17503_13_gram861_run0 := by decide +kernel

private def box17503_13_gram861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram861_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a0))).map Grid.toRows)
private def box17503_13_gram861_run8 : Option (Grid 11) := box17503_13_gram861_run8Rows.map Grid.ofRows
private theorem box17503_13_gram861_run8_eq : (box17503_13_gram861_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a0)) = box17503_13_gram861_run8 := by decide +kernel

private def box17503_13_gram861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram861_run8.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296))).map Grid.toRows)
private def box17503_13_gram861_run16 : Option (Grid 11) := box17503_13_gram861_run16Rows.map Grid.ofRows
private theorem box17503_13_gram861_run16_eq : (box17503_13_gram861_run8.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180824061a951984296)) = box17503_13_gram861_run16 := by decide +kernel

private def box17503_13_gram861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram861_run16.bind (run row17503Orientation.signs 2 0x21a55172))).map Grid.toRows)
private def box17503_13_gram861_run24 : Option (Grid 11) := box17503_13_gram861_run24Rows.map Grid.ofRows
private theorem box17503_13_gram861_run24_eq : (box17503_13_gram861_run16.bind (run row17503Orientation.signs 2 0x21a55172)) = box17503_13_gram861_run24 := by decide +kernel

private theorem box17503_13_gram861_run : box17503_13_gram859_right.bind (run row17503Orientation.signs 26 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a075a853a891a891a4718387a184a1a081) = box17503_13_gram861_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a075a853a891a891a4718387a184a1a081 box17503_13_gram861_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a0 box17503_13_gram861_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a5517275a1a27172612180824061a951984296 box17503_13_gram861_run16_eq (box17503_13_gram861_run24_eq)))

def box17503_13_gram861 : Tree 11 := .close 26 0x21a5517275a1a27172612180824061a951984296619495a392a19381a371a94142a021a075a853a891a891a4718387a184a1a081
private theorem box17503_13_gram861_checked : box17503_13_gram861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram859_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram861_run (by decide +kernel)

def box17503_13_gram859 : Tree 11 := .split 15 0x64a96194a98064a9a098a980a098a980a398a0989381a081908140818031 1 10 (113591201807175) box17503_13_gram860 box17503_13_gram861
private theorem box17503_13_gram859_checked : box17503_13_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram858_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram859_run box17503_13_gram859_left_eq box17503_13_gram859_right_eq box17503_13_gram860_checked box17503_13_gram861_checked

private def box17503_13_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram858_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram862_run0 : Option (Grid 11) := box17503_13_gram862_run0Rows.map Grid.ofRows
private theorem box17503_13_gram862_run0_eq : (box17503_13_gram858_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram862_run0 := by decide +kernel

private theorem box17503_13_gram862_run : box17503_13_gram858_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram862_run0 :=
  box17503_13_gram862_run0_eq

def box17503_13_gram862 : Tree 11 := .close 1 0x91a8
private theorem box17503_13_gram862_checked : box17503_13_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram858_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram862_run (by decide +kernel)

def box17503_13_gram858 : Tree 11 := .split 4 0x903191a8718387a1 1 8 (128102879811978) box17503_13_gram859 box17503_13_gram862
private theorem box17503_13_gram858_checked : box17503_13_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram857_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram858_run box17503_13_gram858_left_eq box17503_13_gram858_right_eq box17503_13_gram859_checked box17503_13_gram862_checked

private def box17503_13_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram857_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5))).map Grid.toRows)
private def box17503_13_gram863_run0 : Option (Grid 11) := box17503_13_gram863_run0Rows.map Grid.ofRows
private theorem box17503_13_gram863_run0_eq : (box17503_13_gram857_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5)) = box17503_13_gram863_run0 := by decide +kernel

private theorem box17503_13_gram863_run : box17503_13_gram857_right.bind (run row17503Orientation.signs 4 0x82a5a28591a882a5) = box17503_13_gram863_run0 :=
  box17503_13_gram863_run0_eq

private def box17503_13_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram863_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram863_left : Option (Grid 11) := box17503_13_gram863_leftRows.map Grid.ofRows
private theorem box17503_13_gram863_left_eq : splitChild? row17503Orientation.signs box17503_13_gram863_run0 0 0 1 8 (128102879811978) false = box17503_13_gram863_left := by decide +kernel

private def box17503_13_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram863_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram863_right : Option (Grid 11) := box17503_13_gram863_rightRows.map Grid.ofRows
private theorem box17503_13_gram863_right_eq : splitChild? row17503Orientation.signs box17503_13_gram863_run0 0 0 1 8 (128102879811978) true = box17503_13_gram863_right := by decide +kernel

private def box17503_13_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram863_left.bind (run row17503Orientation.signs 7 0x90a1a0419041a981a08140818031))).map Grid.toRows)
private def box17503_13_gram864_run0 : Option (Grid 11) := box17503_13_gram864_run0Rows.map Grid.ofRows
private theorem box17503_13_gram864_run0_eq : (box17503_13_gram863_left.bind (run row17503Orientation.signs 7 0x90a1a0419041a981a08140818031)) = box17503_13_gram864_run0 := by decide +kernel

private theorem box17503_13_gram864_run : box17503_13_gram863_left.bind (run row17503Orientation.signs 7 0x90a1a0419041a981a08140818031) = box17503_13_gram864_run0 :=
  box17503_13_gram864_run0_eq

private def box17503_13_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram864_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram864_left : Option (Grid 11) := box17503_13_gram864_leftRows.map Grid.ofRows
private theorem box17503_13_gram864_left_eq : splitChild? row17503Orientation.signs box17503_13_gram864_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram864_left := by decide +kernel

private def box17503_13_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram864_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram864_right : Option (Grid 11) := box17503_13_gram864_rightRows.map Grid.ofRows
private theorem box17503_13_gram864_right_eq : splitChild? row17503Orientation.signs box17503_13_gram864_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram864_right := by decide +kernel

private def box17503_13_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram864_left.bind (run row17503Orientation.signs 7 0x7483438195a891a8718387a184a1))).map Grid.toRows)
private def box17503_13_gram865_run0 : Option (Grid 11) := box17503_13_gram865_run0Rows.map Grid.ofRows
private theorem box17503_13_gram865_run0_eq : (box17503_13_gram864_left.bind (run row17503Orientation.signs 7 0x7483438195a891a8718387a184a1)) = box17503_13_gram865_run0 := by decide +kernel

private theorem box17503_13_gram865_run : box17503_13_gram864_left.bind (run row17503Orientation.signs 7 0x7483438195a891a8718387a184a1) = box17503_13_gram865_run0 :=
  box17503_13_gram865_run0_eq

private def box17503_13_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram865_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram865_left : Option (Grid 11) := box17503_13_gram865_leftRows.map Grid.ofRows
private theorem box17503_13_gram865_left_eq : splitChild? row17503Orientation.signs box17503_13_gram865_run0 0 0 1 10 (113591201807175) false = box17503_13_gram865_left := by decide +kernel

private def box17503_13_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram865_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram865_right : Option (Grid 11) := box17503_13_gram865_rightRows.map Grid.ofRows
private theorem box17503_13_gram865_right_eq : splitChild? row17503Orientation.signs box17503_13_gram865_run0 0 0 1 10 (113591201807175) true = box17503_13_gram865_right := by decide +kernel

private def box17503_13_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram865_left.bind (run row17503Orientation.signs 4 0x53a8a38574a1a381))).map Grid.toRows)
private def box17503_13_gram866_run0 : Option (Grid 11) := box17503_13_gram866_run0Rows.map Grid.ofRows
private theorem box17503_13_gram866_run0_eq : (box17503_13_gram865_left.bind (run row17503Orientation.signs 4 0x53a8a38574a1a381)) = box17503_13_gram866_run0 := by decide +kernel

private theorem box17503_13_gram866_run : box17503_13_gram865_left.bind (run row17503Orientation.signs 4 0x53a8a38574a1a381) = box17503_13_gram866_run0 :=
  box17503_13_gram866_run0_eq

private def box17503_13_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram866_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram866_left : Option (Grid 11) := box17503_13_gram866_leftRows.map Grid.ofRows
private theorem box17503_13_gram866_left_eq : splitChild? row17503Orientation.signs box17503_13_gram866_run0 0 0 1 8 (116080718971593) false = box17503_13_gram866_left := by decide +kernel

private def box17503_13_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram866_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram866_right : Option (Grid 11) := box17503_13_gram866_rightRows.map Grid.ofRows
private theorem box17503_13_gram866_right_eq : splitChild? row17503Orientation.signs box17503_13_gram866_run0 0 0 1 8 (116080718971593) true = box17503_13_gram866_right := by decide +kernel

private def box17503_13_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram866_left.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180421051a8518384a1a081908180312180))).map Grid.toRows)
private def box17503_13_gram867_run0 : Option (Grid 11) := box17503_13_gram867_run0Rows.map Grid.ofRows
private theorem box17503_13_gram867_run0_eq : (box17503_13_gram866_left.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180421051a8518384a1a081908180312180)) = box17503_13_gram867_run0 := by decide +kernel

private def box17503_13_gram867_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram867_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180))).map Grid.toRows)
private def box17503_13_gram867_run8 : Option (Grid 11) := box17503_13_gram867_run8Rows.map Grid.ofRows
private theorem box17503_13_gram867_run8_eq : (box17503_13_gram867_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180)) = box17503_13_gram867_run8 := by decide +kernel

private def box17503_13_gram867_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram867_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a97296))).map Grid.toRows)
private def box17503_13_gram867_run16 : Option (Grid 11) := box17503_13_gram867_run16Rows.map Grid.ofRows
private theorem box17503_13_gram867_run16_eq : (box17503_13_gram867_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a0428064a97296)) = box17503_13_gram867_run16 := by decide +kernel

private def box17503_13_gram867_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram867_run16.bind (run row17503Orientation.signs 4 0xa241218082408420))).map Grid.toRows)
private def box17503_13_gram867_run24 : Option (Grid 11) := box17503_13_gram867_run24Rows.map Grid.ofRows
private theorem box17503_13_gram867_run24_eq : (box17503_13_gram867_run16.bind (run row17503Orientation.signs 4 0xa241218082408420)) = box17503_13_gram867_run24 := by decide +kernel

private theorem box17503_13_gram867_run : box17503_13_gram866_left.bind (run row17503Orientation.signs 28 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180421051a8518384a1a081908180312180) = box17503_13_gram867_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180421051a8518384a1a081908180312180 box17503_13_gram867_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180 box17503_13_gram867_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa241218082408420427682a5a28572a182a0428064a97296 box17503_13_gram867_run16_eq (box17503_13_gram867_run24_eq)))

def box17503_13_gram867 : Tree 11 := .close 28 0xa241218082408420427682a5a28572a182a0428064a9729682a5a28592a14081a25182a0a9802180421051a8518384a1a081908180312180
private theorem box17503_13_gram867_checked : box17503_13_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram866_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram867_run (by decide +kernel)

private def box17503_13_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram866_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a1408121a0a980718387a184a1a08190818031))).map Grid.toRows)
private def box17503_13_gram868_run0 : Option (Grid 11) := box17503_13_gram868_run0Rows.map Grid.ofRows
private theorem box17503_13_gram868_run0_eq : (box17503_13_gram866_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a1408121a0a980718387a184a1a08190818031)) = box17503_13_gram868_run0 := by decide +kernel

private def box17503_13_gram868_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram868_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a14081))).map Grid.toRows)
private def box17503_13_gram868_run8 : Option (Grid 11) := box17503_13_gram868_run8Rows.map Grid.ofRows
private theorem box17503_13_gram868_run8_eq : (box17503_13_gram868_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a14081)) = box17503_13_gram868_run8 := by decide +kernel

private def box17503_13_gram868_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram868_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296))).map Grid.toRows)
private def box17503_13_gram868_run16 : Option (Grid 11) := box17503_13_gram868_run16Rows.map Grid.ofRows
private theorem box17503_13_gram868_run16_eq : (box17503_13_gram868_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a271218082407296)) = box17503_13_gram868_run16 := by decide +kernel

private def box17503_13_gram868_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram868_run16.bind (run row17503Orientation.signs 2 0x21a72187))).map Grid.toRows)
private def box17503_13_gram868_run24 : Option (Grid 11) := box17503_13_gram868_run24Rows.map Grid.ofRows
private theorem box17503_13_gram868_run24_eq : (box17503_13_gram868_run16.bind (run row17503Orientation.signs 2 0x21a72187)) = box17503_13_gram868_run24 := by decide +kernel

private theorem box17503_13_gram868_run : box17503_13_gram866_right.bind (run row17503Orientation.signs 26 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a1408121a0a980718387a184a1a08190818031) = box17503_13_gram868_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a1408121a0a980718387a184a1a08190818031 box17503_13_gram868_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a14081 box17503_13_gram868_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a72187729682a5a28592a1a271218082407296 box17503_13_gram868_run16_eq (box17503_13_gram868_run24_eq)))

def box17503_13_gram868 : Tree 11 := .close 26 0x21a72187729682a5a28592a1a271218082407296429692a1428142a0218064a997a1408121a0a980718387a184a1a08190818031
private theorem box17503_13_gram868_checked : box17503_13_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram866_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram868_run (by decide +kernel)

def box17503_13_gram866 : Tree 11 := .split 4 0x53a8a38574a1a381 1 8 (116080718971593) box17503_13_gram867 box17503_13_gram868
private theorem box17503_13_gram866_checked : box17503_13_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram865_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram866_run box17503_13_gram866_left_eq box17503_13_gram866_right_eq box17503_13_gram867_checked box17503_13_gram868_checked

private def box17503_13_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram865_right.bind (run row17503Orientation.signs 8 0xa385619442a064a961a953a8a980a0989081a371a94191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram869_run0 : Option (Grid 11) := box17503_13_gram869_run0Rows.map Grid.ofRows
private theorem box17503_13_gram869_run0_eq : (box17503_13_gram865_right.bind (run row17503Orientation.signs 8 0xa385619442a064a961a953a8a980a0989081a371a94191a891a4718387a184a1a081)) = box17503_13_gram869_run0 := by decide +kernel

private def box17503_13_gram869_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram869_run0.bind (run row17503Orientation.signs 8 0xa385619442a064a961a953a8a980a0989081))).map Grid.toRows)
private def box17503_13_gram869_run8 : Option (Grid 11) := box17503_13_gram869_run8Rows.map Grid.ofRows
private theorem box17503_13_gram869_run8_eq : (box17503_13_gram869_run0.bind (run row17503Orientation.signs 8 0xa385619442a064a961a953a8a980a0989081)) = box17503_13_gram869_run8 := by decide +kernel

private def box17503_13_gram869_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram869_run8.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_13_gram869_run16 : Option (Grid 11) := box17503_13_gram869_run16Rows.map Grid.ofRows
private theorem box17503_13_gram869_run16_eq : (box17503_13_gram869_run8.bind (run row17503Orientation.signs 1 0xa385)) = box17503_13_gram869_run16 := by decide +kernel

private theorem box17503_13_gram869_run : box17503_13_gram865_right.bind (run row17503Orientation.signs 17 0xa385619442a064a961a953a8a980a0989081a371a94191a891a4718387a184a1a081) = box17503_13_gram869_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa385619442a064a961a953a8a980a0989081a371a94191a891a4718387a184a1a081 box17503_13_gram869_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa385619442a064a961a953a8a980a0989081 box17503_13_gram869_run8_eq (box17503_13_gram869_run16_eq))

private def box17503_13_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram869_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram869_left : Option (Grid 11) := box17503_13_gram869_leftRows.map Grid.ofRows
private theorem box17503_13_gram869_left_eq : splitChild? row17503Orientation.signs box17503_13_gram869_run16 0 0 1 8 (116080718971593) false = box17503_13_gram869_left := by decide +kernel

private def box17503_13_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram869_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram869_right : Option (Grid 11) := box17503_13_gram869_rightRows.map Grid.ofRows
private theorem box17503_13_gram869_right_eq : splitChild? row17503Orientation.signs box17503_13_gram869_run16 0 0 1 8 (116080718971593) true = box17503_13_gram869_right := by decide +kernel

private def box17503_13_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram869_left.bind (run row17503Orientation.signs 8 0xa285a2717261218082407296429692a14281408180312180))).map Grid.toRows)
private def box17503_13_gram870_run0 : Option (Grid 11) := box17503_13_gram870_run0Rows.map Grid.ofRows
private theorem box17503_13_gram870_run0_eq : (box17503_13_gram869_left.bind (run row17503Orientation.signs 8 0xa285a2717261218082407296429692a14281408180312180)) = box17503_13_gram870_run0 := by decide +kernel

private def box17503_13_gram870_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram870_run0.bind (run row17503Orientation.signs 4 0xa285a27172612180))).map Grid.toRows)
private def box17503_13_gram870_run8 : Option (Grid 11) := box17503_13_gram870_run8Rows.map Grid.ofRows
private theorem box17503_13_gram870_run8_eq : (box17503_13_gram870_run0.bind (run row17503Orientation.signs 4 0xa285a27172612180)) = box17503_13_gram870_run8 := by decide +kernel

private theorem box17503_13_gram870_run : box17503_13_gram869_left.bind (run row17503Orientation.signs 12 0xa285a2717261218082407296429692a14281408180312180) = box17503_13_gram870_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa285a2717261218082407296429692a14281408180312180 box17503_13_gram870_run0_eq (box17503_13_gram870_run8_eq)

def box17503_13_gram870 : Tree 11 := .close 12 0xa285a2717261218082407296429692a14281408180312180
private theorem box17503_13_gram870_checked : box17503_13_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram869_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram870_run (by decide +kernel)

private def box17503_13_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram869_right.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a184a140a1a3819381a081908186718031))).map Grid.toRows)
private def box17503_13_gram871_run0 : Option (Grid 11) := box17503_13_gram871_run0Rows.map Grid.ofRows
private theorem box17503_13_gram871_run0_eq : (box17503_13_gram869_right.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a184a140a1a3819381a081908186718031)) = box17503_13_gram871_run0 := by decide +kernel

private def box17503_13_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run0.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a1))).map Grid.toRows)
private def box17503_13_gram871_run8 : Option (Grid 11) := box17503_13_gram871_run8Rows.map Grid.ofRows
private theorem box17503_13_gram871_run8_eq : (box17503_13_gram871_run0.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a1)) = box17503_13_gram871_run8 := by decide +kernel

private def box17503_13_gram871_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run8.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a8))).map Grid.toRows)
private def box17503_13_gram871_run16 : Option (Grid 11) := box17503_13_gram871_run16Rows.map Grid.ofRows
private theorem box17503_13_gram871_run16_eq : (box17503_13_gram871_run8.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a8)) = box17503_13_gram871_run16 := by decide +kernel

private def box17503_13_gram871_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run16.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571))).map Grid.toRows)
private def box17503_13_gram871_run24 : Option (Grid 11) := box17503_13_gram871_run24Rows.map Grid.ofRows
private theorem box17503_13_gram871_run24_eq : (box17503_13_gram871_run16.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571)) = box17503_13_gram871_run24 := by decide +kernel

private def box17503_13_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run24.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152))).map Grid.toRows)
private def box17503_13_gram871_run32 : Option (Grid 11) := box17503_13_gram871_run32Rows.map Grid.ofRows
private theorem box17503_13_gram871_run32_eq : (box17503_13_gram871_run24.bind (run row17503Orientation.signs 8 0x927197617261725197219280618021808640824072964296927682a56194608490626152)) = box17503_13_gram871_run32 := by decide +kernel

private def box17503_13_gram871_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run32.bind (run row17503Orientation.signs 8 0x9271976172617251972192806180218086408240))).map Grid.toRows)
private def box17503_13_gram871_run40 : Option (Grid 11) := box17503_13_gram871_run40Rows.map Grid.ofRows
private theorem box17503_13_gram871_run40_eq : (box17503_13_gram871_run32.bind (run row17503Orientation.signs 8 0x9271976172617251972192806180218086408240)) = box17503_13_gram871_run40 := by decide +kernel

private def box17503_13_gram871_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram871_run40.bind (run row17503Orientation.signs 2 0x92719761))).map Grid.toRows)
private def box17503_13_gram871_run48 : Option (Grid 11) := box17503_13_gram871_run48Rows.map Grid.ofRows
private theorem box17503_13_gram871_run48_eq : (box17503_13_gram871_run40.bind (run row17503Orientation.signs 2 0x92719761)) = box17503_13_gram871_run48 := by decide +kernel

private theorem box17503_13_gram871_run : box17503_13_gram869_right.bind (run row17503Orientation.signs 50 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a184a140a1a3819381a081908186718031) = box17503_13_gram871_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a184a140a1a3819381a081908186718031 box17503_13_gram871_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a1 box17503_13_gram871_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a8 box17503_13_gram871_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571 box17503_13_gram871_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x927197617261725197219280618021808640824072964296927682a56194608490626152 box17503_13_gram871_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9271976172617251972192806180218086408240 box17503_13_gram871_run40_eq (box17503_13_gram871_run48_eq))))))

def box17503_13_gram871 : Tree 11 := .close 50 0x927197617261725197219280618021808640824072964296927682a56194608490626152605297a175a192a142a1408186716571a251725142a021a0849061a975a891a851a850a85198a098608495a3718387a184a140a1a3819381a081908186718031
private theorem box17503_13_gram871_checked : box17503_13_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram869_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram871_run (by decide +kernel)

def box17503_13_gram869 : Tree 11 := .split 17 0xa385619442a064a961a953a8a980a0989081a371a94191a891a4718387a184a1a081 1 8 (116080718971593) box17503_13_gram870 box17503_13_gram871
private theorem box17503_13_gram869_checked : box17503_13_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram865_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram869_run box17503_13_gram869_left_eq box17503_13_gram869_right_eq box17503_13_gram870_checked box17503_13_gram871_checked

def box17503_13_gram865 : Tree 11 := .split 7 0x7483438195a891a8718387a184a1 1 10 (113591201807175) box17503_13_gram866 box17503_13_gram869
private theorem box17503_13_gram865_checked : box17503_13_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram864_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram865_run box17503_13_gram865_left_eq box17503_13_gram865_right_eq box17503_13_gram866_checked box17503_13_gram869_checked

private def box17503_13_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram864_right.bind (run row17503Orientation.signs 3 0xa38575a853a8))).map Grid.toRows)
private def box17503_13_gram872_run0 : Option (Grid 11) := box17503_13_gram872_run0Rows.map Grid.ofRows
private theorem box17503_13_gram872_run0_eq : (box17503_13_gram864_right.bind (run row17503Orientation.signs 3 0xa38575a853a8)) = box17503_13_gram872_run0 := by decide +kernel

private theorem box17503_13_gram872_run : box17503_13_gram864_right.bind (run row17503Orientation.signs 3 0xa38575a853a8) = box17503_13_gram872_run0 :=
  box17503_13_gram872_run0_eq

private def box17503_13_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram872_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram872_left : Option (Grid 11) := box17503_13_gram872_leftRows.map Grid.ofRows
private theorem box17503_13_gram872_left_eq : splitChild? row17503Orientation.signs box17503_13_gram872_run0 0 0 1 10 (113591201807175) false = box17503_13_gram872_left := by decide +kernel

private def box17503_13_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram872_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram872_right : Option (Grid 11) := box17503_13_gram872_rightRows.map Grid.ofRows
private theorem box17503_13_gram872_right_eq : splitChild? row17503Orientation.signs box17503_13_gram872_run0 0 0 1 10 (113591201807175) true = box17503_13_gram872_right := by decide +kernel

private def box17503_13_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram872_left.bind (run row17503Orientation.signs 8 0x745375a154a151a85183438153a884a1a381))).map Grid.toRows)
private def box17503_13_gram873_run0 : Option (Grid 11) := box17503_13_gram873_run0Rows.map Grid.ofRows
private theorem box17503_13_gram873_run0_eq : (box17503_13_gram872_left.bind (run row17503Orientation.signs 8 0x745375a154a151a85183438153a884a1a381)) = box17503_13_gram873_run0 := by decide +kernel

private def box17503_13_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram873_run0.bind (run row17503Orientation.signs 1 0x7453))).map Grid.toRows)
private def box17503_13_gram873_run8 : Option (Grid 11) := box17503_13_gram873_run8Rows.map Grid.ofRows
private theorem box17503_13_gram873_run8_eq : (box17503_13_gram873_run0.bind (run row17503Orientation.signs 1 0x7453)) = box17503_13_gram873_run8 := by decide +kernel

private theorem box17503_13_gram873_run : box17503_13_gram872_left.bind (run row17503Orientation.signs 9 0x745375a154a151a85183438153a884a1a381) = box17503_13_gram873_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x745375a154a151a85183438153a884a1a381 box17503_13_gram873_run0_eq (box17503_13_gram873_run8_eq)

private def box17503_13_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram873_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram873_left : Option (Grid 11) := box17503_13_gram873_leftRows.map Grid.ofRows
private theorem box17503_13_gram873_left_eq : splitChild? row17503Orientation.signs box17503_13_gram873_run8 0 0 1 8 (116080718971593) false = box17503_13_gram873_left := by decide +kernel

private def box17503_13_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram873_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram873_right : Option (Grid 11) := box17503_13_gram873_rightRows.map Grid.ofRows
private theorem box17503_13_gram873_right_eq : splitChild? row17503Orientation.signs box17503_13_gram873_run8 0 0 1 8 (116080718971593) true = box17503_13_gram873_right := by decide +kernel

private def box17503_13_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram873_left.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5a28582a140a1a0819081a25180312180))).map Grid.toRows)
private def box17503_13_gram874_run0 : Option (Grid 11) := box17503_13_gram874_run0Rows.map Grid.ofRows
private theorem box17503_13_gram874_run0_eq : (box17503_13_gram873_left.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5a28582a140a1a0819081a25180312180)) = box17503_13_gram874_run0 := by decide +kernel

private def box17503_13_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram874_run0.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5))).map Grid.toRows)
private def box17503_13_gram874_run8 : Option (Grid 11) := box17503_13_gram874_run8Rows.map Grid.ofRows
private theorem box17503_13_gram874_run8_eq : (box17503_13_gram874_run0.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5)) = box17503_13_gram874_run8 := by decide +kernel

private def box17503_13_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram874_run8.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a285608486926052))).map Grid.toRows)
private def box17503_13_gram874_run16 : Option (Grid 11) := box17503_13_gram874_run16Rows.map Grid.ofRows
private theorem box17503_13_gram874_run16_eq : (box17503_13_gram874_run8.bind (run row17503Orientation.signs 8 0xa271726161802180862082a5a285608486926052)) = box17503_13_gram874_run16 := by decide +kernel

private def box17503_13_gram874_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram874_run16.bind (run row17503Orientation.signs 2 0xa2717261))).map Grid.toRows)
private def box17503_13_gram874_run24 : Option (Grid 11) := box17503_13_gram874_run24Rows.map Grid.ofRows
private theorem box17503_13_gram874_run24_eq : (box17503_13_gram874_run16.bind (run row17503Orientation.signs 2 0xa2717261)) = box17503_13_gram874_run24 := by decide +kernel

private theorem box17503_13_gram874_run : box17503_13_gram873_left.bind (run row17503Orientation.signs 26 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5a28582a140a1a0819081a25180312180) = box17503_13_gram874_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5a28582a140a1a0819081a25180312180 box17503_13_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5 box17503_13_gram874_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa271726161802180862082a5a285608486926052 box17503_13_gram874_run16_eq (box17503_13_gram874_run24_eq)))

def box17503_13_gram874 : Tree 11 := .close 26 0xa271726161802180862082a5a28560848692605292a1408184a082a0a980218050a882a5a28582a140a1a0819081a25180312180
private theorem box17503_13_gram874_checked : box17503_13_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram873_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram874_run (by decide +kernel)

private def box17503_13_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram873_right.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8718387a184a1a3814381a08190818031))).map Grid.toRows)
private def box17503_13_gram875_run0 : Option (Grid 11) := box17503_13_gram875_run0Rows.map Grid.ofRows
private theorem box17503_13_gram875_run0_eq : (box17503_13_gram873_right.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8718387a184a1a3814381a08190818031)) = box17503_13_gram875_run0 := by decide +kernel

private def box17503_13_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run0.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8))).map Grid.toRows)
private def box17503_13_gram875_run8 : Option (Grid 11) := box17503_13_gram875_run8Rows.map Grid.ofRows
private theorem box17503_13_gram875_run8_eq : (box17503_13_gram875_run0.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8)) = box17503_13_gram875_run8 := by decide +kernel

private def box17503_13_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run8.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251))).map Grid.toRows)
private def box17503_13_gram875_run16 : Option (Grid 11) := box17503_13_gram875_run16Rows.map Grid.ofRows
private theorem box17503_13_gram875_run16_eq : (box17503_13_gram875_run8.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251)) = box17503_13_gram875_run16 := by decide +kernel

private def box17503_13_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run16.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120))).map Grid.toRows)
private def box17503_13_gram875_run24 : Option (Grid 11) := box17503_13_gram875_run24Rows.map Grid.ofRows
private theorem box17503_13_gram875_run24_eq : (box17503_13_gram875_run16.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120)) = box17503_13_gram875_run24 := by decide +kernel

private def box17503_13_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run24.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2))).map Grid.toRows)
private def box17503_13_gram875_run32 : Option (Grid 11) := box17503_13_gram875_run32Rows.map Grid.ofRows
private theorem box17503_13_gram875_run32_eq : (box17503_13_gram875_run24.bind (run row17503Orientation.signs 8 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2)) = box17503_13_gram875_run32 := by decide +kernel

private def box17503_13_gram875_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run32.bind (run row17503Orientation.signs 8 0x74a27462643272a142a14381328172612180))).map Grid.toRows)
private def box17503_13_gram875_run40 : Option (Grid 11) := box17503_13_gram875_run40Rows.map Grid.ofRows
private theorem box17503_13_gram875_run40_eq : (box17503_13_gram875_run32.bind (run row17503Orientation.signs 8 0x74a27462643272a142a14381328172612180)) = box17503_13_gram875_run40 := by decide +kernel

private def box17503_13_gram875_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram875_run40.bind (run row17503Orientation.signs 1 0x74a2))).map Grid.toRows)
private def box17503_13_gram875_run48 : Option (Grid 11) := box17503_13_gram875_run48Rows.map Grid.ofRows
private theorem box17503_13_gram875_run48_eq : (box17503_13_gram875_run40.bind (run row17503Orientation.signs 1 0x74a2)) = box17503_13_gram875_run48 := by decide +kernel

private theorem box17503_13_gram875_run : box17503_13_gram873_right.bind (run row17503Orientation.signs 49 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8718387a184a1a3814381a08190818031) = box17503_13_gram875_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8718387a184a1a3814381a08190818031 box17503_13_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8 box17503_13_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251 box17503_13_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120 box17503_13_gram875_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2 box17503_13_gram875_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x74a27462643272a142a14381328172612180 box17503_13_gram875_run40_eq (box17503_13_gram875_run48_eq))))))

def box17503_13_gram875 : Tree 11 := .close 49 0x74a27462643272a142a143813281726121808240324063a7427682a5a285619491a2a69292a172a142a182a0648021806120729682a5a285605274a192a14081a251425182a0a9802180215091a851a850a8718387a184a1a3814381a08190818031
private theorem box17503_13_gram875_checked : box17503_13_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram873_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram875_run (by decide +kernel)

def box17503_13_gram873 : Tree 11 := .split 9 0x745375a154a151a85183438153a884a1a381 1 8 (116080718971593) box17503_13_gram874 box17503_13_gram875
private theorem box17503_13_gram873_checked : box17503_13_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram872_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram873_run box17503_13_gram873_left_eq box17503_13_gram873_right_eq box17503_13_gram874_checked box17503_13_gram875_checked

private def box17503_13_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram872_right.bind (run row17503Orientation.signs 8 0x53a874a17483438191a891a487a184a1a381))).map Grid.toRows)
private def box17503_13_gram876_run0 : Option (Grid 11) := box17503_13_gram876_run0Rows.map Grid.ofRows
private theorem box17503_13_gram876_run0_eq : (box17503_13_gram872_right.bind (run row17503Orientation.signs 8 0x53a874a17483438191a891a487a184a1a381)) = box17503_13_gram876_run0 := by decide +kernel

private def box17503_13_gram876_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram876_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_13_gram876_run8 : Option (Grid 11) := box17503_13_gram876_run8Rows.map Grid.ofRows
private theorem box17503_13_gram876_run8_eq : (box17503_13_gram876_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram876_run8 := by decide +kernel

private theorem box17503_13_gram876_run : box17503_13_gram872_right.bind (run row17503Orientation.signs 9 0x53a874a17483438191a891a487a184a1a381) = box17503_13_gram876_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a874a17483438191a891a487a184a1a381 box17503_13_gram876_run0_eq (box17503_13_gram876_run8_eq)

private def box17503_13_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram876_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram876_left : Option (Grid 11) := box17503_13_gram876_leftRows.map Grid.ofRows
private theorem box17503_13_gram876_left_eq : splitChild? row17503Orientation.signs box17503_13_gram876_run8 0 0 1 8 (116080718971593) false = box17503_13_gram876_left := by decide +kernel

private def box17503_13_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram876_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram876_right : Option (Grid 11) := box17503_13_gram876_rightRows.map Grid.ofRows
private theorem box17503_13_gram876_right_eq : splitChild? row17503Orientation.signs box17503_13_gram876_run8 0 0 1 8 (116080718971593) true = box17503_13_gram876_right := by decide +kernel

private def box17503_13_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram876_left.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8518384a19781a0819081408180312180))).map Grid.toRows)
private def box17503_13_gram877_run0 : Option (Grid 11) := box17503_13_gram877_run0Rows.map Grid.ofRows
private theorem box17503_13_gram877_run0_eq : (box17503_13_gram876_left.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8518384a19781a0819081408180312180)) = box17503_13_gram877_run0 := by decide +kernel

private def box17503_13_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram877_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8))).map Grid.toRows)
private def box17503_13_gram877_run8 : Option (Grid 11) := box17503_13_gram877_run8Rows.map Grid.ofRows
private theorem box17503_13_gram877_run8_eq : (box17503_13_gram877_run0.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8)) = box17503_13_gram877_run8 := by decide +kernel

private def box17503_13_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram877_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a1))).map Grid.toRows)
private def box17503_13_gram877_run16 : Option (Grid 11) := box17503_13_gram877_run16Rows.map Grid.ofRows
private theorem box17503_13_gram877_run16_eq : (box17503_13_gram877_run8.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a1)) = box17503_13_gram877_run16 := by decide +kernel

private def box17503_13_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram877_run16.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a1))).map Grid.toRows)
private def box17503_13_gram877_run24 : Option (Grid 11) := box17503_13_gram877_run24Rows.map Grid.ofRows
private theorem box17503_13_gram877_run24_eq : (box17503_13_gram877_run16.bind (run row17503Orientation.signs 8 0xa241218082408420427682a5a28572a1)) = box17503_13_gram877_run24 := by decide +kernel

private theorem box17503_13_gram877_run : box17503_13_gram876_left.bind (run row17503Orientation.signs 32 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8518384a19781a0819081408180312180) = box17503_13_gram877_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8518384a19781a0819081408180312180 box17503_13_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8 box17503_13_gram877_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a1 box17503_13_gram877_run16_eq (box17503_13_gram877_run24_eq)))

def box17503_13_gram877 : Tree 11 := .close 32 0xa241218082408420427682a5a28572a182a064804280729682a5a285605292a14081a25182a0a9802180421051a850a8518384a19781a0819081408180312180
private theorem box17503_13_gram877_checked : box17503_13_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram876_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram877_run (by decide +kernel)

private def box17503_13_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram876_right.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_13_gram878_run0 : Option (Grid 11) := box17503_13_gram878_run0Rows.map Grid.ofRows
private theorem box17503_13_gram878_run0_eq : (box17503_13_gram876_right.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8718387a184a1a381a081908140818031)) = box17503_13_gram878_run0 := by decide +kernel

private def box17503_13_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram878_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8))).map Grid.toRows)
private def box17503_13_gram878_run8 : Option (Grid 11) := box17503_13_gram878_run8Rows.map Grid.ofRows
private theorem box17503_13_gram878_run8_eq : (box17503_13_gram878_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8)) = box17503_13_gram878_run8 := by decide +kernel

private def box17503_13_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram878_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a3))).map Grid.toRows)
private def box17503_13_gram878_run16 : Option (Grid 11) := box17503_13_gram878_run16Rows.map Grid.ofRows
private theorem box17503_13_gram878_run16_eq : (box17503_13_gram878_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251729675a192a142818490218064a9519895a3)) = box17503_13_gram878_run16 := by decide +kernel

private def box17503_13_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram878_run16.bind (run row17503Orientation.signs 6 0x8420427682a5a27172517296))).map Grid.toRows)
private def box17503_13_gram878_run24 : Option (Grid 11) := box17503_13_gram878_run24Rows.map Grid.ofRows
private theorem box17503_13_gram878_run24_eq : (box17503_13_gram878_run16.bind (run row17503Orientation.signs 6 0x8420427682a5a27172517296)) = box17503_13_gram878_run24 := by decide +kernel

private theorem box17503_13_gram878_run : box17503_13_gram876_right.bind (run row17503Orientation.signs 30 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8718387a184a1a381a081908140818031) = box17503_13_gram878_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8718387a184a1a381a081908140818031 box17503_13_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8 box17503_13_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8420427682a5a2717251729675a192a142818490218064a9519895a3 box17503_13_gram878_run16_eq (box17503_13_gram878_run24_eq)))

def box17503_13_gram878 : Tree 11 := .close 30 0x8420427682a5a2717251729675a192a142818490218064a9519895a397a174a1938142a021a0a98091a851a8718387a184a1a381a081908140818031
private theorem box17503_13_gram878_checked : box17503_13_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram876_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram878_run (by decide +kernel)

def box17503_13_gram876 : Tree 11 := .split 9 0x53a874a17483438191a891a487a184a1a381 1 8 (116080718971593) box17503_13_gram877 box17503_13_gram878
private theorem box17503_13_gram876_checked : box17503_13_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram872_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram876_run box17503_13_gram876_left_eq box17503_13_gram876_right_eq box17503_13_gram877_checked box17503_13_gram878_checked

def box17503_13_gram872 : Tree 11 := .split 3 0xa38575a853a8 1 10 (113591201807175) box17503_13_gram873 box17503_13_gram876
private theorem box17503_13_gram872_checked : box17503_13_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram864_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram872_run box17503_13_gram872_left_eq box17503_13_gram872_right_eq box17503_13_gram873_checked box17503_13_gram876_checked

def box17503_13_gram864 : Tree 11 := .split 7 0x90a1a0419041a981a08140818031 8 10 (-163102426405526) box17503_13_gram865 box17503_13_gram872
private theorem box17503_13_gram864_checked : box17503_13_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram863_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram864_run box17503_13_gram864_left_eq box17503_13_gram864_right_eq box17503_13_gram865_checked box17503_13_gram872_checked

private def box17503_13_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram863_right.bind (run row17503Orientation.signs 8 0x908190a191a874837183908387a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_13_gram879_run0 : Option (Grid 11) := box17503_13_gram879_run0Rows.map Grid.ofRows
private theorem box17503_13_gram879_run0_eq : (box17503_13_gram863_right.bind (run row17503Orientation.signs 8 0x908190a191a874837183908387a184a1a98193814381a0818031)) = box17503_13_gram879_run0 := by decide +kernel

private def box17503_13_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram879_run0.bind (run row17503Orientation.signs 5 0x908190a191a874837183))).map Grid.toRows)
private def box17503_13_gram879_run8 : Option (Grid 11) := box17503_13_gram879_run8Rows.map Grid.ofRows
private theorem box17503_13_gram879_run8_eq : (box17503_13_gram879_run0.bind (run row17503Orientation.signs 5 0x908190a191a874837183)) = box17503_13_gram879_run8 := by decide +kernel

private theorem box17503_13_gram879_run : box17503_13_gram863_right.bind (run row17503Orientation.signs 13 0x908190a191a874837183908387a184a1a98193814381a0818031) = box17503_13_gram879_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908190a191a874837183908387a184a1a98193814381a0818031 box17503_13_gram879_run0_eq (box17503_13_gram879_run8_eq)

private def box17503_13_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram879_run8 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram879_left : Option (Grid 11) := box17503_13_gram879_leftRows.map Grid.ofRows
private theorem box17503_13_gram879_left_eq : splitChild? row17503Orientation.signs box17503_13_gram879_run8 0 0 8 10 (-163102426405526) false = box17503_13_gram879_left := by decide +kernel

private def box17503_13_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram879_run8 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram879_right : Option (Grid 11) := box17503_13_gram879_rightRows.map Grid.ofRows
private theorem box17503_13_gram879_right_eq : splitChild? row17503Orientation.signs box17503_13_gram879_run8 0 0 8 10 (-163102426405526) true = box17503_13_gram879_right := by decide +kernel

private def box17503_13_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram879_left.bind (run row17503Orientation.signs 8 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941703195a891a851a8718387a184a1a081))).map Grid.toRows)
private def box17503_13_gram880_run0 : Option (Grid 11) := box17503_13_gram880_run0Rows.map Grid.ofRows
private theorem box17503_13_gram880_run0_eq : (box17503_13_gram879_left.bind (run row17503Orientation.signs 8 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941703195a891a851a8718387a184a1a081)) = box17503_13_gram880_run0 := by decide +kernel

private def box17503_13_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram880_run0.bind (run row17503Orientation.signs 8 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941))).map Grid.toRows)
private def box17503_13_gram880_run8 : Option (Grid 11) := box17503_13_gram880_run8Rows.map Grid.ofRows
private theorem box17503_13_gram880_run8_eq : (box17503_13_gram880_run0.bind (run row17503Orientation.signs 8 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941)) = box17503_13_gram880_run8 := by decide +kernel

private def box17503_13_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram880_run8.bind (run row17503Orientation.signs 6 0x5198619495a3403164a961a9))).map Grid.toRows)
private def box17503_13_gram880_run16 : Option (Grid 11) := box17503_13_gram880_run16Rows.map Grid.ofRows
private theorem box17503_13_gram880_run16_eq : (box17503_13_gram880_run8.bind (run row17503Orientation.signs 6 0x5198619495a3403164a961a9)) = box17503_13_gram880_run16 := by decide +kernel

private theorem box17503_13_gram880_run : box17503_13_gram879_left.bind (run row17503Orientation.signs 22 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941703195a891a851a8718387a184a1a081) = box17503_13_gram880_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941703195a891a851a8718387a184a1a081 box17503_13_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941 box17503_13_gram880_run8_eq (box17503_13_gram880_run16_eq))

private def box17503_13_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram880_run16 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram880_left : Option (Grid 11) := box17503_13_gram880_leftRows.map Grid.ofRows
private theorem box17503_13_gram880_left_eq : splitChild? row17503Orientation.signs box17503_13_gram880_run16 0 0 1 10 (113591201807175) false = box17503_13_gram880_left := by decide +kernel

private def box17503_13_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram880_run16 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram880_right : Option (Grid 11) := box17503_13_gram880_rightRows.map Grid.ofRows
private theorem box17503_13_gram880_right_eq : splitChild? row17503Orientation.signs box17503_13_gram880_run16 0 0 1 10 (113591201807175) true = box17503_13_gram880_right := by decide +kernel

private def box17503_13_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram880_left.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3504397a175a184a154a140a1a671a941))).map Grid.toRows)
private def box17503_13_gram881_run0 : Option (Grid 11) := box17503_13_gram881_run0Rows.map Grid.ofRows
private theorem box17503_13_gram881_run0_eq : (box17503_13_gram880_left.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3504397a175a184a154a140a1a671a941)) = box17503_13_gram881_run0 := by decide +kernel

private def box17503_13_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram881_run0.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3))).map Grid.toRows)
private def box17503_13_gram881_run8 : Option (Grid 11) := box17503_13_gram881_run8Rows.map Grid.ofRows
private theorem box17503_13_gram881_run8_eq : (box17503_13_gram881_run0.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3)) = box17503_13_gram881_run8 := by decide +kernel

private def box17503_13_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram881_run8.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a09690766052))).map Grid.toRows)
private def box17503_13_gram881_run16 : Option (Grid 11) := box17503_13_gram881_run16Rows.map Grid.ofRows
private theorem box17503_13_gram881_run16_eq : (box17503_13_gram881_run8.bind (run row17503Orientation.signs 8 0x40854053506254a140a160816571869061a960a9a09690766052)) = box17503_13_gram881_run16 := by decide +kernel

private def box17503_13_gram881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram881_run16.bind (run row17503Orientation.signs 5 0x40854053506254a140a1))).map Grid.toRows)
private def box17503_13_gram881_run24 : Option (Grid 11) := box17503_13_gram881_run24Rows.map Grid.ofRows
private theorem box17503_13_gram881_run24_eq : (box17503_13_gram881_run16.bind (run row17503Orientation.signs 5 0x40854053506254a140a1)) = box17503_13_gram881_run24 := by decide +kernel

private theorem box17503_13_gram881_run : box17503_13_gram880_left.bind (run row17503Orientation.signs 29 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3504397a175a184a154a140a1a671a941) = box17503_13_gram881_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3504397a175a184a154a140a1a671a941 box17503_13_gram881_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3 box17503_13_gram881_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x40854053506254a140a160816571869061a960a9a09690766052 box17503_13_gram881_run16_eq (box17503_13_gram881_run24_eq)))

def box17503_13_gram881 : Tree 11 := .close 29 0x40854053506254a140a160816571869061a960a9a0969076605275a1a6718671657161a951a8519895a3504397a175a184a154a140a1a671a941
private theorem box17503_13_gram881_checked : box17503_13_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram880_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram881_run (by decide +kernel)

private def box17503_13_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram880_right.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a893a891a851a891a4508487a184a154a1))).map Grid.toRows)
private def box17503_13_gram882_run0 : Option (Grid 11) := box17503_13_gram882_run0Rows.map Grid.ofRows
private theorem box17503_13_gram882_run0_eq : (box17503_13_gram880_right.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a893a891a851a891a4508487a184a154a1)) = box17503_13_gram882_run0 := by decide +kernel

private def box17503_13_gram882_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram882_run0.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a8))).map Grid.toRows)
private def box17503_13_gram882_run8 : Option (Grid 11) := box17503_13_gram882_run8Rows.map Grid.ofRows
private theorem box17503_13_gram882_run8_eq : (box17503_13_gram882_run0.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a8)) = box17503_13_gram882_run8 := by decide +kernel

private def box17503_13_gram882_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram882_run8.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a36052))).map Grid.toRows)
private def box17503_13_gram882_run16 : Option (Grid 11) := box17503_13_gram882_run16Rows.map Grid.ofRows
private theorem box17503_13_gram882_run16_eq : (box17503_13_gram882_run8.bind (run row17503Orientation.signs 8 0x60526081657186906180652081a961a960a9a0985098a697a19495a36052)) = box17503_13_gram882_run16 := by decide +kernel

private def box17503_13_gram882_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram882_run16.bind (run row17503Orientation.signs 7 0x60526081657186906180652081a9))).map Grid.toRows)
private def box17503_13_gram882_run24 : Option (Grid 11) := box17503_13_gram882_run24Rows.map Grid.ofRows
private theorem box17503_13_gram882_run24_eq : (box17503_13_gram882_run16.bind (run row17503Orientation.signs 7 0x60526081657186906180652081a9)) = box17503_13_gram882_run24 := by decide +kernel

private theorem box17503_13_gram882_run : box17503_13_gram880_right.bind (run row17503Orientation.signs 31 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a893a891a851a891a4508487a184a154a1) = box17503_13_gram882_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a893a891a851a891a4508487a184a154a1 box17503_13_gram882_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a8 box17503_13_gram882_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x60526081657186906180652081a961a960a9a0985098a697a19495a36052 box17503_13_gram882_run16_eq (box17503_13_gram882_run24_eq)))

def box17503_13_gram882 : Tree 11 := .close 31 0x60526081657186906180652081a961a960a9a0985098a697a19495a3605297a1938186716571a371a941903175a893a891a851a891a4508487a184a154a1
private theorem box17503_13_gram882_checked : box17503_13_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram880_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram882_run (by decide +kernel)

def box17503_13_gram880 : Tree 11 := .split 22 0x5198619495a3403164a961a953a8a398a69797a193814381a371a941703195a891a851a8718387a184a1a081 1 10 (113591201807175) box17503_13_gram881 box17503_13_gram882
private theorem box17503_13_gram880_checked : box17503_13_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram879_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram880_run box17503_13_gram880_left_eq box17503_13_gram880_right_eq box17503_13_gram881_checked box17503_13_gram882_checked

private def box17503_13_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram879_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_13_gram883_run0 : Option (Grid 11) := box17503_13_gram883_run0Rows.map Grid.ofRows
private theorem box17503_13_gram883_run0_eq : (box17503_13_gram879_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_13_gram883_run0 := by decide +kernel

private theorem box17503_13_gram883_run : box17503_13_gram879_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_13_gram883_run0 :=
  box17503_13_gram883_run0_eq

private def box17503_13_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram883_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram883_left : Option (Grid 11) := box17503_13_gram883_leftRows.map Grid.ofRows
private theorem box17503_13_gram883_left_eq : splitChild? row17503Orientation.signs box17503_13_gram883_run0 0 0 1 10 (113591201807175) false = box17503_13_gram883_left := by decide +kernel

private def box17503_13_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram883_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram883_right : Option (Grid 11) := box17503_13_gram883_rightRows.map Grid.ofRows
private theorem box17503_13_gram883_right_eq : splitChild? row17503Orientation.signs box17503_13_gram883_run0 0 0 1 10 (113591201807175) true = box17503_13_gram883_right := by decide +kernel

private def box17503_13_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram883_left.bind (run row17503Orientation.signs 4 0x53a897a1a371a941))).map Grid.toRows)
private def box17503_13_gram884_run0 : Option (Grid 11) := box17503_13_gram884_run0Rows.map Grid.ofRows
private theorem box17503_13_gram884_run0_eq : (box17503_13_gram883_left.bind (run row17503Orientation.signs 4 0x53a897a1a371a941)) = box17503_13_gram884_run0 := by decide +kernel

private theorem box17503_13_gram884_run : box17503_13_gram883_left.bind (run row17503Orientation.signs 4 0x53a897a1a371a941) = box17503_13_gram884_run0 :=
  box17503_13_gram884_run0_eq

private def box17503_13_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram884_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram884_left : Option (Grid 11) := box17503_13_gram884_leftRows.map Grid.ofRows
private theorem box17503_13_gram884_left_eq : splitChild? row17503Orientation.signs box17503_13_gram884_run0 0 0 1 8 (140125040652363) false = box17503_13_gram884_left := by decide +kernel

private def box17503_13_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram884_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram884_right : Option (Grid 11) := box17503_13_gram884_rightRows.map Grid.ofRows
private theorem box17503_13_gram884_right_eq : splitChild? row17503Orientation.signs box17503_13_gram884_run0 0 0 1 8 (140125040652363) true = box17503_13_gram884_right := by decide +kernel

private def box17503_13_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram884_left.bind (run row17503Orientation.signs 8 0x5183321064a953a8a38521a0a9804081a04184a1a081908140818031))).map Grid.toRows)
private def box17503_13_gram885_run0 : Option (Grid 11) := box17503_13_gram885_run0Rows.map Grid.ofRows
private theorem box17503_13_gram885_run0_eq : (box17503_13_gram884_left.bind (run row17503Orientation.signs 8 0x5183321064a953a8a38521a0a9804081a04184a1a081908140818031)) = box17503_13_gram885_run0 := by decide +kernel

private def box17503_13_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram885_run0.bind (run row17503Orientation.signs 6 0x5183321064a953a8a38521a0))).map Grid.toRows)
private def box17503_13_gram885_run8 : Option (Grid 11) := box17503_13_gram885_run8Rows.map Grid.ofRows
private theorem box17503_13_gram885_run8_eq : (box17503_13_gram885_run0.bind (run row17503Orientation.signs 6 0x5183321064a953a8a38521a0)) = box17503_13_gram885_run8 := by decide +kernel

private theorem box17503_13_gram885_run : box17503_13_gram884_left.bind (run row17503Orientation.signs 14 0x5183321064a953a8a38521a0a9804081a04184a1a081908140818031) = box17503_13_gram885_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5183321064a953a8a38521a0a9804081a04184a1a081908140818031 box17503_13_gram885_run0_eq (box17503_13_gram885_run8_eq)

private def box17503_13_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram885_run8 0 0 8 10 (-156913523330732) false).map Grid.toRows)
private def box17503_13_gram885_left : Option (Grid 11) := box17503_13_gram885_leftRows.map Grid.ofRows
private theorem box17503_13_gram885_left_eq : splitChild? row17503Orientation.signs box17503_13_gram885_run8 0 0 8 10 (-156913523330732) false = box17503_13_gram885_left := by decide +kernel

private def box17503_13_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram885_run8 0 0 8 10 (-156913523330732) true).map Grid.toRows)
private def box17503_13_gram885_right : Option (Grid 11) := box17503_13_gram885_rightRows.map Grid.ofRows
private theorem box17503_13_gram885_right_eq : splitChild? row17503Orientation.signs box17503_13_gram885_run8 0 0 8 10 (-156913523330732) true = box17503_13_gram885_right := by decide +kernel

private def box17503_13_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram885_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram886_run0 : Option (Grid 11) := box17503_13_gram886_run0Rows.map Grid.ofRows
private theorem box17503_13_gram886_run0_eq : (box17503_13_gram885_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8718387a184a1a381a081)) = box17503_13_gram886_run0 := by decide +kernel

private def box17503_13_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram886_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a8))).map Grid.toRows)
private def box17503_13_gram886_run8 : Option (Grid 11) := box17503_13_gram886_run8Rows.map Grid.ofRows
private theorem box17503_13_gram886_run8_eq : (box17503_13_gram886_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a8)) = box17503_13_gram886_run8 := by decide +kernel

private def box17503_13_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram886_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a8))).map Grid.toRows)
private def box17503_13_gram886_run16 : Option (Grid 11) := box17503_13_gram886_run16Rows.map Grid.ofRows
private theorem box17503_13_gram886_run16_eq : (box17503_13_gram886_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a172a1a251218051a8)) = box17503_13_gram886_run16 := by decide +kernel

private def box17503_13_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram886_run16.bind (run row17503Orientation.signs 2 0x219882a7))).map Grid.toRows)
private def box17503_13_gram886_run24 : Option (Grid 11) := box17503_13_gram886_run24Rows.map Grid.ofRows
private theorem box17503_13_gram886_run24_eq : (box17503_13_gram886_run16.bind (run row17503Orientation.signs 2 0x219882a7)) = box17503_13_gram886_run24 := by decide +kernel

private theorem box17503_13_gram886_run : box17503_13_gram885_left.bind (run row17503Orientation.signs 26 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8718387a184a1a381a081) = box17503_13_gram886_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8718387a184a1a381a081 box17503_13_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a8 box17503_13_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219882a721a77296927692a172a1a251218051a8 box17503_13_gram886_run16_eq (box17503_13_gram886_run24_eq)))

def box17503_13_gram886 : Tree 11 := .close 26 0x219882a721a77296927692a172a1a251218051a85198954397a154a19381438121a095a853a891a851a8718387a184a1a381a081
private theorem box17503_13_gram886_checked : box17503_13_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram886_run (by decide +kernel)

private def box17503_13_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram885_right.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a851a850a8a28587a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram887_run0 : Option (Grid 11) := box17503_13_gram887_run0Rows.map Grid.ofRows
private theorem box17503_13_gram887_run0_eq : (box17503_13_gram885_right.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a851a850a8a28587a184a140a1a381a081)) = box17503_13_gram887_run0 := by decide +kernel

private def box17503_13_gram887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram887_run0.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a8))).map Grid.toRows)
private def box17503_13_gram887_run8 : Option (Grid 11) := box17503_13_gram887_run8Rows.map Grid.ofRows
private theorem box17503_13_gram887_run8_eq : (box17503_13_gram887_run0.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a8)) = box17503_13_gram887_run8 := by decide +kernel

private def box17503_13_gram887_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram887_run8.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251))).map Grid.toRows)
private def box17503_13_gram887_run16 : Option (Grid 11) := box17503_13_gram887_run16Rows.map Grid.ofRows
private theorem box17503_13_gram887_run16_eq : (box17503_13_gram887_run8.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251)) = box17503_13_gram887_run16 := by decide +kernel

private def box17503_13_gram887_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram887_run16.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296))).map Grid.toRows)
private def box17503_13_gram887_run24 : Option (Grid 11) := box17503_13_gram887_run24Rows.map Grid.ofRows
private theorem box17503_13_gram887_run24_eq : (box17503_13_gram887_run16.bind (run row17503Orientation.signs 8 0xa852a271a2518231218082405120321021a932a872964296)) = box17503_13_gram887_run24 := by decide +kernel

private def box17503_13_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram887_run24.bind (run row17503Orientation.signs 4 0xa852a271a2518231))).map Grid.toRows)
private def box17503_13_gram887_run32 : Option (Grid 11) := box17503_13_gram887_run32Rows.map Grid.ofRows
private theorem box17503_13_gram887_run32_eq : (box17503_13_gram887_run24.bind (run row17503Orientation.signs 4 0xa852a271a2518231)) = box17503_13_gram887_run32 := by decide +kernel

private theorem box17503_13_gram887_run : box17503_13_gram885_right.bind (run row17503Orientation.signs 36 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a851a850a8a28587a184a140a1a381a081) = box17503_13_gram887_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a851a850a8a28587a184a140a1a381a081 box17503_13_gram887_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a8 box17503_13_gram887_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251 box17503_13_gram887_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a271a2518231218082405120321021a932a872964296 box17503_13_gram887_run24_eq (box17503_13_gram887_run32_eq))))

def box17503_13_gram887 : Tree 11 := .close 36 0xa852a271a2518231218082405120321021a932a872964296927682a5a285425354a192a14381a251725182a042a021a0a980512075a853a851a850a8a28587a184a140a1a381a081
private theorem box17503_13_gram887_checked : box17503_13_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram885_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram887_run (by decide +kernel)

def box17503_13_gram885 : Tree 11 := .split 14 0x5183321064a953a8a38521a0a9804081a04184a1a081908140818031 8 10 (-156913523330732) box17503_13_gram886 box17503_13_gram887
private theorem box17503_13_gram885_checked : box17503_13_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram884_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram885_run box17503_13_gram885_left_eq box17503_13_gram885_right_eq box17503_13_gram886_checked box17503_13_gram887_checked

private def box17503_13_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram884_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3718387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_13_gram888_run0 : Option (Grid 11) := box17503_13_gram888_run0Rows.map Grid.ofRows
private theorem box17503_13_gram888_run0_eq : (box17503_13_gram884_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3718387a184a1a3819381a08190818031)) = box17503_13_gram888_run0 := by decide +kernel

private def box17503_13_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3))).map Grid.toRows)
private def box17503_13_gram888_run8 : Option (Grid 11) := box17503_13_gram888_run8Rows.map Grid.ofRows
private theorem box17503_13_gram888_run8_eq : (box17503_13_gram888_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3)) = box17503_13_gram888_run8 := by decide +kernel

private def box17503_13_gram888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381))).map Grid.toRows)
private def box17503_13_gram888_run16 : Option (Grid 11) := box17503_13_gram888_run16Rows.map Grid.ofRows
private theorem box17503_13_gram888_run16_eq : (box17503_13_gram888_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381)) = box17503_13_gram888_run16 := by decide +kernel

private def box17503_13_gram888_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a6977296))).map Grid.toRows)
private def box17503_13_gram888_run24 : Option (Grid 11) := box17503_13_gram888_run24Rows.map Grid.ofRows
private theorem box17503_13_gram888_run24_eq : (box17503_13_gram888_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a6977296)) = box17503_13_gram888_run24 := by decide +kernel

private def box17503_13_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251))).map Grid.toRows)
private def box17503_13_gram888_run32 : Option (Grid 11) := box17503_13_gram888_run32Rows.map Grid.ofRows
private theorem box17503_13_gram888_run32_eq : (box17503_13_gram888_run24.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251)) = box17503_13_gram888_run32 := by decide +kernel

private def box17503_13_gram888_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run32.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a67165717251))).map Grid.toRows)
private def box17503_13_gram888_run40 : Option (Grid 11) := box17503_13_gram888_run40Rows.map Grid.ofRows
private theorem box17503_13_gram888_run40_eq : (box17503_13_gram888_run32.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a09692769076a28582436052a67165717251)) = box17503_13_gram888_run40 := by decide +kernel

private def box17503_13_gram888_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run40.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a096))).map Grid.toRows)
private def box17503_13_gram888_run48 : Option (Grid 11) := box17503_13_gram888_run48Rows.map Grid.ofRows
private theorem box17503_13_gram888_run48_eq : (box17503_13_gram888_run40.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a950a8a096)) = box17503_13_gram888_run48 := by decide +kernel

private def box17503_13_gram888_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram888_run48.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_13_gram888_run56 : Option (Grid 11) := box17503_13_gram888_run56Rows.map Grid.ofRows
private theorem box17503_13_gram888_run56_eq : (box17503_13_gram888_run48.bind (run row17503Orientation.signs 1 0xa521)) = box17503_13_gram888_run56 := by decide +kernel

private theorem box17503_13_gram888_run : box17503_13_gram884_right.bind (run row17503Orientation.signs 57 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3718387a184a1a3819381a08190818031) = box17503_13_gram888_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3718387a184a1a3819381a08190818031 box17503_13_gram888_run0_eq (run_from_eq row17503Orientation.signs 8 41 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3 box17503_13_gram888_run8_eq (run_from_eq row17503Orientation.signs 8 33 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381 box17503_13_gram888_run16_eq (run_from_eq row17503Orientation.signs 8 25 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a6977296 box17503_13_gram888_run24_eq (run_from_eq row17503Orientation.signs 8 17 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251 box17503_13_gram888_run32_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121305120a210321032a921a950a8a09692769076a28582436052a67165717251 box17503_13_gram888_run40_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121305120a210321032a921a950a8a096 box17503_13_gram888_run48_eq (box17503_13_gram888_run56_eq)))))))

def box17503_13_gram888 : Tree 11 := .close 57 0xa52121305120a210321032a921a950a8a09692769076a28582436052a671657172514251519842766194954375a154a17251321064a961a953a8a3985198a697729695a397a175a174a192a170a193814381a94121a091a851a850a85198a09895a3718387a184a1a3819381a08190818031
private theorem box17503_13_gram888_checked : box17503_13_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram884_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram888_run (by decide +kernel)

def box17503_13_gram884 : Tree 11 := .split 4 0x53a897a1a371a941 1 8 (140125040652363) box17503_13_gram885 box17503_13_gram888
private theorem box17503_13_gram884_checked : box17503_13_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram883_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram884_run box17503_13_gram884_left_eq box17503_13_gram884_right_eq box17503_13_gram885_checked box17503_13_gram888_checked

private def box17503_13_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram883_right.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a941703153a891a851a891a4718387a184a1a371))).map Grid.toRows)
private def box17503_13_gram889_run0 : Option (Grid 11) := box17503_13_gram889_run0Rows.map Grid.ofRows
private theorem box17503_13_gram889_run0_eq : (box17503_13_gram883_right.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a941703153a891a851a891a4718387a184a1a371)) = box17503_13_gram889_run0 := by decide +kernel

private def box17503_13_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run0.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a9417031))).map Grid.toRows)
private def box17503_13_gram889_run8 : Option (Grid 11) := box17503_13_gram889_run8Rows.map Grid.ofRows
private theorem box17503_13_gram889_run8_eq : (box17503_13_gram889_run0.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a9417031)) = box17503_13_gram889_run8 := by decide +kernel

private def box17503_13_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run8.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a385))).map Grid.toRows)
private def box17503_13_gram889_run16 : Option (Grid 11) := box17503_13_gram889_run16Rows.map Grid.ofRows
private theorem box17503_13_gram889_run16_eq : (box17503_13_gram889_run8.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a385)) = box17503_13_gram889_run16 := by decide +kernel

private def box17503_13_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run16.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a14031))).map Grid.toRows)
private def box17503_13_gram889_run24 : Option (Grid 11) := box17503_13_gram889_run24Rows.map Grid.ofRows
private theorem box17503_13_gram889_run24_eq : (box17503_13_gram889_run16.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a14031)) = box17503_13_gram889_run24 := by decide +kernel

private def box17503_13_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run24.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a6718671))).map Grid.toRows)
private def box17503_13_gram889_run32 : Option (Grid 11) := box17503_13_gram889_run32Rows.map Grid.ofRows
private theorem box17503_13_gram889_run32_eq : (box17503_13_gram889_run24.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a6718671)) = box17503_13_gram889_run32 := by decide +kernel

private def box17503_13_gram889_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a9))).map Grid.toRows)
private def box17503_13_gram889_run40 : Option (Grid 11) := box17503_13_gram889_run40Rows.map Grid.ofRows
private theorem box17503_13_gram889_run40_eq : (box17503_13_gram889_run32.bind (run row17503Orientation.signs 8 0x107670a5a085619460845062615260526081657121a086906480612061a9)) = box17503_13_gram889_run40 := by decide +kernel

private def box17503_13_gram889_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram889_run40.bind (run row17503Orientation.signs 7 0x107670a5a0856194608450626152))).map Grid.toRows)
private def box17503_13_gram889_run48 : Option (Grid 11) := box17503_13_gram889_run48Rows.map Grid.ofRows
private theorem box17503_13_gram889_run48_eq : (box17503_13_gram889_run40.bind (run row17503Orientation.signs 7 0x107670a5a0856194608450626152)) = box17503_13_gram889_run48 := by decide +kernel

private theorem box17503_13_gram889_run : box17503_13_gram883_right.bind (run row17503Orientation.signs 55 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a941703153a891a851a891a4718387a184a1a371) = box17503_13_gram889_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a941703153a891a851a891a4718387a184a1a371 box17503_13_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a9417031 box17503_13_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a385 box17503_13_gram889_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a14031 box17503_13_gram889_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a6718671 box17503_13_gram889_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x107670a5a085619460845062615260526081657121a086906480612061a9 box17503_13_gram889_run40_eq (box17503_13_gram889_run48_eq))))))

def box17503_13_gram889 : Tree 11 := .close 55 0x107670a5a085619460845062615260526081657121a086906480612061a960a950a8a0969076605275a1a671867165715198619495a3504375a154a1403164a961a993a853a85198a098a697a38595a397a1938143819081a371a941703153a891a851a891a4718387a184a1a371
private theorem box17503_13_gram889_checked : box17503_13_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram883_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram889_run (by decide +kernel)

def box17503_13_gram883 : Tree 11 := .split 1 0x95a8 1 10 (113591201807175) box17503_13_gram884 box17503_13_gram889
private theorem box17503_13_gram883_checked : box17503_13_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram879_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram883_run box17503_13_gram883_left_eq box17503_13_gram883_right_eq box17503_13_gram884_checked box17503_13_gram889_checked

def box17503_13_gram879 : Tree 11 := .split 13 0x908190a191a874837183908387a184a1a98193814381a0818031 8 10 (-163102426405526) box17503_13_gram880 box17503_13_gram883
private theorem box17503_13_gram879_checked : box17503_13_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram863_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram879_run box17503_13_gram879_left_eq box17503_13_gram879_right_eq box17503_13_gram880_checked box17503_13_gram883_checked

def box17503_13_gram863 : Tree 11 := .split 4 0x82a5a28591a882a5 1 8 (128102879811978) box17503_13_gram864 box17503_13_gram879
private theorem box17503_13_gram863_checked : box17503_13_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram857_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram863_run box17503_13_gram863_left_eq box17503_13_gram863_right_eq box17503_13_gram864_checked box17503_13_gram879_checked

def box17503_13_gram857 : Tree 11 := .split 1 0x84a1 8 10 (-175480232555113) box17503_13_gram858 box17503_13_gram863
theorem box17503_13_gram857_checked : box17503_13_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram856_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram857_run box17503_13_gram857_left_eq box17503_13_gram857_right_eq box17503_13_gram858_checked box17503_13_gram863_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
