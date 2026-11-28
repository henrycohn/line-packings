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
private def box17503_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram97_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram143_run0 : Option (Grid 11) := box17503_7_gram143_run0Rows.map Grid.ofRows
private theorem box17503_7_gram143_run0_eq : (box17503_7_gram97_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram143_run0 := by decide +kernel

private theorem box17503_7_gram143_run : box17503_7_gram97_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram143_run0 :=
  box17503_7_gram143_run0_eq

private def box17503_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram143_run0 0 0 1 10 (70943010843551) false).map Grid.toRows)
private def box17503_7_gram143_left : Option (Grid 11) := box17503_7_gram143_leftRows.map Grid.ofRows
private theorem box17503_7_gram143_left_eq : splitChild? row17503Orientation.signs box17503_7_gram143_run0 0 0 1 10 (70943010843551) false = box17503_7_gram143_left := by decide +kernel

private def box17503_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram143_run0 0 0 1 10 (70943010843551) true).map Grid.toRows)
private def box17503_7_gram143_right : Option (Grid 11) := box17503_7_gram143_rightRows.map Grid.ofRows
private theorem box17503_7_gram143_right_eq : splitChild? row17503Orientation.signs box17503_7_gram143_run0 0 0 1 10 (70943010843551) true = box17503_7_gram143_right := by decide +kernel

private def box17503_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram143_left.bind (run row17503Orientation.signs 3 0x904140314381))).map Grid.toRows)
private def box17503_7_gram144_run0 : Option (Grid 11) := box17503_7_gram144_run0Rows.map Grid.ofRows
private theorem box17503_7_gram144_run0_eq : (box17503_7_gram143_left.bind (run row17503Orientation.signs 3 0x904140314381)) = box17503_7_gram144_run0 := by decide +kernel

private theorem box17503_7_gram144_run : box17503_7_gram143_left.bind (run row17503Orientation.signs 3 0x904140314381) = box17503_7_gram144_run0 :=
  box17503_7_gram144_run0_eq

private def box17503_7_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram144_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram144_left : Option (Grid 11) := box17503_7_gram144_leftRows.map Grid.ofRows
private theorem box17503_7_gram144_left_eq : splitChild? row17503Orientation.signs box17503_7_gram144_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram144_left := by decide +kernel

private def box17503_7_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram144_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram144_right : Option (Grid 11) := box17503_7_gram144_rightRows.map Grid.ofRows
private theorem box17503_7_gram144_right_eq : splitChild? row17503Orientation.signs box17503_7_gram144_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram144_right := by decide +kernel

private def box17503_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram144_left.bind (run row17503Orientation.signs 3 0x91a8a98484a1))).map Grid.toRows)
private def box17503_7_gram145_run0 : Option (Grid 11) := box17503_7_gram145_run0Rows.map Grid.ofRows
private theorem box17503_7_gram145_run0_eq : (box17503_7_gram144_left.bind (run row17503Orientation.signs 3 0x91a8a98484a1)) = box17503_7_gram145_run0 := by decide +kernel

private theorem box17503_7_gram145_run : box17503_7_gram144_left.bind (run row17503Orientation.signs 3 0x91a8a98484a1) = box17503_7_gram145_run0 :=
  box17503_7_gram145_run0_eq

private def box17503_7_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram145_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram145_left : Option (Grid 11) := box17503_7_gram145_leftRows.map Grid.ofRows
private theorem box17503_7_gram145_left_eq : splitChild? row17503Orientation.signs box17503_7_gram145_run0 0 0 1 8 (173097215861337) false = box17503_7_gram145_left := by decide +kernel

private def box17503_7_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram145_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram145_right : Option (Grid 11) := box17503_7_gram145_rightRows.map Grid.ofRows
private theorem box17503_7_gram145_right_eq : splitChild? row17503Orientation.signs box17503_7_gram145_run0 0 0 1 8 (173097215861337) true = box17503_7_gram145_right := by decide +kernel

private def box17503_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram145_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a98090a14381a041403184a14381a0818031))).map Grid.toRows)
private def box17503_7_gram146_run0 : Option (Grid 11) := box17503_7_gram146_run0Rows.map Grid.ofRows
private theorem box17503_7_gram146_run0_eq : (box17503_7_gram145_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a98090a14381a041403184a14381a0818031)) = box17503_7_gram146_run0 := by decide +kernel

private def box17503_7_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a980))).map Grid.toRows)
private def box17503_7_gram146_run8 : Option (Grid 11) := box17503_7_gram146_run8Rows.map Grid.ofRows
private theorem box17503_7_gram146_run8_eq : (box17503_7_gram146_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a980)) = box17503_7_gram146_run8 := by decide +kernel

private def box17503_7_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram146_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a980))).map Grid.toRows)
private def box17503_7_gram146_run16 : Option (Grid 11) := box17503_7_gram146_run16Rows.map Grid.ofRows
private theorem box17503_7_gram146_run16_eq : (box17503_7_gram146_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a980)) = box17503_7_gram146_run16 := by decide +kernel

private def box17503_7_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram146_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210))).map Grid.toRows)
private def box17503_7_gram146_run24 : Option (Grid 11) := box17503_7_gram146_run24Rows.map Grid.ofRows
private theorem box17503_7_gram146_run24_eq : (box17503_7_gram146_run16.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27121a03210)) = box17503_7_gram146_run24 := by decide +kernel

private def box17503_7_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram146_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_7_gram146_run32 : Option (Grid 11) := box17503_7_gram146_run32Rows.map Grid.ofRows
private theorem box17503_7_gram146_run32_eq : (box17503_7_gram146_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_7_gram146_run32 := by decide +kernel

private theorem box17503_7_gram146_run : box17503_7_gram145_left.bind (run row17503Orientation.signs 34 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a98090a14381a041403184a14381a0818031) = box17503_7_gram146_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a98090a14381a041403184a14381a0818031 box17503_7_gram146_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a980 box17503_7_gram146_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a980 box17503_7_gram146_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a18231218082a5a27121a03210 box17503_7_gram146_run24_eq (box17503_7_gram146_run32_eq))))

def box17503_7_gram146 : Tree 11 := .close 34 0x21a77296a28592a18231218082a5a27121a03210729692a1a28582a5a271729692a1a98097a1908121a0a98090a1a0414031a98090a14381a041403184a14381a0818031
private theorem box17503_7_gram146_checked : box17503_7_gram146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram145_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram146_run (by decide +kernel)

private def box17503_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram145_right.bind (run row17503Orientation.signs 2 0xa0848431))).map Grid.toRows)
private def box17503_7_gram147_run0 : Option (Grid 11) := box17503_7_gram147_run0Rows.map Grid.ofRows
private theorem box17503_7_gram147_run0_eq : (box17503_7_gram145_right.bind (run row17503Orientation.signs 2 0xa0848431)) = box17503_7_gram147_run0 := by decide +kernel

private theorem box17503_7_gram147_run : box17503_7_gram145_right.bind (run row17503Orientation.signs 2 0xa0848431) = box17503_7_gram147_run0 :=
  box17503_7_gram147_run0_eq

def box17503_7_gram147 : Tree 11 := .close 2 0xa0848431
private theorem box17503_7_gram147_checked : box17503_7_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram145_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram147_run (by decide +kernel)

def box17503_7_gram145 : Tree 11 := .split 3 0x91a8a98484a1 1 8 (173097215861337) box17503_7_gram146 box17503_7_gram147
private theorem box17503_7_gram145_checked : box17503_7_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram144_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram145_run box17503_7_gram145_left_eq box17503_7_gram145_right_eq box17503_7_gram146_checked box17503_7_gram147_checked

private theorem box17503_7_gram148_run : box17503_7_gram144_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram144_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram144_right

private def box17503_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram144_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram148_left : Option (Grid 11) := box17503_7_gram148_leftRows.map Grid.ofRows
private theorem box17503_7_gram148_left_eq : splitChild? row17503Orientation.signs box17503_7_gram144_right 0 0 1 8 (173097215861337) false = box17503_7_gram148_left := by decide +kernel

private def box17503_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram144_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram148_right : Option (Grid 11) := box17503_7_gram148_rightRows.map Grid.ofRows
private theorem box17503_7_gram148_right_eq : splitChild? row17503Orientation.signs box17503_7_gram144_right 0 0 1 8 (173097215861337) true = box17503_7_gram148_right := by decide +kernel

private def box17503_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram148_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_7_gram149_run0 : Option (Grid 11) := box17503_7_gram149_run0Rows.map Grid.ofRows
private theorem box17503_7_gram149_run0_eq : (box17503_7_gram148_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_7_gram149_run0 := by decide +kernel

private theorem box17503_7_gram149_run : box17503_7_gram148_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_7_gram149_run0 :=
  box17503_7_gram149_run0_eq

private def box17503_7_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram149_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram149_left : Option (Grid 11) := box17503_7_gram149_leftRows.map Grid.ofRows
private theorem box17503_7_gram149_left_eq : splitChild? row17503Orientation.signs box17503_7_gram149_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram149_left := by decide +kernel

private def box17503_7_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram149_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram149_right : Option (Grid 11) := box17503_7_gram149_rightRows.map Grid.ofRows
private theorem box17503_7_gram149_right_eq : splitChild? row17503Orientation.signs box17503_7_gram149_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram149_right := by decide +kernel

private def box17503_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram149_left.bind (run row17503Orientation.signs 4 0x9083938191a8a081))).map Grid.toRows)
private def box17503_7_gram150_run0 : Option (Grid 11) := box17503_7_gram150_run0Rows.map Grid.ofRows
private theorem box17503_7_gram150_run0_eq : (box17503_7_gram149_left.bind (run row17503Orientation.signs 4 0x9083938191a8a081)) = box17503_7_gram150_run0 := by decide +kernel

private theorem box17503_7_gram150_run : box17503_7_gram149_left.bind (run row17503Orientation.signs 4 0x9083938191a8a081) = box17503_7_gram150_run0 :=
  box17503_7_gram150_run0_eq

private def box17503_7_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram150_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram150_left : Option (Grid 11) := box17503_7_gram150_leftRows.map Grid.ofRows
private theorem box17503_7_gram150_left_eq : splitChild? row17503Orientation.signs box17503_7_gram150_run0 0 0 1 10 (58271646482075) false = box17503_7_gram150_left := by decide +kernel

private def box17503_7_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram150_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram150_right : Option (Grid 11) := box17503_7_gram150_rightRows.map Grid.ofRows
private theorem box17503_7_gram150_right_eq : splitChild? row17503Orientation.signs box17503_7_gram150_run0 0 0 1 10 (58271646482075) true = box17503_7_gram150_right := by decide +kernel

private def box17503_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram150_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98072a190a121a0a980512050a8a04140314381918484a1))).map Grid.toRows)
private def box17503_7_gram151_run0 : Option (Grid 11) := box17503_7_gram151_run0Rows.map Grid.ofRows
private theorem box17503_7_gram151_run0_eq : (box17503_7_gram150_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a98072a190a121a0a980512050a8a04140314381918484a1)) = box17503_7_gram151_run0 := by decide +kernel

private def box17503_7_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram151_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98072a190a121a0))).map Grid.toRows)
private def box17503_7_gram151_run8 : Option (Grid 11) := box17503_7_gram151_run8Rows.map Grid.ofRows
private theorem box17503_7_gram151_run8_eq : (box17503_7_gram151_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1a98072a190a121a0)) = box17503_7_gram151_run8 := by decide +kernel

private theorem box17503_7_gram151_run : box17503_7_gram150_left.bind (run row17503Orientation.signs 15 0x90a1a98090a1a98072a190a121a0a980512050a8a04140314381918484a1) = box17503_7_gram151_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1a98072a190a121a0a980512050a8a04140314381918484a1 box17503_7_gram151_run0_eq (box17503_7_gram151_run8_eq)

private def box17503_7_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram151_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram151_left : Option (Grid 11) := box17503_7_gram151_leftRows.map Grid.ofRows
private theorem box17503_7_gram151_left_eq : splitChild? row17503Orientation.signs box17503_7_gram151_run8 0 0 1 8 (160817496562848) false = box17503_7_gram151_left := by decide +kernel

private def box17503_7_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram151_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram151_right : Option (Grid 11) := box17503_7_gram151_rightRows.map Grid.ofRows
private theorem box17503_7_gram151_right_eq : splitChild? row17503Orientation.signs box17503_7_gram151_run8 0 0 1 8 (160817496562848) true = box17503_7_gram151_right := by decide +kernel

private def box17503_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram151_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a25121a0a98051a89276918497a184a1a08190818031a980))).map Grid.toRows)
private def box17503_7_gram152_run0 : Option (Grid 11) := box17503_7_gram152_run0Rows.map Grid.ofRows
private theorem box17503_7_gram152_run0_eq : (box17503_7_gram151_left.bind (run row17503Orientation.signs 8 0xa092905292a190a1a25121a0a98051a89276918497a184a1a08190818031a980)) = box17503_7_gram152_run0 := by decide +kernel

private def box17503_7_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram152_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a25121a0a98051a8))).map Grid.toRows)
private def box17503_7_gram152_run8 : Option (Grid 11) := box17503_7_gram152_run8Rows.map Grid.ofRows
private theorem box17503_7_gram152_run8_eq : (box17503_7_gram152_run0.bind (run row17503Orientation.signs 8 0xa092905292a190a1a25121a0a98051a8)) = box17503_7_gram152_run8 := by decide +kernel

private theorem box17503_7_gram152_run : box17503_7_gram151_left.bind (run row17503Orientation.signs 16 0xa092905292a190a1a25121a0a98051a89276918497a184a1a08190818031a980) = box17503_7_gram152_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa092905292a190a1a25121a0a98051a89276918497a184a1a08190818031a980 box17503_7_gram152_run0_eq (box17503_7_gram152_run8_eq)

def box17503_7_gram152 : Tree 11 := .close 16 0xa092905292a190a1a25121a0a98051a89276918497a184a1a08190818031a980
private theorem box17503_7_gram152_checked : box17503_7_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram151_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram152_run (by decide +kernel)

private def box17503_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram151_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a0818031))).map Grid.toRows)
private def box17503_7_gram153_run0 : Option (Grid 11) := box17503_7_gram153_run0Rows.map Grid.ofRows
private theorem box17503_7_gram153_run0_eq : (box17503_7_gram151_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a0818031)) = box17503_7_gram153_run0 := by decide +kernel

private def box17503_7_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram153_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_7_gram153_run8 : Option (Grid 11) := box17503_7_gram153_run8Rows.map Grid.ofRows
private theorem box17503_7_gram153_run8_eq : (box17503_7_gram153_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_7_gram153_run8 := by decide +kernel

private theorem box17503_7_gram153_run : box17503_7_gram151_right.bind (run row17503Orientation.signs 11 0x927697a192a172a1a25121a0512051a850a8a0818031) = box17503_7_gram153_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0512051a850a8a0818031 box17503_7_gram153_run0_eq (box17503_7_gram153_run8_eq)

def box17503_7_gram153 : Tree 11 := .close 11 0x927697a192a172a1a25121a0512051a850a8a0818031
private theorem box17503_7_gram153_checked : box17503_7_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram151_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram153_run (by decide +kernel)

def box17503_7_gram151 : Tree 11 := .split 15 0x90a1a98090a1a98072a190a121a0a980512050a8a04140314381918484a1 1 8 (160817496562848) box17503_7_gram152 box17503_7_gram153
private theorem box17503_7_gram151_checked : box17503_7_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram150_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram151_run box17503_7_gram151_left_eq box17503_7_gram151_right_eq box17503_7_gram152_checked box17503_7_gram153_checked

private def box17503_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram150_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a980321021a090a1a04140314381a94184a1a081))).map Grid.toRows)
private def box17503_7_gram154_run0 : Option (Grid 11) := box17503_7_gram154_run0Rows.map Grid.ofRows
private theorem box17503_7_gram154_run0_eq : (box17503_7_gram150_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1a980321021a090a1a04140314381a94184a1a081)) = box17503_7_gram154_run0 := by decide +kernel

private def box17503_7_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram154_run0.bind (run row17503Orientation.signs 5 0x90a1a98090a1a9803210))).map Grid.toRows)
private def box17503_7_gram154_run8 : Option (Grid 11) := box17503_7_gram154_run8Rows.map Grid.ofRows
private theorem box17503_7_gram154_run8_eq : (box17503_7_gram154_run0.bind (run row17503Orientation.signs 5 0x90a1a98090a1a9803210)) = box17503_7_gram154_run8 := by decide +kernel

private theorem box17503_7_gram154_run : box17503_7_gram150_right.bind (run row17503Orientation.signs 13 0x90a1a98090a1a980321021a090a1a04140314381a94184a1a081) = box17503_7_gram154_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a98090a1a980321021a090a1a04140314381a94184a1a081 box17503_7_gram154_run0_eq (box17503_7_gram154_run8_eq)

private def box17503_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram154_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram154_left : Option (Grid 11) := box17503_7_gram154_leftRows.map Grid.ofRows
private theorem box17503_7_gram154_left_eq : splitChild? row17503Orientation.signs box17503_7_gram154_run8 0 0 1 8 (160817496562848) false = box17503_7_gram154_left := by decide +kernel

private def box17503_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram154_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram154_right : Option (Grid 11) := box17503_7_gram154_rightRows.map Grid.ofRows
private theorem box17503_7_gram154_right_eq : splitChild? row17503Orientation.signs box17503_7_gram154_run8 0 0 1 8 (160817496562848) true = box17503_7_gram154_right := by decide +kernel

private def box17503_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram154_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a0a980512051a850a8a08190818031))).map Grid.toRows)
private def box17503_7_gram155_run0 : Option (Grid 11) := box17503_7_gram155_run0Rows.map Grid.ofRows
private theorem box17503_7_gram155_run0_eq : (box17503_7_gram154_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a0a980512051a850a8a08190818031)) = box17503_7_gram155_run0 := by decide +kernel

private def box17503_7_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram155_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a2518231))).map Grid.toRows)
private def box17503_7_gram155_run8 : Option (Grid 11) := box17503_7_gram155_run8Rows.map Grid.ofRows
private theorem box17503_7_gram155_run8_eq : (box17503_7_gram155_run0.bind (run row17503Orientation.signs 7 0x21a77296a28597a192a1a2518231)) = box17503_7_gram155_run8 := by decide +kernel

private theorem box17503_7_gram155_run : box17503_7_gram154_left.bind (run row17503Orientation.signs 15 0x21a77296a28597a192a1a251823121a0a980512051a850a8a08190818031) = box17503_7_gram155_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28597a192a1a251823121a0a980512051a850a8a08190818031 box17503_7_gram155_run0_eq (box17503_7_gram155_run8_eq)

def box17503_7_gram155 : Tree 11 := .close 15 0x21a77296a28597a192a1a251823121a0a980512051a850a8a08190818031
private theorem box17503_7_gram155_checked : box17503_7_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram155_run (by decide +kernel)

private def box17503_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram154_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a89084718387a184a1a081408184318031))).map Grid.toRows)
private def box17503_7_gram156_run0 : Option (Grid 11) := box17503_7_gram156_run0Rows.map Grid.ofRows
private theorem box17503_7_gram156_run0_eq : (box17503_7_gram154_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a89084718387a184a1a081408184318031)) = box17503_7_gram156_run0 := by decide +kernel

private def box17503_7_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram156_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8))).map Grid.toRows)
private def box17503_7_gram156_run8 : Option (Grid 11) := box17503_7_gram156_run8Rows.map Grid.ofRows
private theorem box17503_7_gram156_run8_eq : (box17503_7_gram156_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a980512091a851a850a8)) = box17503_7_gram156_run8 := by decide +kernel

private def box17503_7_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram156_run8.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_7_gram156_run16 : Option (Grid 11) := box17503_7_gram156_run16Rows.map Grid.ofRows
private theorem box17503_7_gram156_run16_eq : (box17503_7_gram156_run8.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_7_gram156_run16 := by decide +kernel

private theorem box17503_7_gram156_run : box17503_7_gram154_right.bind (run row17503Orientation.signs 19 0x927697a192a172a1a25121a0a980512091a851a850a89084718387a184a1a081408184318031) = box17503_7_gram156_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a192a172a1a25121a0a980512091a851a850a89084718387a184a1a081408184318031 box17503_7_gram156_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a192a172a1a25121a0a980512091a851a850a8 box17503_7_gram156_run8_eq (box17503_7_gram156_run16_eq))

def box17503_7_gram156 : Tree 11 := .close 19 0x927697a192a172a1a25121a0a980512091a851a850a89084718387a184a1a081408184318031
private theorem box17503_7_gram156_checked : box17503_7_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram156_run (by decide +kernel)

def box17503_7_gram154 : Tree 11 := .split 13 0x90a1a98090a1a980321021a090a1a04140314381a94184a1a081 1 8 (160817496562848) box17503_7_gram155 box17503_7_gram156
private theorem box17503_7_gram154_checked : box17503_7_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram150_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram154_run box17503_7_gram154_left_eq box17503_7_gram154_right_eq box17503_7_gram155_checked box17503_7_gram156_checked

def box17503_7_gram150 : Tree 11 := .split 4 0x9083938191a8a081 1 10 (58271646482075) box17503_7_gram151 box17503_7_gram154
private theorem box17503_7_gram150_checked : box17503_7_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram149_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram150_run box17503_7_gram150_left_eq box17503_7_gram150_right_eq box17503_7_gram151_checked box17503_7_gram154_checked

private def box17503_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram149_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_7_gram157_run0 : Option (Grid 11) := box17503_7_gram157_run0Rows.map Grid.ofRows
private theorem box17503_7_gram157_run0_eq : (box17503_7_gram149_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_7_gram157_run0 := by decide +kernel

private theorem box17503_7_gram157_run : box17503_7_gram149_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_7_gram157_run0 :=
  box17503_7_gram157_run0_eq

private def box17503_7_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram157_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram157_left : Option (Grid 11) := box17503_7_gram157_leftRows.map Grid.ofRows
private theorem box17503_7_gram157_left_eq : splitChild? row17503Orientation.signs box17503_7_gram157_run0 0 0 1 10 (58271646482075) false = box17503_7_gram157_left := by decide +kernel

private def box17503_7_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram157_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram157_right : Option (Grid 11) := box17503_7_gram157_rightRows.map Grid.ofRows
private theorem box17503_7_gram157_right_eq : splitChild? row17503Orientation.signs box17503_7_gram157_run0 0 0 1 10 (58271646482075) true = box17503_7_gram157_right := by decide +kernel

private def box17503_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram157_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a897a1a941512050a8918484a1a081a041))).map Grid.toRows)
private def box17503_7_gram158_run0 : Option (Grid 11) := box17503_7_gram158_run0Rows.map Grid.ofRows
private theorem box17503_7_gram158_run0_eq : (box17503_7_gram157_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a897a1a941512050a8918484a1a081a041)) = box17503_7_gram158_run0 := by decide +kernel

private def box17503_7_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram158_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a8))).map Grid.toRows)
private def box17503_7_gram158_run8 : Option (Grid 11) := box17503_7_gram158_run8Rows.map Grid.ofRows
private theorem box17503_7_gram158_run8_eq : (box17503_7_gram158_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a8)) = box17503_7_gram158_run8 := by decide +kernel

private def box17503_7_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram158_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251))).map Grid.toRows)
private def box17503_7_gram158_run16 : Option (Grid 11) := box17503_7_gram158_run16Rows.map Grid.ofRows
private theorem box17503_7_gram158_run16_eq : (box17503_7_gram158_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a974976274a192a17451a251)) = box17503_7_gram158_run16 := by decide +kernel

private def box17503_7_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram158_run16.bind (run row17503Orientation.signs 5 0xa52121305120a2103210))).map Grid.toRows)
private def box17503_7_gram158_run24 : Option (Grid 11) := box17503_7_gram158_run24Rows.map Grid.ofRows
private theorem box17503_7_gram158_run24_eq : (box17503_7_gram158_run16.bind (run row17503Orientation.signs 5 0xa52121305120a2103210)) = box17503_7_gram158_run24 := by decide +kernel

private theorem box17503_7_gram158_run : box17503_7_gram157_left.bind (run row17503Orientation.signs 29 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a897a1a941512050a8918484a1a081a041) = box17503_7_gram158_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a897a1a941512050a8918484a1a081a041 box17503_7_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a8 box17503_7_gram158_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa52121305120a210321021a99276a974976274a192a17451a251 box17503_7_gram158_run16_eq (box17503_7_gram158_run24_eq)))

def box17503_7_gram158 : Tree 11 := .close 29 0xa52121305120a210321021a99276a974976274a192a17451a251725121a0927675a154a172a1a25151a897a1a941512050a8918484a1a081a041
private theorem box17503_7_gram158_checked : box17503_7_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram157_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram158_run (by decide +kernel)

private def box17503_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram157_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a041904151a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram159_run0 : Option (Grid 11) := box17503_7_gram159_run0Rows.map Grid.ofRows
private theorem box17503_7_gram159_run0_eq : (box17503_7_gram157_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a041904151a8918484a1a081)) = box17503_7_gram159_run0 := by decide +kernel

private def box17503_7_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram159_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_7_gram159_run8 : Option (Grid 11) := box17503_7_gram159_run8Rows.map Grid.ofRows
private theorem box17503_7_gram159_run8_eq : (box17503_7_gram159_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_7_gram159_run8 := by decide +kernel

private theorem box17503_7_gram159_run : box17503_7_gram157_right.bind (run row17503Orientation.signs 9 0x75a1512050a8a041904151a8918484a1a081) = box17503_7_gram159_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1512050a8a041904151a8918484a1a081 box17503_7_gram159_run0_eq (box17503_7_gram159_run8_eq)

private def box17503_7_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram159_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram159_left : Option (Grid 11) := box17503_7_gram159_leftRows.map Grid.ofRows
private theorem box17503_7_gram159_left_eq : splitChild? row17503Orientation.signs box17503_7_gram159_run8 0 0 1 8 (160817496562848) false = box17503_7_gram159_left := by decide +kernel

private def box17503_7_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram159_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram159_right : Option (Grid 11) := box17503_7_gram159_rightRows.map Grid.ofRows
private theorem box17503_7_gram159_right_eq : splitChild? row17503Orientation.signs box17503_7_gram159_run8 0 0 1 8 (160817496562848) true = box17503_7_gram159_right := by decide +kernel

private def box17503_7_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram159_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8518787a390a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram160_run0 : Option (Grid 11) := box17503_7_gram160_run0Rows.map Grid.ofRows
private theorem box17503_7_gram160_run0_eq : (box17503_7_gram159_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8518787a390a1a981a381a0818031)) = box17503_7_gram160_run0 := by decide +kernel

private def box17503_7_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram160_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a0a980))).map Grid.toRows)
private def box17503_7_gram160_run8 : Option (Grid 11) := box17503_7_gram160_run8Rows.map Grid.ofRows
private theorem box17503_7_gram160_run8_eq : (box17503_7_gram160_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a0a980)) = box17503_7_gram160_run8 := by decide +kernel

private theorem box17503_7_gram160_run : box17503_7_gram159_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0a98051a8518787a390a1a981a381a0818031) = box17503_7_gram160_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0a98051a8518787a390a1a981a381a0818031 box17503_7_gram160_run0_eq (box17503_7_gram160_run8_eq)

def box17503_7_gram160 : Tree 11 := .close 15 0x927697a192a172a1a25121a0a98051a8518787a390a1a981a381a0818031
private theorem box17503_7_gram160_checked : box17503_7_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram160_run (by decide +kernel)

private def box17503_7_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram159_right.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031))).map Grid.toRows)
private def box17503_7_gram161_run0 : Option (Grid 11) := box17503_7_gram161_run0Rows.map Grid.ofRows
private theorem box17503_7_gram161_run0_eq : (box17503_7_gram159_right.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031)) = box17503_7_gram161_run0 := by decide +kernel

private def box17503_7_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram161_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184))).map Grid.toRows)
private def box17503_7_gram161_run8 : Option (Grid 11) := box17503_7_gram161_run8Rows.map Grid.ofRows
private theorem box17503_7_gram161_run8_eq : (box17503_7_gram161_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184)) = box17503_7_gram161_run8 := by decide +kernel

private def box17503_7_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram161_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a1))).map Grid.toRows)
private def box17503_7_gram161_run16 : Option (Grid 11) := box17503_7_gram161_run16Rows.map Grid.ofRows
private theorem box17503_7_gram161_run16_eq : (box17503_7_gram161_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a1)) = box17503_7_gram161_run16 := by decide +kernel

private def box17503_7_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram161_run16.bind (run row17503Orientation.signs 1 0x7521))).map Grid.toRows)
private def box17503_7_gram161_run24 : Option (Grid 11) := box17503_7_gram161_run24Rows.map Grid.ofRows
private theorem box17503_7_gram161_run24_eq : (box17503_7_gram161_run16.bind (run row17503Orientation.signs 1 0x7521)) = box17503_7_gram161_run24 := by decide +kernel

private theorem box17503_7_gram161_run : box17503_7_gram159_right.bind (run row17503Orientation.signs 25 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031) = box17503_7_gram161_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031 box17503_7_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184 box17503_7_gram161_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x752121a0512021a97296927697a175a192a1 box17503_7_gram161_run16_eq (box17503_7_gram161_run24_eq)))

def box17503_7_gram161 : Tree 11 := .close 25 0x752121a0512021a97296927697a175a192a172a1a25121a0a980512051a850a89184908484a190a140a1a981a08184318031
private theorem box17503_7_gram161_checked : box17503_7_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram159_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram161_run (by decide +kernel)

def box17503_7_gram159 : Tree 11 := .split 9 0x75a1512050a8a041904151a8918484a1a081 1 8 (160817496562848) box17503_7_gram160 box17503_7_gram161
private theorem box17503_7_gram159_checked : box17503_7_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram157_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram159_run box17503_7_gram159_left_eq box17503_7_gram159_right_eq box17503_7_gram160_checked box17503_7_gram161_checked

def box17503_7_gram157 : Tree 11 := .split 1 0x75a8 1 10 (58271646482075) box17503_7_gram158 box17503_7_gram159
private theorem box17503_7_gram157_checked : box17503_7_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram149_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram157_run box17503_7_gram157_left_eq box17503_7_gram157_right_eq box17503_7_gram158_checked box17503_7_gram159_checked

def box17503_7_gram149 : Tree 11 := .split 4 0x4031438184a18031 8 10 (-159642561373887) box17503_7_gram150 box17503_7_gram157
private theorem box17503_7_gram149_checked : box17503_7_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram148_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram149_run box17503_7_gram149_left_eq box17503_7_gram149_right_eq box17503_7_gram150_checked box17503_7_gram157_checked

private def box17503_7_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram148_right.bind (run row17503Orientation.signs 8 0x321021a0a041403143819041918484a140a1a08184318031))).map Grid.toRows)
private def box17503_7_gram162_run0 : Option (Grid 11) := box17503_7_gram162_run0Rows.map Grid.ofRows
private theorem box17503_7_gram162_run0_eq : (box17503_7_gram148_right.bind (run row17503Orientation.signs 8 0x321021a0a041403143819041918484a140a1a08184318031)) = box17503_7_gram162_run0 := by decide +kernel

private def box17503_7_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram162_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031))).map Grid.toRows)
private def box17503_7_gram162_run8 : Option (Grid 11) := box17503_7_gram162_run8Rows.map Grid.ofRows
private theorem box17503_7_gram162_run8_eq : (box17503_7_gram162_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031)) = box17503_7_gram162_run8 := by decide +kernel

private theorem box17503_7_gram162_run : box17503_7_gram148_right.bind (run row17503Orientation.signs 12 0x321021a0a041403143819041918484a140a1a08184318031) = box17503_7_gram162_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a0a041403143819041918484a140a1a08184318031 box17503_7_gram162_run0_eq (box17503_7_gram162_run8_eq)

private def box17503_7_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram162_run8 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram162_left : Option (Grid 11) := box17503_7_gram162_leftRows.map Grid.ofRows
private theorem box17503_7_gram162_left_eq : splitChild? row17503Orientation.signs box17503_7_gram162_run8 0 0 8 10 (-159642561373887) false = box17503_7_gram162_left := by decide +kernel

private def box17503_7_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram162_run8 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram162_right : Option (Grid 11) := box17503_7_gram162_rightRows.map Grid.ofRows
private theorem box17503_7_gram162_right_eq : splitChild? row17503Orientation.signs box17503_7_gram162_run8 0 0 8 10 (-159642561373887) true = box17503_7_gram162_right := by decide +kernel

private def box17503_7_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram162_left.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a851a850a8908484a190a140a1a981a081))).map Grid.toRows)
private def box17503_7_gram163_run0 : Option (Grid 11) := box17503_7_gram163_run0Rows.map Grid.ofRows
private theorem box17503_7_gram163_run0_eq : (box17503_7_gram162_left.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a851a850a8908484a190a140a1a981a081)) = box17503_7_gram163_run0 := by decide +kernel

private def box17503_7_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram163_run0.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a8))).map Grid.toRows)
private def box17503_7_gram163_run8 : Option (Grid 11) := box17503_7_gram163_run8Rows.map Grid.ofRows
private theorem box17503_7_gram163_run8_eq : (box17503_7_gram163_run0.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a8)) = box17503_7_gram163_run8 := by decide +kernel

private def box17503_7_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram163_run8.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276))).map Grid.toRows)
private def box17503_7_gram163_run16 : Option (Grid 11) := box17503_7_gram163_run16Rows.map Grid.ofRows
private theorem box17503_7_gram163_run16_eq : (box17503_7_gram163_run8.bind (run row17503Orientation.signs 8 0xa271a25121a05120a21021a972969276)) = box17503_7_gram163_run16 := by decide +kernel

private theorem box17503_7_gram163_run : box17503_7_gram162_left.bind (run row17503Orientation.signs 24 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a851a850a8908484a190a140a1a981a081) = box17503_7_gram163_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a851a850a8908484a190a140a1a981a081 box17503_7_gram163_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a8 box17503_7_gram163_run8_eq (box17503_7_gram163_run16_eq))

def box17503_7_gram163 : Tree 11 := .close 24 0xa271a25121a05120a21021a972969276a28597a192a172a1823121a0a98091a851a850a8908484a190a140a1a981a081
private theorem box17503_7_gram163_checked : box17503_7_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram162_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram163_run (by decide +kernel)

private def box17503_7_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram162_right.bind (run row17503Orientation.signs 3 0x21a091a8a285))).map Grid.toRows)
private def box17503_7_gram164_run0 : Option (Grid 11) := box17503_7_gram164_run0Rows.map Grid.ofRows
private theorem box17503_7_gram164_run0_eq : (box17503_7_gram162_right.bind (run row17503Orientation.signs 3 0x21a091a8a285)) = box17503_7_gram164_run0 := by decide +kernel

private theorem box17503_7_gram164_run : box17503_7_gram162_right.bind (run row17503Orientation.signs 3 0x21a091a8a285) = box17503_7_gram164_run0 :=
  box17503_7_gram164_run0_eq

private def box17503_7_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram164_run0 0 0 1 10 (58271646482075) false).map Grid.toRows)
private def box17503_7_gram164_left : Option (Grid 11) := box17503_7_gram164_leftRows.map Grid.ofRows
private theorem box17503_7_gram164_left_eq : splitChild? row17503Orientation.signs box17503_7_gram164_run0 0 0 1 10 (58271646482075) false = box17503_7_gram164_left := by decide +kernel

private def box17503_7_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram164_run0 0 0 1 10 (58271646482075) true).map Grid.toRows)
private def box17503_7_gram164_right : Option (Grid 11) := box17503_7_gram164_rightRows.map Grid.ofRows
private theorem box17503_7_gram164_right_eq : splitChild? row17503Orientation.signs box17503_7_gram164_run0 0 0 1 10 (58271646482075) true = box17503_7_gram164_right := by decide +kernel

private def box17503_7_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram164_left.bind (run row17503Orientation.signs 8 0x42804298927682a572a1a27142a021a0729697a184a192a140a1a941a04121a0))).map Grid.toRows)
private def box17503_7_gram165_run0 : Option (Grid 11) := box17503_7_gram165_run0Rows.map Grid.ofRows
private theorem box17503_7_gram165_run0_eq : (box17503_7_gram164_left.bind (run row17503Orientation.signs 8 0x42804298927682a572a1a27142a021a0729697a184a192a140a1a941a04121a0)) = box17503_7_gram165_run0 := by decide +kernel

private def box17503_7_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram165_run0.bind (run row17503Orientation.signs 8 0x42804298927682a572a1a27142a021a0))).map Grid.toRows)
private def box17503_7_gram165_run8 : Option (Grid 11) := box17503_7_gram165_run8Rows.map Grid.ofRows
private theorem box17503_7_gram165_run8_eq : (box17503_7_gram165_run0.bind (run row17503Orientation.signs 8 0x42804298927682a572a1a27142a021a0)) = box17503_7_gram165_run8 := by decide +kernel

private theorem box17503_7_gram165_run : box17503_7_gram164_left.bind (run row17503Orientation.signs 16 0x42804298927682a572a1a27142a021a0729697a184a192a140a1a941a04121a0) = box17503_7_gram165_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x42804298927682a572a1a27142a021a0729697a184a192a140a1a941a04121a0 box17503_7_gram165_run0_eq (box17503_7_gram165_run8_eq)

def box17503_7_gram165 : Tree 11 := .close 16 0x42804298927682a572a1a27142a021a0729697a184a192a140a1a941a04121a0
private theorem box17503_7_gram165_checked : box17503_7_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram164_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram165_run (by decide +kernel)

private def box17503_7_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram164_right.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_7_gram166_run0 : Option (Grid 11) := box17503_7_gram166_run0Rows.map Grid.ofRows
private theorem box17503_7_gram166_run0_eq : (box17503_7_gram164_right.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941)) = box17503_7_gram166_run0 := by decide +kernel

private def box17503_7_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram166_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a310))).map Grid.toRows)
private def box17503_7_gram166_run8 : Option (Grid 11) := box17503_7_gram166_run8Rows.map Grid.ofRows
private theorem box17503_7_gram166_run8_eq : (box17503_7_gram166_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a310)) = box17503_7_gram166_run8 := by decide +kernel

private def box17503_7_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram166_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a1))).map Grid.toRows)
private def box17503_7_gram166_run16 : Option (Grid 11) := box17503_7_gram166_run16Rows.map Grid.ofRows
private theorem box17503_7_gram166_run16_eq : (box17503_7_gram166_run8.bind (run row17503Orientation.signs 8 0x752121305120321021a932a87296927682a5a28597a175a192a1)) = box17503_7_gram166_run16 := by decide +kernel

private def box17503_7_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram166_run16.bind (run row17503Orientation.signs 5 0x752121305120321021a9))).map Grid.toRows)
private def box17503_7_gram166_run24 : Option (Grid 11) := box17503_7_gram166_run24Rows.map Grid.ofRows
private theorem box17503_7_gram166_run24_eq : (box17503_7_gram166_run16.bind (run row17503Orientation.signs 5 0x752121305120321021a9)) = box17503_7_gram166_run24 := by decide +kernel

private theorem box17503_7_gram166_run : box17503_7_gram164_right.bind (run row17503Orientation.signs 29 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941) = box17503_7_gram166_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941 box17503_7_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a310 box17503_7_gram166_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x752121305120321021a932a87296927682a5a28597a175a192a1 box17503_7_gram166_run16_eq (box17503_7_gram166_run24_eq)))

def box17503_7_gram166 : Tree 11 := .close 29 0x752121305120321021a932a87296927682a5a28597a175a192a172a1a271a251a941823121a05120a31091a851a850a8729697a192a1a081a941
private theorem box17503_7_gram166_checked : box17503_7_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram164_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram166_run (by decide +kernel)

def box17503_7_gram164 : Tree 11 := .split 3 0x21a091a8a285 1 10 (58271646482075) box17503_7_gram165 box17503_7_gram166
private theorem box17503_7_gram164_checked : box17503_7_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram162_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram164_run box17503_7_gram164_left_eq box17503_7_gram164_right_eq box17503_7_gram165_checked box17503_7_gram166_checked

def box17503_7_gram162 : Tree 11 := .split 12 0x321021a0a041403143819041918484a140a1a08184318031 8 10 (-159642561373887) box17503_7_gram163 box17503_7_gram164
private theorem box17503_7_gram162_checked : box17503_7_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram148_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram162_run box17503_7_gram162_left_eq box17503_7_gram162_right_eq box17503_7_gram163_checked box17503_7_gram164_checked

def box17503_7_gram148 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram149 box17503_7_gram162
private theorem box17503_7_gram148_checked : box17503_7_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram144_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram148_run box17503_7_gram148_left_eq box17503_7_gram148_right_eq box17503_7_gram149_checked box17503_7_gram162_checked

def box17503_7_gram144 : Tree 11 := .split 3 0x904140314381 8 10 (-172313925735363) box17503_7_gram145 box17503_7_gram148
private theorem box17503_7_gram144_checked : box17503_7_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram143_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram144_run box17503_7_gram144_left_eq box17503_7_gram144_right_eq box17503_7_gram145_checked box17503_7_gram148_checked

private theorem box17503_7_gram167_run : box17503_7_gram143_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram143_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram143_right

private def box17503_7_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram143_right 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram167_left : Option (Grid 11) := box17503_7_gram167_leftRows.map Grid.ofRows
private theorem box17503_7_gram167_left_eq : splitChild? row17503Orientation.signs box17503_7_gram143_right 0 0 8 10 (-172313925735363) false = box17503_7_gram167_left := by decide +kernel

private def box17503_7_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram143_right 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram167_right : Option (Grid 11) := box17503_7_gram167_rightRows.map Grid.ofRows
private theorem box17503_7_gram167_right_eq : splitChild? row17503Orientation.signs box17503_7_gram143_right 0 0 8 10 (-172313925735363) true = box17503_7_gram167_right := by decide +kernel

private def box17503_7_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram167_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8))).map Grid.toRows)
private def box17503_7_gram168_run0 : Option (Grid 11) := box17503_7_gram168_run0Rows.map Grid.ofRows
private theorem box17503_7_gram168_run0_eq : (box17503_7_gram167_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8)) = box17503_7_gram168_run0 := by decide +kernel

private theorem box17503_7_gram168_run : box17503_7_gram167_left.bind (run row17503Orientation.signs 6 0x619484a964a961a9a94191a8) = box17503_7_gram168_run0 :=
  box17503_7_gram168_run0_eq

private def box17503_7_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram168_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram168_left : Option (Grid 11) := box17503_7_gram168_leftRows.map Grid.ofRows
private theorem box17503_7_gram168_left_eq : splitChild? row17503Orientation.signs box17503_7_gram168_run0 0 0 1 8 (173097215861337) false = box17503_7_gram168_left := by decide +kernel

private def box17503_7_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram168_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram168_right : Option (Grid 11) := box17503_7_gram168_rightRows.map Grid.ofRows
private theorem box17503_7_gram168_right_eq : splitChild? row17503Orientation.signs box17503_7_gram168_run0 0 0 1 8 (173097215861337) true = box17503_7_gram168_right := by decide +kernel

private def box17503_7_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram168_left.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381a0414031718387a184a14381a0818031))).map Grid.toRows)
private def box17503_7_gram169_run0 : Option (Grid 11) := box17503_7_gram169_run0Rows.map Grid.ofRows
private theorem box17503_7_gram169_run0_eq : (box17503_7_gram168_left.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381a0414031718387a184a14381a0818031)) = box17503_7_gram169_run0 := by decide +kernel

private def box17503_7_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram169_run0.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381))).map Grid.toRows)
private def box17503_7_gram169_run8 : Option (Grid 11) := box17503_7_gram169_run8Rows.map Grid.ofRows
private theorem box17503_7_gram169_run8_eq : (box17503_7_gram169_run0.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381)) = box17503_7_gram169_run8 := by decide +kernel

private def box17503_7_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram169_run8.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a97296))).map Grid.toRows)
private def box17503_7_gram169_run16 : Option (Grid 11) := box17503_7_gram169_run16Rows.map Grid.ofRows
private theorem box17503_7_gram169_run16_eq : (box17503_7_gram169_run8.bind (run row17503Orientation.signs 8 0xa285827372a13281a27172612180321061a982a5a671a27121a061a97296)) = box17503_7_gram169_run16 := by decide +kernel

private def box17503_7_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram169_run16.bind (run row17503Orientation.signs 7 0xa285827372a13281a27172612180))).map Grid.toRows)
private def box17503_7_gram169_run24 : Option (Grid 11) := box17503_7_gram169_run24Rows.map Grid.ofRows
private theorem box17503_7_gram169_run24_eq : (box17503_7_gram169_run16.bind (run row17503Orientation.signs 7 0xa285827372a13281a27172612180)) = box17503_7_gram169_run24 := by decide +kernel

private theorem box17503_7_gram169_run : box17503_7_gram168_left.bind (run row17503Orientation.signs 31 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381a0414031718387a184a14381a0818031) = box17503_7_gram169_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381a0414031718387a184a14381a0818031 box17503_7_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381 box17503_7_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa285827372a13281a27172612180321061a982a5a671a27121a061a97296 box17503_7_gram169_run16_eq (box17503_7_gram169_run24_eq)))

def box17503_7_gram169 : Tree 11 := .close 31 0xa285827372a13281a27172612180321061a982a5a671a27121a061a9729692a1a671a041403121a0a69797a14381a0414031718387a184a14381a0818031
private theorem box17503_7_gram169_checked : box17503_7_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram169_run (by decide +kernel)

private def box17503_7_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram168_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_7_gram170_run0 : Option (Grid 11) := box17503_7_gram170_run0Rows.map Grid.ofRows
private theorem box17503_7_gram170_run0_eq : (box17503_7_gram168_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_7_gram170_run0 := by decide +kernel

private theorem box17503_7_gram170_run : box17503_7_gram168_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_7_gram170_run0 :=
  box17503_7_gram170_run0_eq

def box17503_7_gram170 : Tree 11 := .close 1 0xa081
private theorem box17503_7_gram170_checked : box17503_7_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram168_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram170_run (by decide +kernel)

def box17503_7_gram168 : Tree 11 := .split 6 0x619484a964a961a9a94191a8 1 8 (173097215861337) box17503_7_gram169 box17503_7_gram170
private theorem box17503_7_gram168_checked : box17503_7_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram167_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram168_run box17503_7_gram168_left_eq box17503_7_gram168_right_eq box17503_7_gram169_checked box17503_7_gram170_checked

private def box17503_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram167_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_7_gram171_run0 : Option (Grid 11) := box17503_7_gram171_run0Rows.map Grid.ofRows
private theorem box17503_7_gram171_run0_eq : (box17503_7_gram167_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_7_gram171_run0 := by decide +kernel

private theorem box17503_7_gram171_run : box17503_7_gram167_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_7_gram171_run0 :=
  box17503_7_gram171_run0_eq

private def box17503_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram171_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram171_left : Option (Grid 11) := box17503_7_gram171_leftRows.map Grid.ofRows
private theorem box17503_7_gram171_left_eq : splitChild? row17503Orientation.signs box17503_7_gram171_run0 0 0 1 8 (173097215861337) false = box17503_7_gram171_left := by decide +kernel

private def box17503_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram171_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram171_right : Option (Grid 11) := box17503_7_gram171_rightRows.map Grid.ofRows
private theorem box17503_7_gram171_right_eq : splitChild? row17503Orientation.signs box17503_7_gram171_run0 0 0 1 8 (173097215861337) true = box17503_7_gram171_right := by decide +kernel

private def box17503_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram171_left.bind (run row17503Orientation.signs 5 0x4381908384a193818031))).map Grid.toRows)
private def box17503_7_gram172_run0 : Option (Grid 11) := box17503_7_gram172_run0Rows.map Grid.ofRows
private theorem box17503_7_gram172_run0_eq : (box17503_7_gram171_left.bind (run row17503Orientation.signs 5 0x4381908384a193818031)) = box17503_7_gram172_run0 := by decide +kernel

private theorem box17503_7_gram172_run : box17503_7_gram171_left.bind (run row17503Orientation.signs 5 0x4381908384a193818031) = box17503_7_gram172_run0 :=
  box17503_7_gram172_run0_eq

private def box17503_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram172_run0 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram172_left : Option (Grid 11) := box17503_7_gram172_leftRows.map Grid.ofRows
private theorem box17503_7_gram172_left_eq : splitChild? row17503Orientation.signs box17503_7_gram172_run0 0 0 1 10 (83614375205027) false = box17503_7_gram172_left := by decide +kernel

private def box17503_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram172_run0 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram172_right : Option (Grid 11) := box17503_7_gram172_rightRows.map Grid.ofRows
private theorem box17503_7_gram172_right_eq : splitChild? row17503Orientation.signs box17503_7_gram172_run0 0 0 1 10 (83614375205027) true = box17503_7_gram172_right := by decide +kernel

private def box17503_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram172_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_7_gram173_run0 : Option (Grid 11) := box17503_7_gram173_run0Rows.map Grid.ofRows
private theorem box17503_7_gram173_run0_eq : (box17503_7_gram172_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_7_gram173_run0 := by decide +kernel

private theorem box17503_7_gram173_run : box17503_7_gram172_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_7_gram173_run0 :=
  box17503_7_gram173_run0_eq

private def box17503_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram173_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram173_left : Option (Grid 11) := box17503_7_gram173_leftRows.map Grid.ofRows
private theorem box17503_7_gram173_left_eq : splitChild? row17503Orientation.signs box17503_7_gram173_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram173_left := by decide +kernel

private def box17503_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram173_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram173_right : Option (Grid 11) := box17503_7_gram173_rightRows.map Grid.ofRows
private theorem box17503_7_gram173_right_eq : splitChild? row17503Orientation.signs box17503_7_gram173_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram173_right := by decide +kernel

private def box17503_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a1a081))).map Grid.toRows)
private def box17503_7_gram174_run0 : Option (Grid 11) := box17503_7_gram174_run0Rows.map Grid.ofRows
private theorem box17503_7_gram174_run0_eq : (box17503_7_gram173_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a1a081)) = box17503_7_gram174_run0 := by decide +kernel

private def box17503_7_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram174_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a1))).map Grid.toRows)
private def box17503_7_gram174_run8 : Option (Grid 11) := box17503_7_gram174_run8Rows.map Grid.ofRows
private theorem box17503_7_gram174_run8_eq : (box17503_7_gram174_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a1)) = box17503_7_gram174_run8 := by decide +kernel

private def box17503_7_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram174_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5))).map Grid.toRows)
private def box17503_7_gram174_run16 : Option (Grid 11) := box17503_7_gram174_run16Rows.map Grid.ofRows
private theorem box17503_7_gram174_run16_eq : (box17503_7_gram174_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a2718231218082a5)) = box17503_7_gram174_run16 := by decide +kernel

private def box17503_7_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram174_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram174_run24 : Option (Grid 11) := box17503_7_gram174_run24Rows.map Grid.ofRows
private theorem box17503_7_gram174_run24_eq : (box17503_7_gram174_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram174_run24 := by decide +kernel

private theorem box17503_7_gram174_run : box17503_7_gram173_left.bind (run row17503Orientation.signs 25 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a1a081) = box17503_7_gram174_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a1a081 box17503_7_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a1 box17503_7_gram174_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a2718231218082a5 box17503_7_gram174_run16_eq (box17503_7_gram174_run24_eq)))

def box17503_7_gram174 : Tree 11 := .close 25 0x21a77296a28597a192a1a2718231218082a5718387a1a2713210729671a497a174a192a1a94121a091a87483718387a1a081
private theorem box17503_7_gram174_checked : box17503_7_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram174_run (by decide +kernel)

private def box17503_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram173_right.bind (run row17503Orientation.signs 3 0xa285a94191a8))).map Grid.toRows)
private def box17503_7_gram175_run0 : Option (Grid 11) := box17503_7_gram175_run0Rows.map Grid.ofRows
private theorem box17503_7_gram175_run0_eq : (box17503_7_gram173_right.bind (run row17503Orientation.signs 3 0xa285a94191a8)) = box17503_7_gram175_run0 := by decide +kernel

private theorem box17503_7_gram175_run : box17503_7_gram173_right.bind (run row17503Orientation.signs 3 0xa285a94191a8) = box17503_7_gram175_run0 :=
  box17503_7_gram175_run0_eq

private def box17503_7_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram175_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram175_left : Option (Grid 11) := box17503_7_gram175_leftRows.map Grid.ofRows
private theorem box17503_7_gram175_left_eq : splitChild? row17503Orientation.signs box17503_7_gram175_run0 0 0 1 8 (160817496562848) false = box17503_7_gram175_left := by decide +kernel

private def box17503_7_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram175_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram175_right : Option (Grid 11) := box17503_7_gram175_rightRows.map Grid.ofRows
private theorem box17503_7_gram175_right_eq : splitChild? row17503Orientation.signs box17503_7_gram175_run0 0 0 1 8 (160817496562848) true = box17503_7_gram175_right := by decide +kernel

private def box17503_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram175_left.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram176_run0 : Option (Grid 11) := box17503_7_gram176_run0Rows.map Grid.ofRows
private theorem box17503_7_gram176_run0_eq : (box17503_7_gram175_left.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a381a0818031)) = box17503_7_gram176_run0 := by decide +kernel

private def box17503_7_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram176_run0.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a9805120))).map Grid.toRows)
private def box17503_7_gram176_run8 : Option (Grid 11) := box17503_7_gram176_run8Rows.map Grid.ofRows
private theorem box17503_7_gram176_run8_eq : (box17503_7_gram176_run0.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a9805120)) = box17503_7_gram176_run8 := by decide +kernel

private def box17503_7_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram176_run8.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a285))).map Grid.toRows)
private def box17503_7_gram176_run16 : Option (Grid 11) := box17503_7_gram176_run16Rows.map Grid.ofRows
private theorem box17503_7_gram176_run16_eq : (box17503_7_gram176_run8.bind (run row17503Orientation.signs 8 0x52a1a271a25121305120321021a932a87296927682a5a285)) = box17503_7_gram176_run16 := by decide +kernel

private def box17503_7_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram176_run16.bind (run row17503Orientation.signs 4 0x52a1a271a2512130))).map Grid.toRows)
private def box17503_7_gram176_run24 : Option (Grid 11) := box17503_7_gram176_run24Rows.map Grid.ofRows
private theorem box17503_7_gram176_run24_eq : (box17503_7_gram176_run16.bind (run row17503Orientation.signs 4 0x52a1a271a2512130)) = box17503_7_gram176_run24 := by decide +kernel

private theorem box17503_7_gram176_run : box17503_7_gram175_left.bind (run row17503Orientation.signs 28 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a381a0818031) = box17503_7_gram176_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a381a0818031 box17503_7_gram176_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a9805120 box17503_7_gram176_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x52a1a271a25121305120321021a932a87296927682a5a285 box17503_7_gram176_run16_eq (box17503_7_gram176_run24_eq)))

def box17503_7_gram176 : Tree 11 := .close 28 0x52a1a271a25121305120321021a932a87296927682a5a28597a192a172a1a25182a021a0a980512051a850a8918484a190a1a381a0818031
private theorem box17503_7_gram176_checked : box17503_7_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram176_run (by decide +kernel)

private def box17503_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram175_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8748387a184a14381a081408184318031))).map Grid.toRows)
private def box17503_7_gram177_run0 : Option (Grid 11) := box17503_7_gram177_run0Rows.map Grid.ofRows
private theorem box17503_7_gram177_run0_eq : (box17503_7_gram175_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8748387a184a14381a081408184318031)) = box17503_7_gram177_run0 := by decide +kernel

private def box17503_7_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram177_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram177_run8 : Option (Grid 11) := box17503_7_gram177_run8Rows.map Grid.ofRows
private theorem box17503_7_gram177_run8_eq : (box17503_7_gram177_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8)) = box17503_7_gram177_run8 := by decide +kernel

private def box17503_7_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram177_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941))).map Grid.toRows)
private def box17503_7_gram177_run16 : Option (Grid 11) := box17503_7_gram177_run16Rows.map Grid.ofRows
private theorem box17503_7_gram177_run16_eq : (box17503_7_gram177_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941)) = box17503_7_gram177_run16 := by decide +kernel

private def box17503_7_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram177_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4))).map Grid.toRows)
private def box17503_7_gram177_run24 : Option (Grid 11) := box17503_7_gram177_run24Rows.map Grid.ofRows
private theorem box17503_7_gram177_run24_eq : (box17503_7_gram177_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4)) = box17503_7_gram177_run24 := by decide +kernel

private def box17503_7_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram177_run24.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a1))).map Grid.toRows)
private def box17503_7_gram177_run32 : Option (Grid 11) := box17503_7_gram177_run32Rows.map Grid.ofRows
private theorem box17503_7_gram177_run32_eq : (box17503_7_gram177_run24.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a1)) = box17503_7_gram177_run32 := by decide +kernel

private theorem box17503_7_gram177_run : box17503_7_gram175_right.bind (run row17503Orientation.signs 38 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8748387a184a14381a081408184318031) = box17503_7_gram177_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8748387a184a14381a081408184318031 box17503_7_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8 box17503_7_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941 box17503_7_gram177_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4 box17503_7_gram177_run24_eq (box17503_7_gram177_run32_eq))))

def box17503_7_gram177 : Tree 11 := .close 38 0x21a77296a285824392a142a1a271a25142a021a032105198729671a4954397a174a154a192a193814381a941a041403121a0512053a891a851a850a8748387a184a14381a081408184318031
private theorem box17503_7_gram177_checked : box17503_7_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram175_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram177_run (by decide +kernel)

def box17503_7_gram175 : Tree 11 := .split 3 0xa285a94191a8 1 8 (160817496562848) box17503_7_gram176 box17503_7_gram177
private theorem box17503_7_gram175_checked : box17503_7_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram173_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram175_run box17503_7_gram175_left_eq box17503_7_gram175_right_eq box17503_7_gram176_checked box17503_7_gram177_checked

def box17503_7_gram173 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-159642561373887) box17503_7_gram174 box17503_7_gram175
private theorem box17503_7_gram173_checked : box17503_7_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram172_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram173_run box17503_7_gram173_left_eq box17503_7_gram173_right_eq box17503_7_gram174_checked box17503_7_gram175_checked

private def box17503_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram172_right.bind (run row17503Orientation.signs 8 0xa041403171a474a1438191a451a4748387a184a1))).map Grid.toRows)
private def box17503_7_gram178_run0 : Option (Grid 11) := box17503_7_gram178_run0Rows.map Grid.ofRows
private theorem box17503_7_gram178_run0_eq : (box17503_7_gram172_right.bind (run row17503Orientation.signs 8 0xa041403171a474a1438191a451a4748387a184a1)) = box17503_7_gram178_run0 := by decide +kernel

private def box17503_7_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram178_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_7_gram178_run8 : Option (Grid 11) := box17503_7_gram178_run8Rows.map Grid.ofRows
private theorem box17503_7_gram178_run8_eq : (box17503_7_gram178_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_7_gram178_run8 := by decide +kernel

private theorem box17503_7_gram178_run : box17503_7_gram172_right.bind (run row17503Orientation.signs 10 0xa041403171a474a1438191a451a4748387a184a1) = box17503_7_gram178_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403171a474a1438191a451a4748387a184a1 box17503_7_gram178_run0_eq (box17503_7_gram178_run8_eq)

private def box17503_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram178_run8 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram178_left : Option (Grid 11) := box17503_7_gram178_leftRows.map Grid.ofRows
private theorem box17503_7_gram178_left_eq : splitChild? row17503Orientation.signs box17503_7_gram178_run8 0 0 8 10 (-159642561373887) false = box17503_7_gram178_left := by decide +kernel

private def box17503_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram178_run8 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram178_right : Option (Grid 11) := box17503_7_gram178_rightRows.map Grid.ofRows
private theorem box17503_7_gram178_right_eq : splitChild? row17503Orientation.signs box17503_7_gram178_run8 0 0 8 10 (-159642561373887) true = box17503_7_gram178_right := by decide +kernel

private def box17503_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram178_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a27132107296a38597a192a1a94121a053a891a8718387a1a381a081))).map Grid.toRows)
private def box17503_7_gram179_run0 : Option (Grid 11) := box17503_7_gram179_run0Rows.map Grid.ofRows
private theorem box17503_7_gram179_run0_eq : (box17503_7_gram178_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a27132107296a38597a192a1a94121a053a891a8718387a1a381a081)) = box17503_7_gram179_run0 := by decide +kernel

private def box17503_7_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram179_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a27132107296a38597a192a1))).map Grid.toRows)
private def box17503_7_gram179_run8 : Option (Grid 11) := box17503_7_gram179_run8Rows.map Grid.ofRows
private theorem box17503_7_gram179_run8_eq : (box17503_7_gram179_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a27132107296a38597a192a1)) = box17503_7_gram179_run8 := by decide +kernel

private def box17503_7_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram179_run8.bind (run row17503Orientation.signs 4 0x8132328182312130))).map Grid.toRows)
private def box17503_7_gram179_run16 : Option (Grid 11) := box17503_7_gram179_run16Rows.map Grid.ofRows
private theorem box17503_7_gram179_run16_eq : (box17503_7_gram179_run8.bind (run row17503Orientation.signs 4 0x8132328182312130)) = box17503_7_gram179_run16 := by decide +kernel

private theorem box17503_7_gram179_run : box17503_7_gram178_left.bind (run row17503Orientation.signs 20 0x813232818231213032a882a5a27132107296a38597a192a1a94121a053a891a8718387a1a381a081) = box17503_7_gram179_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x813232818231213032a882a5a27132107296a38597a192a1a94121a053a891a8718387a1a381a081 box17503_7_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x813232818231213032a882a5a27132107296a38597a192a1 box17503_7_gram179_run8_eq (box17503_7_gram179_run16_eq))

def box17503_7_gram179 : Tree 11 := .close 20 0x813232818231213032a882a5a27132107296a38597a192a1a94121a053a891a8718387a1a381a081
private theorem box17503_7_gram179_checked : box17503_7_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram179_run (by decide +kernel)

private def box17503_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram178_right.bind (run row17503Orientation.signs 6 0xa385a285a94153a891a882a5))).map Grid.toRows)
private def box17503_7_gram180_run0 : Option (Grid 11) := box17503_7_gram180_run0Rows.map Grid.ofRows
private theorem box17503_7_gram180_run0_eq : (box17503_7_gram178_right.bind (run row17503Orientation.signs 6 0xa385a285a94153a891a882a5)) = box17503_7_gram180_run0 := by decide +kernel

private theorem box17503_7_gram180_run : box17503_7_gram178_right.bind (run row17503Orientation.signs 6 0xa385a285a94153a891a882a5) = box17503_7_gram180_run0 :=
  box17503_7_gram180_run0_eq

private def box17503_7_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram180_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram180_left : Option (Grid 11) := box17503_7_gram180_leftRows.map Grid.ofRows
private theorem box17503_7_gram180_left_eq : splitChild? row17503Orientation.signs box17503_7_gram180_run0 0 0 1 8 (160817496562848) false = box17503_7_gram180_left := by decide +kernel

private def box17503_7_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram180_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram180_right : Option (Grid 11) := box17503_7_gram180_rightRows.map Grid.ofRows
private theorem box17503_7_gram180_right_eq : splitChild? row17503Orientation.signs box17503_7_gram180_run0 0 0 1 8 (160817496562848) true = box17503_7_gram180_right := by decide +kernel

private def box17503_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram180_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram181_run0 : Option (Grid 11) := box17503_7_gram181_run0Rows.map Grid.ofRows
private theorem box17503_7_gram181_run0_eq : (box17503_7_gram180_left.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a140a1a38193814381a0818031)) = box17503_7_gram181_run0 := by decide +kernel

private def box17503_7_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a87183))).map Grid.toRows)
private def box17503_7_gram181_run8 : Option (Grid 11) := box17503_7_gram181_run8Rows.map Grid.ofRows
private theorem box17503_7_gram181_run8_eq : (box17503_7_gram181_run0.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a87183)) = box17503_7_gram181_run8 := by decide +kernel

private def box17503_7_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a1))).map Grid.toRows)
private def box17503_7_gram181_run16 : Option (Grid 11) := box17503_7_gram181_run16Rows.map Grid.ofRows
private theorem box17503_7_gram181_run16_eq : (box17503_7_gram181_run8.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a1)) = box17503_7_gram181_run16 := by decide +kernel

private def box17503_7_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run16.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041))).map Grid.toRows)
private def box17503_7_gram181_run24 : Option (Grid 11) := box17503_7_gram181_run24Rows.map Grid.ofRows
private theorem box17503_7_gram181_run24_eq : (box17503_7_gram181_run16.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041)) = box17503_7_gram181_run24 := by decide +kernel

private def box17503_7_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run24.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a8))).map Grid.toRows)
private def box17503_7_gram181_run32 : Option (Grid 11) := box17503_7_gram181_run32Rows.map Grid.ofRows
private theorem box17503_7_gram181_run32_eq : (box17503_7_gram181_run24.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a8)) = box17503_7_gram181_run32 := by decide +kernel

private def box17503_7_gram181_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run32.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276))).map Grid.toRows)
private def box17503_7_gram181_run40 : Option (Grid 11) := box17503_7_gram181_run40Rows.map Grid.ofRows
private theorem box17503_7_gram181_run40_eq : (box17503_7_gram181_run32.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276)) = box17503_7_gram181_run40 := by decide +kernel

private def box17503_7_gram181_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run40.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a595438243))).map Grid.toRows)
private def box17503_7_gram181_run48 : Option (Grid 11) := box17503_7_gram181_run48Rows.map Grid.ofRows
private theorem box17503_7_gram181_run48_eq : (box17503_7_gram181_run40.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a595438243)) = box17503_7_gram181_run48 := by decide +kernel

private def box17503_7_gram181_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run48.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a2517251))).map Grid.toRows)
private def box17503_7_gram181_run56 : Option (Grid 11) := box17503_7_gram181_run56Rows.map Grid.ofRows
private theorem box17503_7_gram181_run56_eq : (box17503_7_gram181_run48.bind (run row17503Orientation.signs 8 0xa29772969276a2858243976292a142a1a271a2517251)) = box17503_7_gram181_run56 := by decide +kernel

private def box17503_7_gram181_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram181_run56.bind (run row17503Orientation.signs 3 0xa29772969276))).map Grid.toRows)
private def box17503_7_gram181_run64 : Option (Grid 11) := box17503_7_gram181_run64Rows.map Grid.ofRows
private theorem box17503_7_gram181_run64_eq : (box17503_7_gram181_run56.bind (run row17503Orientation.signs 3 0xa29772969276)) = box17503_7_gram181_run64 := by decide +kernel

private theorem box17503_7_gram181_run : box17503_7_gram180_left.bind (run row17503Orientation.signs 67 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a140a1a38193814381a0818031) = box17503_7_gram181_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a140a1a38193814381a0818031 box17503_7_gram181_run0_eq (run_from_eq row17503Orientation.signs 8 51 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a87183 box17503_7_gram181_run8_eq (run_from_eq row17503Orientation.signs 8 43 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a1 box17503_7_gram181_run16_eq (run_from_eq row17503Orientation.signs 8 35 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041 box17503_7_gram181_run24_eq (run_from_eq row17503Orientation.signs 8 27 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a8 box17503_7_gram181_run32_eq (run_from_eq row17503Orientation.signs 8 19 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276 box17503_7_gram181_run40_eq (run_from_eq row17503Orientation.signs 8 11 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a595438243 box17503_7_gram181_run48_eq (run_from_eq row17503Orientation.signs 8 3 0xa29772969276a2858243976292a142a1a271a2517251 box17503_7_gram181_run56_eq (box17503_7_gram181_run64_eq))))))))

def box17503_7_gram181 : Tree 11 := .close 67 0xa29772969276a2858243976292a142a1a271a25172514251218051989276427682a59543824375a154a1a27172513210519872964276954375a154a192a1725142a021a053a851987296954375a154a192a1a341a041403121a053a8519864a7954397a174a154a14381a341a041403153a851a8718387a184a140a1a38193814381a0818031
private theorem box17503_7_gram181_checked : box17503_7_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram180_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram181_run (by decide +kernel)

private def box17503_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram180_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8718387a184a14381a081408184318031))).map Grid.toRows)
private def box17503_7_gram182_run0 : Option (Grid 11) := box17503_7_gram182_run0Rows.map Grid.ofRows
private theorem box17503_7_gram182_run0_eq : (box17503_7_gram180_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8718387a184a14381a081408184318031)) = box17503_7_gram182_run0 := by decide +kernel

private def box17503_7_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram182_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8))).map Grid.toRows)
private def box17503_7_gram182_run8 : Option (Grid 11) := box17503_7_gram182_run8Rows.map Grid.ofRows
private theorem box17503_7_gram182_run8_eq : (box17503_7_gram182_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8)) = box17503_7_gram182_run8 := by decide +kernel

private def box17503_7_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram182_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1))).map Grid.toRows)
private def box17503_7_gram182_run16 : Option (Grid 11) := box17503_7_gram182_run16Rows.map Grid.ofRows
private theorem box17503_7_gram182_run16_eq : (box17503_7_gram182_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1)) = box17503_7_gram182_run16 := by decide +kernel

private def box17503_7_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram182_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a0))).map Grid.toRows)
private def box17503_7_gram182_run24 : Option (Grid 11) := box17503_7_gram182_run24Rows.map Grid.ofRows
private theorem box17503_7_gram182_run24_eq : (box17503_7_gram182_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25142a0)) = box17503_7_gram182_run24 := by decide +kernel

private def box17503_7_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram182_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_7_gram182_run32 : Option (Grid 11) := box17503_7_gram182_run32Rows.map Grid.ofRows
private theorem box17503_7_gram182_run32_eq : (box17503_7_gram182_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_7_gram182_run32 := by decide +kernel

private theorem box17503_7_gram182_run : box17503_7_gram180_right.bind (run row17503Orientation.signs 33 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8718387a184a14381a081408184318031) = box17503_7_gram182_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8718387a184a14381a081408184318031 box17503_7_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8 box17503_7_gram182_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a1 box17503_7_gram182_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a285824392a142a1a271a25142a0 box17503_7_gram182_run24_eq (box17503_7_gram182_run32_eq))))

def box17503_7_gram182 : Tree 11 := .close 33 0x21a77296a285824392a142a1a271a25142a021a0321051987296954397a154a192a193814381a941a041403121a091a851a8718387a184a14381a081408184318031
private theorem box17503_7_gram182_checked : box17503_7_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram180_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram182_run (by decide +kernel)

def box17503_7_gram180 : Tree 11 := .split 6 0xa385a285a94153a891a882a5 1 8 (160817496562848) box17503_7_gram181 box17503_7_gram182
private theorem box17503_7_gram180_checked : box17503_7_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram180_run box17503_7_gram180_left_eq box17503_7_gram180_right_eq box17503_7_gram181_checked box17503_7_gram182_checked

def box17503_7_gram178 : Tree 11 := .split 10 0xa041403171a474a1438191a451a4748387a184a1 8 10 (-159642561373887) box17503_7_gram179 box17503_7_gram180
private theorem box17503_7_gram178_checked : box17503_7_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram172_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram178_run box17503_7_gram178_left_eq box17503_7_gram178_right_eq box17503_7_gram179_checked box17503_7_gram180_checked

def box17503_7_gram172 : Tree 11 := .split 5 0x4381908384a193818031 1 10 (83614375205027) box17503_7_gram173 box17503_7_gram178
private theorem box17503_7_gram172_checked : box17503_7_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram172_run box17503_7_gram172_left_eq box17503_7_gram172_right_eq box17503_7_gram173_checked box17503_7_gram178_checked

private def box17503_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram171_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a887a184a1a08184318031))).map Grid.toRows)
private def box17503_7_gram183_run0 : Option (Grid 11) := box17503_7_gram183_run0Rows.map Grid.ofRows
private theorem box17503_7_gram183_run0_eq : (box17503_7_gram171_right.bind (run row17503Orientation.signs 8 0xa04140317483438191a887a184a1a08184318031)) = box17503_7_gram183_run0 := by decide +kernel

private def box17503_7_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram183_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_7_gram183_run8 : Option (Grid 11) := box17503_7_gram183_run8Rows.map Grid.ofRows
private theorem box17503_7_gram183_run8_eq : (box17503_7_gram183_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_7_gram183_run8 := by decide +kernel

private theorem box17503_7_gram183_run : box17503_7_gram171_right.bind (run row17503Orientation.signs 10 0xa04140317483438191a887a184a1a08184318031) = box17503_7_gram183_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa04140317483438191a887a184a1a08184318031 box17503_7_gram183_run0_eq (box17503_7_gram183_run8_eq)

private def box17503_7_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram183_run8 0 0 1 10 (83614375205027) false).map Grid.toRows)
private def box17503_7_gram183_left : Option (Grid 11) := box17503_7_gram183_leftRows.map Grid.ofRows
private theorem box17503_7_gram183_left_eq : splitChild? row17503Orientation.signs box17503_7_gram183_run8 0 0 1 10 (83614375205027) false = box17503_7_gram183_left := by decide +kernel

private def box17503_7_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram183_run8 0 0 1 10 (83614375205027) true).map Grid.toRows)
private def box17503_7_gram183_right : Option (Grid 11) := box17503_7_gram183_rightRows.map Grid.ofRows
private theorem box17503_7_gram183_right_eq : splitChild? row17503Orientation.signs box17503_7_gram183_run8 0 0 1 10 (83614375205027) true = box17503_7_gram183_right := by decide +kernel

private def box17503_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram183_left.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310321064a9729697a192a1a941a04121a0))).map Grid.toRows)
private def box17503_7_gram184_run0 : Option (Grid 11) := box17503_7_gram184_run0Rows.map Grid.ofRows
private theorem box17503_7_gram184_run0_eq : (box17503_7_gram183_left.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310321064a9729697a192a1a941a04121a0)) = box17503_7_gram184_run0 := by decide +kernel

private def box17503_7_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram184_run0.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310))).map Grid.toRows)
private def box17503_7_gram184_run8 : Option (Grid 11) := box17503_7_gram184_run8Rows.map Grid.ofRows
private theorem box17503_7_gram184_run8_eq : (box17503_7_gram184_run0.bind (run row17503Orientation.signs 8 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310)) = box17503_7_gram184_run8 := by decide +kernel

private def box17503_7_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram184_run8.bind (run row17503Orientation.signs 7 0x824082304230321032a8427682a5))).map Grid.toRows)
private def box17503_7_gram184_run16 : Option (Grid 11) := box17503_7_gram184_run16Rows.map Grid.ofRows
private theorem box17503_7_gram184_run16_eq : (box17503_7_gram184_run8.bind (run row17503Orientation.signs 7 0x824082304230321032a8427682a5)) = box17503_7_gram184_run16 := by decide +kernel

private theorem box17503_7_gram184_run : box17503_7_gram183_left.bind (run row17503Orientation.signs 23 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310321064a9729697a192a1a941a04121a0) = box17503_7_gram184_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310321064a9729697a192a1a941a04121a0 box17503_7_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310 box17503_7_gram184_run8_eq (box17503_7_gram184_run16_eq))

def box17503_7_gram184 : Tree 11 := .close 23 0x824082304230321032a8427682a5a28574a172a1a271823142a021a0a310321064a9729697a192a1a941a04121a0
private theorem box17503_7_gram184_checked : box17503_7_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram184_run (by decide +kernel)

private def box17503_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram183_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a142a021a0a3104310a2104210321084a140a1a08121a0))).map Grid.toRows)
private def box17503_7_gram185_run0 : Option (Grid 11) := box17503_7_gram185_run0Rows.map Grid.ofRows
private theorem box17503_7_gram185_run0_eq : (box17503_7_gram183_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a142a021a0a3104310a2104210321084a140a1a08121a0)) = box17503_7_gram185_run0 := by decide +kernel

private def box17503_7_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram185_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a142a021a0a310))).map Grid.toRows)
private def box17503_7_gram185_run8 : Option (Grid 11) := box17503_7_gram185_run8Rows.map Grid.ofRows
private theorem box17503_7_gram185_run8_eq : (box17503_7_gram185_run0.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384824342a142a021a0a310)) = box17503_7_gram185_run8 := by decide +kernel

private def box17503_7_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram185_run8.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_7_gram185_run16 : Option (Grid 11) := box17503_7_gram185_run16Rows.map Grid.ofRows
private theorem box17503_7_gram185_run16_eq : (box17503_7_gram185_run8.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_7_gram185_run16 := by decide +kernel

private theorem box17503_7_gram185_run : box17503_7_gram183_right.bind (run row17503Orientation.signs 18 0x312032a882a5a285a384824342a142a021a0a3104310a2104210321084a140a1a08121a0) = box17503_7_gram185_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a882a5a285a384824342a142a021a0a3104310a2104210321084a140a1a08121a0 box17503_7_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a882a5a285a384824342a142a021a0a310 box17503_7_gram185_run8_eq (box17503_7_gram185_run16_eq))

def box17503_7_gram185 : Tree 11 := .close 18 0x312032a882a5a285a384824342a142a021a0a3104310a2104210321084a140a1a08121a0
private theorem box17503_7_gram185_checked : box17503_7_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram185_run (by decide +kernel)

def box17503_7_gram183 : Tree 11 := .split 10 0xa04140317483438191a887a184a1a08184318031 1 10 (83614375205027) box17503_7_gram184 box17503_7_gram185
private theorem box17503_7_gram183_checked : box17503_7_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram171_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram183_run box17503_7_gram183_left_eq box17503_7_gram183_right_eq box17503_7_gram184_checked box17503_7_gram185_checked

def box17503_7_gram171 : Tree 11 := .split 1 0x91a8 1 8 (173097215861337) box17503_7_gram172 box17503_7_gram183
private theorem box17503_7_gram171_checked : box17503_7_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram167_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram171_run box17503_7_gram171_left_eq box17503_7_gram171_right_eq box17503_7_gram172_checked box17503_7_gram183_checked

def box17503_7_gram167 : Tree 11 := .split 0 0x0 8 10 (-172313925735363) box17503_7_gram168 box17503_7_gram171
private theorem box17503_7_gram167_checked : box17503_7_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram143_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram167_run box17503_7_gram167_left_eq box17503_7_gram167_right_eq box17503_7_gram168_checked box17503_7_gram171_checked

def box17503_7_gram143 : Tree 11 := .split 1 0x8431 1 10 (70943010843551) box17503_7_gram144 box17503_7_gram167
theorem box17503_7_gram143_checked : box17503_7_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram143_run box17503_7_gram143_left_eq box17503_7_gram143_right_eq box17503_7_gram144_checked box17503_7_gram167_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
