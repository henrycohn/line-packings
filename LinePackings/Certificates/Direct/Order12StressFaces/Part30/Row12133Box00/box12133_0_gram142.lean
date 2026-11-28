module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box12133_0_gram142_run0 : Option (Grid 12) := box12133_0_gram142_run0Rows.map Grid.ofRows
private theorem box12133_0_gram142_run0_eq : (box12133_0_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041)) = box12133_0_gram142_run0 := by decide +kernel

private theorem box12133_0_gram142_run : box12133_0_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041) = box12133_0_gram142_run0 :=
  box12133_0_gram142_run0_eq

private def box12133_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_run0 0 0 1 8 (111320701832466) false).map Grid.toRows)
private def box12133_0_gram142_left : Option (Grid 12) := box12133_0_gram142_leftRows.map Grid.ofRows
private theorem box12133_0_gram142_left_eq : splitChild? row12133Orientation.signs box12133_0_gram142_run0 0 0 1 8 (111320701832466) false = box12133_0_gram142_left := by decide +kernel

private def box12133_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_run0 0 0 1 8 (111320701832466) true).map Grid.toRows)
private def box12133_0_gram142_right : Option (Grid 12) := box12133_0_gram142_rightRows.map Grid.ofRows
private theorem box12133_0_gram142_right_eq : splitChild? row12133Orientation.signs box12133_0_gram142_run0 0 0 1 8 (111320701832466) true = box12133_0_gram142_right := by decide +kernel

private theorem box12133_0_gram143_run : box12133_0_gram142_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram142_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram142_left

private def box12133_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_left 0 0 4 8 (92857791537020) false).map Grid.toRows)
private def box12133_0_gram143_left : Option (Grid 12) := box12133_0_gram143_leftRows.map Grid.ofRows
private theorem box12133_0_gram143_left_eq : splitChild? row12133Orientation.signs box12133_0_gram142_left 0 0 4 8 (92857791537020) false = box12133_0_gram143_left := by decide +kernel

private def box12133_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_left 0 0 4 8 (92857791537020) true).map Grid.toRows)
private def box12133_0_gram143_right : Option (Grid 12) := box12133_0_gram143_rightRows.map Grid.ofRows
private theorem box12133_0_gram143_right_eq : splitChild? row12133Orientation.signs box12133_0_gram142_left 0 0 4 8 (92857791537020) true = box12133_0_gram143_right := by decide +kernel

private theorem box12133_0_gram144_run : box12133_0_gram143_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram143_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram143_left

private def box12133_0_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram143_left 0 0 1 10 (156520458802562) false).map Grid.toRows)
private def box12133_0_gram144_left : Option (Grid 12) := box12133_0_gram144_leftRows.map Grid.ofRows
private theorem box12133_0_gram144_left_eq : splitChild? row12133Orientation.signs box12133_0_gram143_left 0 0 1 10 (156520458802562) false = box12133_0_gram144_left := by decide +kernel

private def box12133_0_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram143_left 0 0 1 10 (156520458802562) true).map Grid.toRows)
private def box12133_0_gram144_right : Option (Grid 12) := box12133_0_gram144_rightRows.map Grid.ofRows
private theorem box12133_0_gram144_right_eq : splitChild? row12133Orientation.signs box12133_0_gram143_left 0 0 1 10 (156520458802562) true = box12133_0_gram144_right := by decide +kernel

private theorem box12133_0_gram145_run : box12133_0_gram144_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram144_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram144_left

private def box12133_0_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram144_left 0 0 1 8 (64902393225976) false).map Grid.toRows)
private def box12133_0_gram145_left : Option (Grid 12) := box12133_0_gram145_leftRows.map Grid.ofRows
private theorem box12133_0_gram145_left_eq : splitChild? row12133Orientation.signs box12133_0_gram144_left 0 0 1 8 (64902393225976) false = box12133_0_gram145_left := by decide +kernel

private def box12133_0_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram144_left 0 0 1 8 (64902393225976) true).map Grid.toRows)
private def box12133_0_gram145_right : Option (Grid 12) := box12133_0_gram145_rightRows.map Grid.ofRows
private theorem box12133_0_gram145_right_eq : splitChild? row12133Orientation.signs box12133_0_gram144_left 0 0 1 8 (64902393225976) true = box12133_0_gram145_right := by decide +kernel

private def box12133_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram145_left.bind (run row12133Orientation.signs 4 0xb183618343818731))).map Grid.toRows)
private def box12133_0_gram146_run0 : Option (Grid 12) := box12133_0_gram146_run0Rows.map Grid.ofRows
private theorem box12133_0_gram146_run0_eq : (box12133_0_gram145_left.bind (run row12133Orientation.signs 4 0xb183618343818731)) = box12133_0_gram146_run0 := by decide +kernel

private theorem box12133_0_gram146_run : box12133_0_gram145_left.bind (run row12133Orientation.signs 4 0xb183618343818731) = box12133_0_gram146_run0 :=
  box12133_0_gram146_run0_eq

private def box12133_0_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram146_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram146_left : Option (Grid 12) := box12133_0_gram146_leftRows.map Grid.ofRows
private theorem box12133_0_gram146_left_eq : splitChild? row12133Orientation.signs box12133_0_gram146_run0 0 0 4 8 (53233834805465) false = box12133_0_gram146_left := by decide +kernel

private def box12133_0_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram146_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram146_right : Option (Grid 12) := box12133_0_gram146_rightRows.map Grid.ofRows
private theorem box12133_0_gram146_right_eq : splitChild? row12133Orientation.signs box12133_0_gram146_run0 0 0 4 8 (53233834805465) true = box12133_0_gram146_right := by decide +kernel

private def box12133_0_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram146_left.bind (run row12133Orientation.signs 10 0xb043904143104210b498a984918490844081a841))).map Grid.toRows)
private def box12133_0_gram147_run0 : Option (Grid 12) := box12133_0_gram147_run0Rows.map Grid.ofRows
private theorem box12133_0_gram147_run0_eq : (box12133_0_gram146_left.bind (run row12133Orientation.signs 10 0xb043904143104210b498a984918490844081a841)) = box12133_0_gram147_run0 := by decide +kernel

private theorem box12133_0_gram147_run : box12133_0_gram146_left.bind (run row12133Orientation.signs 10 0xb043904143104210b498a984918490844081a841) = box12133_0_gram147_run0 :=
  box12133_0_gram147_run0_eq

private def box12133_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram147_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram147_left : Option (Grid 12) := box12133_0_gram147_leftRows.map Grid.ofRows
private theorem box12133_0_gram147_left_eq : splitChild? row12133Orientation.signs box12133_0_gram147_run0 0 0 1 10 (132702028681120) false = box12133_0_gram147_left := by decide +kernel

private def box12133_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram147_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram147_right : Option (Grid 12) := box12133_0_gram147_rightRows.map Grid.ofRows
private theorem box12133_0_gram147_right_eq : splitChild? row12133Orientation.signs box12133_0_gram147_run0 0 0 1 10 (132702028681120) true = box12133_0_gram147_right := by decide +kernel

private def box12133_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram147_left.bind (run row12133Orientation.signs 2 0xa940a041))).map Grid.toRows)
private def box12133_0_gram148_run0 : Option (Grid 12) := box12133_0_gram148_run0Rows.map Grid.ofRows
private theorem box12133_0_gram148_run0_eq : (box12133_0_gram147_left.bind (run row12133Orientation.signs 2 0xa940a041)) = box12133_0_gram148_run0 := by decide +kernel

private theorem box12133_0_gram148_run : box12133_0_gram147_left.bind (run row12133Orientation.signs 2 0xa940a041) = box12133_0_gram148_run0 :=
  box12133_0_gram148_run0_eq

private def box12133_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram148_run0 0 0 1 8 (41693238922731) false).map Grid.toRows)
private def box12133_0_gram148_left : Option (Grid 12) := box12133_0_gram148_leftRows.map Grid.ofRows
private theorem box12133_0_gram148_left_eq : splitChild? row12133Orientation.signs box12133_0_gram148_run0 0 0 1 8 (41693238922731) false = box12133_0_gram148_left := by decide +kernel

private def box12133_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram148_run0 0 0 1 8 (41693238922731) true).map Grid.toRows)
private def box12133_0_gram148_right : Option (Grid 12) := box12133_0_gram148_rightRows.map Grid.ofRows
private theorem box12133_0_gram148_right_eq : splitChild? row12133Orientation.signs box12133_0_gram148_run0 0 0 1 8 (41693238922731) true = box12133_0_gram148_right := by decide +kernel

private def box12133_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram148_left.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b183ba81b7814381a081708140818671a84180418731))).map Grid.toRows)
private def box12133_0_gram149_run0 : Option (Grid 12) := box12133_0_gram149_run0Rows.map Grid.ofRows
private theorem box12133_0_gram149_run0_eq : (box12133_0_gram148_left.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b183ba81b7814381a081708140818671a84180418731)) = box12133_0_gram149_run0 := by decide +kernel

private theorem box12133_0_gram149_run : box12133_0_gram148_left.bind (run row12133Orientation.signs 29 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b183ba81b7814381a081708140818671a84180418731) = box12133_0_gram149_run0 :=
  box12133_0_gram149_run0_eq

def box12133_0_gram149 : Tree 12 := .close 29 0x40b3b062b2a1ba40b498ba85a2856084b243843142a0b580a8404310421050a964a7b076b183ba81b7814381a081708140818671a84180418731
private theorem box12133_0_gram149_checked : box12133_0_gram149.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram148_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram149_run (by decide +kernel)

private def box12133_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram148_right.bind (run row12133Orientation.signs 25 0x40b3b062b2a1ba85a28560848240642082a56084867142a0ba81a041b580a84064204310421050a9b1984081a84187318031))).map Grid.toRows)
private def box12133_0_gram150_run0 : Option (Grid 12) := box12133_0_gram150_run0Rows.map Grid.ofRows
private theorem box12133_0_gram150_run0_eq : (box12133_0_gram148_right.bind (run row12133Orientation.signs 25 0x40b3b062b2a1ba85a28560848240642082a56084867142a0ba81a041b580a84064204310421050a9b1984081a84187318031)) = box12133_0_gram150_run0 := by decide +kernel

private theorem box12133_0_gram150_run : box12133_0_gram148_right.bind (run row12133Orientation.signs 25 0x40b3b062b2a1ba85a28560848240642082a56084867142a0ba81a041b580a84064204310421050a9b1984081a84187318031) = box12133_0_gram150_run0 :=
  box12133_0_gram150_run0_eq

def box12133_0_gram150 : Tree 12 := .close 25 0x40b3b062b2a1ba85a28560848240642082a56084867142a0ba81a041b580a84064204310421050a9b1984081a84187318031
private theorem box12133_0_gram150_checked : box12133_0_gram150.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram148_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram150_run (by decide +kernel)

def box12133_0_gram148 : Tree 12 := .split 2 0xa940a041 1 8 (41693238922731) box12133_0_gram149 box12133_0_gram150
private theorem box12133_0_gram148_checked : box12133_0_gram148.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram148_run box12133_0_gram148_left_eq box12133_0_gram148_right_eq box12133_0_gram149_checked box12133_0_gram150_checked

private def box12133_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram147_right.bind (run row12133Orientation.signs 32 0xb062b2a1a285608464208295608492a186716420a285824092a442a0a285824042a554b8ba85b58050a950a4549050a45490a9405098ba819041a840b19891a4a841a041))).map Grid.toRows)
private def box12133_0_gram151_run0 : Option (Grid 12) := box12133_0_gram151_run0Rows.map Grid.ofRows
private theorem box12133_0_gram151_run0_eq : (box12133_0_gram147_right.bind (run row12133Orientation.signs 32 0xb062b2a1a285608464208295608492a186716420a285824092a442a0a285824042a554b8ba85b58050a950a4549050a45490a9405098ba819041a840b19891a4a841a041)) = box12133_0_gram151_run0 := by decide +kernel

private def box12133_0_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram151_run0.bind (run row12133Orientation.signs 2 0xb062b2a1))).map Grid.toRows)
private def box12133_0_gram151_run32 : Option (Grid 12) := box12133_0_gram151_run32Rows.map Grid.ofRows
private theorem box12133_0_gram151_run32_eq : (box12133_0_gram151_run0.bind (run row12133Orientation.signs 2 0xb062b2a1)) = box12133_0_gram151_run32 := by decide +kernel

private theorem box12133_0_gram151_run : box12133_0_gram147_right.bind (run row12133Orientation.signs 34 0xb062b2a1a285608464208295608492a186716420a285824092a442a0a285824042a554b8ba85b58050a950a4549050a45490a9405098ba819041a840b19891a4a841a041) = box12133_0_gram151_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb062b2a1a285608464208295608492a186716420a285824092a442a0a285824042a554b8ba85b58050a950a4549050a45490a9405098ba819041a840b19891a4a841a041 box12133_0_gram151_run0_eq (box12133_0_gram151_run32_eq)

private def box12133_0_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram151_run32 0 0 1 8 (41693238922731) false).map Grid.toRows)
private def box12133_0_gram151_left : Option (Grid 12) := box12133_0_gram151_leftRows.map Grid.ofRows
private theorem box12133_0_gram151_left_eq : splitChild? row12133Orientation.signs box12133_0_gram151_run32 0 0 1 8 (41693238922731) false = box12133_0_gram151_left := by decide +kernel

private def box12133_0_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram151_run32 0 0 1 8 (41693238922731) true).map Grid.toRows)
private def box12133_0_gram151_right : Option (Grid 12) := box12133_0_gram151_rightRows.map Grid.ofRows
private theorem box12133_0_gram151_right_eq : splitChild? row12133Orientation.signs box12133_0_gram151_run32 0 0 1 8 (41693238922731) true = box12133_0_gram151_right := by decide +kernel

private def box12133_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram151_left.bind (run row12133Orientation.signs 5 0xb0a2a0818041b2a0ba40))).map Grid.toRows)
private def box12133_0_gram152_run0 : Option (Grid 12) := box12133_0_gram152_run0Rows.map Grid.ofRows
private theorem box12133_0_gram152_run0_eq : (box12133_0_gram151_left.bind (run row12133Orientation.signs 5 0xb0a2a0818041b2a0ba40)) = box12133_0_gram152_run0 := by decide +kernel

private theorem box12133_0_gram152_run : box12133_0_gram151_left.bind (run row12133Orientation.signs 5 0xb0a2a0818041b2a0ba40) = box12133_0_gram152_run0 :=
  box12133_0_gram152_run0_eq

def box12133_0_gram152 : Tree 12 := .close 5 0xb0a2a0818041b2a0ba40
private theorem box12133_0_gram152_checked : box12133_0_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram151_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram152_run (by decide +kernel)

private def box12133_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram151_right.bind (run row12133Orientation.signs 4 0x40b3b0a2b2a0ba40))).map Grid.toRows)
private def box12133_0_gram153_run0 : Option (Grid 12) := box12133_0_gram153_run0Rows.map Grid.ofRows
private theorem box12133_0_gram153_run0_eq : (box12133_0_gram151_right.bind (run row12133Orientation.signs 4 0x40b3b0a2b2a0ba40)) = box12133_0_gram153_run0 := by decide +kernel

private theorem box12133_0_gram153_run : box12133_0_gram151_right.bind (run row12133Orientation.signs 4 0x40b3b0a2b2a0ba40) = box12133_0_gram153_run0 :=
  box12133_0_gram153_run0_eq

def box12133_0_gram153 : Tree 12 := .close 4 0x40b3b0a2b2a0ba40
private theorem box12133_0_gram153_checked : box12133_0_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram151_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram153_run (by decide +kernel)

def box12133_0_gram151 : Tree 12 := .split 34 0xb062b2a1a285608464208295608492a186716420a285824092a442a0a285824042a554b8ba85b58050a950a4549050a45490a9405098ba819041a840b19891a4a841a041 1 8 (41693238922731) box12133_0_gram152 box12133_0_gram153
private theorem box12133_0_gram151_checked : box12133_0_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram151_run box12133_0_gram151_left_eq box12133_0_gram151_right_eq box12133_0_gram152_checked box12133_0_gram153_checked

def box12133_0_gram147 : Tree 12 := .split 10 0xb043904143104210b498a984918490844081a841 1 10 (132702028681120) box12133_0_gram148 box12133_0_gram151
private theorem box12133_0_gram147_checked : box12133_0_gram147.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram146_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram147_run box12133_0_gram147_left_eq box12133_0_gram147_right_eq box12133_0_gram148_checked box12133_0_gram151_checked

private def box12133_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram146_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081))).map Grid.toRows)
private def box12133_0_gram154_run0 : Option (Grid 12) := box12133_0_gram154_run0Rows.map Grid.ofRows
private theorem box12133_0_gram154_run0_eq : (box12133_0_gram146_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081)) = box12133_0_gram154_run0 := by decide +kernel

private theorem box12133_0_gram154_run : box12133_0_gram146_right.bind (run row12133Orientation.signs 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081) = box12133_0_gram154_run0 :=
  box12133_0_gram154_run0_eq

def box12133_0_gram154 : Tree 12 := .close 22 0xb062b27121b0b076b0846084867180417031403164a771b361b37483b7314310b498b1989184438170814081
private theorem box12133_0_gram154_checked : box12133_0_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram146_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram154_run (by decide +kernel)

def box12133_0_gram146 : Tree 12 := .split 4 0xb183618343818731 4 8 (53233834805465) box12133_0_gram147 box12133_0_gram154
private theorem box12133_0_gram146_checked : box12133_0_gram146.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram145_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram146_run box12133_0_gram146_left_eq box12133_0_gram146_right_eq box12133_0_gram147_checked box12133_0_gram154_checked

private def box12133_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram145_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_0_gram155_run0 : Option (Grid 12) := box12133_0_gram155_run0Rows.map Grid.ofRows
private theorem box12133_0_gram155_run0_eq : (box12133_0_gram145_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_0_gram155_run0 := by decide +kernel

private theorem box12133_0_gram155_run : box12133_0_gram145_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_0_gram155_run0 :=
  box12133_0_gram155_run0_eq

private def box12133_0_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram155_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram155_left : Option (Grid 12) := box12133_0_gram155_leftRows.map Grid.ofRows
private theorem box12133_0_gram155_left_eq : splitChild? row12133Orientation.signs box12133_0_gram155_run0 0 0 4 8 (53233834805465) false = box12133_0_gram155_left := by decide +kernel

private def box12133_0_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram155_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram155_right : Option (Grid 12) := box12133_0_gram155_rightRows.map Grid.ofRows
private theorem box12133_0_gram155_right_eq : splitChild? row12133Orientation.signs box12133_0_gram155_run0 0 0 4 8 (53233834805465) true = box12133_0_gram155_right := by decide +kernel

private def box12133_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram155_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_0_gram156_run0 : Option (Grid 12) := box12133_0_gram156_run0Rows.map Grid.ofRows
private theorem box12133_0_gram156_run0_eq : (box12133_0_gram155_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_0_gram156_run0 := by decide +kernel

private theorem box12133_0_gram156_run : box12133_0_gram155_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_0_gram156_run0 :=
  box12133_0_gram156_run0_eq

private def box12133_0_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram156_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram156_left : Option (Grid 12) := box12133_0_gram156_leftRows.map Grid.ofRows
private theorem box12133_0_gram156_left_eq : splitChild? row12133Orientation.signs box12133_0_gram156_run0 0 0 1 10 (132702028681120) false = box12133_0_gram156_left := by decide +kernel

private def box12133_0_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram156_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram156_right : Option (Grid 12) := box12133_0_gram156_rightRows.map Grid.ofRows
private theorem box12133_0_gram156_right_eq : splitChild? row12133Orientation.signs box12133_0_gram156_run0 0 0 1 10 (132702028681120) true = box12133_0_gram156_right := by decide +kernel

private def box12133_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram156_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_0_gram157_run0 : Option (Grid 12) := box12133_0_gram157_run0Rows.map Grid.ofRows
private theorem box12133_0_gram157_run0_eq : (box12133_0_gram156_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_0_gram157_run0 := by decide +kernel

private theorem box12133_0_gram157_run : box12133_0_gram156_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_0_gram157_run0 :=
  box12133_0_gram157_run0_eq

private def box12133_0_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram157_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram157_left : Option (Grid 12) := box12133_0_gram157_leftRows.map Grid.ofRows
private theorem box12133_0_gram157_left_eq : splitChild? row12133Orientation.signs box12133_0_gram157_run0 0 0 1 8 (88111547529221) false = box12133_0_gram157_left := by decide +kernel

private def box12133_0_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram157_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram157_right : Option (Grid 12) := box12133_0_gram157_rightRows.map Grid.ofRows
private theorem box12133_0_gram157_right_eq : splitChild? row12133Orientation.signs box12133_0_gram157_run0 0 0 1 8 (88111547529221) true = box12133_0_gram157_right := by decide +kernel

private def box12133_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram157_left.bind (run row12133Orientation.signs 32 0x21ba21a992b8a2958295b2a192a12130321021a992b8a295829592a192b8a285824092a442a0a2858240b2a142a0a285824042a554b8ba85b58050a9a940a840ba81a0414210b19882a5b084908490814081a8418031))).map Grid.toRows)
private def box12133_0_gram158_run0 : Option (Grid 12) := box12133_0_gram158_run0Rows.map Grid.ofRows
private theorem box12133_0_gram158_run0_eq : (box12133_0_gram157_left.bind (run row12133Orientation.signs 32 0x21ba21a992b8a2958295b2a192a12130321021a992b8a295829592a192b8a285824092a442a0a2858240b2a142a0a285824042a554b8ba85b58050a9a940a840ba81a0414210b19882a5b084908490814081a8418031)) = box12133_0_gram158_run0 := by decide +kernel

private def box12133_0_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram158_run0.bind (run row12133Orientation.signs 11 0x21ba21a992b8a2958295b2a192a12130321021a992b8))).map Grid.toRows)
private def box12133_0_gram158_run32 : Option (Grid 12) := box12133_0_gram158_run32Rows.map Grid.ofRows
private theorem box12133_0_gram158_run32_eq : (box12133_0_gram158_run0.bind (run row12133Orientation.signs 11 0x21ba21a992b8a2958295b2a192a12130321021a992b8)) = box12133_0_gram158_run32 := by decide +kernel

private theorem box12133_0_gram158_run : box12133_0_gram157_left.bind (run row12133Orientation.signs 43 0x21ba21a992b8a2958295b2a192a12130321021a992b8a295829592a192b8a285824092a442a0a2858240b2a142a0a285824042a554b8ba85b58050a9a940a840ba81a0414210b19882a5b084908490814081a8418031) = box12133_0_gram158_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x21ba21a992b8a2958295b2a192a12130321021a992b8a295829592a192b8a285824092a442a0a2858240b2a142a0a285824042a554b8ba85b58050a9a940a840ba81a0414210b19882a5b084908490814081a8418031 box12133_0_gram158_run0_eq (box12133_0_gram158_run32_eq)

private def box12133_0_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram158_run32 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram158_left : Option (Grid 12) := box12133_0_gram158_leftRows.map Grid.ofRows
private theorem box12133_0_gram158_left_eq : splitChild? row12133Orientation.signs box12133_0_gram158_run32 0 0 4 8 (33421856439687) false = box12133_0_gram158_left := by decide +kernel

private def box12133_0_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram158_run32 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram158_right : Option (Grid 12) := box12133_0_gram158_rightRows.map Grid.ofRows
private theorem box12133_0_gram158_right_eq : splitChild? row12133Orientation.signs box12133_0_gram158_run32 0 0 4 8 (33421856439687) true = box12133_0_gram158_right := by decide +kernel

private def box12133_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram158_left.bind (run row12133Orientation.signs 7 0xb0626032b2a1ba81a84121303210))).map Grid.toRows)
private def box12133_0_gram159_run0 : Option (Grid 12) := box12133_0_gram159_run0Rows.map Grid.ofRows
private theorem box12133_0_gram159_run0_eq : (box12133_0_gram158_left.bind (run row12133Orientation.signs 7 0xb0626032b2a1ba81a84121303210)) = box12133_0_gram159_run0 := by decide +kernel

private theorem box12133_0_gram159_run : box12133_0_gram158_left.bind (run row12133Orientation.signs 7 0xb0626032b2a1ba81a84121303210) = box12133_0_gram159_run0 :=
  box12133_0_gram159_run0_eq

def box12133_0_gram159 : Tree 12 := .close 7 0xb0626032b2a1ba81a84121303210
private theorem box12133_0_gram159_checked : box12133_0_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram158_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram159_run (by decide +kernel)

private def box12133_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram158_right.bind (run row12133Orientation.signs 4 0xb0a2b06260323210))).map Grid.toRows)
private def box12133_0_gram160_run0 : Option (Grid 12) := box12133_0_gram160_run0Rows.map Grid.ofRows
private theorem box12133_0_gram160_run0_eq : (box12133_0_gram158_right.bind (run row12133Orientation.signs 4 0xb0a2b06260323210)) = box12133_0_gram160_run0 := by decide +kernel

private theorem box12133_0_gram160_run : box12133_0_gram158_right.bind (run row12133Orientation.signs 4 0xb0a2b06260323210) = box12133_0_gram160_run0 :=
  box12133_0_gram160_run0_eq

def box12133_0_gram160 : Tree 12 := .close 4 0xb0a2b06260323210
private theorem box12133_0_gram160_checked : box12133_0_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram158_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram160_run (by decide +kernel)

def box12133_0_gram158 : Tree 12 := .split 43 0x21ba21a992b8a2958295b2a192a12130321021a992b8a295829592a192b8a285824092a442a0a2858240b2a142a0a285824042a554b8ba85b58050a9a940a840ba81a0414210b19882a5b084908490814081a8418031 4 8 (33421856439687) box12133_0_gram159 box12133_0_gram160
private theorem box12133_0_gram158_checked : box12133_0_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram157_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram158_run box12133_0_gram158_left_eq box12133_0_gram158_right_eq box12133_0_gram159_checked box12133_0_gram160_checked

private def box12133_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram157_right.bind (run row12133Orientation.signs 13 0x51a4a941a0415490b580b19850989184b0849084908140818031))).map Grid.toRows)
private def box12133_0_gram161_run0 : Option (Grid 12) := box12133_0_gram161_run0Rows.map Grid.ofRows
private theorem box12133_0_gram161_run0_eq : (box12133_0_gram157_right.bind (run row12133Orientation.signs 13 0x51a4a941a0415490b580b19850989184b0849084908140818031)) = box12133_0_gram161_run0 := by decide +kernel

private theorem box12133_0_gram161_run : box12133_0_gram157_right.bind (run row12133Orientation.signs 13 0x51a4a941a0415490b580b19850989184b0849084908140818031) = box12133_0_gram161_run0 :=
  box12133_0_gram161_run0_eq

private def box12133_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram161_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram161_left : Option (Grid 12) := box12133_0_gram161_leftRows.map Grid.ofRows
private theorem box12133_0_gram161_left_eq : splitChild? row12133Orientation.signs box12133_0_gram161_run0 0 0 4 8 (33421856439687) false = box12133_0_gram161_left := by decide +kernel

private def box12133_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram161_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram161_right : Option (Grid 12) := box12133_0_gram161_rightRows.map Grid.ofRows
private theorem box12133_0_gram161_right_eq : splitChild? row12133Orientation.signs box12133_0_gram161_run0 0 0 4 8 (33421856439687) true = box12133_0_gram161_right := by decide +kernel

private def box12133_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram161_left.bind (run row12133Orientation.signs 20 0xb052b2a1b58151a950a9b098ba85a0819081a941b580b198b098a285918490848043ba814381a841))).map Grid.toRows)
private def box12133_0_gram162_run0 : Option (Grid 12) := box12133_0_gram162_run0Rows.map Grid.ofRows
private theorem box12133_0_gram162_run0_eq : (box12133_0_gram161_left.bind (run row12133Orientation.signs 20 0xb052b2a1b58151a950a9b098ba85a0819081a941b580b198b098a285918490848043ba814381a841)) = box12133_0_gram162_run0 := by decide +kernel

private theorem box12133_0_gram162_run : box12133_0_gram161_left.bind (run row12133Orientation.signs 20 0xb052b2a1b58151a950a9b098ba85a0819081a941b580b198b098a285918490848043ba814381a841) = box12133_0_gram162_run0 :=
  box12133_0_gram162_run0_eq

def box12133_0_gram162 : Tree 12 := .close 20 0xb052b2a1b58151a950a9b098ba85a0819081a941b580b198b098a285918490848043ba814381a841
private theorem box12133_0_gram162_checked : box12133_0_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram162_run (by decide +kernel)

private def box12133_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram161_right.bind (run row12133Orientation.signs 15 0x40b8b052b2a1b5815081ba4151a9b498b198ba85a2859184ba81a841a840))).map Grid.toRows)
private def box12133_0_gram163_run0 : Option (Grid 12) := box12133_0_gram163_run0Rows.map Grid.ofRows
private theorem box12133_0_gram163_run0_eq : (box12133_0_gram161_right.bind (run row12133Orientation.signs 15 0x40b8b052b2a1b5815081ba4151a9b498b198ba85a2859184ba81a841a840)) = box12133_0_gram163_run0 := by decide +kernel

private theorem box12133_0_gram163_run : box12133_0_gram161_right.bind (run row12133Orientation.signs 15 0x40b8b052b2a1b5815081ba4151a9b498b198ba85a2859184ba81a841a840) = box12133_0_gram163_run0 :=
  box12133_0_gram163_run0_eq

def box12133_0_gram163 : Tree 12 := .close 15 0x40b8b052b2a1b5815081ba4151a9b498b198ba85a2859184ba81a841a840
private theorem box12133_0_gram163_checked : box12133_0_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram163_run (by decide +kernel)

def box12133_0_gram161 : Tree 12 := .split 13 0x51a4a941a0415490b580b19850989184b0849084908140818031 4 8 (33421856439687) box12133_0_gram162 box12133_0_gram163
private theorem box12133_0_gram161_checked : box12133_0_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram157_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram161_run box12133_0_gram161_left_eq box12133_0_gram161_right_eq box12133_0_gram162_checked box12133_0_gram163_checked

def box12133_0_gram157 : Tree 12 := .split 1 0xa941 1 8 (88111547529221) box12133_0_gram158 box12133_0_gram161
private theorem box12133_0_gram157_checked : box12133_0_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram156_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram157_run box12133_0_gram157_left_eq box12133_0_gram157_right_eq box12133_0_gram158_checked box12133_0_gram161_checked

private def box12133_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram156_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_0_gram164_run0 : Option (Grid 12) := box12133_0_gram164_run0Rows.map Grid.ofRows
private theorem box12133_0_gram164_run0_eq : (box12133_0_gram156_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_0_gram164_run0 := by decide +kernel

private theorem box12133_0_gram164_run : box12133_0_gram156_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_0_gram164_run0 :=
  box12133_0_gram164_run0_eq

private def box12133_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram164_run0 0 0 1 8 (88111547529221) false).map Grid.toRows)
private def box12133_0_gram164_left : Option (Grid 12) := box12133_0_gram164_leftRows.map Grid.ofRows
private theorem box12133_0_gram164_left_eq : splitChild? row12133Orientation.signs box12133_0_gram164_run0 0 0 1 8 (88111547529221) false = box12133_0_gram164_left := by decide +kernel

private def box12133_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram164_run0 0 0 1 8 (88111547529221) true).map Grid.toRows)
private def box12133_0_gram164_right : Option (Grid 12) := box12133_0_gram164_rightRows.map Grid.ofRows
private theorem box12133_0_gram164_right_eq : splitChild? row12133Orientation.signs box12133_0_gram164_run0 0 0 1 8 (88111547529221) true = box12133_0_gram164_right := by decide +kernel

private def box12133_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram164_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031))).map Grid.toRows)
private def box12133_0_gram165_run0 : Option (Grid 12) := box12133_0_gram165_run0Rows.map Grid.ofRows
private theorem box12133_0_gram165_run0_eq : (box12133_0_gram164_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031)) = box12133_0_gram165_run0 := by decide +kernel

private theorem box12133_0_gram165_run : box12133_0_gram164_left.bind (run row12133Orientation.signs 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031) = box12133_0_gram165_run0 :=
  box12133_0_gram165_run0_eq

def box12133_0_gram165 : Tree 12 := .close 17 0xb052b581b280824042a551a450a4a04154904210b198b09850989084908140818031
private theorem box12133_0_gram165_checked : box12133_0_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram164_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram165_run (by decide +kernel)

private def box12133_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram164_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031))).map Grid.toRows)
private def box12133_0_gram166_run0 : Option (Grid 12) := box12133_0_gram166_run0Rows.map Grid.ofRows
private theorem box12133_0_gram166_run0_eq : (box12133_0_gram164_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031)) = box12133_0_gram166_run0 := by decide +kernel

private theorem box12133_0_gram166_run : box12133_0_gram164_right.bind (run row12133Orientation.signs 6 0x108551a45480509890818031) = box12133_0_gram166_run0 :=
  box12133_0_gram166_run0_eq

def box12133_0_gram166 : Tree 12 := .close 6 0x108551a45480509890818031
private theorem box12133_0_gram166_checked : box12133_0_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram166_run (by decide +kernel)

def box12133_0_gram164 : Tree 12 := .split 1 0x91a4 1 8 (88111547529221) box12133_0_gram165 box12133_0_gram166
private theorem box12133_0_gram164_checked : box12133_0_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram156_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram164_run box12133_0_gram164_left_eq box12133_0_gram164_right_eq box12133_0_gram165_checked box12133_0_gram166_checked

def box12133_0_gram156 : Tree 12 := .split 2 0xb4989184 1 10 (132702028681120) box12133_0_gram157 box12133_0_gram164
private theorem box12133_0_gram156_checked : box12133_0_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram155_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram156_run box12133_0_gram156_left_eq box12133_0_gram156_right_eq box12133_0_gram157_checked box12133_0_gram164_checked

private def box12133_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram155_right.bind (run row12133Orientation.signs 17 0x54b8ba85b5809580a8405098b084908490314210b498b1989384918443814081a841))).map Grid.toRows)
private def box12133_0_gram167_run0 : Option (Grid 12) := box12133_0_gram167_run0Rows.map Grid.ofRows
private theorem box12133_0_gram167_run0_eq : (box12133_0_gram155_right.bind (run row12133Orientation.signs 17 0x54b8ba85b5809580a8405098b084908490314210b498b1989384918443814081a841)) = box12133_0_gram167_run0 := by decide +kernel

private theorem box12133_0_gram167_run : box12133_0_gram155_right.bind (run row12133Orientation.signs 17 0x54b8ba85b5809580a8405098b084908490314210b498b1989384918443814081a841) = box12133_0_gram167_run0 :=
  box12133_0_gram167_run0_eq

private def box12133_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram167_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram167_left : Option (Grid 12) := box12133_0_gram167_leftRows.map Grid.ofRows
private theorem box12133_0_gram167_left_eq : splitChild? row12133Orientation.signs box12133_0_gram167_run0 0 0 1 10 (132702028681120) false = box12133_0_gram167_left := by decide +kernel

private def box12133_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram167_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram167_right : Option (Grid 12) := box12133_0_gram167_rightRows.map Grid.ofRows
private theorem box12133_0_gram167_right_eq : splitChild? row12133Orientation.signs box12133_0_gram167_run0 0 0 1 10 (132702028681120) true = box12133_0_gram167_right := by decide +kernel

private def box12133_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram167_left.bind (run row12133Orientation.signs 32 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b581ba4054b8ba85b1a451a4ba41b54054b8ba85ba81b540b1a454a0a840ba85ba81a841a041))).map Grid.toRows)
private def box12133_0_gram168_run0 : Option (Grid 12) := box12133_0_gram168_run0Rows.map Grid.ofRows
private theorem box12133_0_gram168_run0_eq : (box12133_0_gram167_left.bind (run row12133Orientation.signs 32 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b581ba4054b8ba85b1a451a4ba41b54054b8ba85ba81b540b1a454a0a840ba85ba81a841a041)) = box12133_0_gram168_run0 := by decide +kernel

private def box12133_0_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram168_run0.bind (run row12133Orientation.signs 21 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8))).map Grid.toRows)
private def box12133_0_gram168_run32 : Option (Grid 12) := box12133_0_gram168_run32Rows.map Grid.ofRows
private theorem box12133_0_gram168_run32_eq : (box12133_0_gram168_run0.bind (run row12133Orientation.signs 21 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8)) = box12133_0_gram168_run32 := by decide +kernel

private theorem box12133_0_gram168_run : box12133_0_gram167_left.bind (run row12133Orientation.signs 53 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b581ba4054b8ba85b1a451a4ba41b54054b8ba85ba81b540b1a454a0a840ba85ba81a841a041) = box12133_0_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b581ba4054b8ba85b1a451a4ba41b54054b8ba85ba81b540b1a454a0a840ba85ba81a841a041 box12133_0_gram168_run0_eq (box12133_0_gram168_run32_eq)

def box12133_0_gram168 : Tree 12 := .close 53 0x21a551a4a2b1b271b73121b021a054b8a0b4b1a471b3b243b05243b1b58142a5ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b58154b8ba85b1a451a4b581ba4054b8ba85b1a451a4ba41b54054b8ba85ba81b540b1a454a0a840ba85ba81a841a041
private theorem box12133_0_gram168_checked : box12133_0_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram168_run (by decide +kernel)

private def box12133_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram167_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81))).map Grid.toRows)
private def box12133_0_gram169_run0 : Option (Grid 12) := box12133_0_gram169_run0Rows.map Grid.ofRows
private theorem box12133_0_gram169_run0_eq : (box12133_0_gram167_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81)) = box12133_0_gram169_run0 := by decide +kernel

private theorem box12133_0_gram169_run : box12133_0_gram167_right.bind (run row12133Orientation.signs 8 0x108551a454b8b598b581b1a451a4ba81) = box12133_0_gram169_run0 :=
  box12133_0_gram169_run0_eq

def box12133_0_gram169 : Tree 12 := .close 8 0x108551a454b8b598b581b1a451a4ba81
private theorem box12133_0_gram169_checked : box12133_0_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram169_run (by decide +kernel)

def box12133_0_gram167 : Tree 12 := .split 17 0x54b8ba85b5809580a8405098b084908490314210b498b1989384918443814081a841 1 10 (132702028681120) box12133_0_gram168 box12133_0_gram169
private theorem box12133_0_gram167_checked : box12133_0_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram155_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram167_run box12133_0_gram167_left_eq box12133_0_gram167_right_eq box12133_0_gram168_checked box12133_0_gram169_checked

def box12133_0_gram155 : Tree 12 := .split 3 0x904140818031 4 8 (53233834805465) box12133_0_gram156 box12133_0_gram167
private theorem box12133_0_gram155_checked : box12133_0_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram145_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram155_run box12133_0_gram155_left_eq box12133_0_gram155_right_eq box12133_0_gram156_checked box12133_0_gram167_checked

def box12133_0_gram145 : Tree 12 := .split 0 0x0 1 8 (64902393225976) box12133_0_gram146 box12133_0_gram155
private theorem box12133_0_gram145_checked : box12133_0_gram145.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram144_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram145_run box12133_0_gram145_left_eq box12133_0_gram145_right_eq box12133_0_gram146_checked box12133_0_gram155_checked

private def box12133_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram144_right.bind (run row12133Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box12133_0_gram170_run0 : Option (Grid 12) := box12133_0_gram170_run0Rows.map Grid.ofRows
private theorem box12133_0_gram170_run0_eq : (box12133_0_gram144_right.bind (run row12133Orientation.signs 2 0xa041a031)) = box12133_0_gram170_run0 := by decide +kernel

private theorem box12133_0_gram170_run : box12133_0_gram144_right.bind (run row12133Orientation.signs 2 0xa041a031) = box12133_0_gram170_run0 :=
  box12133_0_gram170_run0_eq

private def box12133_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram170_run0 0 0 1 8 (64902393225976) false).map Grid.toRows)
private def box12133_0_gram170_left : Option (Grid 12) := box12133_0_gram170_leftRows.map Grid.ofRows
private theorem box12133_0_gram170_left_eq : splitChild? row12133Orientation.signs box12133_0_gram170_run0 0 0 1 8 (64902393225976) false = box12133_0_gram170_left := by decide +kernel

private def box12133_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram170_run0 0 0 1 8 (64902393225976) true).map Grid.toRows)
private def box12133_0_gram170_right : Option (Grid 12) := box12133_0_gram170_rightRows.map Grid.ofRows
private theorem box12133_0_gram170_right_eq : splitChild? row12133Orientation.signs box12133_0_gram170_run0 0 0 1 8 (64902393225976) true = box12133_0_gram170_right := by decide +kernel

private def box12133_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram170_left.bind (run row12133Orientation.signs 4 0x91a4431043814081))).map Grid.toRows)
private def box12133_0_gram171_run0 : Option (Grid 12) := box12133_0_gram171_run0Rows.map Grid.ofRows
private theorem box12133_0_gram171_run0_eq : (box12133_0_gram170_left.bind (run row12133Orientation.signs 4 0x91a4431043814081)) = box12133_0_gram171_run0 := by decide +kernel

private theorem box12133_0_gram171_run : box12133_0_gram170_left.bind (run row12133Orientation.signs 4 0x91a4431043814081) = box12133_0_gram171_run0 :=
  box12133_0_gram171_run0_eq

private def box12133_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram171_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram171_left : Option (Grid 12) := box12133_0_gram171_leftRows.map Grid.ofRows
private theorem box12133_0_gram171_left_eq : splitChild? row12133Orientation.signs box12133_0_gram171_run0 0 0 4 8 (53233834805465) false = box12133_0_gram171_left := by decide +kernel

private def box12133_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram171_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram171_right : Option (Grid 12) := box12133_0_gram171_rightRows.map Grid.ofRows
private theorem box12133_0_gram171_right_eq : splitChild? row12133Orientation.signs box12133_0_gram171_run0 0 0 4 8 (53233834805465) true = box12133_0_gram171_right := by decide +kernel

private def box12133_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram171_left.bind (run row12133Orientation.signs 19 0xa09590a4a950a9405098908550a4a043a341904154904310509891a490a4a98490844081a841))).map Grid.toRows)
private def box12133_0_gram172_run0 : Option (Grid 12) := box12133_0_gram172_run0Rows.map Grid.ofRows
private theorem box12133_0_gram172_run0_eq : (box12133_0_gram171_left.bind (run row12133Orientation.signs 19 0xa09590a4a950a9405098908550a4a043a341904154904310509891a490a4a98490844081a841)) = box12133_0_gram172_run0 := by decide +kernel

private theorem box12133_0_gram172_run : box12133_0_gram171_left.bind (run row12133Orientation.signs 19 0xa09590a4a950a9405098908550a4a043a341904154904310509891a490a4a98490844081a841) = box12133_0_gram172_run0 :=
  box12133_0_gram172_run0_eq

def box12133_0_gram172 : Tree 12 := .close 19 0xa09590a4a950a9405098908550a4a043a341904154904310509891a490a4a98490844081a841
private theorem box12133_0_gram172_checked : box12133_0_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram172_run (by decide +kernel)

private def box12133_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram171_right.bind (run row12133Orientation.signs 13 0x4095908550a4403154a0548050989084a0434381408190418041))).map Grid.toRows)
private def box12133_0_gram173_run0 : Option (Grid 12) := box12133_0_gram173_run0Rows.map Grid.ofRows
private theorem box12133_0_gram173_run0_eq : (box12133_0_gram171_right.bind (run row12133Orientation.signs 13 0x4095908550a4403154a0548050989084a0434381408190418041)) = box12133_0_gram173_run0 := by decide +kernel

private theorem box12133_0_gram173_run : box12133_0_gram171_right.bind (run row12133Orientation.signs 13 0x4095908550a4403154a0548050989084a0434381408190418041) = box12133_0_gram173_run0 :=
  box12133_0_gram173_run0_eq

def box12133_0_gram173 : Tree 12 := .close 13 0x4095908550a4403154a0548050989084a0434381408190418041
private theorem box12133_0_gram173_checked : box12133_0_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram171_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram173_run (by decide +kernel)

def box12133_0_gram171 : Tree 12 := .split 4 0x91a4431043814081 4 8 (53233834805465) box12133_0_gram172 box12133_0_gram173
private theorem box12133_0_gram171_checked : box12133_0_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram171_run box12133_0_gram171_left_eq box12133_0_gram171_right_eq box12133_0_gram172_checked box12133_0_gram173_checked

private def box12133_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram170_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031))).map Grid.toRows)
private def box12133_0_gram174_run0 : Option (Grid 12) := box12133_0_gram174_run0Rows.map Grid.ofRows
private theorem box12133_0_gram174_run0_eq : (box12133_0_gram170_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031)) = box12133_0_gram174_run0 := by decide +kernel

private theorem box12133_0_gram174_run : box12133_0_gram170_right.bind (run row12133Orientation.signs 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031) = box12133_0_gram174_run0 :=
  box12133_0_gram174_run0_eq

private def box12133_0_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram174_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram174_left : Option (Grid 12) := box12133_0_gram174_leftRows.map Grid.ofRows
private theorem box12133_0_gram174_left_eq : splitChild? row12133Orientation.signs box12133_0_gram174_run0 0 0 4 8 (53233834805465) false = box12133_0_gram174_left := by decide +kernel

private def box12133_0_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram174_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram174_right : Option (Grid 12) := box12133_0_gram174_rightRows.map Grid.ofRows
private theorem box12133_0_gram174_right_eq : splitChild? row12133Orientation.signs box12133_0_gram174_run0 0 0 4 8 (53233834805465) true = box12133_0_gram174_right := by decide +kernel

private def box12133_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram174_left.bind (run row12133Orientation.signs 32 0xa095908550a4a051a94154b851985098918591a451a450a454a1b5819081a94154b851a454a1b581b198519891a451a4a9415490b498509891a4918490849081a941))).map Grid.toRows)
private def box12133_0_gram175_run0 : Option (Grid 12) := box12133_0_gram175_run0Rows.map Grid.ofRows
private theorem box12133_0_gram175_run0_eq : (box12133_0_gram174_left.bind (run row12133Orientation.signs 32 0xa095908550a4a051a94154b851985098918591a451a450a454a1b5819081a94154b851a454a1b581b198519891a451a4a9415490b498509891a4918490849081a941)) = box12133_0_gram175_run0 := by decide +kernel

private def box12133_0_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram175_run0.bind (run row12133Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12133_0_gram175_run32 : Option (Grid 12) := box12133_0_gram175_run32Rows.map Grid.ofRows
private theorem box12133_0_gram175_run32_eq : (box12133_0_gram175_run0.bind (run row12133Orientation.signs 1 0xa095)) = box12133_0_gram175_run32 := by decide +kernel

private theorem box12133_0_gram175_run : box12133_0_gram174_left.bind (run row12133Orientation.signs 33 0xa095908550a4a051a94154b851985098918591a451a450a454a1b5819081a94154b851a454a1b581b198519891a451a4a9415490b498509891a4918490849081a941) = box12133_0_gram175_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa095908550a4a051a94154b851985098918591a451a450a454a1b5819081a94154b851a454a1b581b198519891a451a4a9415490b498509891a4918490849081a941 box12133_0_gram175_run0_eq (box12133_0_gram175_run32_eq)

def box12133_0_gram175 : Tree 12 := .close 33 0xa095908550a4a051a94154b851985098918591a451a450a454a1b5819081a94154b851a454a1b581b198519891a451a4a9415490b498509891a4918490849081a941
private theorem box12133_0_gram175_checked : box12133_0_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram175_run (by decide +kernel)

private def box12133_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram174_right.bind (run row12133Orientation.signs 16 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084b498b1984081a841))).map Grid.toRows)
private def box12133_0_gram176_run0 : Option (Grid 12) := box12133_0_gram176_run0Rows.map Grid.ofRows
private theorem box12133_0_gram176_run0_eq : (box12133_0_gram174_right.bind (run row12133Orientation.signs 16 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084b498b1984081a841)) = box12133_0_gram176_run0 := by decide +kernel

private theorem box12133_0_gram176_run : box12133_0_gram174_right.bind (run row12133Orientation.signs 16 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084b498b1984081a841) = box12133_0_gram176_run0 :=
  box12133_0_gram176_run0_eq

def box12133_0_gram176 : Tree 12 := .close 16 0x108551a454b8b581b1a451a4ba8154b8ba85b580b184b084b498b1984081a841
private theorem box12133_0_gram176_checked : box12133_0_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram174_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram176_run (by decide +kernel)

def box12133_0_gram174 : Tree 12 := .split 12 0x91a4a94191a4a94191a4a941904191a4a941918440818031 4 8 (53233834805465) box12133_0_gram175 box12133_0_gram176
private theorem box12133_0_gram174_checked : box12133_0_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram174_run box12133_0_gram174_left_eq box12133_0_gram174_right_eq box12133_0_gram175_checked box12133_0_gram176_checked

def box12133_0_gram170 : Tree 12 := .split 2 0xa041a031 1 8 (64902393225976) box12133_0_gram171 box12133_0_gram174
private theorem box12133_0_gram170_checked : box12133_0_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram144_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram170_run box12133_0_gram170_left_eq box12133_0_gram170_right_eq box12133_0_gram171_checked box12133_0_gram174_checked

def box12133_0_gram144 : Tree 12 := .split 0 0x0 1 10 (156520458802562) box12133_0_gram145 box12133_0_gram170
private theorem box12133_0_gram144_checked : box12133_0_gram144.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram143_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram144_run box12133_0_gram144_left_eq box12133_0_gram144_right_eq box12133_0_gram145_checked box12133_0_gram170_checked

private def box12133_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram143_right.bind (run row12133Orientation.signs 32 0x541040a550b451a450a4a073b0524081703154b8b598b498519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_0_gram177_run0 : Option (Grid 12) := box12133_0_gram177_run0Rows.map Grid.ofRows
private theorem box12133_0_gram177_run0_eq : (box12133_0_gram143_right.bind (run row12133Orientation.signs 32 0x541040a550b451a450a4a073b0524081703154b8b598b498519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381)) = box12133_0_gram177_run0 := by decide +kernel

private def box12133_0_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram177_run0.bind (run row12133Orientation.signs 7 0x541040a550b451a450a4a073b052))).map Grid.toRows)
private def box12133_0_gram177_run32 : Option (Grid 12) := box12133_0_gram177_run32Rows.map Grid.ofRows
private theorem box12133_0_gram177_run32_eq : (box12133_0_gram177_run0.bind (run row12133Orientation.signs 7 0x541040a550b451a450a4a073b052)) = box12133_0_gram177_run32 := by decide +kernel

private theorem box12133_0_gram177_run : box12133_0_gram143_right.bind (run row12133Orientation.signs 39 0x541040a550b451a450a4a073b0524081703154b8b598b498519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381) = box12133_0_gram177_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x541040a550b451a450a4a073b0524081703154b8b598b498519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381 box12133_0_gram177_run0_eq (box12133_0_gram177_run32_eq)

def box12133_0_gram177 : Tree 12 := .close 39 0x541040a550b451a450a4a073b0524081703154b8b598b498519881b470b49184b08474b371b34081b7319580b54084b954b8b498509881b4b1849084408184b9b498b1989041403184b9b4984381
private theorem box12133_0_gram177_checked : box12133_0_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram177_run (by decide +kernel)

def box12133_0_gram143 : Tree 12 := .split 0 0x0 4 8 (92857791537020) box12133_0_gram144 box12133_0_gram177
private theorem box12133_0_gram143_checked : box12133_0_gram143.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram143_run box12133_0_gram143_left_eq box12133_0_gram143_right_eq box12133_0_gram144_checked box12133_0_gram177_checked

private theorem box12133_0_gram178_run : box12133_0_gram142_right.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram142_right :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram142_right

private def box12133_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_right 0 0 4 8 (92857791537020) false).map Grid.toRows)
private def box12133_0_gram178_left : Option (Grid 12) := box12133_0_gram178_leftRows.map Grid.ofRows
private theorem box12133_0_gram178_left_eq : splitChild? row12133Orientation.signs box12133_0_gram142_right 0 0 4 8 (92857791537020) false = box12133_0_gram178_left := by decide +kernel

private def box12133_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram142_right 0 0 4 8 (92857791537020) true).map Grid.toRows)
private def box12133_0_gram178_right : Option (Grid 12) := box12133_0_gram178_rightRows.map Grid.ofRows
private theorem box12133_0_gram178_right_eq : splitChild? row12133Orientation.signs box12133_0_gram142_right 0 0 4 8 (92857791537020) true = box12133_0_gram178_right := by decide +kernel

private def box12133_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram178_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_0_gram179_run0 : Option (Grid 12) := box12133_0_gram179_run0Rows.map Grid.ofRows
private theorem box12133_0_gram179_run0_eq : (box12133_0_gram178_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_0_gram179_run0 := by decide +kernel

private theorem box12133_0_gram179_run : box12133_0_gram178_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_0_gram179_run0 :=
  box12133_0_gram179_run0_eq

private def box12133_0_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram179_run0 0 0 1 10 (156520458802562) false).map Grid.toRows)
private def box12133_0_gram179_left : Option (Grid 12) := box12133_0_gram179_leftRows.map Grid.ofRows
private theorem box12133_0_gram179_left_eq : splitChild? row12133Orientation.signs box12133_0_gram179_run0 0 0 1 10 (156520458802562) false = box12133_0_gram179_left := by decide +kernel

private def box12133_0_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram179_run0 0 0 1 10 (156520458802562) true).map Grid.toRows)
private def box12133_0_gram179_right : Option (Grid 12) := box12133_0_gram179_rightRows.map Grid.ofRows
private theorem box12133_0_gram179_right_eq : splitChild? row12133Orientation.signs box12133_0_gram179_run0 0 0 1 10 (156520458802562) true = box12133_0_gram179_right := by decide +kernel

private theorem box12133_0_gram180_run : box12133_0_gram179_left.bind (run row12133Orientation.signs 0 0x0) = box12133_0_gram179_left :=
  run_from_zero row12133Orientation.signs 0 box12133_0_gram179_left

private def box12133_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram179_left 0 0 1 8 (157739010438956) false).map Grid.toRows)
private def box12133_0_gram180_left : Option (Grid 12) := box12133_0_gram180_leftRows.map Grid.ofRows
private theorem box12133_0_gram180_left_eq : splitChild? row12133Orientation.signs box12133_0_gram179_left 0 0 1 8 (157739010438956) false = box12133_0_gram180_left := by decide +kernel

private def box12133_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram179_left 0 0 1 8 (157739010438956) true).map Grid.toRows)
private def box12133_0_gram180_right : Option (Grid 12) := box12133_0_gram180_rightRows.map Grid.ofRows
private theorem box12133_0_gram180_right_eq : splitChild? row12133Orientation.signs box12133_0_gram179_left 0 0 1 8 (157739010438956) true = box12133_0_gram180_right := by decide +kernel

private def box12133_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram180_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_0_gram181_run0 : Option (Grid 12) := box12133_0_gram181_run0Rows.map Grid.ofRows
private theorem box12133_0_gram181_run0_eq : (box12133_0_gram180_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_0_gram181_run0 := by decide +kernel

private theorem box12133_0_gram181_run : box12133_0_gram180_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_0_gram181_run0 :=
  box12133_0_gram181_run0_eq

private def box12133_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram181_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram181_left : Option (Grid 12) := box12133_0_gram181_leftRows.map Grid.ofRows
private theorem box12133_0_gram181_left_eq : splitChild? row12133Orientation.signs box12133_0_gram181_run0 0 0 4 8 (53233834805465) false = box12133_0_gram181_left := by decide +kernel

private def box12133_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram181_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram181_right : Option (Grid 12) := box12133_0_gram181_rightRows.map Grid.ofRows
private theorem box12133_0_gram181_right_eq : splitChild? row12133Orientation.signs box12133_0_gram181_run0 0 0 4 8 (53233834805465) true = box12133_0_gram181_right := by decide +kernel

private def box12133_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram181_left.bind (run row12133Orientation.signs 2 0x90319184))).map Grid.toRows)
private def box12133_0_gram182_run0 : Option (Grid 12) := box12133_0_gram182_run0Rows.map Grid.ofRows
private theorem box12133_0_gram182_run0_eq : (box12133_0_gram181_left.bind (run row12133Orientation.signs 2 0x90319184)) = box12133_0_gram182_run0 := by decide +kernel

private theorem box12133_0_gram182_run : box12133_0_gram181_left.bind (run row12133Orientation.signs 2 0x90319184) = box12133_0_gram182_run0 :=
  box12133_0_gram182_run0_eq

private def box12133_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram182_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram182_left : Option (Grid 12) := box12133_0_gram182_leftRows.map Grid.ofRows
private theorem box12133_0_gram182_left_eq : splitChild? row12133Orientation.signs box12133_0_gram182_run0 0 0 1 10 (132702028681120) false = box12133_0_gram182_left := by decide +kernel

private def box12133_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram182_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram182_right : Option (Grid 12) := box12133_0_gram182_rightRows.map Grid.ofRows
private theorem box12133_0_gram182_right_eq : splitChild? row12133Orientation.signs box12133_0_gram182_run0 0 0 1 10 (132702028681120) true = box12133_0_gram182_right := by decide +kernel

private def box12133_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram182_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_0_gram183_run0 : Option (Grid 12) := box12133_0_gram183_run0Rows.map Grid.ofRows
private theorem box12133_0_gram183_run0_eq : (box12133_0_gram182_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_0_gram183_run0 := by decide +kernel

private theorem box12133_0_gram183_run : box12133_0_gram182_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_0_gram183_run0 :=
  box12133_0_gram183_run0_eq

private def box12133_0_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram183_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram183_left : Option (Grid 12) := box12133_0_gram183_leftRows.map Grid.ofRows
private theorem box12133_0_gram183_left_eq : splitChild? row12133Orientation.signs box12133_0_gram183_run0 0 0 1 8 (134529856135711) false = box12133_0_gram183_left := by decide +kernel

private def box12133_0_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram183_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram183_right : Option (Grid 12) := box12133_0_gram183_rightRows.map Grid.ofRows
private theorem box12133_0_gram183_right_eq : splitChild? row12133Orientation.signs box12133_0_gram183_run0 0 0 1 8 (134529856135711) true = box12133_0_gram183_right := by decide +kernel

private def box12133_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram183_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031))).map Grid.toRows)
private def box12133_0_gram184_run0 : Option (Grid 12) := box12133_0_gram184_run0Rows.map Grid.ofRows
private theorem box12133_0_gram184_run0_eq : (box12133_0_gram183_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031)) = box12133_0_gram184_run0 := by decide +kernel

private theorem box12133_0_gram184_run : box12133_0_gram183_left.bind (run row12133Orientation.signs 9 0xb5805398b098509890849381908140818031) = box12133_0_gram184_run0 :=
  box12133_0_gram184_run0_eq

private def box12133_0_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram184_run0 0 0 4 8 (33421856439687) false).map Grid.toRows)
private def box12133_0_gram184_left : Option (Grid 12) := box12133_0_gram184_leftRows.map Grid.ofRows
private theorem box12133_0_gram184_left_eq : splitChild? row12133Orientation.signs box12133_0_gram184_run0 0 0 4 8 (33421856439687) false = box12133_0_gram184_left := by decide +kernel

private def box12133_0_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram184_run0 0 0 4 8 (33421856439687) true).map Grid.toRows)
private def box12133_0_gram184_right : Option (Grid 12) := box12133_0_gram184_rightRows.map Grid.ofRows
private theorem box12133_0_gram184_right_eq : splitChild? row12133Orientation.signs box12133_0_gram184_run0 0 0 4 8 (33421856439687) true = box12133_0_gram184_right := by decide +kernel

private def box12133_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram184_left.bind (run row12133Orientation.signs 14 0xb052b5815081b23151a9b398b198b09851a493849184908454834381))).map Grid.toRows)
private def box12133_0_gram185_run0 : Option (Grid 12) := box12133_0_gram185_run0Rows.map Grid.ofRows
private theorem box12133_0_gram185_run0_eq : (box12133_0_gram184_left.bind (run row12133Orientation.signs 14 0xb052b5815081b23151a9b398b198b09851a493849184908454834381)) = box12133_0_gram185_run0 := by decide +kernel

private theorem box12133_0_gram185_run : box12133_0_gram184_left.bind (run row12133Orientation.signs 14 0xb052b5815081b23151a9b398b198b09851a493849184908454834381) = box12133_0_gram185_run0 :=
  box12133_0_gram185_run0_eq

def box12133_0_gram185 : Tree 12 := .close 14 0xb052b5815081b23151a9b398b198b09851a493849184908454834381
private theorem box12133_0_gram185_checked : box12133_0_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram185_run (by decide +kernel)

private def box12133_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram184_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_0_gram186_run0 : Option (Grid 12) := box12133_0_gram186_run0Rows.map Grid.ofRows
private theorem box12133_0_gram186_run0_eq : (box12133_0_gram184_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_0_gram186_run0 := by decide +kernel

private theorem box12133_0_gram186_run : box12133_0_gram184_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_0_gram186_run0 :=
  box12133_0_gram186_run0_eq

def box12133_0_gram186 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_0_gram186_checked : box12133_0_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram186_run (by decide +kernel)

def box12133_0_gram184 : Tree 12 := .split 9 0xb5805398b098509890849381908140818031 4 8 (33421856439687) box12133_0_gram185 box12133_0_gram186
private theorem box12133_0_gram184_checked : box12133_0_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram183_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram184_run box12133_0_gram184_left_eq box12133_0_gram184_right_eq box12133_0_gram185_checked box12133_0_gram186_checked

private def box12133_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram183_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381))).map Grid.toRows)
private def box12133_0_gram187_run0 : Option (Grid 12) := box12133_0_gram187_run0Rows.map Grid.ofRows
private theorem box12133_0_gram187_run0_eq : (box12133_0_gram183_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381)) = box12133_0_gram187_run0 := by decide +kernel

private theorem box12133_0_gram187_run : box12133_0_gram183_right.bind (run row12133Orientation.signs 7 0x805151a951a45483539893814381) = box12133_0_gram187_run0 :=
  box12133_0_gram187_run0_eq

def box12133_0_gram187 : Tree 12 := .close 7 0x805151a951a45483539893814381
private theorem box12133_0_gram187_checked : box12133_0_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram183_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram187_run (by decide +kernel)

def box12133_0_gram183 : Tree 12 := .split 1 0xa941 1 8 (134529856135711) box12133_0_gram184 box12133_0_gram187
private theorem box12133_0_gram183_checked : box12133_0_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram182_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram183_run box12133_0_gram183_left_eq box12133_0_gram183_right_eq box12133_0_gram184_checked box12133_0_gram187_checked

private def box12133_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram182_right.bind (run row12133Orientation.signs 4 0x53989381a94191a4))).map Grid.toRows)
private def box12133_0_gram188_run0 : Option (Grid 12) := box12133_0_gram188_run0Rows.map Grid.ofRows
private theorem box12133_0_gram188_run0_eq : (box12133_0_gram182_right.bind (run row12133Orientation.signs 4 0x53989381a94191a4)) = box12133_0_gram188_run0 := by decide +kernel

private theorem box12133_0_gram188_run : box12133_0_gram182_right.bind (run row12133Orientation.signs 4 0x53989381a94191a4) = box12133_0_gram188_run0 :=
  box12133_0_gram188_run0_eq

private def box12133_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram188_run0 0 0 1 8 (134384192968900) false).map Grid.toRows)
private def box12133_0_gram188_left : Option (Grid 12) := box12133_0_gram188_leftRows.map Grid.ofRows
private theorem box12133_0_gram188_left_eq : splitChild? row12133Orientation.signs box12133_0_gram188_run0 0 0 1 8 (134384192968900) false = box12133_0_gram188_left := by decide +kernel

private def box12133_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram188_run0 0 0 1 8 (134384192968900) true).map Grid.toRows)
private def box12133_0_gram188_right : Option (Grid 12) := box12133_0_gram188_rightRows.map Grid.ofRows
private theorem box12133_0_gram188_right_eq : splitChild? row12133Orientation.signs box12133_0_gram188_run0 0 0 1 8 (134384192968900) true = box12133_0_gram188_right := by decide +kernel

private def box12133_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram188_left.bind (run row12133Orientation.signs 12 0x531053a951a95098a38551a45483a391938143819081a841))).map Grid.toRows)
private def box12133_0_gram189_run0 : Option (Grid 12) := box12133_0_gram189_run0Rows.map Grid.ofRows
private theorem box12133_0_gram189_run0_eq : (box12133_0_gram188_left.bind (run row12133Orientation.signs 12 0x531053a951a95098a38551a45483a391938143819081a841)) = box12133_0_gram189_run0 := by decide +kernel

private theorem box12133_0_gram189_run : box12133_0_gram188_left.bind (run row12133Orientation.signs 12 0x531053a951a95098a38551a45483a391938143819081a841) = box12133_0_gram189_run0 :=
  box12133_0_gram189_run0_eq

def box12133_0_gram189 : Tree 12 := .close 12 0x531053a951a95098a38551a45483a391938143819081a841
private theorem box12133_0_gram189_checked : box12133_0_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram188_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram189_run (by decide +kernel)

private def box12133_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram188_right.bind (run row12133Orientation.signs 5 0x51a951a4548351834381))).map Grid.toRows)
private def box12133_0_gram190_run0 : Option (Grid 12) := box12133_0_gram190_run0Rows.map Grid.ofRows
private theorem box12133_0_gram190_run0_eq : (box12133_0_gram188_right.bind (run row12133Orientation.signs 5 0x51a951a4548351834381)) = box12133_0_gram190_run0 := by decide +kernel

private theorem box12133_0_gram190_run : box12133_0_gram188_right.bind (run row12133Orientation.signs 5 0x51a951a4548351834381) = box12133_0_gram190_run0 :=
  box12133_0_gram190_run0_eq

def box12133_0_gram190 : Tree 12 := .close 5 0x51a951a4548351834381
private theorem box12133_0_gram190_checked : box12133_0_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram188_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram190_run (by decide +kernel)

def box12133_0_gram188 : Tree 12 := .split 4 0x53989381a94191a4 1 8 (134384192968900) box12133_0_gram189 box12133_0_gram190
private theorem box12133_0_gram188_checked : box12133_0_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram182_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram188_run box12133_0_gram188_left_eq box12133_0_gram188_right_eq box12133_0_gram189_checked box12133_0_gram190_checked

def box12133_0_gram182 : Tree 12 := .split 2 0x90319184 1 10 (132702028681120) box12133_0_gram183 box12133_0_gram188
private theorem box12133_0_gram182_checked : box12133_0_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram182_run box12133_0_gram182_left_eq box12133_0_gram182_right_eq box12133_0_gram183_checked box12133_0_gram188_checked

private def box12133_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram181_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081))).map Grid.toRows)
private def box12133_0_gram191_run0 : Option (Grid 12) := box12133_0_gram191_run0Rows.map Grid.ofRows
private theorem box12133_0_gram191_run0_eq : (box12133_0_gram181_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081)) = box12133_0_gram191_run0 := by decide +kernel

private theorem box12133_0_gram191_run : box12133_0_gram181_right.bind (run row12133Orientation.signs 5 0xb580b184b084b4984081) = box12133_0_gram191_run0 :=
  box12133_0_gram191_run0_eq

private def box12133_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram191_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram191_left : Option (Grid 12) := box12133_0_gram191_leftRows.map Grid.ofRows
private theorem box12133_0_gram191_left_eq : splitChild? row12133Orientation.signs box12133_0_gram191_run0 0 0 1 10 (132702028681120) false = box12133_0_gram191_left := by decide +kernel

private def box12133_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram191_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram191_right : Option (Grid 12) := box12133_0_gram191_rightRows.map Grid.ofRows
private theorem box12133_0_gram191_right_eq : splitChild? row12133Orientation.signs box12133_0_gram191_run0 0 0 1 10 (132702028681120) true = box12133_0_gram191_right := by decide +kernel

private def box12133_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram191_left.bind (run row12133Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12133_0_gram192_run0 : Option (Grid 12) := box12133_0_gram192_run0Rows.map Grid.ofRows
private theorem box12133_0_gram192_run0_eq : (box12133_0_gram191_left.bind (run row12133Orientation.signs 1 0xb1a4)) = box12133_0_gram192_run0 := by decide +kernel

private theorem box12133_0_gram192_run : box12133_0_gram191_left.bind (run row12133Orientation.signs 1 0xb1a4) = box12133_0_gram192_run0 :=
  box12133_0_gram192_run0_eq

private def box12133_0_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram192_run0 0 0 1 8 (134529856135711) false).map Grid.toRows)
private def box12133_0_gram192_left : Option (Grid 12) := box12133_0_gram192_leftRows.map Grid.ofRows
private theorem box12133_0_gram192_left_eq : splitChild? row12133Orientation.signs box12133_0_gram192_run0 0 0 1 8 (134529856135711) false = box12133_0_gram192_left := by decide +kernel

private def box12133_0_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram192_run0 0 0 1 8 (134529856135711) true).map Grid.toRows)
private def box12133_0_gram192_right : Option (Grid 12) := box12133_0_gram192_rightRows.map Grid.ofRows
private theorem box12133_0_gram192_right_eq : splitChild? row12133Orientation.signs box12133_0_gram192_run0 0 0 1 8 (134529856135711) true = box12133_0_gram192_right := by decide +kernel

private def box12133_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram192_left.bind (run row12133Orientation.signs 23 0xa951a94151a991b851b8b19891a5b1a451a454b851b8ba85b1a4a941b580b198ba85ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_0_gram193_run0 : Option (Grid 12) := box12133_0_gram193_run0Rows.map Grid.ofRows
private theorem box12133_0_gram193_run0_eq : (box12133_0_gram192_left.bind (run row12133Orientation.signs 23 0xa951a94151a991b851b8b19891a5b1a451a454b851b8ba85b1a4a941b580b198ba85ba849184b0844081a8418031)) = box12133_0_gram193_run0 := by decide +kernel

private theorem box12133_0_gram193_run : box12133_0_gram192_left.bind (run row12133Orientation.signs 23 0xa951a94151a991b851b8b19891a5b1a451a454b851b8ba85b1a4a941b580b198ba85ba849184b0844081a8418031) = box12133_0_gram193_run0 :=
  box12133_0_gram193_run0_eq

def box12133_0_gram193 : Tree 12 := .close 23 0xa951a94151a991b851b8b19891a5b1a451a454b851b8ba85b1a4a941b580b198ba85ba849184b0844081a8418031
private theorem box12133_0_gram193_checked : box12133_0_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram192_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram193_run (by decide +kernel)

private def box12133_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram192_right.bind (run row12133Orientation.signs 10 0xba85a8b1b581ba41b1a4b198ba859184ba81a841))).map Grid.toRows)
private def box12133_0_gram194_run0 : Option (Grid 12) := box12133_0_gram194_run0Rows.map Grid.ofRows
private theorem box12133_0_gram194_run0_eq : (box12133_0_gram192_right.bind (run row12133Orientation.signs 10 0xba85a8b1b581ba41b1a4b198ba859184ba81a841)) = box12133_0_gram194_run0 := by decide +kernel

private theorem box12133_0_gram194_run : box12133_0_gram192_right.bind (run row12133Orientation.signs 10 0xba85a8b1b581ba41b1a4b198ba859184ba81a841) = box12133_0_gram194_run0 :=
  box12133_0_gram194_run0_eq

def box12133_0_gram194 : Tree 12 := .close 10 0xba85a8b1b581ba41b1a4b198ba859184ba81a841
private theorem box12133_0_gram194_checked : box12133_0_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram192_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram194_run (by decide +kernel)

def box12133_0_gram192 : Tree 12 := .split 1 0xb1a4 1 8 (134529856135711) box12133_0_gram193 box12133_0_gram194
private theorem box12133_0_gram192_checked : box12133_0_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram191_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram192_run box12133_0_gram192_left_eq box12133_0_gram192_right_eq box12133_0_gram193_checked box12133_0_gram194_checked

private def box12133_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram191_right.bind (run row12133Orientation.signs 12 0x51a451ba54b8ba85b581ba4151b8b1a4ba8551a4ba84a841))).map Grid.toRows)
private def box12133_0_gram195_run0 : Option (Grid 12) := box12133_0_gram195_run0Rows.map Grid.ofRows
private theorem box12133_0_gram195_run0_eq : (box12133_0_gram191_right.bind (run row12133Orientation.signs 12 0x51a451ba54b8ba85b581ba4151b8b1a4ba8551a4ba84a841)) = box12133_0_gram195_run0 := by decide +kernel

private theorem box12133_0_gram195_run : box12133_0_gram191_right.bind (run row12133Orientation.signs 12 0x51a451ba54b8ba85b581ba4151b8b1a4ba8551a4ba84a841) = box12133_0_gram195_run0 :=
  box12133_0_gram195_run0_eq

def box12133_0_gram195 : Tree 12 := .close 12 0x51a451ba54b8ba85b581ba4151b8b1a4ba8551a4ba84a841
private theorem box12133_0_gram195_checked : box12133_0_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram195_run (by decide +kernel)

def box12133_0_gram191 : Tree 12 := .split 5 0xb580b184b084b4984081 1 10 (132702028681120) box12133_0_gram192 box12133_0_gram195
private theorem box12133_0_gram191_checked : box12133_0_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram181_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram191_run box12133_0_gram191_left_eq box12133_0_gram191_right_eq box12133_0_gram192_checked box12133_0_gram195_checked

def box12133_0_gram181 : Tree 12 := .split 1 0x8031 4 8 (53233834805465) box12133_0_gram182 box12133_0_gram191
private theorem box12133_0_gram181_checked : box12133_0_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram180_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram181_run box12133_0_gram181_left_eq box12133_0_gram181_right_eq box12133_0_gram182_checked box12133_0_gram191_checked

private def box12133_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram180_right.bind (run row12133Orientation.signs 3 0xa94184318031))).map Grid.toRows)
private def box12133_0_gram196_run0 : Option (Grid 12) := box12133_0_gram196_run0Rows.map Grid.ofRows
private theorem box12133_0_gram196_run0_eq : (box12133_0_gram180_right.bind (run row12133Orientation.signs 3 0xa94184318031)) = box12133_0_gram196_run0 := by decide +kernel

private theorem box12133_0_gram196_run : box12133_0_gram180_right.bind (run row12133Orientation.signs 3 0xa94184318031) = box12133_0_gram196_run0 :=
  box12133_0_gram196_run0_eq

private def box12133_0_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram196_run0 0 0 4 8 (58192222200754) false).map Grid.toRows)
private def box12133_0_gram196_left : Option (Grid 12) := box12133_0_gram196_leftRows.map Grid.ofRows
private theorem box12133_0_gram196_left_eq : splitChild? row12133Orientation.signs box12133_0_gram196_run0 0 0 4 8 (58192222200754) false = box12133_0_gram196_left := by decide +kernel

private def box12133_0_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram196_run0 0 0 4 8 (58192222200754) true).map Grid.toRows)
private def box12133_0_gram196_right : Option (Grid 12) := box12133_0_gram196_rightRows.map Grid.ofRows
private theorem box12133_0_gram196_right_eq : splitChild? row12133Orientation.signs box12133_0_gram196_run0 0 0 4 8 (58192222200754) true = box12133_0_gram196_right := by decide +kernel

private def box12133_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram196_left.bind (run row12133Orientation.signs 18 0xa154548343b154a153a951a95398b1985198a194a3919381a941b498a194918481434381))).map Grid.toRows)
private def box12133_0_gram197_run0 : Option (Grid 12) := box12133_0_gram197_run0Rows.map Grid.ofRows
private theorem box12133_0_gram197_run0_eq : (box12133_0_gram196_left.bind (run row12133Orientation.signs 18 0xa154548343b154a153a951a95398b1985198a194a3919381a941b498a194918481434381)) = box12133_0_gram197_run0 := by decide +kernel

private theorem box12133_0_gram197_run : box12133_0_gram196_left.bind (run row12133Orientation.signs 18 0xa154548343b154a153a951a95398b1985198a194a3919381a941b498a194918481434381) = box12133_0_gram197_run0 :=
  box12133_0_gram197_run0_eq

def box12133_0_gram197 : Tree 12 := .close 18 0xa154548343b154a153a951a95398b1985198a194a3919381a941b498a194918481434381
private theorem box12133_0_gram197_checked : box12133_0_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram197_run (by decide +kernel)

private def box12133_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram196_right.bind (run row12133Orientation.signs 13 0xb580b084403143b1b38443b1ba84b384b184b498b19891844381))).map Grid.toRows)
private def box12133_0_gram198_run0 : Option (Grid 12) := box12133_0_gram198_run0Rows.map Grid.ofRows
private theorem box12133_0_gram198_run0_eq : (box12133_0_gram196_right.bind (run row12133Orientation.signs 13 0xb580b084403143b1b38443b1ba84b384b184b498b19891844381)) = box12133_0_gram198_run0 := by decide +kernel

private theorem box12133_0_gram198_run : box12133_0_gram196_right.bind (run row12133Orientation.signs 13 0xb580b084403143b1b38443b1ba84b384b184b498b19891844381) = box12133_0_gram198_run0 :=
  box12133_0_gram198_run0_eq

private def box12133_0_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram198_run0 0 0 1 10 (132702028681120) false).map Grid.toRows)
private def box12133_0_gram198_left : Option (Grid 12) := box12133_0_gram198_leftRows.map Grid.ofRows
private theorem box12133_0_gram198_left_eq : splitChild? row12133Orientation.signs box12133_0_gram198_run0 0 0 1 10 (132702028681120) false = box12133_0_gram198_left := by decide +kernel

private def box12133_0_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram198_run0 0 0 1 10 (132702028681120) true).map Grid.toRows)
private def box12133_0_gram198_right : Option (Grid 12) := box12133_0_gram198_rightRows.map Grid.ofRows
private theorem box12133_0_gram198_right_eq : splitChild? row12133Orientation.signs box12133_0_gram198_run0 0 0 1 10 (132702028681120) true = box12133_0_gram198_right := by decide +kernel

private def box12133_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram198_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_0_gram199_run0 : Option (Grid 12) := box12133_0_gram199_run0Rows.map Grid.ofRows
private theorem box12133_0_gram199_run0_eq : (box12133_0_gram198_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_0_gram199_run0 := by decide +kernel

private theorem box12133_0_gram199_run : box12133_0_gram198_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_0_gram199_run0 :=
  box12133_0_gram199_run0_eq

private def box12133_0_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram199_run0 0 0 1 8 (180948164742201) false).map Grid.toRows)
private def box12133_0_gram199_left : Option (Grid 12) := box12133_0_gram199_leftRows.map Grid.ofRows
private theorem box12133_0_gram199_left_eq : splitChild? row12133Orientation.signs box12133_0_gram199_run0 0 0 1 8 (180948164742201) false = box12133_0_gram199_left := by decide +kernel

private def box12133_0_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram199_run0 0 0 1 8 (180948164742201) true).map Grid.toRows)
private def box12133_0_gram199_right : Option (Grid 12) := box12133_0_gram199_rightRows.map Grid.ofRows
private theorem box12133_0_gram199_right_eq : splitChild? row12133Orientation.signs box12133_0_gram199_run0 0 0 1 8 (180948164742201) true = box12133_0_gram199_right := by decide +kernel

private def box12133_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram199_left.bind (run row12133Orientation.signs 12 0xb19891a5a1b481b4b1a451835398b198ba8593844381a841))).map Grid.toRows)
private def box12133_0_gram200_run0 : Option (Grid 12) := box12133_0_gram200_run0Rows.map Grid.ofRows
private theorem box12133_0_gram200_run0_eq : (box12133_0_gram199_left.bind (run row12133Orientation.signs 12 0xb19891a5a1b481b4b1a451835398b198ba8593844381a841)) = box12133_0_gram200_run0 := by decide +kernel

private theorem box12133_0_gram200_run : box12133_0_gram199_left.bind (run row12133Orientation.signs 12 0xb19891a5a1b481b4b1a451835398b198ba8593844381a841) = box12133_0_gram200_run0 :=
  box12133_0_gram200_run0_eq

def box12133_0_gram200 : Tree 12 := .close 12 0xb19891a5a1b481b4b1a451835398b198ba8593844381a841
private theorem box12133_0_gram200_checked : box12133_0_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram199_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram200_run (by decide +kernel)

private def box12133_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram199_right.bind (run row12133Orientation.signs 6 0x8194915454a151a951989184))).map Grid.toRows)
private def box12133_0_gram201_run0 : Option (Grid 12) := box12133_0_gram201_run0Rows.map Grid.ofRows
private theorem box12133_0_gram201_run0_eq : (box12133_0_gram199_right.bind (run row12133Orientation.signs 6 0x8194915454a151a951989184)) = box12133_0_gram201_run0 := by decide +kernel

private theorem box12133_0_gram201_run : box12133_0_gram199_right.bind (run row12133Orientation.signs 6 0x8194915454a151a951989184) = box12133_0_gram201_run0 :=
  box12133_0_gram201_run0_eq

def box12133_0_gram201 : Tree 12 := .close 6 0x8194915454a151a951989184
private theorem box12133_0_gram201_checked : box12133_0_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram199_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram201_run (by decide +kernel)

def box12133_0_gram199 : Tree 12 := .split 1 0xa941 1 8 (180948164742201) box12133_0_gram200 box12133_0_gram201
private theorem box12133_0_gram199_checked : box12133_0_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram199_run box12133_0_gram199_left_eq box12133_0_gram199_right_eq box12133_0_gram200_checked box12133_0_gram201_checked

private def box12133_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram198_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941))).map Grid.toRows)
private def box12133_0_gram202_run0 : Option (Grid 12) := box12133_0_gram202_run0Rows.map Grid.ofRows
private theorem box12133_0_gram202_run0_eq : (box12133_0_gram198_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941)) = box12133_0_gram202_run0 := by decide +kernel

private theorem box12133_0_gram202_run : box12133_0_gram198_right.bind (run row12133Orientation.signs 7 0x915454a151a9519891a451a4a941) = box12133_0_gram202_run0 :=
  box12133_0_gram202_run0_eq

def box12133_0_gram202 : Tree 12 := .close 7 0x915454a151a9519891a451a4a941
private theorem box12133_0_gram202_checked : box12133_0_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram202_run (by decide +kernel)

def box12133_0_gram198 : Tree 12 := .split 13 0xb580b084403143b1b38443b1ba84b384b184b498b19891844381 1 10 (132702028681120) box12133_0_gram199 box12133_0_gram202
private theorem box12133_0_gram198_checked : box12133_0_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram196_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram198_run box12133_0_gram198_left_eq box12133_0_gram198_right_eq box12133_0_gram199_checked box12133_0_gram202_checked

def box12133_0_gram196 : Tree 12 := .split 3 0xa94184318031 4 8 (58192222200754) box12133_0_gram197 box12133_0_gram198
private theorem box12133_0_gram196_checked : box12133_0_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram180_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram196_run box12133_0_gram196_left_eq box12133_0_gram196_right_eq box12133_0_gram197_checked box12133_0_gram198_checked

def box12133_0_gram180 : Tree 12 := .split 0 0x0 1 8 (157739010438956) box12133_0_gram181 box12133_0_gram196
private theorem box12133_0_gram180_checked : box12133_0_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram179_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram180_run box12133_0_gram180_left_eq box12133_0_gram180_right_eq box12133_0_gram181_checked box12133_0_gram196_checked

private def box12133_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram179_right.bind (run row12133Orientation.signs 3 0x91a451a4a941))).map Grid.toRows)
private def box12133_0_gram203_run0 : Option (Grid 12) := box12133_0_gram203_run0Rows.map Grid.ofRows
private theorem box12133_0_gram203_run0_eq : (box12133_0_gram179_right.bind (run row12133Orientation.signs 3 0x91a451a4a941)) = box12133_0_gram203_run0 := by decide +kernel

private theorem box12133_0_gram203_run : box12133_0_gram179_right.bind (run row12133Orientation.signs 3 0x91a451a4a941) = box12133_0_gram203_run0 :=
  box12133_0_gram203_run0_eq

private def box12133_0_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram203_run0 0 0 4 8 (53233834805465) false).map Grid.toRows)
private def box12133_0_gram203_left : Option (Grid 12) := box12133_0_gram203_leftRows.map Grid.ofRows
private theorem box12133_0_gram203_left_eq : splitChild? row12133Orientation.signs box12133_0_gram203_run0 0 0 4 8 (53233834805465) false = box12133_0_gram203_left := by decide +kernel

private def box12133_0_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram203_run0 0 0 4 8 (53233834805465) true).map Grid.toRows)
private def box12133_0_gram203_right : Option (Grid 12) := box12133_0_gram203_rightRows.map Grid.ofRows
private theorem box12133_0_gram203_right_eq : splitChild? row12133Orientation.signs box12133_0_gram203_run0 0 0 4 8 (53233834805465) true = box12133_0_gram203_right := by decide +kernel

private def box12133_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram203_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184))).map Grid.toRows)
private def box12133_0_gram204_run0 : Option (Grid 12) := box12133_0_gram204_run0Rows.map Grid.ofRows
private theorem box12133_0_gram204_run0_eq : (box12133_0_gram203_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184)) = box12133_0_gram204_run0 := by decide +kernel

private theorem box12133_0_gram204_run : box12133_0_gram203_left.bind (run row12133Orientation.signs 6 0x519454a154915198a1949184) = box12133_0_gram204_run0 :=
  box12133_0_gram204_run0_eq

def box12133_0_gram204 : Tree 12 := .close 6 0x519454a154915198a1949184
private theorem box12133_0_gram204_checked : box12133_0_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram203_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram204_run (by decide +kernel)

private def box12133_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram203_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498))).map Grid.toRows)
private def box12133_0_gram205_run0 : Option (Grid 12) := box12133_0_gram205_run0Rows.map Grid.ofRows
private theorem box12133_0_gram205_run0_eq : (box12133_0_gram203_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498)) = box12133_0_gram205_run0 := by decide +kernel

private theorem box12133_0_gram205_run : box12133_0_gram203_right.bind (run row12133Orientation.signs 4 0x91a4b194a941b498) = box12133_0_gram205_run0 :=
  box12133_0_gram205_run0_eq

private def box12133_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram205_run0 0 0 1 8 (149731930945154) false).map Grid.toRows)
private def box12133_0_gram205_left : Option (Grid 12) := box12133_0_gram205_leftRows.map Grid.ofRows
private theorem box12133_0_gram205_left_eq : splitChild? row12133Orientation.signs box12133_0_gram205_run0 0 0 1 8 (149731930945154) false = box12133_0_gram205_left := by decide +kernel

private def box12133_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_0_gram205_run0 0 0 1 8 (149731930945154) true).map Grid.toRows)
private def box12133_0_gram205_right : Option (Grid 12) := box12133_0_gram205_rightRows.map Grid.ofRows
private theorem box12133_0_gram205_right_eq : splitChild? row12133Orientation.signs box12133_0_gram205_run0 0 0 1 8 (149731930945154) true = box12133_0_gram205_right := by decide +kernel

private def box12133_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram205_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198))).map Grid.toRows)
private def box12133_0_gram206_run0 : Option (Grid 12) := box12133_0_gram206_run0Rows.map Grid.ofRows
private theorem box12133_0_gram206_run0_eq : (box12133_0_gram205_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198)) = box12133_0_gram206_run0 := by decide +kernel

private theorem box12133_0_gram206_run : box12133_0_gram205_left.bind (run row12133Orientation.signs 5 0x51a454b85198b581b198) = box12133_0_gram206_run0 :=
  box12133_0_gram206_run0_eq

def box12133_0_gram206 : Tree 12 := .close 5 0x51a454b85198b581b198
private theorem box12133_0_gram206_checked : box12133_0_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram205_left = true :=
  Tree.checkToFrom_close_eq box12133_0_gram206_run (by decide +kernel)

private def box12133_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram205_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581))).map Grid.toRows)
private def box12133_0_gram207_run0 : Option (Grid 12) := box12133_0_gram207_run0Rows.map Grid.ofRows
private theorem box12133_0_gram207_run0_eq : (box12133_0_gram205_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581)) = box12133_0_gram207_run0 := by decide +kernel

private theorem box12133_0_gram207_run : box12133_0_gram205_right.bind (run row12133Orientation.signs 7 0xa15454a154b85198a1949184b581) = box12133_0_gram207_run0 :=
  box12133_0_gram207_run0_eq

def box12133_0_gram207 : Tree 12 := .close 7 0xa15454a154b85198a1949184b581
private theorem box12133_0_gram207_checked : box12133_0_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram207_run (by decide +kernel)

def box12133_0_gram205 : Tree 12 := .split 4 0x91a4b194a941b498 1 8 (149731930945154) box12133_0_gram206 box12133_0_gram207
private theorem box12133_0_gram205_checked : box12133_0_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram203_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram205_run box12133_0_gram205_left_eq box12133_0_gram205_right_eq box12133_0_gram206_checked box12133_0_gram207_checked

def box12133_0_gram203 : Tree 12 := .split 3 0x91a451a4a941 4 8 (53233834805465) box12133_0_gram204 box12133_0_gram205
private theorem box12133_0_gram203_checked : box12133_0_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram179_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram203_run box12133_0_gram203_left_eq box12133_0_gram203_right_eq box12133_0_gram204_checked box12133_0_gram205_checked

def box12133_0_gram179 : Tree 12 := .split 1 0x9184 1 10 (156520458802562) box12133_0_gram180 box12133_0_gram203
private theorem box12133_0_gram179_checked : box12133_0_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram178_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram179_run box12133_0_gram179_left_eq box12133_0_gram179_right_eq box12133_0_gram180_checked box12133_0_gram203_checked

private def box12133_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram178_right.bind (run row12133Orientation.signs 32 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b954b8b498539864a742b6b59374b1b7a653b4b3849384b18443b1ba41b58084b964b954b8b498b194ba84b384b1849184b084438184b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_0_gram208_run0 : Option (Grid 12) := box12133_0_gram208_run0Rows.map Grid.ofRows
private theorem box12133_0_gram208_run0_eq : (box12133_0_gram178_right.bind (run row12133Orientation.signs 32 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b954b8b498539864a742b6b59374b1b7a653b4b3849384b18443b1ba41b58084b964b954b8b498b194ba84b384b1849184b084438184b9b49884b9b49884b9b498)) = box12133_0_gram208_run0 := by decide +kernel

private def box12133_0_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_0_gram208_run0.bind (run row12133Orientation.signs 18 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b9))).map Grid.toRows)
private def box12133_0_gram208_run32 : Option (Grid 12) := box12133_0_gram208_run32Rows.map Grid.ofRows
private theorem box12133_0_gram208_run32_eq : (box12133_0_gram208_run0.bind (run row12133Orientation.signs 18 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b9)) = box12133_0_gram208_run32 := by decide +kernel

private theorem box12133_0_gram208_run : box12133_0_gram178_right.bind (run row12133Orientation.signs 50 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b954b8b498539864a742b6b59374b1b7a653b4b3849384b18443b1ba41b58084b964b954b8b498b194ba84b384b1849184b084438184b9b49884b9b49884b9b498) = box12133_0_gram208_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b954b8b498539864a742b6b59374b1b7a653b4b3849384b18443b1ba41b58084b964b954b8b498b194ba84b384b1849184b084438184b9b49884b9b49884b9b498 box12133_0_gram208_run0_eq (box12133_0_gram208_run32_eq)

def box12133_0_gram208 : Tree 12 := .close 50 0xb43243b14251325154b8b498539842b651a4b3849384b184a1545183b24343b184b964b954b8b498539864a742b6b59374b1b7a653b4b3849384b18443b1ba41b58084b964b954b8b498b194ba84b384b1849184b084438184b9b49884b9b49884b9b498
private theorem box12133_0_gram208_checked : box12133_0_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram178_right = true :=
  Tree.checkToFrom_close_eq box12133_0_gram208_run (by decide +kernel)

def box12133_0_gram178 : Tree 12 := .split 0 0x0 4 8 (92857791537020) box12133_0_gram179 box12133_0_gram208
private theorem box12133_0_gram178_checked : box12133_0_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram142_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram178_run box12133_0_gram178_left_eq box12133_0_gram178_right_eq box12133_0_gram179_checked box12133_0_gram208_checked

def box12133_0_gram142 : Tree 12 := .split 3 0x91a451a4a041 1 8 (111320701832466) box12133_0_gram143 box12133_0_gram178
theorem box12133_0_gram142_checked : box12133_0_gram142.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram142_run box12133_0_gram142_left_eq box12133_0_gram142_right_eq box12133_0_gram143_checked box12133_0_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
