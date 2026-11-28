module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram53_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_11_gram111_run0 : Option (Grid 12) := box27679_11_gram111_run0Rows.map Grid.ofRows
private theorem box27679_11_gram111_run0_eq : (box27679_11_gram53_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_11_gram111_run0 := by decide +kernel

private theorem box27679_11_gram111_run : box27679_11_gram53_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_11_gram111_run0 :=
  box27679_11_gram111_run0_eq

private def box27679_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram111_run0 0 0 1 7 (-129261377868177) false).map Grid.toRows)
private def box27679_11_gram111_left : Option (Grid 12) := box27679_11_gram111_leftRows.map Grid.ofRows
private theorem box27679_11_gram111_left_eq : splitChild? row27679Orientation.signs box27679_11_gram111_run0 0 0 1 7 (-129261377868177) false = box27679_11_gram111_left := by decide +kernel

private def box27679_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram111_run0 0 0 1 7 (-129261377868177) true).map Grid.toRows)
private def box27679_11_gram111_right : Option (Grid 12) := box27679_11_gram111_rightRows.map Grid.ofRows
private theorem box27679_11_gram111_right_eq : splitChild? row27679Orientation.signs box27679_11_gram111_run0 0 0 1 7 (-129261377868177) true = box27679_11_gram111_right := by decide +kernel

private def box27679_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram111_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_11_gram112_run0 : Option (Grid 12) := box27679_11_gram112_run0Rows.map Grid.ofRows
private theorem box27679_11_gram112_run0_eq : (box27679_11_gram111_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_11_gram112_run0 := by decide +kernel

private theorem box27679_11_gram112_run : box27679_11_gram111_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_11_gram112_run0 :=
  box27679_11_gram112_run0_eq

def box27679_11_gram112 : Tree 12 := .close 1 0x7341
private theorem box27679_11_gram112_checked : box27679_11_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram112_run (by decide +kernel)

private theorem box27679_11_gram113_run : box27679_11_gram111_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram111_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram111_right

private def box27679_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram111_right 0 0 1 7 (-113697994752890) false).map Grid.toRows)
private def box27679_11_gram113_left : Option (Grid 12) := box27679_11_gram113_leftRows.map Grid.ofRows
private theorem box27679_11_gram113_left_eq : splitChild? row27679Orientation.signs box27679_11_gram111_right 0 0 1 7 (-113697994752890) false = box27679_11_gram113_left := by decide +kernel

private def box27679_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram111_right 0 0 1 7 (-113697994752890) true).map Grid.toRows)
private def box27679_11_gram113_right : Option (Grid 12) := box27679_11_gram113_rightRows.map Grid.ofRows
private theorem box27679_11_gram113_right_eq : splitChild? row27679Orientation.signs box27679_11_gram111_right 0 0 1 7 (-113697994752890) true = box27679_11_gram113_right := by decide +kernel

private def box27679_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram113_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_11_gram114_run0 : Option (Grid 12) := box27679_11_gram114_run0Rows.map Grid.ofRows
private theorem box27679_11_gram114_run0_eq : (box27679_11_gram113_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_11_gram114_run0 := by decide +kernel

private theorem box27679_11_gram114_run : box27679_11_gram113_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_11_gram114_run0 :=
  box27679_11_gram114_run0_eq

def box27679_11_gram114 : Tree 12 := .close 1 0x4173
private theorem box27679_11_gram114_checked : box27679_11_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram113_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram114_run (by decide +kernel)

private def box27679_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram113_right.bind (run row27679Orientation.signs 4 0x7031b78354717341))).map Grid.toRows)
private def box27679_11_gram115_run0 : Option (Grid 12) := box27679_11_gram115_run0Rows.map Grid.ofRows
private theorem box27679_11_gram115_run0_eq : (box27679_11_gram113_right.bind (run row27679Orientation.signs 4 0x7031b78354717341)) = box27679_11_gram115_run0 := by decide +kernel

private theorem box27679_11_gram115_run : box27679_11_gram113_right.bind (run row27679Orientation.signs 4 0x7031b78354717341) = box27679_11_gram115_run0 :=
  box27679_11_gram115_run0_eq

private def box27679_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram115_run0 0 0 3 4 (174431569246509) false).map Grid.toRows)
private def box27679_11_gram115_left : Option (Grid 12) := box27679_11_gram115_leftRows.map Grid.ofRows
private theorem box27679_11_gram115_left_eq : splitChild? row27679Orientation.signs box27679_11_gram115_run0 0 0 3 4 (174431569246509) false = box27679_11_gram115_left := by decide +kernel

private def box27679_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram115_run0 0 0 3 4 (174431569246509) true).map Grid.toRows)
private def box27679_11_gram115_right : Option (Grid 12) := box27679_11_gram115_rightRows.map Grid.ofRows
private theorem box27679_11_gram115_right_eq : splitChild? row27679Orientation.signs box27679_11_gram115_run0 0 0 3 4 (174431569246509) true = box27679_11_gram115_right := by decide +kernel

private def box27679_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram115_left.bind (run row27679Orientation.signs 22 0xb084b790b490b084b490b084b490b084b490854197409140b084b19381938473984391439043804370434031))).map Grid.toRows)
private def box27679_11_gram116_run0 : Option (Grid 12) := box27679_11_gram116_run0Rows.map Grid.ofRows
private theorem box27679_11_gram116_run0_eq : (box27679_11_gram115_left.bind (run row27679Orientation.signs 22 0xb084b790b490b084b490b084b490b084b490854197409140b084b19381938473984391439043804370434031)) = box27679_11_gram116_run0 := by decide +kernel

private theorem box27679_11_gram116_run : box27679_11_gram115_left.bind (run row27679Orientation.signs 22 0xb084b790b490b084b490b084b490b084b490854197409140b084b19381938473984391439043804370434031) = box27679_11_gram116_run0 :=
  box27679_11_gram116_run0_eq

private def box27679_11_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram116_run0 0 0 1 7 (-105916303195247) false).map Grid.toRows)
private def box27679_11_gram116_left : Option (Grid 12) := box27679_11_gram116_leftRows.map Grid.ofRows
private theorem box27679_11_gram116_left_eq : splitChild? row27679Orientation.signs box27679_11_gram116_run0 0 0 1 7 (-105916303195247) false = box27679_11_gram116_left := by decide +kernel

private def box27679_11_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram116_run0 0 0 1 7 (-105916303195247) true).map Grid.toRows)
private def box27679_11_gram116_right : Option (Grid 12) := box27679_11_gram116_rightRows.map Grid.ofRows
private theorem box27679_11_gram116_right_eq : splitChild? row27679Orientation.signs box27679_11_gram116_run0 0 0 1 7 (-105916303195247) true = box27679_11_gram116_right := by decide +kernel

private def box27679_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram116_left.bind (run row27679Orientation.signs 32 0x32766375327576535372763275bab5a7639775965296b5849273527376537632957185715471b790b4903270974075ba6397b584b0847632857154717031b790b4903270974075bab584b084b7938473974354717341973175317031))).map Grid.toRows)
private def box27679_11_gram117_run0 : Option (Grid 12) := box27679_11_gram117_run0Rows.map Grid.ofRows
private theorem box27679_11_gram117_run0_eq : (box27679_11_gram116_left.bind (run row27679Orientation.signs 32 0x32766375327576535372763275bab5a7639775965296b5849273527376537632957185715471b790b4903270974075ba6397b584b0847632857154717031b790b4903270974075bab584b084b7938473974354717341973175317031)) = box27679_11_gram117_run0 := by decide +kernel

private def box27679_11_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram117_run0.bind (run row27679Orientation.signs 14 0x32766375327576535372763275bab5a7639775965296b58492735273))).map Grid.toRows)
private def box27679_11_gram117_run32 : Option (Grid 12) := box27679_11_gram117_run32Rows.map Grid.ofRows
private theorem box27679_11_gram117_run32_eq : (box27679_11_gram117_run0.bind (run row27679Orientation.signs 14 0x32766375327576535372763275bab5a7639775965296b58492735273)) = box27679_11_gram117_run32 := by decide +kernel

private theorem box27679_11_gram117_run : box27679_11_gram116_left.bind (run row27679Orientation.signs 46 0x32766375327576535372763275bab5a7639775965296b5849273527376537632957185715471b790b4903270974075ba6397b584b0847632857154717031b790b4903270974075bab584b084b7938473974354717341973175317031) = box27679_11_gram117_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x32766375327576535372763275bab5a7639775965296b5849273527376537632957185715471b790b4903270974075ba6397b584b0847632857154717031b790b4903270974075bab584b084b7938473974354717341973175317031 box27679_11_gram117_run0_eq (box27679_11_gram117_run32_eq)

def box27679_11_gram117 : Tree 12 := .close 46 0x32766375327576535372763275bab5a7639775965296b5849273527376537632957185715471b790b4903270974075ba6397b584b0847632857154717031b790b4903270974075bab584b084b7938473974354717341973175317031
private theorem box27679_11_gram117_checked : box27679_11_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram116_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram117_run (by decide +kernel)

private def box27679_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram116_right.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b49075baa3976397b084927375637632b571b790b4903270974075bab184b084b5717031b790b490974075baa387b184b084b7838473b5719741734170417031b190))).map Grid.toRows)
private def box27679_11_gram118_run0 : Option (Grid 12) := box27679_11_gram118_run0Rows.map Grid.ofRows
private theorem box27679_11_gram118_run0_eq : (box27679_11_gram116_right.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b49075baa3976397b084927375637632b571b790b4903270974075bab184b084b5717031b790b490974075baa387b184b084b7838473b5719741734170417031b190)) = box27679_11_gram118_run0 := by decide +kernel

private def box27679_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram118_run0.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b490))).map Grid.toRows)
private def box27679_11_gram118_run32 : Option (Grid 12) := box27679_11_gram118_run32Rows.map Grid.ofRows
private theorem box27679_11_gram118_run32_eq : (box27679_11_gram118_run0.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b490)) = box27679_11_gram118_run32 := by decide +kernel

private def box27679_11_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram118_run32.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175))).map Grid.toRows)
private def box27679_11_gram118_run64 : Option (Grid 12) := box27679_11_gram118_run64Rows.map Grid.ofRows
private theorem box27679_11_gram118_run64_eq : (box27679_11_gram118_run32.bind (run row27679Orientation.signs 32 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175)) = box27679_11_gram118_run64 := by decide +kernel

private def box27679_11_gram118_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram118_run64.bind (run row27679Orientation.signs 7 0x54bab5a7b596b6a5a675a475b584))).map Grid.toRows)
private def box27679_11_gram118_run96 : Option (Grid 12) := box27679_11_gram118_run96Rows.map Grid.ofRows
private theorem box27679_11_gram118_run96_eq : (box27679_11_gram118_run64.bind (run row27679Orientation.signs 7 0x54bab5a7b596b6a5a675a475b584)) = box27679_11_gram118_run96 := by decide +kernel

private theorem box27679_11_gram118_run : box27679_11_gram116_right.bind (run row27679Orientation.signs 103 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b49075baa3976397b084927375637632b571b790b4903270974075bab184b084b5717031b790b490974075baa387b184b084b7838473b5719741734170417031b190) = box27679_11_gram118_run96 :=
  run_from_eq row27679Orientation.signs 32 71 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b49075baa3976397b084927375637632b571b790b4903270974075bab184b084b5717031b790b490974075baa387b184b084b7838473b5719741734170417031b190 box27679_11_gram118_run0_eq (run_from_eq row27679Orientation.signs 32 39 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b490 box27679_11_gram118_run32_eq (run_from_eq row27679Orientation.signs 32 7 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175 box27679_11_gram118_run64_eq (box27679_11_gram118_run96_eq)))

def box27679_11_gram118 : Tree 12 := .close 103 0x54bab5a7b596b6a5a675a475b584a673765376327532957185715471a371537175bab5a785a763975296b7a5a175b584a854527376537632753295718571a4715471537175bab5a763975296a175b584527375329571857154715371b790b49075ba5296b584b08452737532957185715471b790b49075ba75965296b584b08452737632957185715471b790b49075baa3976397b084927375637632b571b790b4903270974075bab184b084b5717031b790b490974075baa387b184b084b7838473b5719741734170417031b190
private theorem box27679_11_gram118_checked : box27679_11_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram116_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram118_run (by decide +kernel)

def box27679_11_gram116 : Tree 12 := .split 22 0xb084b790b490b084b490b084b490b084b490854197409140b084b19381938473984391439043804370434031 1 7 (-105916303195247) box27679_11_gram117 box27679_11_gram118
private theorem box27679_11_gram116_checked : box27679_11_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram115_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram116_run box27679_11_gram116_left_eq box27679_11_gram116_right_eq box27679_11_gram117_checked box27679_11_gram118_checked

private def box27679_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram115_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_11_gram119_run0 : Option (Grid 12) := box27679_11_gram119_run0Rows.map Grid.ofRows
private theorem box27679_11_gram119_run0_eq : (box27679_11_gram115_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_11_gram119_run0 := by decide +kernel

private theorem box27679_11_gram119_run : box27679_11_gram115_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_11_gram119_run0 :=
  box27679_11_gram119_run0_eq

def box27679_11_gram119 : Tree 12 := .close 1 0x7043
private theorem box27679_11_gram119_checked : box27679_11_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram119_run (by decide +kernel)

def box27679_11_gram115 : Tree 12 := .split 4 0x7031b78354717341 3 4 (174431569246509) box27679_11_gram116 box27679_11_gram119
private theorem box27679_11_gram115_checked : box27679_11_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram115_run box27679_11_gram115_left_eq box27679_11_gram115_right_eq box27679_11_gram116_checked box27679_11_gram119_checked

def box27679_11_gram113 : Tree 12 := .split 0 0x0 1 7 (-113697994752890) box27679_11_gram114 box27679_11_gram115
private theorem box27679_11_gram113_checked : box27679_11_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram113_run box27679_11_gram113_left_eq box27679_11_gram113_right_eq box27679_11_gram114_checked box27679_11_gram115_checked

def box27679_11_gram111 : Tree 12 := .split 1 0xb384 1 7 (-129261377868177) box27679_11_gram112 box27679_11_gram113
theorem box27679_11_gram111_checked : box27679_11_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram111_run box27679_11_gram111_left_eq box27679_11_gram111_right_eq box27679_11_gram112_checked box27679_11_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
