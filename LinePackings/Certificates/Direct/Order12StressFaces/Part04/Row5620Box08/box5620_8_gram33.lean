module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_8_gram33_run : box5620_8_gram3_right.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram3_right :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram3_right

private def box5620_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_right 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5620_8_gram33_left : Option (Grid 12) := box5620_8_gram33_leftRows.map Grid.ofRows
private theorem box5620_8_gram33_left_eq : splitChild? row5620Orientation.signs box5620_8_gram3_right 0 0 1 9 (64666156701617) false = box5620_8_gram33_left := by decide +kernel

private def box5620_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_right 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5620_8_gram33_right : Option (Grid 12) := box5620_8_gram33_rightRows.map Grid.ofRows
private theorem box5620_8_gram33_right_eq : splitChild? row5620Orientation.signs box5620_8_gram3_right 0 0 1 9 (64666156701617) true = box5620_8_gram33_right := by decide +kernel

private theorem box5620_8_gram34_run : box5620_8_gram33_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram33_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram33_left

private def box5620_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram33_left 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5620_8_gram34_left : Option (Grid 12) := box5620_8_gram34_leftRows.map Grid.ofRows
private theorem box5620_8_gram34_left_eq : splitChild? row5620Orientation.signs box5620_8_gram33_left 0 0 3 9 (-167719813483758) false = box5620_8_gram34_left := by decide +kernel

private def box5620_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram33_left 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5620_8_gram34_right : Option (Grid 12) := box5620_8_gram34_rightRows.map Grid.ofRows
private theorem box5620_8_gram34_right_eq : splitChild? row5620Orientation.signs box5620_8_gram33_left 0 0 3 9 (-167719813483758) true = box5620_8_gram34_right := by decide +kernel

private def box5620_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram34_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_8_gram35_run0 : Option (Grid 12) := box5620_8_gram35_run0Rows.map Grid.ofRows
private theorem box5620_8_gram35_run0_eq : (box5620_8_gram34_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_8_gram35_run0 := by decide +kernel

private theorem box5620_8_gram35_run : box5620_8_gram34_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_8_gram35_run0 :=
  box5620_8_gram35_run0_eq

private def box5620_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram35_run0 0 0 7 9 (-137782141837352) false).map Grid.toRows)
private def box5620_8_gram35_left : Option (Grid 12) := box5620_8_gram35_leftRows.map Grid.ofRows
private theorem box5620_8_gram35_left_eq : splitChild? row5620Orientation.signs box5620_8_gram35_run0 0 0 7 9 (-137782141837352) false = box5620_8_gram35_left := by decide +kernel

private def box5620_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram35_run0 0 0 7 9 (-137782141837352) true).map Grid.toRows)
private def box5620_8_gram35_right : Option (Grid 12) := box5620_8_gram35_rightRows.map Grid.ofRows
private theorem box5620_8_gram35_right_eq : splitChild? row5620Orientation.signs box5620_8_gram35_run0 0 0 7 9 (-137782141837352) true = box5620_8_gram35_right := by decide +kernel

private def box5620_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram35_left.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_8_gram36_run0 : Option (Grid 12) := box5620_8_gram36_run0Rows.map Grid.ofRows
private theorem box5620_8_gram36_run0_eq : (box5620_8_gram35_left.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_8_gram36_run0 := by decide +kernel

private theorem box5620_8_gram36_run : box5620_8_gram35_left.bind (run row5620Orientation.signs 2 0x40314391) = box5620_8_gram36_run0 :=
  box5620_8_gram36_run0_eq

private def box5620_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram36_run0 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5620_8_gram36_left : Option (Grid 12) := box5620_8_gram36_leftRows.map Grid.ofRows
private theorem box5620_8_gram36_left_eq : splitChild? row5620Orientation.signs box5620_8_gram36_run0 0 0 3 9 (-187416309892333) false = box5620_8_gram36_left := by decide +kernel

private def box5620_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram36_run0 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5620_8_gram36_right : Option (Grid 12) := box5620_8_gram36_rightRows.map Grid.ofRows
private theorem box5620_8_gram36_right_eq : splitChild? row5620Orientation.signs box5620_8_gram36_run0 0 0 3 9 (-187416309892333) true = box5620_8_gram36_right := by decide +kernel

private def box5620_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram36_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram37_run0 : Option (Grid 12) := box5620_8_gram37_run0Rows.map Grid.ofRows
private theorem box5620_8_gram37_run0_eq : (box5620_8_gram36_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram37_run0 := by decide +kernel

private theorem box5620_8_gram37_run : box5620_8_gram36_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram37_run0 :=
  box5620_8_gram37_run0_eq

def box5620_8_gram37 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram37_checked : box5620_8_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram37_run (by decide +kernel)

private def box5620_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram36_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a19391737163a697a397a097769390639043))).map Grid.toRows)
private def box5620_8_gram38_run0 : Option (Grid 12) := box5620_8_gram38_run0Rows.map Grid.ofRows
private theorem box5620_8_gram38_run0_eq : (box5620_8_gram36_right.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a19391737163a697a397a097769390639043)) = box5620_8_gram38_run0 := by decide +kernel

private def box5620_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram38_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a193))).map Grid.toRows)
private def box5620_8_gram38_run8 : Option (Grid 12) := box5620_8_gram38_run8Rows.map Grid.ofRows
private theorem box5620_8_gram38_run8_eq : (box5620_8_gram38_run0.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a193)) = box5620_8_gram38_run8 := by decide +kernel

private def box5620_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram38_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2))).map Grid.toRows)
private def box5620_8_gram38_run16 : Option (Grid 12) := box5620_8_gram38_run16Rows.map Grid.ofRows
private theorem box5620_8_gram38_run16_eq : (box5620_8_gram38_run8.bind (run row5620Orientation.signs 8 0x90a5904350a2a092a29192614031952121905120a29595a250a2)) = box5620_8_gram38_run16 := by decide +kernel

private def box5620_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram38_run16.bind (run row5620Orientation.signs 5 0x90a5904350a2a092a291))).map Grid.toRows)
private def box5620_8_gram38_run24 : Option (Grid 12) := box5620_8_gram38_run24Rows.map Grid.ofRows
private theorem box5620_8_gram38_run24_eq : (box5620_8_gram38_run16.bind (run row5620Orientation.signs 5 0x90a5904350a2a092a291)) = box5620_8_gram38_run24 := by decide +kernel

private theorem box5620_8_gram38_run : box5620_8_gram36_right.bind (run row5620Orientation.signs 29 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a19391737163a697a397a097769390639043) = box5620_8_gram38_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a19391737163a697a397a097769390639043 box5620_8_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a193 box5620_8_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5904350a2a092a29192614031952121905120a29595a250a2 box5620_8_gram38_run16_eq (box5620_8_gram38_run24_eq)))

def box5620_8_gram38 : Tree 12 := .close 29 0x90a5904350a2a092a29192614031952121905120a29595a250a2a0924391a2919261219051a9a176a19391737163a697a397a097769390639043
private theorem box5620_8_gram38_checked : box5620_8_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram38_run (by decide +kernel)

def box5620_8_gram36 : Tree 12 := .split 2 0x40314391 3 9 (-187416309892333) box5620_8_gram37 box5620_8_gram38
private theorem box5620_8_gram36_checked : box5620_8_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram36_run box5620_8_gram36_left_eq box5620_8_gram36_right_eq box5620_8_gram37_checked box5620_8_gram38_checked

private def box5620_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram35_right.bind (run row5620Orientation.signs 8 0xa29595a2a2914031a17371634391a697a39776939173))).map Grid.toRows)
private def box5620_8_gram39_run0 : Option (Grid 12) := box5620_8_gram39_run0Rows.map Grid.ofRows
private theorem box5620_8_gram39_run0_eq : (box5620_8_gram35_right.bind (run row5620Orientation.signs 8 0xa29595a2a2914031a17371634391a697a39776939173)) = box5620_8_gram39_run0 := by decide +kernel

private def box5620_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram39_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5620_8_gram39_run8 : Option (Grid 12) := box5620_8_gram39_run8Rows.map Grid.ofRows
private theorem box5620_8_gram39_run8_eq : (box5620_8_gram39_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291)) = box5620_8_gram39_run8 := by decide +kernel

private theorem box5620_8_gram39_run : box5620_8_gram35_right.bind (run row5620Orientation.signs 11 0xa29595a2a2914031a17371634391a697a39776939173) = box5620_8_gram39_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a2914031a17371634391a697a39776939173 box5620_8_gram39_run0_eq (box5620_8_gram39_run8_eq)

private def box5620_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram39_run8 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5620_8_gram39_left : Option (Grid 12) := box5620_8_gram39_leftRows.map Grid.ofRows
private theorem box5620_8_gram39_left_eq : splitChild? row5620Orientation.signs box5620_8_gram39_run8 0 0 3 9 (-187416309892333) false = box5620_8_gram39_left := by decide +kernel

private def box5620_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram39_run8 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5620_8_gram39_right : Option (Grid 12) := box5620_8_gram39_rightRows.map Grid.ofRows
private theorem box5620_8_gram39_right_eq : splitChild? row5620Orientation.signs box5620_8_gram39_run8 0 0 3 9 (-187416309892333) true = box5620_8_gram39_right := by decide +kernel

private def box5620_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram39_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram40_run0 : Option (Grid 12) := box5620_8_gram40_run0Rows.map Grid.ofRows
private theorem box5620_8_gram40_run0_eq : (box5620_8_gram39_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram40_run0 := by decide +kernel

private theorem box5620_8_gram40_run : box5620_8_gram39_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram40_run0 :=
  box5620_8_gram40_run0_eq

def box5620_8_gram40 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram40_checked : box5620_8_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram40_run (by decide +kernel)

private def box5620_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram39_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a291926171902190a397a097a1767693917390639043))).map Grid.toRows)
private def box5620_8_gram41_run0 : Option (Grid 12) := box5620_8_gram41_run0Rows.map Grid.ofRows
private theorem box5620_8_gram41_run0_eq : (box5620_8_gram39_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a291926171902190a397a097a1767693917390639043)) = box5620_8_gram41_run0 := by decide +kernel

private def box5620_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a29192617190))).map Grid.toRows)
private def box5620_8_gram41_run8 : Option (Grid 12) := box5620_8_gram41_run8Rows.map Grid.ofRows
private theorem box5620_8_gram41_run8_eq : (box5620_8_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a29192617190)) = box5620_8_gram41_run8 := by decide +kernel

private def box5620_8_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9))).map Grid.toRows)
private def box5620_8_gram41_run16 : Option (Grid 12) := box5620_8_gram41_run16Rows.map Grid.ofRows
private theorem box5620_8_gram41_run16_eq : (box5620_8_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290219072a9)) = box5620_8_gram41_run16 := by decide +kernel

private def box5620_8_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram41_run16.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_8_gram41_run24 : Option (Grid 12) := box5620_8_gram41_run24Rows.map Grid.ofRows
private theorem box5620_8_gram41_run24_eq : (box5620_8_gram41_run16.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_8_gram41_run24 := by decide +kernel

private theorem box5620_8_gram41_run : box5620_8_gram39_right.bind (run row5620Orientation.signs 25 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a291926171902190a397a097a1767693917390639043) = box5620_8_gram41_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a291926171902190a397a097a1767693917390639043 box5620_8_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a29192617190 box5620_8_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a29595a2a291926175907290219072a9 box5620_8_gram41_run16_eq (box5620_8_gram41_run24_eq)))

def box5620_8_gram41 : Tree 12 := .close 25 0x72a5a29595a2a291926175907290219072a9a193a17395a250a2a092a291926171902190a397a097a1767693917390639043
private theorem box5620_8_gram41_checked : box5620_8_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram41_run (by decide +kernel)

def box5620_8_gram39 : Tree 12 := .split 11 0xa29595a2a2914031a17371634391a697a39776939173 3 9 (-187416309892333) box5620_8_gram40 box5620_8_gram41
private theorem box5620_8_gram39_checked : box5620_8_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram39_run box5620_8_gram39_left_eq box5620_8_gram39_right_eq box5620_8_gram40_checked box5620_8_gram41_checked

def box5620_8_gram35 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-137782141837352) box5620_8_gram36 box5620_8_gram39
private theorem box5620_8_gram35_checked : box5620_8_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram35_run box5620_8_gram35_left_eq box5620_8_gram35_right_eq box5620_8_gram36_checked box5620_8_gram39_checked

private def box5620_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram34_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_8_gram42_run0 : Option (Grid 12) := box5620_8_gram42_run0Rows.map Grid.ofRows
private theorem box5620_8_gram42_run0_eq : (box5620_8_gram34_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_8_gram42_run0 := by decide +kernel

private theorem box5620_8_gram42_run : box5620_8_gram34_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_8_gram42_run0 :=
  box5620_8_gram42_run0_eq

private def box5620_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram42_run0 0 0 7 9 (-137782141837352) false).map Grid.toRows)
private def box5620_8_gram42_left : Option (Grid 12) := box5620_8_gram42_leftRows.map Grid.ofRows
private theorem box5620_8_gram42_left_eq : splitChild? row5620Orientation.signs box5620_8_gram42_run0 0 0 7 9 (-137782141837352) false = box5620_8_gram42_left := by decide +kernel

private def box5620_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram42_run0 0 0 7 9 (-137782141837352) true).map Grid.toRows)
private def box5620_8_gram42_right : Option (Grid 12) := box5620_8_gram42_rightRows.map Grid.ofRows
private theorem box5620_8_gram42_right_eq : splitChild? row5620Orientation.signs box5620_8_gram42_run0 0 0 7 9 (-137782141837352) true = box5620_8_gram42_right := by decide +kernel

private def box5620_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram42_left.bind (run row5620Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5620_8_gram43_run0 : Option (Grid 12) := box5620_8_gram43_run0Rows.map Grid.ofRows
private theorem box5620_8_gram43_run0_eq : (box5620_8_gram42_left.bind (run row5620Orientation.signs 3 0xa063a697a397)) = box5620_8_gram43_run0 := by decide +kernel

private theorem box5620_8_gram43_run : box5620_8_gram42_left.bind (run row5620Orientation.signs 3 0xa063a697a397) = box5620_8_gram43_run0 :=
  box5620_8_gram43_run0_eq

private def box5620_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram43_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram43_left : Option (Grid 12) := box5620_8_gram43_leftRows.map Grid.ofRows
private theorem box5620_8_gram43_left_eq : splitChild? row5620Orientation.signs box5620_8_gram43_run0 0 0 1 9 (43448595549854) false = box5620_8_gram43_left := by decide +kernel

private def box5620_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram43_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram43_right : Option (Grid 12) := box5620_8_gram43_rightRows.map Grid.ofRows
private theorem box5620_8_gram43_right_eq : splitChild? row5620Orientation.signs box5620_8_gram43_run0 0 0 1 9 (43448595549854) true = box5620_8_gram43_right := by decide +kernel

private def box5620_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram43_left.bind (run row5620Orientation.signs 5 0xa29595a2a29365929261))).map Grid.toRows)
private def box5620_8_gram44_run0 : Option (Grid 12) := box5620_8_gram44_run0Rows.map Grid.ofRows
private theorem box5620_8_gram44_run0_eq : (box5620_8_gram43_left.bind (run row5620Orientation.signs 5 0xa29595a2a29365929261)) = box5620_8_gram44_run0 := by decide +kernel

private theorem box5620_8_gram44_run : box5620_8_gram43_left.bind (run row5620Orientation.signs 5 0xa29595a2a29365929261) = box5620_8_gram44_run0 :=
  box5620_8_gram44_run0_eq

private def box5620_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram44_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram44_left : Option (Grid 12) := box5620_8_gram44_leftRows.map Grid.ofRows
private theorem box5620_8_gram44_left_eq : splitChild? row5620Orientation.signs box5620_8_gram44_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram44_left := by decide +kernel

private def box5620_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram44_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram44_right : Option (Grid 12) := box5620_8_gram44_rightRows.map Grid.ofRows
private theorem box5620_8_gram44_right_eq : splitChild? row5620Orientation.signs box5620_8_gram44_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram44_right := by decide +kernel

private def box5620_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram44_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a291926132613210a17671632190a6977693a1939063))).map Grid.toRows)
private def box5620_8_gram45_run0 : Option (Grid 12) := box5620_8_gram45_run0Rows.map Grid.ofRows
private theorem box5620_8_gram45_run0_eq : (box5620_8_gram44_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a291926132613210a17671632190a6977693a1939063)) = box5620_8_gram45_run0 := by decide +kernel

private def box5620_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram45_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a29192613261))).map Grid.toRows)
private def box5620_8_gram45_run8 : Option (Grid 12) := box5620_8_gram45_run8Rows.map Grid.ofRows
private theorem box5620_8_gram45_run8_eq : (box5620_8_gram45_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a29192613261)) = box5620_8_gram45_run8 := by decide +kernel

private def box5620_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram45_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295))).map Grid.toRows)
private def box5620_8_gram45_run16 : Option (Grid 12) := box5620_8_gram45_run16Rows.map Grid.ofRows
private theorem box5620_8_gram45_run16_eq : (box5620_8_gram45_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a29195212190512072a951a9a295)) = box5620_8_gram45_run16 := by decide +kernel

private def box5620_8_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram45_run16.bind (run row5620Orientation.signs 4 0x72a992a5a2957293))).map Grid.toRows)
private def box5620_8_gram45_run24 : Option (Grid 12) := box5620_8_gram45_run24Rows.map Grid.ofRows
private theorem box5620_8_gram45_run24_eq : (box5620_8_gram45_run16.bind (run row5620Orientation.signs 4 0x72a992a5a2957293)) = box5620_8_gram45_run24 := by decide +kernel

private theorem box5620_8_gram45_run : box5620_8_gram44_left.bind (run row5620Orientation.signs 28 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a291926132613210a17671632190a6977693a1939063) = box5620_8_gram45_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a291926132613210a17671632190a6977693a1939063 box5620_8_gram45_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a29192613261 box5620_8_gram45_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x72a992a5a295729395a2a29195212190512072a951a9a295 box5620_8_gram45_run16_eq (box5620_8_gram45_run24_eq)))

def box5620_8_gram45 : Tree 12 := .close 28 0x72a992a5a295729395a2a29195212190512072a951a9a295906395a25062a1326032a291926132613210a17671632190a6977693a1939063
private theorem box5620_8_gram45_checked : box5620_8_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram45_run (by decide +kernel)

private def box5620_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram44_right.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a13260323291926171902130a120a397a09732967693a2939031))).map Grid.toRows)
private def box5620_8_gram46_run0 : Option (Grid 12) := box5620_8_gram46_run0Rows.map Grid.ofRows
private theorem box5620_8_gram46_run0_eq : (box5620_8_gram44_right.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a13260323291926171902130a120a397a09732967693a2939031)) = box5620_8_gram46_run0 := by decide +kernel

private def box5620_8_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram46_run0.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a1326032329192617190))).map Grid.toRows)
private def box5620_8_gram46_run8 : Option (Grid 12) := box5620_8_gram46_run8Rows.map Grid.ofRows
private theorem box5620_8_gram46_run8_eq : (box5620_8_gram46_run0.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a1326032329192617190)) = box5620_8_gram46_run8 := by decide +kernel

private def box5620_8_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram46_run8.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693))).map Grid.toRows)
private def box5620_8_gram46_run16 : Option (Grid 12) := box5620_8_gram46_run16Rows.map Grid.ofRows
private theorem box5620_8_gram46_run16_eq : (box5620_8_gram46_run8.bind (run row5620Orientation.signs 8 0xa29595a2a2919261952121305120321051a9a176a295a693)) = box5620_8_gram46_run16 := by decide +kernel

private def box5620_8_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram46_run16.bind (run row5620Orientation.signs 4 0xa29595a2a2919261))).map Grid.toRows)
private def box5620_8_gram46_run24 : Option (Grid 12) := box5620_8_gram46_run24Rows.map Grid.ofRows
private theorem box5620_8_gram46_run24_eq : (box5620_8_gram46_run16.bind (run row5620Orientation.signs 4 0xa29595a2a2919261)) = box5620_8_gram46_run24 := by decide +kernel

private theorem box5620_8_gram46_run : box5620_8_gram44_right.bind (run row5620Orientation.signs 28 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a13260323291926171902130a120a397a09732967693a2939031) = box5620_8_gram46_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a13260323291926171902130a120a397a09732967693a2939031 box5620_8_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 12 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a1326032329192617190 box5620_8_gram46_run8_eq (run_from_eq row5620Orientation.signs 8 4 0xa29595a2a2919261952121305120321051a9a176a295a693 box5620_8_gram46_run16_eq (box5620_8_gram46_run24_eq)))

def box5620_8_gram46 : Tree 12 := .close 28 0xa29595a2a2919261952121305120321051a9a176a295a693719395a25062a13260323291926171902130a120a397a09732967693a2939031
private theorem box5620_8_gram46_checked : box5620_8_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram46_run (by decide +kernel)

def box5620_8_gram44 : Tree 12 := .split 5 0xa29595a2a29365929261 3 9 (-148023317075183) box5620_8_gram45 box5620_8_gram46
private theorem box5620_8_gram44_checked : box5620_8_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram44_run box5620_8_gram44_left_eq box5620_8_gram44_right_eq box5620_8_gram45_checked box5620_8_gram46_checked

private def box5620_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram43_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_8_gram47_run0 : Option (Grid 12) := box5620_8_gram47_run0Rows.map Grid.ofRows
private theorem box5620_8_gram47_run0_eq : (box5620_8_gram43_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_8_gram47_run0 := by decide +kernel

private theorem box5620_8_gram47_run : box5620_8_gram43_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_8_gram47_run0 :=
  box5620_8_gram47_run0_eq

private def box5620_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram47_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram47_left : Option (Grid 12) := box5620_8_gram47_leftRows.map Grid.ofRows
private theorem box5620_8_gram47_left_eq : splitChild? row5620Orientation.signs box5620_8_gram47_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram47_left := by decide +kernel

private def box5620_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram47_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram47_right : Option (Grid 12) := box5620_8_gram47_rightRows.map Grid.ofRows
private theorem box5620_8_gram47_right_eq : splitChild? row5620Orientation.signs box5620_8_gram47_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram47_right := by decide +kernel

private def box5620_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram47_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a3978396819480947693a19390639843439140919031))).map Grid.toRows)
private def box5620_8_gram48_run0 : Option (Grid 12) := box5620_8_gram48_run0Rows.map Grid.ofRows
private theorem box5620_8_gram48_run0_eq : (box5620_8_gram47_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a3978396819480947693a19390639843439140919031)) = box5620_8_gram48_run0 := by decide +kernel

private def box5620_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram48_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a39783968194))).map Grid.toRows)
private def box5620_8_gram48_run8 : Option (Grid 12) := box5620_8_gram48_run8Rows.map Grid.ofRows
private theorem box5620_8_gram48_run8_eq : (box5620_8_gram48_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a39783968194)) = box5620_8_gram48_run8 := by decide +kernel

private def box5620_8_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram48_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a1767163))).map Grid.toRows)
private def box5620_8_gram48_run16 : Option (Grid 12) := box5620_8_gram48_run16Rows.map Grid.ofRows
private theorem box5620_8_gram48_run16_eq : (box5620_8_gram48_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a1767163)) = box5620_8_gram48_run16 := by decide +kernel

private def box5620_8_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram48_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130))).map Grid.toRows)
private def box5620_8_gram48_run24 : Option (Grid 12) := box5620_8_gram48_run24Rows.map Grid.ofRows
private theorem box5620_8_gram48_run24_eq : (box5620_8_gram48_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142908130)) = box5620_8_gram48_run24 := by decide +kernel

private def box5620_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram48_run24.bind (run row5620Orientation.signs 5 0x321032a99286a2952194))).map Grid.toRows)
private def box5620_8_gram48_run32 : Option (Grid 12) := box5620_8_gram48_run32Rows.map Grid.ofRows
private theorem box5620_8_gram48_run32_eq : (box5620_8_gram48_run24.bind (run row5620Orientation.signs 5 0x321032a99286a2952194)) = box5620_8_gram48_run32 := by decide +kernel

private theorem box5620_8_gram48_run : box5620_8_gram47_left.bind (run row5620Orientation.signs 37 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a3978396819480947693a19390639843439140919031) = box5620_8_gram48_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a3978396819480947693a19390639843439140919031 box5620_8_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a39783968194 box5620_8_gram48_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a1767163 box5620_8_gram48_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a99286a2952194428395a2a29182914291984142908130 box5620_8_gram48_run24_eq (box5620_8_gram48_run32_eq))))

def box5620_8_gram48 : Tree 12 := .close 37 0x321032a99286a2952194428395a2a29182914291984142908130839692868062829198418130a17671638043806282912190a697a3978396819480947693a19390639843439140919031
private theorem box5620_8_gram48_checked : box5620_8_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram48_run (by decide +kernel)

private def box5620_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram47_right.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a28162983282912130a397329681947693a293a1939832))).map Grid.toRows)
private def box5620_8_gram49_run0 : Option (Grid 12) := box5620_8_gram49_run0Rows.map Grid.ofRows
private theorem box5620_8_gram49_run0_eq : (box5620_8_gram47_right.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a28162983282912130a397329681947693a293a1939832)) = box5620_8_gram49_run0 := by decide +kernel

private def box5620_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run0.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a2816298328291))).map Grid.toRows)
private def box5620_8_gram49_run8 : Option (Grid 12) := box5620_8_gram49_run8Rows.map Grid.ofRows
private theorem box5620_8_gram49_run8_eq : (box5620_8_gram49_run0.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a2816298328291)) = box5620_8_gram49_run8 := by decide +kernel

private def box5620_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run8.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a281629832829198412130))).map Grid.toRows)
private def box5620_8_gram49_run16 : Option (Grid 12) := box5620_8_gram49_run16Rows.map Grid.ofRows
private theorem box5620_8_gram49_run16_eq : (box5620_8_gram49_run8.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a281629832829198412130)) = box5620_8_gram49_run16 := by decide +kernel

private def box5620_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run16.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a295))).map Grid.toRows)
private def box5620_8_gram49_run24 : Option (Grid 12) := box5620_8_gram49_run24Rows.map Grid.ofRows
private theorem box5620_8_gram49_run24_eq : (box5620_8_gram49_run16.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a295)) = box5620_8_gram49_run24 := by decide +kernel

private def box5620_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run24.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a26592806298328291))).map Grid.toRows)
private def box5620_8_gram49_run32 : Option (Grid 12) := box5620_8_gram49_run32Rows.map Grid.ofRows
private theorem box5620_8_gram49_run32_eq : (box5620_8_gram49_run24.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a26592806298328291)) = box5620_8_gram49_run32 := by decide +kernel

private def box5620_8_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run32.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286))).map Grid.toRows)
private def box5620_8_gram49_run40 : Option (Grid 12) := box5620_8_gram49_run40Rows.map Grid.ofRows
private theorem box5620_8_gram49_run40_eq : (box5620_8_gram49_run32.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286)) = box5620_8_gram49_run40 := by decide +kernel

private def box5620_8_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run40.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a13260328291))).map Grid.toRows)
private def box5620_8_gram49_run48 : Option (Grid 12) := box5620_8_gram49_run48Rows.map Grid.ofRows
private theorem box5620_8_gram49_run48_eq : (box5620_8_gram49_run40.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a13260328291)) = box5620_8_gram49_run48 := by decide +kernel

private def box5620_8_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run48.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194))).map Grid.toRows)
private def box5620_8_gram49_run56 : Option (Grid 12) := box5620_8_gram49_run56Rows.map Grid.ofRows
private theorem box5620_8_gram49_run56_eq : (box5620_8_gram49_run48.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194)) = box5620_8_gram49_run56 := by decide +kernel

private def box5620_8_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run56.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120))).map Grid.toRows)
private def box5620_8_gram49_run64 : Option (Grid 12) := box5620_8_gram49_run64Rows.map Grid.ofRows
private theorem box5620_8_gram49_run64_eq : (box5620_8_gram49_run56.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120)) = box5620_8_gram49_run64 := by decide +kernel

private def box5620_8_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run64.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a2))).map Grid.toRows)
private def box5620_8_gram49_run72 : Option (Grid 12) := box5620_8_gram49_run72Rows.map Grid.ofRows
private theorem box5620_8_gram49_run72_eq : (box5620_8_gram49_run64.bind (run row5620Orientation.signs 8 0x763232812130321072a932a9839692a5a2958194a293729395a2)) = box5620_8_gram49_run72 := by decide +kernel

private def box5620_8_gram49_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram49_run72.bind (run row5620Orientation.signs 5 0x763232812130321072a9))).map Grid.toRows)
private def box5620_8_gram49_run80 : Option (Grid 12) := box5620_8_gram49_run80Rows.map Grid.ofRows
private theorem box5620_8_gram49_run80_eq : (box5620_8_gram49_run72.bind (run row5620Orientation.signs 5 0x763232812130321072a9)) = box5620_8_gram49_run80 := by decide +kernel

private theorem box5620_8_gram49_run : box5620_8_gram47_right.bind (run row5620Orientation.signs 85 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a28162983282912130a397329681947693a293a1939832) = box5620_8_gram49_run80 :=
  run_from_eq row5620Orientation.signs 8 77 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a28162983282912130a397329681947693a293a1939832 box5620_8_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 69 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a2816298328291 box5620_8_gram49_run8_eq (run_from_eq row5620Orientation.signs 8 61 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a281629832829198412130 box5620_8_gram49_run16_eq (run_from_eq row5620Orientation.signs 8 53 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a295 box5620_8_gram49_run24_eq (run_from_eq row5620Orientation.signs 8 45 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a26592806298328291 box5620_8_gram49_run32_eq (run_from_eq row5620Orientation.signs 8 37 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286 box5620_8_gram49_run40_eq (run_from_eq row5620Orientation.signs 8 29 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a13260328291 box5620_8_gram49_run48_eq (run_from_eq row5620Orientation.signs 8 21 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194 box5620_8_gram49_run56_eq (run_from_eq row5620Orientation.signs 8 13 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120 box5620_8_gram49_run64_eq (run_from_eq row5620Orientation.signs 8 5 0x763232812130321072a932a9839692a5a2958194a293729395a2 box5620_8_gram49_run72_eq (box5620_8_gram49_run80_eq))))))))))

def box5620_8_gram49 : Tree 12 := .close 85 0x763232812130321072a932a9839692a5a2958194a293729395a298328291984198219521813021305120321072a951a9839632969286a2958194a29395a2806250629832a1326032829198418031813021303210839632969286a2958194a29395a265928062983282919841803121303210839632969286a2958194a29395a2816298328291984121303210a2958194a29395a28162983282912130a397329681947693a293a1939832
private theorem box5620_8_gram49_checked : box5620_8_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram49_run (by decide +kernel)

def box5620_8_gram47 : Tree 12 := .split 2 0x82918194 3 9 (-148023317075183) box5620_8_gram48 box5620_8_gram49
private theorem box5620_8_gram47_checked : box5620_8_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram47_run box5620_8_gram47_left_eq box5620_8_gram47_right_eq box5620_8_gram48_checked box5620_8_gram49_checked

def box5620_8_gram43 : Tree 12 := .split 3 0xa063a697a397 1 9 (43448595549854) box5620_8_gram44 box5620_8_gram47
private theorem box5620_8_gram43_checked : box5620_8_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram43_run box5620_8_gram43_left_eq box5620_8_gram43_right_eq box5620_8_gram44_checked box5620_8_gram47_checked

private def box5620_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram42_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_8_gram50_run0 : Option (Grid 12) := box5620_8_gram50_run0Rows.map Grid.ofRows
private theorem box5620_8_gram50_run0_eq : (box5620_8_gram42_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_8_gram50_run0 := by decide +kernel

private theorem box5620_8_gram50_run : box5620_8_gram42_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_8_gram50_run0 :=
  box5620_8_gram50_run0_eq

private def box5620_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram50_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram50_left : Option (Grid 12) := box5620_8_gram50_leftRows.map Grid.ofRows
private theorem box5620_8_gram50_left_eq : splitChild? row5620Orientation.signs box5620_8_gram50_run0 0 0 1 9 (43448595549854) false = box5620_8_gram50_left := by decide +kernel

private def box5620_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram50_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram50_right : Option (Grid 12) := box5620_8_gram50_rightRows.map Grid.ofRows
private theorem box5620_8_gram50_right_eq : splitChild? row5620Orientation.signs box5620_8_gram50_run0 0 0 1 9 (43448595549854) true = box5620_8_gram50_right := by decide +kernel

private def box5620_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram50_left.bind (run row5620Orientation.signs 3 0xa17392617190))).map Grid.toRows)
private def box5620_8_gram51_run0 : Option (Grid 12) := box5620_8_gram51_run0Rows.map Grid.ofRows
private theorem box5620_8_gram51_run0_eq : (box5620_8_gram50_left.bind (run row5620Orientation.signs 3 0xa17392617190)) = box5620_8_gram51_run0 := by decide +kernel

private theorem box5620_8_gram51_run : box5620_8_gram50_left.bind (run row5620Orientation.signs 3 0xa17392617190) = box5620_8_gram51_run0 :=
  box5620_8_gram51_run0_eq

private def box5620_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram51_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram51_left : Option (Grid 12) := box5620_8_gram51_leftRows.map Grid.ofRows
private theorem box5620_8_gram51_left_eq : splitChild? row5620Orientation.signs box5620_8_gram51_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram51_left := by decide +kernel

private def box5620_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram51_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram51_right : Option (Grid 12) := box5620_8_gram51_rightRows.map Grid.ofRows
private theorem box5620_8_gram51_right_eq : splitChild? row5620Orientation.signs box5620_8_gram51_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram51_right := by decide +kernel

private def box5620_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram51_left.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2a29192612190a697a176a69376939063))).map Grid.toRows)
private def box5620_8_gram52_run0 : Option (Grid 12) := box5620_8_gram52_run0Rows.map Grid.ofRows
private theorem box5620_8_gram52_run0_eq : (box5620_8_gram51_left.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2a29192612190a697a176a69376939063)) = box5620_8_gram52_run0 := by decide +kernel

private def box5620_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram52_run0.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2))).map Grid.toRows)
private def box5620_8_gram52_run8 : Option (Grid 12) := box5620_8_gram52_run8Rows.map Grid.ofRows
private theorem box5620_8_gram52_run8_eq : (box5620_8_gram52_run0.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2)) = box5620_8_gram52_run8 := by decide +kernel

private def box5620_8_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram52_run8.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032))).map Grid.toRows)
private def box5620_8_gram52_run16 : Option (Grid 12) := box5620_8_gram52_run16Rows.map Grid.ofRows
private theorem box5620_8_gram52_run16_eq : (box5620_8_gram52_run8.bind (run row5620Orientation.signs 8 0x973292612130329772a5a295729395a2a291759095a25062a1326032)) = box5620_8_gram52_run16 := by decide +kernel

private def box5620_8_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram52_run16.bind (run row5620Orientation.signs 6 0x973292612130329772a5a295))).map Grid.toRows)
private def box5620_8_gram52_run24 : Option (Grid 12) := box5620_8_gram52_run24Rows.map Grid.ofRows
private theorem box5620_8_gram52_run24_eq : (box5620_8_gram52_run16.bind (run row5620Orientation.signs 6 0x973292612130329772a5a295)) = box5620_8_gram52_run24 := by decide +kernel

private theorem box5620_8_gram52_run : box5620_8_gram51_left.bind (run row5620Orientation.signs 30 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2a29192612190a697a176a69376939063) = box5620_8_gram52_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2a29192612190a697a176a69376939063 box5620_8_gram52_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2 box5620_8_gram52_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x973292612130329772a5a295729395a2a291759095a25062a1326032 box5620_8_gram52_run16_eq (box5620_8_gram52_run24_eq)))

def box5620_8_gram52 : Tree 12 := .close 30 0x973292612130329772a5a295729395a2a291759095a25062a1326032a2912190321072a9a176a295716395a2a29192612190a697a176a69376939063
private theorem box5620_8_gram52_checked : box5620_8_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram52_run (by decide +kernel)

private def box5620_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram51_right.bind (run row5620Orientation.signs 8 0x92a5a291952121305120321051a9a1765062a1323291926171902130a697a39732967693a2939031))).map Grid.toRows)
private def box5620_8_gram53_run0 : Option (Grid 12) := box5620_8_gram53_run0Rows.map Grid.ofRows
private theorem box5620_8_gram53_run0_eq : (box5620_8_gram51_right.bind (run row5620Orientation.signs 8 0x92a5a291952121305120321051a9a1765062a1323291926171902130a697a39732967693a2939031)) = box5620_8_gram53_run0 := by decide +kernel

private def box5620_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram53_run0.bind (run row5620Orientation.signs 8 0x92a5a291952121305120321051a9a1765062a13232919261))).map Grid.toRows)
private def box5620_8_gram53_run8 : Option (Grid 12) := box5620_8_gram53_run8Rows.map Grid.ofRows
private theorem box5620_8_gram53_run8_eq : (box5620_8_gram53_run0.bind (run row5620Orientation.signs 8 0x92a5a291952121305120321051a9a1765062a13232919261)) = box5620_8_gram53_run8 := by decide +kernel

private def box5620_8_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram53_run8.bind (run row5620Orientation.signs 4 0x92a5a29195212130))).map Grid.toRows)
private def box5620_8_gram53_run16 : Option (Grid 12) := box5620_8_gram53_run16Rows.map Grid.ofRows
private theorem box5620_8_gram53_run16_eq : (box5620_8_gram53_run8.bind (run row5620Orientation.signs 4 0x92a5a29195212130)) = box5620_8_gram53_run16 := by decide +kernel

private theorem box5620_8_gram53_run : box5620_8_gram51_right.bind (run row5620Orientation.signs 20 0x92a5a291952121305120321051a9a1765062a1323291926171902130a697a39732967693a2939031) = box5620_8_gram53_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x92a5a291952121305120321051a9a1765062a1323291926171902130a697a39732967693a2939031 box5620_8_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a291952121305120321051a9a1765062a13232919261 box5620_8_gram53_run8_eq (box5620_8_gram53_run16_eq))

def box5620_8_gram53 : Tree 12 := .close 20 0x92a5a291952121305120321051a9a1765062a1323291926171902130a697a39732967693a2939031
private theorem box5620_8_gram53_checked : box5620_8_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram53_run (by decide +kernel)

def box5620_8_gram51 : Tree 12 := .split 3 0xa17392617190 3 9 (-148023317075183) box5620_8_gram52 box5620_8_gram53
private theorem box5620_8_gram51_checked : box5620_8_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram51_run box5620_8_gram51_left_eq box5620_8_gram51_right_eq box5620_8_gram52_checked box5620_8_gram53_checked

private def box5620_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram50_right.bind (run row5620Orientation.signs 4 0x8291403181944391))).map Grid.toRows)
private def box5620_8_gram54_run0 : Option (Grid 12) := box5620_8_gram54_run0Rows.map Grid.ofRows
private theorem box5620_8_gram54_run0_eq : (box5620_8_gram50_right.bind (run row5620Orientation.signs 4 0x8291403181944391)) = box5620_8_gram54_run0 := by decide +kernel

private theorem box5620_8_gram54_run : box5620_8_gram50_right.bind (run row5620Orientation.signs 4 0x8291403181944391) = box5620_8_gram54_run0 :=
  box5620_8_gram54_run0_eq

private def box5620_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram54_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram54_left : Option (Grid 12) := box5620_8_gram54_leftRows.map Grid.ofRows
private theorem box5620_8_gram54_left_eq : splitChild? row5620Orientation.signs box5620_8_gram54_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram54_left := by decide +kernel

private def box5620_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram54_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram54_right : Option (Grid 12) := box5620_8_gram54_rightRows.map Grid.ofRows
private theorem box5620_8_gram54_right_eq : splitChild? row5620Orientation.signs box5620_8_gram54_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram54_right := by decide +kernel

private def box5620_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram54_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a3978396819480947693a19390639843439140919031))).map Grid.toRows)
private def box5620_8_gram55_run0 : Option (Grid 12) := box5620_8_gram55_run0Rows.map Grid.ofRows
private theorem box5620_8_gram55_run0_eq : (box5620_8_gram54_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a3978396819480947693a19390639843439140919031)) = box5620_8_gram55_run0 := by decide +kernel

private def box5620_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram55_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a39783968194))).map Grid.toRows)
private def box5620_8_gram55_run8 : Option (Grid 12) := box5620_8_gram55_run8Rows.map Grid.ofRows
private theorem box5620_8_gram55_run8_eq : (box5620_8_gram55_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a39783968194)) = box5620_8_gram55_run8 := by decide +kernel

private def box5620_8_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram55_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a1739173))).map Grid.toRows)
private def box5620_8_gram55_run16 : Option (Grid 12) := box5620_8_gram55_run16Rows.map Grid.ofRows
private theorem box5620_8_gram55_run16_eq : (box5620_8_gram55_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a1739173)) = box5620_8_gram55_run16 := by decide +kernel

private def box5620_8_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram55_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a28062))).map Grid.toRows)
private def box5620_8_gram55_run24 : Option (Grid 12) := box5620_8_gram55_run24Rows.map Grid.ofRows
private theorem box5620_8_gram55_run24_eq : (box5620_8_gram55_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a28062)) = box5620_8_gram55_run24 := by decide +kernel

private def box5620_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram55_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142902190))).map Grid.toRows)
private def box5620_8_gram55_run32 : Option (Grid 12) := box5620_8_gram55_run32Rows.map Grid.ofRows
private theorem box5620_8_gram55_run32_eq : (box5620_8_gram55_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a29182914291984142902190)) = box5620_8_gram55_run32 := by decide +kernel

private def box5620_8_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram55_run32.bind (run row5620Orientation.signs 5 0x321032a99286a2952194))).map Grid.toRows)
private def box5620_8_gram55_run40 : Option (Grid 12) := box5620_8_gram55_run40Rows.map Grid.ofRows
private theorem box5620_8_gram55_run40_eq : (box5620_8_gram55_run32.bind (run row5620Orientation.signs 5 0x321032a99286a2952194)) = box5620_8_gram55_run40 := by decide +kernel

private theorem box5620_8_gram55_run : box5620_8_gram54_left.bind (run row5620Orientation.signs 45 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a3978396819480947693a19390639843439140919031) = box5620_8_gram55_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a3978396819480947693a19390639843439140919031 box5620_8_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a39783968194 box5620_8_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a1739173 box5620_8_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a28062 box5620_8_gram55_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a99286a2952194428395a2a29182914291984142902190 box5620_8_gram55_run32_eq (box5620_8_gram55_run40_eq)))))

def box5620_8_gram55 : Tree 12 := .close 45 0x321032a99286a2952194428395a2a2918291429198414290219081303210839632969286a29595a280624391a2918291984180318130a173917371638043806282912190a3978396819480947693a19390639843439140919031
private theorem box5620_8_gram55_checked : box5620_8_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram55_run (by decide +kernel)

private def box5620_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram54_right.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286819480629832829198418031321083969286819481629832829198412130321081948162983282912130329681949832))).map Grid.toRows)
private def box5620_8_gram56_run0 : Option (Grid 12) := box5620_8_gram56_run0Rows.map Grid.ofRows
private theorem box5620_8_gram56_run0_eq : (box5620_8_gram54_right.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286819480629832829198418031321083969286819481629832829198412130321081948162983282912130329681949832)) = box5620_8_gram56_run0 := by decide +kernel

private def box5620_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run0.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832829198418031813021308396329692868194806298328291984180313210839692868194816298328291984121303210))).map Grid.toRows)
private def box5620_8_gram56_run8 : Option (Grid 12) := box5620_8_gram56_run8Rows.map Grid.ofRows
private theorem box5620_8_gram56_run8_eq : (box5620_8_gram56_run0.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832829198418031813021308396329692868194806298328291984180313210839692868194816298328291984121303210)) = box5620_8_gram56_run8 := by decide +kernel

private def box5620_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run8.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130213032108396329692868194806298328291984180318130213083963296928681948062983282919841803132108396))).map Grid.toRows)
private def box5620_8_gram56_run16 : Option (Grid 12) := box5620_8_gram56_run16Rows.map Grid.ofRows
private theorem box5620_8_gram56_run16_eq : (box5620_8_gram56_run8.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130213032108396329692868194806298328291984180318130213083963296928681948062983282919841803132108396)) = box5620_8_gram56_run16 := by decide +kernel

private def box5620_8_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run16.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286))).map Grid.toRows)
private def box5620_8_gram56_run24 : Option (Grid 12) := box5620_8_gram56_run24Rows.map Grid.ofRows
private theorem box5620_8_gram56_run24_eq : (box5620_8_gram56_run16.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286)) = box5620_8_gram56_run24 := by decide +kernel

private def box5620_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run24.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832))).map Grid.toRows)
private def box5620_8_gram56_run32 : Option (Grid 12) := box5620_8_gram56_run32Rows.map Grid.ofRows
private theorem box5620_8_gram56_run32_eq : (box5620_8_gram56_run24.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832)) = box5620_8_gram56_run32 := by decide +kernel

private def box5620_8_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run32.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130))).map Grid.toRows)
private def box5620_8_gram56_run40 : Option (Grid 12) := box5620_8_gram56_run40Rows.map Grid.ofRows
private theorem box5620_8_gram56_run40_eq : (box5620_8_gram56_run32.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130)) = box5620_8_gram56_run40 := by decide +kernel

private def box5620_8_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run40.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062))).map Grid.toRows)
private def box5620_8_gram56_run48 : Option (Grid 12) := box5620_8_gram56_run48Rows.map Grid.ofRows
private theorem box5620_8_gram56_run48_eq : (box5620_8_gram56_run40.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062)) = box5620_8_gram56_run48 := by decide +kernel

private def box5620_8_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram56_run48.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130))).map Grid.toRows)
private def box5620_8_gram56_run56 : Option (Grid 12) := box5620_8_gram56_run56Rows.map Grid.ofRows
private theorem box5620_8_gram56_run56_eq : (box5620_8_gram56_run48.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130)) = box5620_8_gram56_run56 := by decide +kernel

private theorem box5620_8_gram56_run : box5620_8_gram54_right.bind (run row5620Orientation.signs 64 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286819480629832829198418031321083969286819481629832829198412130321081948162983282912130329681949832) = box5620_8_gram56_run56 :=
  run_from_eq row5620Orientation.signs 8 56 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286819480629832829198418031321083969286819481629832829198412130321081948162983282912130329681949832 box5620_8_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 48 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832829198418031813021308396329692868194806298328291984180313210839692868194816298328291984121303210 box5620_8_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 40 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130213032108396329692868194806298328291984180318130213083963296928681948062983282919841803132108396 box5620_8_gram56_run16_eq (run_from_eq row5620Orientation.signs 8 32 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286 box5620_8_gram56_run24_eq (run_from_eq row5620Orientation.signs 8 24 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180319821813021303210839632969286819480629832 box5620_8_gram56_run32_eq (run_from_eq row5620Orientation.signs 8 16 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803198218130 box5620_8_gram56_run40_eq (run_from_eq row5620Orientation.signs 8 8 0x9842829142919281984198214230813021303210839632969286819442838062 box5620_8_gram56_run48_eq (box5620_8_gram56_run56_eq)))))))

def box5620_8_gram56 : Tree 12 := .close 64 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031982181302130321083963296928681948062983282919841803181302130839632969286819480629832829198418031321083969286819481629832829198412130321081948162983282912130329681949832
private theorem box5620_8_gram56_checked : box5620_8_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram56_run (by decide +kernel)

def box5620_8_gram54 : Tree 12 := .split 4 0x8291403181944391 3 9 (-148023317075183) box5620_8_gram55 box5620_8_gram56
private theorem box5620_8_gram54_checked : box5620_8_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram54_run box5620_8_gram54_left_eq box5620_8_gram54_right_eq box5620_8_gram55_checked box5620_8_gram56_checked

def box5620_8_gram50 : Tree 12 := .split 1 0xa397 1 9 (43448595549854) box5620_8_gram51 box5620_8_gram54
private theorem box5620_8_gram50_checked : box5620_8_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram50_run box5620_8_gram50_left_eq box5620_8_gram50_right_eq box5620_8_gram51_checked box5620_8_gram54_checked

def box5620_8_gram42 : Tree 12 := .split 1 0x9063 7 9 (-137782141837352) box5620_8_gram43 box5620_8_gram50
private theorem box5620_8_gram42_checked : box5620_8_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram42_run box5620_8_gram42_left_eq box5620_8_gram42_right_eq box5620_8_gram43_checked box5620_8_gram50_checked

def box5620_8_gram34 : Tree 12 := .split 0 0x0 3 9 (-167719813483758) box5620_8_gram35 box5620_8_gram42
private theorem box5620_8_gram34_checked : box5620_8_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram34_run box5620_8_gram34_left_eq box5620_8_gram34_right_eq box5620_8_gram35_checked box5620_8_gram42_checked

private def box5620_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram33_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321))).map Grid.toRows)
private def box5620_8_gram57_run0 : Option (Grid 12) := box5620_8_gram57_run0Rows.map Grid.ofRows
private theorem box5620_8_gram57_run0_eq : (box5620_8_gram33_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321)) = box5620_8_gram57_run0 := by decide +kernel

private def box5620_8_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram57_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841))).map Grid.toRows)
private def box5620_8_gram57_run8 : Option (Grid 12) := box5620_8_gram57_run8Rows.map Grid.ofRows
private theorem box5620_8_gram57_run8_eq : (box5620_8_gram57_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841)) = box5620_8_gram57_run8 := by decide +kernel

private def box5620_8_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram57_run8.bind (run row5620Orientation.signs 2 0x32102186))).map Grid.toRows)
private def box5620_8_gram57_run16 : Option (Grid 12) := box5620_8_gram57_run16Rows.map Grid.ofRows
private theorem box5620_8_gram57_run16_eq : (box5620_8_gram57_run8.bind (run row5620Orientation.signs 2 0x32102186)) = box5620_8_gram57_run16 := by decide +kernel

private theorem box5620_8_gram57_run : box5620_8_gram33_right.bind (run row5620Orientation.signs 18 0x321021868194982121303210218681948291984198218130806282918031839681949321) = box5620_8_gram57_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x321021868194982121303210218681948291984198218130806282918031839681949321 box5620_8_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x3210218681949821213032102186819482919841 box5620_8_gram57_run8_eq (box5620_8_gram57_run16_eq))

def box5620_8_gram57 : Tree 12 := .close 18 0x321021868194982121303210218681948291984198218130806282918031839681949321
private theorem box5620_8_gram57_checked : box5620_8_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram57_run (by decide +kernel)

def box5620_8_gram33 : Tree 12 := .split 0 0x0 1 9 (64666156701617) box5620_8_gram34 box5620_8_gram57
theorem box5620_8_gram33_checked : box5620_8_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram33_run box5620_8_gram33_left_eq box5620_8_gram33_right_eq box5620_8_gram34_checked box5620_8_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
