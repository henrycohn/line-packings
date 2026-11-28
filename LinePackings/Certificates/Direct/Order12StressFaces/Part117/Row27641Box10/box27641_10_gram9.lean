module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

/-! # Gram checks for row 27641 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram8_left.bind (run row27641Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27641_10_gram9_run0 : Option (Grid 12) := box27641_10_gram9_run0Rows.map Grid.ofRows
private theorem box27641_10_gram9_run0_eq : (box27641_10_gram8_left.bind (run row27641Orientation.signs 1 0xa194)) = box27641_10_gram9_run0 := by decide +kernel

private theorem box27641_10_gram9_run : box27641_10_gram8_left.bind (run row27641Orientation.signs 1 0xa194) = box27641_10_gram9_run0 :=
  box27641_10_gram9_run0_eq

private def box27641_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram9_run0 0 0 5 9 (-64483923815178) false).map Grid.toRows)
private def box27641_10_gram9_left : Option (Grid 12) := box27641_10_gram9_leftRows.map Grid.ofRows
private theorem box27641_10_gram9_left_eq : splitChild? row27641Orientation.signs box27641_10_gram9_run0 0 0 5 9 (-64483923815178) false = box27641_10_gram9_left := by decide +kernel

private def box27641_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram9_run0 0 0 5 9 (-64483923815178) true).map Grid.toRows)
private def box27641_10_gram9_right : Option (Grid 12) := box27641_10_gram9_rightRows.map Grid.ofRows
private theorem box27641_10_gram9_right_eq : splitChild? row27641Orientation.signs box27641_10_gram9_run0 0 0 5 9 (-64483923815178) true = box27641_10_gram9_right := by decide +kernel

private def box27641_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram9_left.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_10_gram10_run0 : Option (Grid 12) := box27641_10_gram10_run0Rows.map Grid.ofRows
private theorem box27641_10_gram10_run0_eq : (box27641_10_gram9_left.bind (run row27641Orientation.signs 1 0x8593)) = box27641_10_gram10_run0 := by decide +kernel

private theorem box27641_10_gram10_run : box27641_10_gram9_left.bind (run row27641Orientation.signs 1 0x8593) = box27641_10_gram10_run0 :=
  box27641_10_gram10_run0_eq

private def box27641_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram10_run0 0 0 1 9 (91454273992237) false).map Grid.toRows)
private def box27641_10_gram10_left : Option (Grid 12) := box27641_10_gram10_leftRows.map Grid.ofRows
private theorem box27641_10_gram10_left_eq : splitChild? row27641Orientation.signs box27641_10_gram10_run0 0 0 1 9 (91454273992237) false = box27641_10_gram10_left := by decide +kernel

private def box27641_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram10_run0 0 0 1 9 (91454273992237) true).map Grid.toRows)
private def box27641_10_gram10_right : Option (Grid 12) := box27641_10_gram10_rightRows.map Grid.ofRows
private theorem box27641_10_gram10_right_eq : splitChild? row27641Orientation.signs box27641_10_gram10_run0 0 0 1 9 (91454273992237) true = box27641_10_gram10_right := by decide +kernel

private def box27641_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram10_left.bind (run row27641Orientation.signs 13 0x97a8403181938643a051a84165b96394a1949184849343919641))).map Grid.toRows)
private def box27641_10_gram11_run0 : Option (Grid 12) := box27641_10_gram11_run0Rows.map Grid.ofRows
private theorem box27641_10_gram11_run0_eq : (box27641_10_gram10_left.bind (run row27641Orientation.signs 13 0x97a8403181938643a051a84165b96394a1949184849343919641)) = box27641_10_gram11_run0 := by decide +kernel

private theorem box27641_10_gram11_run : box27641_10_gram10_left.bind (run row27641Orientation.signs 13 0x97a8403181938643a051a84165b96394a1949184849343919641) = box27641_10_gram11_run0 :=
  box27641_10_gram11_run0_eq

private def box27641_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram11_run0 0 0 5 9 (-84523026290642) false).map Grid.toRows)
private def box27641_10_gram11_left : Option (Grid 12) := box27641_10_gram11_leftRows.map Grid.ofRows
private theorem box27641_10_gram11_left_eq : splitChild? row27641Orientation.signs box27641_10_gram11_run0 0 0 5 9 (-84523026290642) false = box27641_10_gram11_left := by decide +kernel

private def box27641_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram11_run0 0 0 5 9 (-84523026290642) true).map Grid.toRows)
private def box27641_10_gram11_right : Option (Grid 12) := box27641_10_gram11_rightRows.map Grid.ofRows
private theorem box27641_10_gram11_right_eq : splitChild? row27641Orientation.signs box27641_10_gram11_run0 0 0 5 9 (-84523026290642) true = box27641_10_gram11_right := by decide +kernel

private def box27641_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram11_left.bind (run row27641Orientation.signs 2 0x71a575a9))).map Grid.toRows)
private def box27641_10_gram12_run0 : Option (Grid 12) := box27641_10_gram12_run0Rows.map Grid.ofRows
private theorem box27641_10_gram12_run0_eq : (box27641_10_gram11_left.bind (run row27641Orientation.signs 2 0x71a575a9)) = box27641_10_gram12_run0 := by decide +kernel

private theorem box27641_10_gram12_run : box27641_10_gram11_left.bind (run row27641Orientation.signs 2 0x71a575a9) = box27641_10_gram12_run0 :=
  box27641_10_gram12_run0_eq

private def box27641_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram12_run0 0 0 1 9 (73082236904406) false).map Grid.toRows)
private def box27641_10_gram12_left : Option (Grid 12) := box27641_10_gram12_leftRows.map Grid.ofRows
private theorem box27641_10_gram12_left_eq : splitChild? row27641Orientation.signs box27641_10_gram12_run0 0 0 1 9 (73082236904406) false = box27641_10_gram12_left := by decide +kernel

private def box27641_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram12_run0 0 0 1 9 (73082236904406) true).map Grid.toRows)
private def box27641_10_gram12_right : Option (Grid 12) := box27641_10_gram12_rightRows.map Grid.ofRows
private theorem box27641_10_gram12_right_eq : splitChild? row27641Orientation.signs box27641_10_gram12_run0 0 0 1 9 (73082236904406) true = box27641_10_gram12_right := by decide +kernel

private def box27641_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram12_left.bind (run row27641Orientation.signs 32 0x9261962192a02160a94092303210a287a087619596848654a05465b3849370628591549153914391a09180917681928182616051a8418641549071902160612086946394a19481947194609491848493869143915091409196419041))).map Grid.toRows)
private def box27641_10_gram13_run0 : Option (Grid 12) := box27641_10_gram13_run0Rows.map Grid.ofRows
private theorem box27641_10_gram13_run0_eq : (box27641_10_gram12_left.bind (run row27641Orientation.signs 32 0x9261962192a02160a94092303210a287a087619596848654a05465b3849370628591549153914391a09180917681928182616051a8418641549071902160612086946394a19481947194609491848493869143915091409196419041)) = box27641_10_gram13_run0 := by decide +kernel

private def box27641_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram13_run0.bind (run row27641Orientation.signs 14 0x9261962192a02160a94092303210a287a087619596848654a05465b3))).map Grid.toRows)
private def box27641_10_gram13_run32 : Option (Grid 12) := box27641_10_gram13_run32Rows.map Grid.ofRows
private theorem box27641_10_gram13_run32_eq : (box27641_10_gram13_run0.bind (run row27641Orientation.signs 14 0x9261962192a02160a94092303210a287a087619596848654a05465b3)) = box27641_10_gram13_run32 := by decide +kernel

private theorem box27641_10_gram13_run : box27641_10_gram12_left.bind (run row27641Orientation.signs 46 0x9261962192a02160a94092303210a287a087619596848654a05465b3849370628591549153914391a09180917681928182616051a8418641549071902160612086946394a19481947194609491848493869143915091409196419041) = box27641_10_gram13_run32 :=
  run_from_eq row27641Orientation.signs 32 14 0x9261962192a02160a94092303210a287a087619596848654a05465b3849370628591549153914391a09180917681928182616051a8418641549071902160612086946394a19481947194609491848493869143915091409196419041 box27641_10_gram13_run0_eq (box27641_10_gram13_run32_eq)

def box27641_10_gram13 : Tree 12 := .close 46 0x9261962192a02160a94092303210a287a087619596848654a05465b3849370628591549153914391a09180917681928182616051a8418641549071902160612086946394a19481947194609491848493869143915091409196419041
private theorem box27641_10_gram13_checked : box27641_10_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram13_run (by decide +kernel)

private def box27641_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a8978491a0918091a841a19563946094819343919031))).map Grid.toRows)
private def box27641_10_gram14_run0 : Option (Grid 12) := box27641_10_gram14_run0Rows.map Grid.ofRows
private theorem box27641_10_gram14_run0_eq : (box27641_10_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a8978491a0918091a841a19563946094819343919031)) = box27641_10_gram14_run0 := by decide +kernel

private theorem box27641_10_gram14_run : box27641_10_gram12_right.bind (run row27641Orientation.signs 15 0x71837398a89797a8a8978491a0918091a841a19563946094819343919031) = box27641_10_gram14_run0 :=
  box27641_10_gram14_run0_eq

private def box27641_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram14_run0 0 0 5 9 (-94542577528374) false).map Grid.toRows)
private def box27641_10_gram14_left : Option (Grid 12) := box27641_10_gram14_leftRows.map Grid.ofRows
private theorem box27641_10_gram14_left_eq : splitChild? row27641Orientation.signs box27641_10_gram14_run0 0 0 5 9 (-94542577528374) false = box27641_10_gram14_left := by decide +kernel

private def box27641_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram14_run0 0 0 5 9 (-94542577528374) true).map Grid.toRows)
private def box27641_10_gram14_right : Option (Grid 12) := box27641_10_gram14_rightRows.map Grid.ofRows
private theorem box27641_10_gram14_right_eq : splitChild? row27641Orientation.signs box27641_10_gram14_run0 0 0 5 9 (-94542577528374) true = box27641_10_gram14_right := by decide +kernel

private def box27641_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9))).map Grid.toRows)
private def box27641_10_gram15_run0 : Option (Grid 12) := box27641_10_gram15_run0Rows.map Grid.ofRows
private theorem box27641_10_gram15_run0_eq : (box27641_10_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9)) = box27641_10_gram15_run0 := by decide +kernel

private theorem box27641_10_gram15_run : box27641_10_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9) = box27641_10_gram15_run0 :=
  box27641_10_gram15_run0_eq

private def box27641_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram15_run0 0 0 1 9 (82268255448321) false).map Grid.toRows)
private def box27641_10_gram15_left : Option (Grid 12) := box27641_10_gram15_leftRows.map Grid.ofRows
private theorem box27641_10_gram15_left_eq : splitChild? row27641Orientation.signs box27641_10_gram15_run0 0 0 1 9 (82268255448321) false = box27641_10_gram15_left := by decide +kernel

private def box27641_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram15_run0 0 0 1 9 (82268255448321) true).map Grid.toRows)
private def box27641_10_gram15_right : Option (Grid 12) := box27641_10_gram15_rightRows.map Grid.ofRows
private theorem box27641_10_gram15_right_eq : splitChild? row27641Orientation.signs box27641_10_gram15_run0 0 0 1 9 (82268255448321) true = box27641_10_gram15_right := by decide +kernel

private def box27641_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681612070a96094a964a65496548654a0548193a6918691859154915091409196419031))).map Grid.toRows)
private def box27641_10_gram16_run0 : Option (Grid 12) := box27641_10_gram16_run0Rows.map Grid.ofRows
private theorem box27641_10_gram16_run0_eq : (box27641_10_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681612070a96094a964a65496548654a0548193a6918691859154915091409196419031)) = box27641_10_gram16_run0 := by decide +kernel

private theorem box27641_10_gram16_run : box27641_10_gram15_left.bind (run row27641Orientation.signs 21 0xa087706280917681612070a96094a964a65496548654a0548193a6918691859154915091409196419031) = box27641_10_gram16_run0 :=
  box27641_10_gram16_run0_eq

def box27641_10_gram16 : Tree 12 := .close 21 0xa087706280917681612070a96094a964a65496548654a0548193a6918691859154915091409196419031
private theorem box27641_10_gram16_checked : box27641_10_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram16_run (by decide +kernel)

private def box27641_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram15_right.bind (run row27641Orientation.signs 26 0x7062768171a997a870a8a897a987869180919781a841965070a9a195a095609465b3849381937193539143915091409196419031))).map Grid.toRows)
private def box27641_10_gram17_run0 : Option (Grid 12) := box27641_10_gram17_run0Rows.map Grid.ofRows
private theorem box27641_10_gram17_run0_eq : (box27641_10_gram15_right.bind (run row27641Orientation.signs 26 0x7062768171a997a870a8a897a987869180919781a841965070a9a195a095609465b3849381937193539143915091409196419031)) = box27641_10_gram17_run0 := by decide +kernel

private theorem box27641_10_gram17_run : box27641_10_gram15_right.bind (run row27641Orientation.signs 26 0x7062768171a997a870a8a897a987869180919781a841965070a9a195a095609465b3849381937193539143915091409196419031) = box27641_10_gram17_run0 :=
  box27641_10_gram17_run0_eq

def box27641_10_gram17 : Tree 12 := .close 26 0x7062768171a997a870a8a897a987869180919781a841965070a9a195a095609465b3849381937193539143915091409196419031
private theorem box27641_10_gram17_checked : box27641_10_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram17_run (by decide +kernel)

def box27641_10_gram15 : Tree 12 := .split 5 0x549071a5509175a950a9 1 9 (82268255448321) box27641_10_gram16 box27641_10_gram17
private theorem box27641_10_gram15_checked : box27641_10_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram15_run box27641_10_gram15_left_eq box27641_10_gram15_right_eq box27641_10_gram16_checked box27641_10_gram17_checked

private def box27641_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram14_right.bind (run row27641Orientation.signs 22 0xa910a0877095706297817681612071a5609496548654869154915490965075a8759865b38593859153915091))).map Grid.toRows)
private def box27641_10_gram18_run0 : Option (Grid 12) := box27641_10_gram18_run0Rows.map Grid.ofRows
private theorem box27641_10_gram18_run0_eq : (box27641_10_gram14_right.bind (run row27641Orientation.signs 22 0xa910a0877095706297817681612071a5609496548654869154915490965075a8759865b38593859153915091)) = box27641_10_gram18_run0 := by decide +kernel

private theorem box27641_10_gram18_run : box27641_10_gram14_right.bind (run row27641Orientation.signs 22 0xa910a0877095706297817681612071a5609496548654869154915490965075a8759865b38593859153915091) = box27641_10_gram18_run0 :=
  box27641_10_gram18_run0_eq

def box27641_10_gram18 : Tree 12 := .close 22 0xa910a0877095706297817681612071a5609496548654869154915490965075a8759865b38593859153915091
private theorem box27641_10_gram18_checked : box27641_10_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram18_run (by decide +kernel)

def box27641_10_gram14 : Tree 12 := .split 15 0x71837398a89797a8a8978491a0918091a841a19563946094819343919031 5 9 (-94542577528374) box27641_10_gram15 box27641_10_gram18
private theorem box27641_10_gram14_checked : box27641_10_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram14_run box27641_10_gram14_left_eq box27641_10_gram14_right_eq box27641_10_gram15_checked box27641_10_gram18_checked

def box27641_10_gram12 : Tree 12 := .split 2 0x71a575a9 1 9 (73082236904406) box27641_10_gram13 box27641_10_gram14
private theorem box27641_10_gram12_checked : box27641_10_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram12_run box27641_10_gram12_left_eq box27641_10_gram12_right_eq box27641_10_gram13_checked box27641_10_gram14_checked

private def box27641_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a6519650635097a861a46394609465b37183a6915061a651965063507398a89761a4609465b3a691605196415091506150a997a861a4a691a091a8417598a1958591))).map Grid.toRows)
private def box27641_10_gram19_run0 : Option (Grid 12) := box27641_10_gram19_run0Rows.map Grid.ofRows
private theorem box27641_10_gram19_run0_eq : (box27641_10_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a6519650635097a861a46394609465b37183a6915061a651965063507398a89761a4609465b3a691605196415091506150a997a861a4a691a091a8417598a1958591)) = box27641_10_gram19_run0 := by decide +kernel

private def box27641_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram19_run0.bind (run row27641Orientation.signs 3 0x61a465b3a651))).map Grid.toRows)
private def box27641_10_gram19_run32 : Option (Grid 12) := box27641_10_gram19_run32Rows.map Grid.ofRows
private theorem box27641_10_gram19_run32_eq : (box27641_10_gram19_run0.bind (run row27641Orientation.signs 3 0x61a465b3a651)) = box27641_10_gram19_run32 := by decide +kernel

private theorem box27641_10_gram19_run : box27641_10_gram11_right.bind (run row27641Orientation.signs 35 0x61a465b3a6519650635097a861a46394609465b37183a6915061a651965063507398a89761a4609465b3a691605196415091506150a997a861a4a691a091a8417598a1958591) = box27641_10_gram19_run32 :=
  run_from_eq row27641Orientation.signs 32 3 0x61a465b3a6519650635097a861a46394609465b37183a6915061a651965063507398a89761a4609465b3a691605196415091506150a997a861a4a691a091a8417598a1958591 box27641_10_gram19_run0_eq (box27641_10_gram19_run32_eq)

private def box27641_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram19_run32 0 0 1 9 (73082236904406) false).map Grid.toRows)
private def box27641_10_gram19_left : Option (Grid 12) := box27641_10_gram19_leftRows.map Grid.ofRows
private theorem box27641_10_gram19_left_eq : splitChild? row27641Orientation.signs box27641_10_gram19_run32 0 0 1 9 (73082236904406) false = box27641_10_gram19_left := by decide +kernel

private def box27641_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram19_run32 0 0 1 9 (73082236904406) true).map Grid.toRows)
private def box27641_10_gram19_right : Option (Grid 12) := box27641_10_gram19_rightRows.map Grid.ofRows
private theorem box27641_10_gram19_right_eq : splitChild? row27641Orientation.signs box27641_10_gram19_run32 0 0 1 9 (73082236904406) true = box27641_10_gram19_right := by decide +kernel

private def box27641_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram19_left.bind (run row27641Orientation.signs 5 0x65b36591539196516350))).map Grid.toRows)
private def box27641_10_gram20_run0 : Option (Grid 12) := box27641_10_gram20_run0Rows.map Grid.ofRows
private theorem box27641_10_gram20_run0_eq : (box27641_10_gram19_left.bind (run row27641Orientation.signs 5 0x65b36591539196516350)) = box27641_10_gram20_run0 := by decide +kernel

private theorem box27641_10_gram20_run : box27641_10_gram19_left.bind (run row27641Orientation.signs 5 0x65b36591539196516350) = box27641_10_gram20_run0 :=
  box27641_10_gram20_run0_eq

def box27641_10_gram20 : Tree 12 := .close 5 0x65b36591539196516350
private theorem box27641_10_gram20_checked : box27641_10_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram20_run (by decide +kernel)

private def box27641_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram19_right.bind (run row27641Orientation.signs 25 0xa087a0957095a964706280917681a651a8417190612086b9759871a5b8957095609485938193a69186915391509196519031))).map Grid.toRows)
private def box27641_10_gram21_run0 : Option (Grid 12) := box27641_10_gram21_run0Rows.map Grid.ofRows
private theorem box27641_10_gram21_run0_eq : (box27641_10_gram19_right.bind (run row27641Orientation.signs 25 0xa087a0957095a964706280917681a651a8417190612086b9759871a5b8957095609485938193a69186915391509196519031)) = box27641_10_gram21_run0 := by decide +kernel

private theorem box27641_10_gram21_run : box27641_10_gram19_right.bind (run row27641Orientation.signs 25 0xa087a0957095a964706280917681a651a8417190612086b9759871a5b8957095609485938193a69186915391509196519031) = box27641_10_gram21_run0 :=
  box27641_10_gram21_run0_eq

def box27641_10_gram21 : Tree 12 := .close 25 0xa087a0957095a964706280917681a651a8417190612086b9759871a5b8957095609485938193a69186915391509196519031
private theorem box27641_10_gram21_checked : box27641_10_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram21_run (by decide +kernel)

def box27641_10_gram19 : Tree 12 := .split 35 0x61a465b3a6519650635097a861a46394609465b37183a6915061a651965063507398a89761a4609465b3a691605196415091506150a997a861a4a691a091a8417598a1958591 1 9 (73082236904406) box27641_10_gram20 box27641_10_gram21
private theorem box27641_10_gram19_checked : box27641_10_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram19_run box27641_10_gram19_left_eq box27641_10_gram19_right_eq box27641_10_gram20_checked box27641_10_gram21_checked

def box27641_10_gram11 : Tree 12 := .split 13 0x97a8403181938643a051a84165b96394a1949184849343919641 5 9 (-84523026290642) box27641_10_gram12 box27641_10_gram19
private theorem box27641_10_gram11_checked : box27641_10_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram11_run box27641_10_gram11_left_eq box27641_10_gram11_right_eq box27641_10_gram12_checked box27641_10_gram19_checked

private def box27641_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091))).map Grid.toRows)
private def box27641_10_gram22_run0 : Option (Grid 12) := box27641_10_gram22_run0Rows.map Grid.ofRows
private theorem box27641_10_gram22_run0_eq : (box27641_10_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091)) = box27641_10_gram22_run0 := by decide +kernel

private theorem box27641_10_gram22_run : box27641_10_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091) = box27641_10_gram22_run0 :=
  box27641_10_gram22_run0_eq

private def box27641_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram22_run0 0 0 5 9 (-84523026290642) false).map Grid.toRows)
private def box27641_10_gram22_left : Option (Grid 12) := box27641_10_gram22_leftRows.map Grid.ofRows
private theorem box27641_10_gram22_left_eq : splitChild? row27641Orientation.signs box27641_10_gram22_run0 0 0 5 9 (-84523026290642) false = box27641_10_gram22_left := by decide +kernel

private def box27641_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram22_run0 0 0 5 9 (-84523026290642) true).map Grid.toRows)
private def box27641_10_gram22_right : Option (Grid 12) := box27641_10_gram22_rightRows.map Grid.ofRows
private theorem box27641_10_gram22_right_eq : splitChild? row27641Orientation.signs box27641_10_gram22_run0 0 0 5 9 (-84523026290642) true = box27641_10_gram22_right := by decide +kernel

private def box27641_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195))).map Grid.toRows)
private def box27641_10_gram23_run0 : Option (Grid 12) := box27641_10_gram23_run0Rows.map Grid.ofRows
private theorem box27641_10_gram23_run0_eq : (box27641_10_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195)) = box27641_10_gram23_run0 := by decide +kernel

private theorem box27641_10_gram23_run : box27641_10_gram22_left.bind (run row27641Orientation.signs 3 0x71a575a9a195) = box27641_10_gram23_run0 :=
  box27641_10_gram23_run0_eq

private def box27641_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram23_run0 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27641_10_gram23_left : Option (Grid 12) := box27641_10_gram23_leftRows.map Grid.ofRows
private theorem box27641_10_gram23_left_eq : splitChild? row27641Orientation.signs box27641_10_gram23_run0 0 0 1 9 (110466002830160) false = box27641_10_gram23_left := by decide +kernel

private def box27641_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram23_run0 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27641_10_gram23_right : Option (Grid 12) := box27641_10_gram23_rightRows.map Grid.ofRows
private theorem box27641_10_gram23_right_eq : splitChild? row27641Orientation.signs box27641_10_gram23_run0 0 0 1 9 (110466002830160) true = box27641_10_gram23_right := by decide +kernel

private def box27641_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram23_left.bind (run row27641Orientation.signs 18 0x719397a87398a8978641b8a997a8a987609484918091a841a341403181934391a0919031))).map Grid.toRows)
private def box27641_10_gram24_run0 : Option (Grid 12) := box27641_10_gram24_run0Rows.map Grid.ofRows
private theorem box27641_10_gram24_run0_eq : (box27641_10_gram23_left.bind (run row27641Orientation.signs 18 0x719397a87398a8978641b8a997a8a987609484918091a841a341403181934391a0919031)) = box27641_10_gram24_run0 := by decide +kernel

private theorem box27641_10_gram24_run : box27641_10_gram23_left.bind (run row27641Orientation.signs 18 0x719397a87398a8978641b8a997a8a987609484918091a841a341403181934391a0919031) = box27641_10_gram24_run0 :=
  box27641_10_gram24_run0_eq

private def box27641_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram24_run0 0 0 5 9 (-94542577528374) false).map Grid.toRows)
private def box27641_10_gram24_left : Option (Grid 12) := box27641_10_gram24_leftRows.map Grid.ofRows
private theorem box27641_10_gram24_left_eq : splitChild? row27641Orientation.signs box27641_10_gram24_run0 0 0 5 9 (-94542577528374) false = box27641_10_gram24_left := by decide +kernel

private def box27641_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram24_run0 0 0 5 9 (-94542577528374) true).map Grid.toRows)
private def box27641_10_gram24_right : Option (Grid 12) := box27641_10_gram24_rightRows.map Grid.ofRows
private theorem box27641_10_gram24_right_eq : splitChild? row27641Orientation.signs box27641_10_gram24_run0 0 0 5 9 (-94542577528374) true = box27641_10_gram24_right := by decide +kernel

private def box27641_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram24_left.bind (run row27641Orientation.signs 21 0x80a77062768171a970a997a8a897a98786919781a051a84171ba86b9b7a9ba95b895b195a19585935091))).map Grid.toRows)
private def box27641_10_gram25_run0 : Option (Grid 12) := box27641_10_gram25_run0Rows.map Grid.ofRows
private theorem box27641_10_gram25_run0_eq : (box27641_10_gram24_left.bind (run row27641Orientation.signs 21 0x80a77062768171a970a997a8a897a98786919781a051a84171ba86b9b7a9ba95b895b195a19585935091)) = box27641_10_gram25_run0 := by decide +kernel

private theorem box27641_10_gram25_run : box27641_10_gram24_left.bind (run row27641Orientation.signs 21 0x80a77062768171a970a997a8a897a98786919781a051a84171ba86b9b7a9ba95b895b195a19585935091) = box27641_10_gram25_run0 :=
  box27641_10_gram25_run0_eq

def box27641_10_gram25 : Tree 12 := .close 21 0x80a77062768171a970a997a8a897a98786919781a051a84171ba86b9b7a9ba95b895b195a19585935091
private theorem box27641_10_gram25_checked : box27641_10_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram25_run (by decide +kernel)

private def box27641_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram24_right.bind (run row27641Orientation.signs 32 0x706460727681867174a074907130762071a970a97398a0876072706297817681762171a97193978171bab7a970a973987193978171baa98771a571938691a84173ba86b9b7a975a8ba95b895b195a1958593))).map Grid.toRows)
private def box27641_10_gram26_run0 : Option (Grid 12) := box27641_10_gram26_run0Rows.map Grid.ofRows
private theorem box27641_10_gram26_run0_eq : (box27641_10_gram24_right.bind (run row27641Orientation.signs 32 0x706460727681867174a074907130762071a970a97398a0876072706297817681762171a97193978171bab7a970a973987193978171baa98771a571938691a84173ba86b9b7a975a8ba95b895b195a1958593)) = box27641_10_gram26_run0 := by decide +kernel

private def box27641_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram26_run0.bind (run row27641Orientation.signs 9 0x706460727681867174a074907130762071a9))).map Grid.toRows)
private def box27641_10_gram26_run32 : Option (Grid 12) := box27641_10_gram26_run32Rows.map Grid.ofRows
private theorem box27641_10_gram26_run32_eq : (box27641_10_gram26_run0.bind (run row27641Orientation.signs 9 0x706460727681867174a074907130762071a9)) = box27641_10_gram26_run32 := by decide +kernel

private theorem box27641_10_gram26_run : box27641_10_gram24_right.bind (run row27641Orientation.signs 41 0x706460727681867174a074907130762071a970a97398a0876072706297817681762171a97193978171bab7a970a973987193978171baa98771a571938691a84173ba86b9b7a975a8ba95b895b195a1958593) = box27641_10_gram26_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x706460727681867174a074907130762071a970a97398a0876072706297817681762171a97193978171bab7a970a973987193978171baa98771a571938691a84173ba86b9b7a975a8ba95b895b195a1958593 box27641_10_gram26_run0_eq (box27641_10_gram26_run32_eq)

def box27641_10_gram26 : Tree 12 := .close 41 0x706460727681867174a074907130762071a970a97398a0876072706297817681762171a97193978171bab7a970a973987193978171baa98771a571938691a84173ba86b9b7a975a8ba95b895b195a1958593
private theorem box27641_10_gram26_checked : box27641_10_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram26_run (by decide +kernel)

def box27641_10_gram24 : Tree 12 := .split 18 0x719397a87398a8978641b8a997a8a987609484918091a841a341403181934391a0919031 5 9 (-94542577528374) box27641_10_gram25 box27641_10_gram26
private theorem box27641_10_gram24_checked : box27641_10_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram24_run box27641_10_gram24_left_eq box27641_10_gram24_right_eq box27641_10_gram25_checked box27641_10_gram26_checked

private def box27641_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram23_right.bind (run row27641Orientation.signs 24 0x70627681867186417620612086b9b8a971a970a997a8a987ba956094a8414031a19584938193719396b14391a0919031))).map Grid.toRows)
private def box27641_10_gram27_run0 : Option (Grid 12) := box27641_10_gram27_run0Rows.map Grid.ofRows
private theorem box27641_10_gram27_run0_eq : (box27641_10_gram23_right.bind (run row27641Orientation.signs 24 0x70627681867186417620612086b9b8a971a970a997a8a987ba956094a8414031a19584938193719396b14391a0919031)) = box27641_10_gram27_run0 := by decide +kernel

private theorem box27641_10_gram27_run : box27641_10_gram23_right.bind (run row27641Orientation.signs 24 0x70627681867186417620612086b9b8a971a970a997a8a987ba956094a8414031a19584938193719396b14391a0919031) = box27641_10_gram27_run0 :=
  box27641_10_gram27_run0_eq

def box27641_10_gram27 : Tree 12 := .close 24 0x70627681867186417620612086b9b8a971a970a997a8a987ba956094a8414031a19584938193719396b14391a0919031
private theorem box27641_10_gram27_checked : box27641_10_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram27_run (by decide +kernel)

def box27641_10_gram23 : Tree 12 := .split 3 0x71a575a9a195 1 9 (110466002830160) box27641_10_gram24 box27641_10_gram27
private theorem box27641_10_gram23_checked : box27641_10_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram23_run box27641_10_gram23_left_eq box27641_10_gram23_right_eq box27641_10_gram24_checked box27641_10_gram27_checked

private def box27641_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram22_right.bind (run row27641Orientation.signs 5 0x7193739897a8a8978593))).map Grid.toRows)
private def box27641_10_gram28_run0 : Option (Grid 12) := box27641_10_gram28_run0Rows.map Grid.ofRows
private theorem box27641_10_gram28_run0_eq : (box27641_10_gram22_right.bind (run row27641Orientation.signs 5 0x7193739897a8a8978593)) = box27641_10_gram28_run0 := by decide +kernel

private theorem box27641_10_gram28_run : box27641_10_gram22_right.bind (run row27641Orientation.signs 5 0x7193739897a8a8978593) = box27641_10_gram28_run0 :=
  box27641_10_gram28_run0_eq

private def box27641_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram28_run0 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27641_10_gram28_left : Option (Grid 12) := box27641_10_gram28_leftRows.map Grid.ofRows
private theorem box27641_10_gram28_left_eq : splitChild? row27641Orientation.signs box27641_10_gram28_run0 0 0 1 9 (110466002830160) false = box27641_10_gram28_left := by decide +kernel

private def box27641_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram28_run0 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27641_10_gram28_right : Option (Grid 12) := box27641_10_gram28_rightRows.map Grid.ofRows
private theorem box27641_10_gram28_right_eq : splitChild? row27641Orientation.signs box27641_10_gram28_run0 0 0 1 9 (110466002830160) true = box27641_10_gram28_right := by decide +kernel

private def box27641_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram28_left.bind (run row27641Orientation.signs 32 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a8417398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a571939781759871a56094859180918641403175988193859143919031))).map Grid.toRows)
private def box27641_10_gram29_run0 : Option (Grid 12) := box27641_10_gram29_run0Rows.map Grid.ofRows
private theorem box27641_10_gram29_run0_eq : (box27641_10_gram28_left.bind (run row27641Orientation.signs 32 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a8417398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a571939781759871a56094859180918641403175988193859143919031)) = box27641_10_gram29_run0 := by decide +kernel

private def box27641_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram29_run0.bind (run row27641Orientation.signs 32 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a841))).map Grid.toRows)
private def box27641_10_gram29_run32 : Option (Grid 12) := box27641_10_gram29_run32Rows.map Grid.ofRows
private theorem box27641_10_gram29_run32_eq : (box27641_10_gram29_run0.bind (run row27641Orientation.signs 32 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a841)) = box27641_10_gram29_run32 := by decide +kernel

private def box27641_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram29_run32.bind (run row27641Orientation.signs 1 0x8064))).map Grid.toRows)
private def box27641_10_gram29_run64 : Option (Grid 12) := box27641_10_gram29_run64Rows.map Grid.ofRows
private theorem box27641_10_gram29_run64_eq : (box27641_10_gram29_run32.bind (run row27641Orientation.signs 1 0x8064)) = box27641_10_gram29_run64 := by decide +kernel

private theorem box27641_10_gram29_run : box27641_10_gram28_left.bind (run row27641Orientation.signs 65 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a8417398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a571939781759871a56094859180918641403175988193859143919031) = box27641_10_gram29_run64 :=
  run_from_eq row27641Orientation.signs 32 33 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a8417398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a571939781759871a56094859180918641403175988193859143919031 box27641_10_gram29_run0_eq (run_from_eq row27641Orientation.signs 32 1 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a841 box27641_10_gram29_run32_eq (box27641_10_gram29_run64_eq))

def box27641_10_gram29 : Tree 12 := .close 65 0x80646072869176919781968186717130762073a971a970a97398a387a187a0877062769173919781a841a341a94071a9a097a187a087719370627691a0919781a8417398a89771a57193978175a9739871a57193978175a9739871a57193978175a9739871a571939781759871a56094859180918641403175988193859143919031
private theorem box27641_10_gram29_checked : box27641_10_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram29_run (by decide +kernel)

private def box27641_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram28_right.bind (run row27641Orientation.signs 32 0x7062768186717621762071a970a9a09771a5a1937193978370628691864176212160612086b9b8a975a973a970a997a8a398a9876094a841a3414031a19584938193719396b14391a0919031))).map Grid.toRows)
private def box27641_10_gram30_run0 : Option (Grid 12) := box27641_10_gram30_run0Rows.map Grid.ofRows
private theorem box27641_10_gram30_run0_eq : (box27641_10_gram28_right.bind (run row27641Orientation.signs 32 0x7062768186717621762071a970a9a09771a5a1937193978370628691864176212160612086b9b8a975a973a970a997a8a398a9876094a841a3414031a19584938193719396b14391a0919031)) = box27641_10_gram30_run0 := by decide +kernel

private def box27641_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram30_run0.bind (run row27641Orientation.signs 6 0x7062768186717621762071a9))).map Grid.toRows)
private def box27641_10_gram30_run32 : Option (Grid 12) := box27641_10_gram30_run32Rows.map Grid.ofRows
private theorem box27641_10_gram30_run32_eq : (box27641_10_gram30_run0.bind (run row27641Orientation.signs 6 0x7062768186717621762071a9)) = box27641_10_gram30_run32 := by decide +kernel

private theorem box27641_10_gram30_run : box27641_10_gram28_right.bind (run row27641Orientation.signs 38 0x7062768186717621762071a970a9a09771a5a1937193978370628691864176212160612086b9b8a975a973a970a997a8a398a9876094a841a3414031a19584938193719396b14391a0919031) = box27641_10_gram30_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x7062768186717621762071a970a9a09771a5a1937193978370628691864176212160612086b9b8a975a973a970a997a8a398a9876094a841a3414031a19584938193719396b14391a0919031 box27641_10_gram30_run0_eq (box27641_10_gram30_run32_eq)

def box27641_10_gram30 : Tree 12 := .close 38 0x7062768186717621762071a970a9a09771a5a1937193978370628691864176212160612086b9b8a975a973a970a997a8a398a9876094a841a3414031a19584938193719396b14391a0919031
private theorem box27641_10_gram30_checked : box27641_10_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram30_run (by decide +kernel)

def box27641_10_gram28 : Tree 12 := .split 5 0x7193739897a8a8978593 1 9 (110466002830160) box27641_10_gram29 box27641_10_gram30
private theorem box27641_10_gram28_checked : box27641_10_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram28_run box27641_10_gram28_left_eq box27641_10_gram28_right_eq box27641_10_gram29_checked box27641_10_gram30_checked

def box27641_10_gram22 : Tree 12 := .split 9 0x7183739897a8a051a841a195819396b15091 5 9 (-84523026290642) box27641_10_gram23 box27641_10_gram28
private theorem box27641_10_gram22_checked : box27641_10_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram22_run box27641_10_gram22_left_eq box27641_10_gram22_right_eq box27641_10_gram23_checked box27641_10_gram28_checked

def box27641_10_gram10 : Tree 12 := .split 1 0x8593 1 9 (91454273992237) box27641_10_gram11 box27641_10_gram22
private theorem box27641_10_gram10_checked : box27641_10_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram10_run box27641_10_gram10_left_eq box27641_10_gram10_right_eq box27641_10_gram11_checked box27641_10_gram22_checked

private theorem box27641_10_gram31_run : box27641_10_gram9_right.bind (run row27641Orientation.signs 0 0x0) = box27641_10_gram9_right :=
  run_from_zero row27641Orientation.signs 0 box27641_10_gram9_right

private def box27641_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram9_right 0 0 1 9 (91454273992237) false).map Grid.toRows)
private def box27641_10_gram31_left : Option (Grid 12) := box27641_10_gram31_leftRows.map Grid.ofRows
private theorem box27641_10_gram31_left_eq : splitChild? row27641Orientation.signs box27641_10_gram9_right 0 0 1 9 (91454273992237) false = box27641_10_gram31_left := by decide +kernel

private def box27641_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram9_right 0 0 1 9 (91454273992237) true).map Grid.toRows)
private def box27641_10_gram31_right : Option (Grid 12) := box27641_10_gram31_rightRows.map Grid.ofRows
private theorem box27641_10_gram31_right_eq : splitChild? row27641Orientation.signs box27641_10_gram9_right 0 0 1 9 (91454273992237) true = box27641_10_gram31_right := by decide +kernel

private def box27641_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram31_left.bind (run row27641Orientation.signs 15 0x619565a491a461a4a194a96496a1a691a6515490a195a194659150919641))).map Grid.toRows)
private def box27641_10_gram32_run0 : Option (Grid 12) := box27641_10_gram32_run0Rows.map Grid.ofRows
private theorem box27641_10_gram32_run0_eq : (box27641_10_gram31_left.bind (run row27641Orientation.signs 15 0x619565a491a461a4a194a96496a1a691a6515490a195a194659150919641)) = box27641_10_gram32_run0 := by decide +kernel

private theorem box27641_10_gram32_run : box27641_10_gram31_left.bind (run row27641Orientation.signs 15 0x619565a491a461a4a194a96496a1a691a6515490a195a194659150919641) = box27641_10_gram32_run0 :=
  box27641_10_gram32_run0_eq

def box27641_10_gram32 : Tree 12 := .close 15 0x619565a491a461a4a194a96496a1a691a6515490a195a194659150919641
private theorem box27641_10_gram32_checked : box27641_10_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram32_run (by decide +kernel)

private def box27641_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram31_right.bind (run row27641Orientation.signs 13 0x7183739897a880915061a841a34140316094819396b143919031))).map Grid.toRows)
private def box27641_10_gram33_run0 : Option (Grid 12) := box27641_10_gram33_run0Rows.map Grid.ofRows
private theorem box27641_10_gram33_run0_eq : (box27641_10_gram31_right.bind (run row27641Orientation.signs 13 0x7183739897a880915061a841a34140316094819396b143919031)) = box27641_10_gram33_run0 := by decide +kernel

private theorem box27641_10_gram33_run : box27641_10_gram31_right.bind (run row27641Orientation.signs 13 0x7183739897a880915061a841a34140316094819396b143919031) = box27641_10_gram33_run0 :=
  box27641_10_gram33_run0_eq

private def box27641_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram33_run0 0 0 5 9 (-44444821339714) false).map Grid.toRows)
private def box27641_10_gram33_left : Option (Grid 12) := box27641_10_gram33_leftRows.map Grid.ofRows
private theorem box27641_10_gram33_left_eq : splitChild? row27641Orientation.signs box27641_10_gram33_run0 0 0 5 9 (-44444821339714) false = box27641_10_gram33_left := by decide +kernel

private def box27641_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram33_run0 0 0 5 9 (-44444821339714) true).map Grid.toRows)
private def box27641_10_gram33_right : Option (Grid 12) := box27641_10_gram33_rightRows.map Grid.ofRows
private theorem box27641_10_gram33_right_eq : splitChild? row27641Orientation.signs box27641_10_gram33_run0 0 0 5 9 (-44444821339714) true = box27641_10_gram33_right := by decide +kernel

private def box27641_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram33_left.bind (run row27641Orientation.signs 13 0x718375987398a89797a886b1a051a84186b9b895b195a1958593))).map Grid.toRows)
private def box27641_10_gram34_run0 : Option (Grid 12) := box27641_10_gram34_run0Rows.map Grid.ofRows
private theorem box27641_10_gram34_run0_eq : (box27641_10_gram33_left.bind (run row27641Orientation.signs 13 0x718375987398a89797a886b1a051a84186b9b895b195a1958593)) = box27641_10_gram34_run0 := by decide +kernel

private theorem box27641_10_gram34_run : box27641_10_gram33_left.bind (run row27641Orientation.signs 13 0x718375987398a89797a886b1a051a84186b9b895b195a1958593) = box27641_10_gram34_run0 :=
  box27641_10_gram34_run0_eq

private def box27641_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram34_run0 0 0 1 9 (110466002830160) false).map Grid.toRows)
private def box27641_10_gram34_left : Option (Grid 12) := box27641_10_gram34_leftRows.map Grid.ofRows
private theorem box27641_10_gram34_left_eq : splitChild? row27641Orientation.signs box27641_10_gram34_run0 0 0 1 9 (110466002830160) false = box27641_10_gram34_left := by decide +kernel

private def box27641_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram34_run0 0 0 1 9 (110466002830160) true).map Grid.toRows)
private def box27641_10_gram34_right : Option (Grid 12) := box27641_10_gram34_rightRows.map Grid.ofRows
private theorem box27641_10_gram34_right_eq : splitChild? row27641Orientation.signs box27641_10_gram34_run0 0 0 1 9 (110466002830160) true = box27641_10_gram34_right := by decide +kernel

private def box27641_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram34_left.bind (run row27641Orientation.signs 32 0x876186707620612086b971a970a9a187a08771a5a195a0956094a964965471937062a891549180919781a6817681a65160514031759871a5a195609485935493819386915391439150919031))).map Grid.toRows)
private def box27641_10_gram35_run0 : Option (Grid 12) := box27641_10_gram35_run0Rows.map Grid.ofRows
private theorem box27641_10_gram35_run0_eq : (box27641_10_gram34_left.bind (run row27641Orientation.signs 32 0x876186707620612086b971a970a9a187a08771a5a195a0956094a964965471937062a891549180919781a6817681a65160514031759871a5a195609485935493819386915391439150919031)) = box27641_10_gram35_run0 := by decide +kernel

private def box27641_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram35_run0.bind (run row27641Orientation.signs 6 0x876186707620612086b971a9))).map Grid.toRows)
private def box27641_10_gram35_run32 : Option (Grid 12) := box27641_10_gram35_run32Rows.map Grid.ofRows
private theorem box27641_10_gram35_run32_eq : (box27641_10_gram35_run0.bind (run row27641Orientation.signs 6 0x876186707620612086b971a9)) = box27641_10_gram35_run32 := by decide +kernel

private theorem box27641_10_gram35_run : box27641_10_gram34_left.bind (run row27641Orientation.signs 38 0x876186707620612086b971a970a9a187a08771a5a195a0956094a964965471937062a891549180919781a6817681a65160514031759871a5a195609485935493819386915391439150919031) = box27641_10_gram35_run32 :=
  run_from_eq row27641Orientation.signs 32 6 0x876186707620612086b971a970a9a187a08771a5a195a0956094a964965471937062a891549180919781a6817681a65160514031759871a5a195609485935493819386915391439150919031 box27641_10_gram35_run0_eq (box27641_10_gram35_run32_eq)

def box27641_10_gram35 : Tree 12 := .close 38 0x876186707620612086b971a970a9a187a08771a5a195a0956094a964965471937062a891549180919781a6817681a65160514031759871a5a195609485935493819386915391439150919031
private theorem box27641_10_gram35_checked : box27641_10_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram35_run (by decide +kernel)

private def box27641_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram34_right.bind (run row27641Orientation.signs 32 0xa950a94050a940a880a7a897a087a09570959753706276815341612075a997a87398a897a98771a560949654719386b18691549180919781a84140315490759871a5b895b195a195859384938193719396b15391439150919031))).map Grid.toRows)
private def box27641_10_gram36_run0 : Option (Grid 12) := box27641_10_gram36_run0Rows.map Grid.ofRows
private theorem box27641_10_gram36_run0_eq : (box27641_10_gram34_right.bind (run row27641Orientation.signs 32 0xa950a94050a940a880a7a897a087a09570959753706276815341612075a997a87398a897a98771a560949654719386b18691549180919781a84140315490759871a5b895b195a195859384938193719396b15391439150919031)) = box27641_10_gram36_run0 := by decide +kernel

private def box27641_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram36_run0.bind (run row27641Orientation.signs 13 0xa950a94050a940a880a7a897a087a09570959753706276815341))).map Grid.toRows)
private def box27641_10_gram36_run32 : Option (Grid 12) := box27641_10_gram36_run32Rows.map Grid.ofRows
private theorem box27641_10_gram36_run32_eq : (box27641_10_gram36_run0.bind (run row27641Orientation.signs 13 0xa950a94050a940a880a7a897a087a09570959753706276815341)) = box27641_10_gram36_run32 := by decide +kernel

private theorem box27641_10_gram36_run : box27641_10_gram34_right.bind (run row27641Orientation.signs 45 0xa950a94050a940a880a7a897a087a09570959753706276815341612075a997a87398a897a98771a560949654719386b18691549180919781a84140315490759871a5b895b195a195859384938193719396b15391439150919031) = box27641_10_gram36_run32 :=
  run_from_eq row27641Orientation.signs 32 13 0xa950a94050a940a880a7a897a087a09570959753706276815341612075a997a87398a897a98771a560949654719386b18691549180919781a84140315490759871a5b895b195a195859384938193719396b15391439150919031 box27641_10_gram36_run0_eq (box27641_10_gram36_run32_eq)

def box27641_10_gram36 : Tree 12 := .close 45 0xa950a94050a940a880a7a897a087a09570959753706276815341612075a997a87398a897a98771a560949654719386b18691549180919781a84140315490759871a5b895b195a195859384938193719396b15391439150919031
private theorem box27641_10_gram36_checked : box27641_10_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram36_run (by decide +kernel)

def box27641_10_gram34 : Tree 12 := .split 13 0x718375987398a89797a886b1a051a84186b9b895b195a1958593 1 9 (110466002830160) box27641_10_gram35 box27641_10_gram36
private theorem box27641_10_gram34_checked : box27641_10_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram34_run box27641_10_gram34_left_eq box27641_10_gram34_right_eq box27641_10_gram35_checked box27641_10_gram36_checked

private def box27641_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram33_right.bind (run row27641Orientation.signs 32 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a18771a560946184719386a186919781965086b97598a89796b573a571a5b895a39565a4609496a1a891a6915491a651a05160518541534154907598a19585935091))).map Grid.toRows)
private def box27641_10_gram37_run0 : Option (Grid 12) := box27641_10_gram37_run0Rows.map Grid.ofRows
private theorem box27641_10_gram37_run0_eq : (box27641_10_gram33_right.bind (run row27641Orientation.signs 32 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a18771a560946184719386a186919781965086b97598a89796b573a571a5b895a39565a4609496a1a891a6915491a651a05160518541534154907598a19585935091)) = box27641_10_gram37_run0 := by decide +kernel

private def box27641_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram37_run0.bind (run row27641Orientation.signs 14 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a187))).map Grid.toRows)
private def box27641_10_gram37_run32 : Option (Grid 12) := box27641_10_gram37_run32Rows.map Grid.ofRows
private theorem box27641_10_gram37_run32_eq : (box27641_10_gram37_run0.bind (run row27641Orientation.signs 14 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a187)) = box27641_10_gram37_run32 := by decide +kernel

private theorem box27641_10_gram37_run : box27641_10_gram33_right.bind (run row27641Orientation.signs 46 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a18771a560946184719386a186919781965086b97598a89796b573a571a5b895a39565a4609496a1a891a6915491a651a05160518541534154907598a19585935091) = box27641_10_gram37_run32 :=
  run_from_eq row27641Orientation.signs 32 14 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a18771a560946184719386a186919781965086b97598a89796b573a571a5b895a39565a4609496a1a891a6915491a651a05160518541534154907598a19585935091 box27641_10_gram37_run0_eq (box27641_10_gram37_run32_eq)

def box27641_10_gram37 : Tree 12 := .close 46 0xa087a0957095a964a864706286a1a68196817681a65175a9a897a18771a560946184719386a186919781965086b97598a89796b573a571a5b895a39565a4609496a1a891a6915491a651a05160518541534154907598a19585935091
private theorem box27641_10_gram37_checked : box27641_10_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram37_run (by decide +kernel)

def box27641_10_gram33 : Tree 12 := .split 13 0x7183739897a880915061a841a34140316094819396b143919031 5 9 (-44444821339714) box27641_10_gram34 box27641_10_gram37
private theorem box27641_10_gram33_checked : box27641_10_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram33_run box27641_10_gram33_left_eq box27641_10_gram33_right_eq box27641_10_gram34_checked box27641_10_gram37_checked

def box27641_10_gram31 : Tree 12 := .split 0 0x0 1 9 (91454273992237) box27641_10_gram32 box27641_10_gram33
private theorem box27641_10_gram31_checked : box27641_10_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram31_run box27641_10_gram31_left_eq box27641_10_gram31_right_eq box27641_10_gram32_checked box27641_10_gram33_checked

def box27641_10_gram9 : Tree 12 := .split 1 0xa194 5 9 (-64483923815178) box27641_10_gram10 box27641_10_gram31
theorem box27641_10_gram9_checked : box27641_10_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram9_run box27641_10_gram9_left_eq box27641_10_gram9_right_eq box27641_10_gram10_checked box27641_10_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
