module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram838_run : box27686_8_gram837_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram837_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram837_left

private def box27686_8_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram837_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
private def box27686_8_gram838_left : Option (Grid 12) := box27686_8_gram838_leftRows.map Grid.ofRows
private theorem box27686_8_gram838_left_eq : splitChild? row27686Orientation.signs box27686_8_gram837_left 0 0 1 7 (-88234466724836) false = box27686_8_gram838_left := by decide +kernel

private def box27686_8_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram837_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
private def box27686_8_gram838_right : Option (Grid 12) := box27686_8_gram838_rightRows.map Grid.ofRows
private theorem box27686_8_gram838_right_eq : splitChild? row27686Orientation.signs box27686_8_gram837_left 0 0 1 7 (-88234466724836) true = box27686_8_gram838_right := by decide +kernel

private def box27686_8_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram838_left.bind (run row27686Orientation.signs 9 0x43515471a974507375a1a471437175317031))).map Grid.toRows)
private def box27686_8_gram839_run0 : Option (Grid 12) := box27686_8_gram839_run0Rows.map Grid.ofRows
private theorem box27686_8_gram839_run0_eq : (box27686_8_gram838_left.bind (run row27686Orientation.signs 9 0x43515471a974507375a1a471437175317031)) = box27686_8_gram839_run0 := by decide +kernel

private theorem box27686_8_gram839_run : box27686_8_gram838_left.bind (run row27686Orientation.signs 9 0x43515471a974507375a1a471437175317031) = box27686_8_gram839_run0 :=
  box27686_8_gram839_run0_eq

private def box27686_8_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram839_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram839_left : Option (Grid 12) := box27686_8_gram839_leftRows.map Grid.ofRows
private theorem box27686_8_gram839_left_eq : splitChild? row27686Orientation.signs box27686_8_gram839_run0 0 0 1 10 (135120817922785) false = box27686_8_gram839_left := by decide +kernel

private def box27686_8_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram839_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram839_right : Option (Grid 12) := box27686_8_gram839_rightRows.map Grid.ofRows
private theorem box27686_8_gram839_right_eq : splitChild? row27686Orientation.signs box27686_8_gram839_run0 0 0 1 10 (135120817922785) true = box27686_8_gram839_right := by decide +kernel

private def box27686_8_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram839_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_8_gram840_run0 : Option (Grid 12) := box27686_8_gram840_run0Rows.map Grid.ofRows
private theorem box27686_8_gram840_run0_eq : (box27686_8_gram839_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051)) = box27686_8_gram840_run0 := by decide +kernel

private theorem box27686_8_gram840_run : box27686_8_gram839_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051) = box27686_8_gram840_run0 :=
  box27686_8_gram840_run0_eq

private def box27686_8_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram840_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram840_left : Option (Grid 12) := box27686_8_gram840_leftRows.map Grid.ofRows
private theorem box27686_8_gram840_left_eq : splitChild? row27686Orientation.signs box27686_8_gram840_run0 0 0 3 7 (72908962913483) false = box27686_8_gram840_left := by decide +kernel

private def box27686_8_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram840_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram840_right : Option (Grid 12) := box27686_8_gram840_rightRows.map Grid.ofRows
private theorem box27686_8_gram840_right_eq : splitChild? row27686Orientation.signs box27686_8_gram840_run0 0 0 3 7 (72908962913483) true = box27686_8_gram840_right := by decide +kernel

private def box27686_8_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram840_left.bind (run row27686Orientation.signs 32 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a9838073a34198a087a0a4908490a980a94080a4a0848493807398a087a084a0983084a5a9838573807387a098308073a3415431403187a0a940a073807343717031))).map Grid.toRows)
private def box27686_8_gram841_run0 : Option (Grid 12) := box27686_8_gram841_run0Rows.map Grid.ofRows
private theorem box27686_8_gram841_run0_eq : (box27686_8_gram840_left.bind (run row27686Orientation.signs 32 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a9838073a34198a087a0a4908490a980a94080a4a0848493807398a087a084a0983084a5a9838573807387a098308073a3415431403187a0a940a073807343717031)) = box27686_8_gram841_run0 := by decide +kernel

private def box27686_8_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram841_run0.bind (run row27686Orientation.signs 14 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a983))).map Grid.toRows)
private def box27686_8_gram841_run32 : Option (Grid 12) := box27686_8_gram841_run32Rows.map Grid.ofRows
private theorem box27686_8_gram841_run32_eq : (box27686_8_gram841_run0.bind (run row27686Orientation.signs 14 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a983)) = box27686_8_gram841_run32 := by decide +kernel

private theorem box27686_8_gram841_run : box27686_8_gram840_left.bind (run row27686Orientation.signs 46 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a9838073a34198a087a0a4908490a980a94080a4a0848493807398a087a084a0983084a5a9838573807387a098308073a3415431403187a0a940a073807343717031) = box27686_8_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a9838073a34198a087a0a4908490a980a94080a4a0848493807398a087a084a0983084a5a9838573807387a098308073a3415431403187a0a940a073807343717031 box27686_8_gram841_run0_eq (box27686_8_gram841_run32_eq)

def box27686_8_gram841 : Tree 12 := .close 46 0x90a890a4a084a9838073a34187a0a4908490a94090a8a398a084a9838073a34198a087a0a4908490a980a94080a4a0848493807398a087a084a0983084a5a9838573807387a098308073a3415431403187a0a940a073807343717031
private theorem box27686_8_gram841_checked : box27686_8_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram841_run (by decide +kernel)

private def box27686_8_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram840_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031))).map Grid.toRows)
private def box27686_8_gram842_run0 : Option (Grid 12) := box27686_8_gram842_run0Rows.map Grid.ofRows
private theorem box27686_8_gram842_run0_eq : (box27686_8_gram840_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031)) = box27686_8_gram842_run0 := by decide +kernel

private theorem box27686_8_gram842_run : box27686_8_gram840_right.bind (run row27686Orientation.signs 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031) = box27686_8_gram842_run0 :=
  box27686_8_gram842_run0_eq

def box27686_8_gram842 : Tree 12 := .close 14 0xa094a98398a0a940984084a7a3758493a983a0738073873175317031
private theorem box27686_8_gram842_checked : box27686_8_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram842_run (by decide +kernel)

def box27686_8_gram840 : Tree 12 := .split 7 0xa3414031435175a154a1a471a051 3 7 (72908962913483) box27686_8_gram841 box27686_8_gram842
private theorem box27686_8_gram840_checked : box27686_8_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram839_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram840_run box27686_8_gram840_left_eq box27686_8_gram840_right_eq box27686_8_gram841_checked box27686_8_gram842_checked

private def box27686_8_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram839_right.bind (run row27686Orientation.signs 32 0x43a7917498a397a387a38193a9839173a0738073a341403198a0a490a940917497a387a3a983a073807343517051a3415031403198a0a940984084a7a37587a380a38493a983a073547153714351a341a37575a154a1a471a051))).map Grid.toRows)
private def box27686_8_gram843_run0 : Option (Grid 12) := box27686_8_gram843_run0Rows.map Grid.ofRows
private theorem box27686_8_gram843_run0_eq : (box27686_8_gram839_right.bind (run row27686Orientation.signs 32 0x43a7917498a397a387a38193a9839173a0738073a341403198a0a490a940917497a387a3a983a073807343517051a3415031403198a0a940984084a7a37587a380a38493a983a073547153714351a341a37575a154a1a471a051)) = box27686_8_gram843_run0 := by decide +kernel

private def box27686_8_gram843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram843_run0.bind (run row27686Orientation.signs 13 0x43a7917498a397a387a38193a9839173a0738073a341403198a0))).map Grid.toRows)
private def box27686_8_gram843_run32 : Option (Grid 12) := box27686_8_gram843_run32Rows.map Grid.ofRows
private theorem box27686_8_gram843_run32_eq : (box27686_8_gram843_run0.bind (run row27686Orientation.signs 13 0x43a7917498a397a387a38193a9839173a0738073a341403198a0)) = box27686_8_gram843_run32 := by decide +kernel

private theorem box27686_8_gram843_run : box27686_8_gram839_right.bind (run row27686Orientation.signs 45 0x43a7917498a397a387a38193a9839173a0738073a341403198a0a490a940917497a387a3a983a073807343517051a3415031403198a0a940984084a7a37587a380a38493a983a073547153714351a341a37575a154a1a471a051) = box27686_8_gram843_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x43a7917498a397a387a38193a9839173a0738073a341403198a0a490a940917497a387a3a983a073807343517051a3415031403198a0a940984084a7a37587a380a38493a983a073547153714351a341a37575a154a1a471a051 box27686_8_gram843_run0_eq (box27686_8_gram843_run32_eq)

private def box27686_8_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram843_run32 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram843_left : Option (Grid 12) := box27686_8_gram843_leftRows.map Grid.ofRows
private theorem box27686_8_gram843_left_eq : splitChild? row27686Orientation.signs box27686_8_gram843_run32 0 0 3 7 (72908962913483) false = box27686_8_gram843_left := by decide +kernel

private def box27686_8_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram843_run32 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram843_right : Option (Grid 12) := box27686_8_gram843_rightRows.map Grid.ofRows
private theorem box27686_8_gram843_right_eq : splitChild? row27686Orientation.signs box27686_8_gram843_run32 0 0 3 7 (72908962913483) true = box27686_8_gram843_right := by decide +kernel

private def box27686_8_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram843_left.bind (run row27686Orientation.signs 32 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b5738573957153718741a3419031a4908490a940974095b8b39885a743a7a375917498a397a387a375a3b7938193b78385739173a0738073537187417031403184a0a4908490a940))).map Grid.toRows)
private def box27686_8_gram844_run0 : Option (Grid 12) := box27686_8_gram844_run0Rows.map Grid.ofRows
private theorem box27686_8_gram844_run0_eq : (box27686_8_gram843_left.bind (run row27686Orientation.signs 32 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b5738573957153718741a3419031a4908490a940974095b8b39885a743a7a375917498a397a387a375a3b7938193b78385739173a0738073537187417031403184a0a4908490a940)) = box27686_8_gram844_run0 := by decide +kernel

private def box27686_8_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram844_run0.bind (run row27686Orientation.signs 25 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b573857395715371))).map Grid.toRows)
private def box27686_8_gram844_run32 : Option (Grid 12) := box27686_8_gram844_run32Rows.map Grid.ofRows
private theorem box27686_8_gram844_run32_eq : (box27686_8_gram844_run0.bind (run row27686Orientation.signs 25 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b573857395715371)) = box27686_8_gram844_run32 := by decide +kernel

private theorem box27686_8_gram844_run : box27686_8_gram843_left.bind (run row27686Orientation.signs 57 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b5738573957153718741a3419031a4908490a940974095b8b39885a743a7a375917498a397a387a375a3b7938193b78385739173a0738073537187417031403184a0a4908490a940) = box27686_8_gram844_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b5738573957153718741a3419031a4908490a940974095b8b39885a743a7a375917498a397a387a375a3b7938193b78385739173a0738073537187417031403184a0a4908490a940 box27686_8_gram844_run0_eq (box27686_8_gram844_run32_eq)

def box27686_8_gram844 : Tree 12 := .close 57 0x91a4a194917497a3a98391535371a341a490a94095b8b59895a785a743a7a37598a397a387a375a3a983b5738573957153718741a3419031a4908490a940974095b8b39885a743a7a375917498a397a387a375a3b7938193b78385739173a0738073537187417031403184a0a4908490a940
private theorem box27686_8_gram844_checked : box27686_8_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram844_run (by decide +kernel)

private def box27686_8_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram843_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_8_gram845_run0 : Option (Grid 12) := box27686_8_gram845_run0Rows.map Grid.ofRows
private theorem box27686_8_gram845_run0_eq : (box27686_8_gram843_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_8_gram845_run0 := by decide +kernel

private theorem box27686_8_gram845_run : box27686_8_gram843_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_8_gram845_run0 :=
  box27686_8_gram845_run0_eq

def box27686_8_gram845 : Tree 12 := .close 2 0xa1757531
private theorem box27686_8_gram845_checked : box27686_8_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram845_run (by decide +kernel)

def box27686_8_gram843 : Tree 12 := .split 45 0x43a7917498a397a387a38193a9839173a0738073a341403198a0a490a940917497a387a3a983a073807343517051a3415031403198a0a940984084a7a37587a380a38493a983a073547153714351a341a37575a154a1a471a051 3 7 (72908962913483) box27686_8_gram844 box27686_8_gram845
private theorem box27686_8_gram843_checked : box27686_8_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram843_run box27686_8_gram843_left_eq box27686_8_gram843_right_eq box27686_8_gram844_checked box27686_8_gram845_checked

def box27686_8_gram839 : Tree 12 := .split 9 0x43515471a974507375a1a471437175317031 1 10 (135120817922785) box27686_8_gram840 box27686_8_gram843
private theorem box27686_8_gram839_checked : box27686_8_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram838_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram839_run box27686_8_gram839_left_eq box27686_8_gram839_right_eq box27686_8_gram840_checked box27686_8_gram843_checked

private def box27686_8_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram838_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031))).map Grid.toRows)
private def box27686_8_gram846_run0 : Option (Grid 12) := box27686_8_gram846_run0Rows.map Grid.ofRows
private theorem box27686_8_gram846_run0_eq : (box27686_8_gram838_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031)) = box27686_8_gram846_run0 := by decide +kernel

private theorem box27686_8_gram846_run : box27686_8_gram838_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031) = box27686_8_gram846_run0 :=
  box27686_8_gram846_run0_eq

private def box27686_8_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram846_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram846_left : Option (Grid 12) := box27686_8_gram846_leftRows.map Grid.ofRows
private theorem box27686_8_gram846_left_eq : splitChild? row27686Orientation.signs box27686_8_gram846_run0 0 0 1 10 (135120817922785) false = box27686_8_gram846_left := by decide +kernel

private def box27686_8_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram846_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram846_right : Option (Grid 12) := box27686_8_gram846_rightRows.map Grid.ofRows
private theorem box27686_8_gram846_right_eq : splitChild? row27686Orientation.signs box27686_8_gram846_run0 0 0 1 10 (135120817922785) true = box27686_8_gram846_right := by decide +kernel

private def box27686_8_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram846_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_8_gram847_run0 : Option (Grid 12) := box27686_8_gram847_run0Rows.map Grid.ofRows
private theorem box27686_8_gram847_run0_eq : (box27686_8_gram846_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_8_gram847_run0 := by decide +kernel

private theorem box27686_8_gram847_run : box27686_8_gram846_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_8_gram847_run0 :=
  box27686_8_gram847_run0_eq

private def box27686_8_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram847_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram847_left : Option (Grid 12) := box27686_8_gram847_leftRows.map Grid.ofRows
private theorem box27686_8_gram847_left_eq : splitChild? row27686Orientation.signs box27686_8_gram847_run0 0 0 3 7 (72908962913483) false = box27686_8_gram847_left := by decide +kernel

private def box27686_8_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram847_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram847_right : Option (Grid 12) := box27686_8_gram847_rightRows.map Grid.ofRows
private theorem box27686_8_gram847_right_eq : splitChild? row27686Orientation.signs box27686_8_gram847_run0 0 0 3 7 (72908962913483) true = box27686_8_gram847_right := by decide +kernel

private def box27686_8_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram847_left.bind (run row27686Orientation.signs 3 0x857340314371))).map Grid.toRows)
private def box27686_8_gram848_run0 : Option (Grid 12) := box27686_8_gram848_run0Rows.map Grid.ofRows
private theorem box27686_8_gram848_run0_eq : (box27686_8_gram847_left.bind (run row27686Orientation.signs 3 0x857340314371)) = box27686_8_gram848_run0 := by decide +kernel

private theorem box27686_8_gram848_run : box27686_8_gram847_left.bind (run row27686Orientation.signs 3 0x857340314371) = box27686_8_gram848_run0 :=
  box27686_8_gram848_run0_eq

private def box27686_8_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram848_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram848_left : Option (Grid 12) := box27686_8_gram848_leftRows.map Grid.ofRows
private theorem box27686_8_gram848_left_eq : splitChild? row27686Orientation.signs box27686_8_gram848_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram848_left := by decide +kernel

private def box27686_8_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram848_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram848_right : Option (Grid 12) := box27686_8_gram848_rightRows.map Grid.ofRows
private theorem box27686_8_gram848_right_eq : splitChild? row27686Orientation.signs box27686_8_gram848_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram848_right := by decide +kernel

private def box27686_8_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram848_left.bind (run row27686Orientation.signs 32 0xa084a0838073a34184a0a49080a4a08487a38493a98380738471a34198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_8_gram849_run0 : Option (Grid 12) := box27686_8_gram849_run0Rows.map Grid.ofRows
private theorem box27686_8_gram849_run0_eq : (box27686_8_gram848_left.bind (run row27686Orientation.signs 32 0xa084a0838073a34184a0a49080a4a08487a38493a98380738471a34198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031)) = box27686_8_gram849_run0 := by decide +kernel

private theorem box27686_8_gram849_run : box27686_8_gram848_left.bind (run row27686Orientation.signs 32 0xa084a0838073a34184a0a49080a4a08487a38493a98380738471a34198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031) = box27686_8_gram849_run0 :=
  box27686_8_gram849_run0_eq

def box27686_8_gram849 : Tree 12 := .close 32 0xa084a0838073a34184a0a49080a4a08487a38493a98380738471a34198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031
private theorem box27686_8_gram849_checked : box27686_8_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram849_run (by decide +kernel)

private def box27686_8_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram848_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a487a187719487938493819397839873917387a14391973181909180984084a791749783807387a1a481874184938193987398a084a0a9409740914087a38493a0738073a341403187a39143a471a371437197317031))).map Grid.toRows)
private def box27686_8_gram850_run0 : Option (Grid 12) := box27686_8_gram850_run0Rows.map Grid.ofRows
private theorem box27686_8_gram850_run0_eq : (box27686_8_gram848_right.bind (run row27686Orientation.signs 32 0x41a884a781a7a487a187719487938493819397839873917387a14391973181909180984084a791749783807387a1a481874184938193987398a084a0a9409740914087a38493a0738073a341403187a39143a471a371437197317031)) = box27686_8_gram850_run0 := by decide +kernel

private def box27686_8_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram850_run0.bind (run row27686Orientation.signs 14 0x41a884a781a7a487a187719487938493819397839873917387a14391))).map Grid.toRows)
private def box27686_8_gram850_run32 : Option (Grid 12) := box27686_8_gram850_run32Rows.map Grid.ofRows
private theorem box27686_8_gram850_run32_eq : (box27686_8_gram850_run0.bind (run row27686Orientation.signs 14 0x41a884a781a7a487a187719487938493819397839873917387a14391)) = box27686_8_gram850_run32 := by decide +kernel

private theorem box27686_8_gram850_run : box27686_8_gram848_right.bind (run row27686Orientation.signs 46 0x41a884a781a7a487a187719487938493819397839873917387a14391973181909180984084a791749783807387a1a481874184938193987398a084a0a9409740914087a38493a0738073a341403187a39143a471a371437197317031) = box27686_8_gram850_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x41a884a781a7a487a187719487938493819397839873917387a14391973181909180984084a791749783807387a1a481874184938193987398a084a0a9409740914087a38493a0738073a341403187a39143a471a371437197317031 box27686_8_gram850_run0_eq (box27686_8_gram850_run32_eq)

def box27686_8_gram850 : Tree 12 := .close 46 0x41a884a781a7a487a187719487938493819397839873917387a14391973181909180984084a791749783807387a1a481874184938193987398a084a0a9409740914087a38493a0738073a341403187a39143a471a371437197317031
private theorem box27686_8_gram850_checked : box27686_8_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram850_run (by decide +kernel)

def box27686_8_gram848 : Tree 12 := .split 3 0x857340314371 1 7 (-76512878925349) box27686_8_gram849 box27686_8_gram850
private theorem box27686_8_gram848_checked : box27686_8_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram847_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram848_run box27686_8_gram848_left_eq box27686_8_gram848_right_eq box27686_8_gram849_checked box27686_8_gram850_checked

private def box27686_8_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram847_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_8_gram851_run0 : Option (Grid 12) := box27686_8_gram851_run0Rows.map Grid.ofRows
private theorem box27686_8_gram851_run0_eq : (box27686_8_gram847_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_8_gram851_run0 := by decide +kernel

private theorem box27686_8_gram851_run : box27686_8_gram847_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_8_gram851_run0 :=
  box27686_8_gram851_run0_eq

private def box27686_8_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram851_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram851_left : Option (Grid 12) := box27686_8_gram851_leftRows.map Grid.ofRows
private theorem box27686_8_gram851_left_eq : splitChild? row27686Orientation.signs box27686_8_gram851_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram851_left := by decide +kernel

private def box27686_8_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram851_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram851_right : Option (Grid 12) := box27686_8_gram851_rightRows.map Grid.ofRows
private theorem box27686_8_gram851_right_eq : splitChild? row27686Orientation.signs box27686_8_gram851_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram851_right := by decide +kernel

private def box27686_8_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram851_left.bind (run row27686Orientation.signs 28 0xa084807387a1849381939843403198a084a08490a940984084a787a380a384939173a073985395439143a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_8_gram852_run0 : Option (Grid 12) := box27686_8_gram852_run0Rows.map Grid.ofRows
private theorem box27686_8_gram852_run0_eq : (box27686_8_gram851_left.bind (run row27686Orientation.signs 28 0xa084807387a1849381939843403198a084a08490a940984084a787a380a384939173a073985395439143a4715471a3715371437175317031)) = box27686_8_gram852_run0 := by decide +kernel

private theorem box27686_8_gram852_run : box27686_8_gram851_left.bind (run row27686Orientation.signs 28 0xa084807387a1849381939843403198a084a08490a940984084a787a380a384939173a073985395439143a4715471a3715371437175317031) = box27686_8_gram852_run0 :=
  box27686_8_gram852_run0_eq

def box27686_8_gram852 : Tree 12 := .close 28 0xa084807387a1849381939843403198a084a08490a940984084a787a380a384939173a073985395439143a4715471a3715371437175317031
private theorem box27686_8_gram852_checked : box27686_8_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram852_run (by decide +kernel)

private def box27686_8_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram851_right.bind (run row27686Orientation.signs 32 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a08491749783a273807387a1874184a0a940a08481938073984387a184a0a49084938193a9838073403198a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_8_gram853_run0 : Option (Grid 12) := box27686_8_gram853_run0Rows.map Grid.ofRows
private theorem box27686_8_gram853_run0_eq : (box27686_8_gram851_right.bind (run row27686Orientation.signs 32 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a08491749783a273807387a1874184a0a940a08481938073984387a184a0a49084938193a9838073403198a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_8_gram853_run0 := by decide +kernel

private def box27686_8_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram853_run0.bind (run row27686Orientation.signs 18 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a0849174))).map Grid.toRows)
private def box27686_8_gram853_run32 : Option (Grid 12) := box27686_8_gram853_run32Rows.map Grid.ofRows
private theorem box27686_8_gram853_run32_eq : (box27686_8_gram853_run0.bind (run row27686Orientation.signs 18 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a0849174)) = box27686_8_gram853_run32 := by decide +kernel

private theorem box27686_8_gram853_run : box27686_8_gram851_right.bind (run row27686Orientation.signs 50 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a08491749783a273807387a1874184a0a940a08481938073984387a184a0a49084938193a9838073403198a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_8_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a08491749783a273807387a1874184a0a940a08481938073984387a184a0a49084938193a9838073403198a0a940984084a787a380a38493a0739143a471a37143717031 box27686_8_gram853_run0_eq (box27686_8_gram853_run32_eq)

def box27686_8_gram853 : Tree 12 := .close 50 0xa084807370a287a1a091a47191a0a4908490a1908190a980984090a884a780a4a08491749783a273807387a1874184a0a940a08481938073984387a184a0a49084938193a9838073403198a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_8_gram853_checked : box27686_8_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram851_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram853_run (by decide +kernel)

def box27686_8_gram851 : Tree 12 := .split 2 0x40314371 1 7 (-76512878925349) box27686_8_gram852 box27686_8_gram853
private theorem box27686_8_gram851_checked : box27686_8_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram847_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram851_run box27686_8_gram851_left_eq box27686_8_gram851_right_eq box27686_8_gram852_checked box27686_8_gram853_checked

def box27686_8_gram847 : Tree 12 := .split 3 0xa051507375a1 3 7 (72908962913483) box27686_8_gram848 box27686_8_gram851
private theorem box27686_8_gram847_checked : box27686_8_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram846_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram847_run box27686_8_gram847_left_eq box27686_8_gram847_right_eq box27686_8_gram848_checked box27686_8_gram851_checked

private def box27686_8_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram846_right.bind (run row27686Orientation.signs 3 0x923061a575a1))).map Grid.toRows)
private def box27686_8_gram854_run0 : Option (Grid 12) := box27686_8_gram854_run0Rows.map Grid.ofRows
private theorem box27686_8_gram854_run0_eq : (box27686_8_gram846_right.bind (run row27686Orientation.signs 3 0x923061a575a1)) = box27686_8_gram854_run0 := by decide +kernel

private theorem box27686_8_gram854_run : box27686_8_gram846_right.bind (run row27686Orientation.signs 3 0x923061a575a1) = box27686_8_gram854_run0 :=
  box27686_8_gram854_run0_eq

private def box27686_8_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram854_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram854_left : Option (Grid 12) := box27686_8_gram854_leftRows.map Grid.ofRows
private theorem box27686_8_gram854_left_eq : splitChild? row27686Orientation.signs box27686_8_gram854_run0 0 0 3 7 (72908962913483) false = box27686_8_gram854_left := by decide +kernel

private def box27686_8_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram854_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram854_right : Option (Grid 12) := box27686_8_gram854_rightRows.map Grid.ofRows
private theorem box27686_8_gram854_right_eq : splitChild? row27686Orientation.signs box27686_8_gram854_run0 0 0 3 7 (72908962913483) true = box27686_8_gram854_right := by decide +kernel

private theorem box27686_8_gram855_run : box27686_8_gram854_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram854_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram854_left

private def box27686_8_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram854_left 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram855_left : Option (Grid 12) := box27686_8_gram855_leftRows.map Grid.ofRows
private theorem box27686_8_gram855_left_eq : splitChild? row27686Orientation.signs box27686_8_gram854_left 0 0 1 7 (-76512878925349) false = box27686_8_gram855_left := by decide +kernel

private def box27686_8_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram854_left 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram855_right : Option (Grid 12) := box27686_8_gram855_rightRows.map Grid.ofRows
private theorem box27686_8_gram855_right_eq : splitChild? row27686Orientation.signs box27686_8_gram854_left 0 0 1 7 (-76512878925349) true = box27686_8_gram855_right := by decide +kernel

private def box27686_8_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram855_left.bind (run row27686Orientation.signs 19 0x8793a94098409740849340313270984084a787a38493a07380735073a471a371437197317031))).map Grid.toRows)
private def box27686_8_gram856_run0 : Option (Grid 12) := box27686_8_gram856_run0Rows.map Grid.ofRows
private theorem box27686_8_gram856_run0_eq : (box27686_8_gram855_left.bind (run row27686Orientation.signs 19 0x8793a94098409740849340313270984084a787a38493a07380735073a471a371437197317031)) = box27686_8_gram856_run0 := by decide +kernel

private theorem box27686_8_gram856_run : box27686_8_gram855_left.bind (run row27686Orientation.signs 19 0x8793a94098409740849340313270984084a787a38493a07380735073a471a371437197317031) = box27686_8_gram856_run0 :=
  box27686_8_gram856_run0_eq

private def box27686_8_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram856_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram856_left : Option (Grid 12) := box27686_8_gram856_leftRows.map Grid.ofRows
private theorem box27686_8_gram856_left_eq : splitChild? row27686Orientation.signs box27686_8_gram856_run0 0 0 1 10 (146842405722272) false = box27686_8_gram856_left := by decide +kernel

private def box27686_8_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram856_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram856_right : Option (Grid 12) := box27686_8_gram856_rightRows.map Grid.ofRows
private theorem box27686_8_gram856_right_eq : splitChild? row27686Orientation.signs box27686_8_gram856_run0 0 0 1 10 (146842405722272) true = box27686_8_gram856_right := by decide +kernel

private def box27686_8_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram856_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_8_gram857_run0 : Option (Grid 12) := box27686_8_gram857_run0Rows.map Grid.ofRows
private theorem box27686_8_gram857_run0_eq : (box27686_8_gram856_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341)) = box27686_8_gram857_run0 := by decide +kernel

private theorem box27686_8_gram857_run : box27686_8_gram856_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341) = box27686_8_gram857_run0 :=
  box27686_8_gram857_run0_eq

def box27686_8_gram857 : Tree 12 := .close 11 0x93a898a3a983a341a940984084a787a3a471a051a341
private theorem box27686_8_gram857_checked : box27686_8_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram856_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram857_run (by decide +kernel)

private def box27686_8_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram856_right.bind (run row27686Orientation.signs 32 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a782a761a587a390a3879384938193a983a273217380739143a3414031a62132a021a0a94098409740914084a743a761a587a390a3a983a273a073a471a051a341))).map Grid.toRows)
private def box27686_8_gram858_run0 : Option (Grid 12) := box27686_8_gram858_run0Rows.map Grid.ofRows
private theorem box27686_8_gram858_run0_eq : (box27686_8_gram856_right.bind (run row27686Orientation.signs 32 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a782a761a587a390a3879384938193a983a273217380739143a3414031a62132a021a0a94098409740914084a743a761a587a390a3a983a273a073a471a051a341)) = box27686_8_gram858_run0 := by decide +kernel

private def box27686_8_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram858_run0.bind (run row27686Orientation.signs 15 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a7))).map Grid.toRows)
private def box27686_8_gram858_run32 : Option (Grid 12) := box27686_8_gram858_run32Rows.map Grid.ofRows
private theorem box27686_8_gram858_run32_eq : (box27686_8_gram858_run0.bind (run row27686Orientation.signs 15 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a7)) = box27686_8_gram858_run32 := by decide +kernel

private theorem box27686_8_gram858_run : box27686_8_gram856_right.bind (run row27686Orientation.signs 47 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a782a761a587a390a3879384938193a983a273217380739143a3414031a62132a021a0a94098409740914084a743a761a587a390a3a983a273a073a471a051a341) = box27686_8_gram858_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a782a761a587a390a3879384938193a983a273217380739143a3414031a62132a021a0a94098409740914084a743a761a587a390a3a983a273a073a471a051a341 box27686_8_gram858_run0_eq (box27686_8_gram858_run32_eq)

def box27686_8_gram858 : Tree 12 := .close 47 0x98b696a598a395a3a9839571a341a621862182a0a490a940984084a743a782a761a587a390a3879384938193a983a273217380739143a3414031a62132a021a0a94098409740914084a743a761a587a390a3a983a273a073a471a051a341
private theorem box27686_8_gram858_checked : box27686_8_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram856_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram858_run (by decide +kernel)

def box27686_8_gram856 : Tree 12 := .split 19 0x8793a94098409740849340313270984084a787a38493a07380735073a471a371437197317031 1 10 (146842405722272) box27686_8_gram857 box27686_8_gram858
private theorem box27686_8_gram856_checked : box27686_8_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram856_run box27686_8_gram856_left_eq box27686_8_gram856_right_eq box27686_8_gram857_checked box27686_8_gram858_checked

private def box27686_8_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram855_right.bind (run row27686Orientation.signs 17 0x6372974076a2a273537140313270a07350739753954375a1a471a371537143717031))).map Grid.toRows)
private def box27686_8_gram859_run0 : Option (Grid 12) := box27686_8_gram859_run0Rows.map Grid.ofRows
private theorem box27686_8_gram859_run0_eq : (box27686_8_gram855_right.bind (run row27686Orientation.signs 17 0x6372974076a2a273537140313270a07350739753954375a1a471a371537143717031)) = box27686_8_gram859_run0 := by decide +kernel

private theorem box27686_8_gram859_run : box27686_8_gram855_right.bind (run row27686Orientation.signs 17 0x6372974076a2a273537140313270a07350739753954375a1a471a371537143717031) = box27686_8_gram859_run0 :=
  box27686_8_gram859_run0_eq

private def box27686_8_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram859_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram859_left : Option (Grid 12) := box27686_8_gram859_leftRows.map Grid.ofRows
private theorem box27686_8_gram859_left_eq : splitChild? row27686Orientation.signs box27686_8_gram859_run0 0 0 1 10 (146842405722272) false = box27686_8_gram859_left := by decide +kernel

private def box27686_8_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram859_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram859_right : Option (Grid 12) := box27686_8_gram859_rightRows.map Grid.ofRows
private theorem box27686_8_gram859_right_eq : splitChild? row27686Orientation.signs box27686_8_gram859_run0 0 0 1 10 (146842405722272) true = box27686_8_gram859_right := by decide +kernel

private def box27686_8_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram859_left.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783a2739143a051a34150314031a9409840914084a743a787a390a387938493a983527380735371a3414031a940984084a743a787a380a375a1a471a371a051a341))).map Grid.toRows)
private def box27686_8_gram860_run0 : Option (Grid 12) := box27686_8_gram860_run0Rows.map Grid.ofRows
private theorem box27686_8_gram860_run0_eq : (box27686_8_gram859_left.bind (run row27686Orientation.signs 32 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783a2739143a051a34150314031a9409840914084a743a787a390a387938493a983527380735371a3414031a940984084a743a787a380a375a1a471a371a051a341)) = box27686_8_gram860_run0 := by decide +kernel

private def box27686_8_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram860_run0.bind (run row27686Orientation.signs 29 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783))).map Grid.toRows)
private def box27686_8_gram860_run32 : Option (Grid 12) := box27686_8_gram860_run32Rows.map Grid.ofRows
private theorem box27686_8_gram860_run32_eq : (box27686_8_gram860_run0.bind (run row27686Orientation.signs 29 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783)) = box27686_8_gram860_run32 := by decide +kernel

private theorem box27686_8_gram860_run : box27686_8_gram859_left.bind (run row27686Orientation.signs 61 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783a2739143a051a34150314031a9409840914084a743a787a390a387938493a983527380735371a3414031a940984084a743a787a380a375a1a471a371a051a341) = box27686_8_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783a2739143a051a34150314031a9409840914084a743a787a390a387938493a983527380735371a3414031a940984084a743a787a380a375a1a471a371a051a341 box27686_8_gram860_run0_eq (box27686_8_gram860_run32_eq)

def box27686_8_gram860 : Tree 12 := .close 61 0x52b3b573b273b753b792b56292a0a940b39852b6b26598a3b2a390a39783b573b79287a192a0a9409740b398b79498a392a390a38193a9839783a2739143a051a34150314031a9409840914084a743a787a390a387938493a983527380735371a3414031a940984084a743a787a380a375a1a471a371a051a341
private theorem box27686_8_gram860_checked : box27686_8_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram859_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram860_run (by decide +kernel)

private def box27686_8_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram859_right.bind (run row27686Orientation.signs 32 0x98b696758621762186b996a561a58193a9839873827396729571a621a94098409740914084a761a587a392a3a9832173a073a65376539143904363525371a341403132a0a940984084a743a7a2735273807387a175a1a471a051a341))).map Grid.toRows)
private def box27686_8_gram861_run0 : Option (Grid 12) := box27686_8_gram861_run0Rows.map Grid.ofRows
private theorem box27686_8_gram861_run0_eq : (box27686_8_gram859_right.bind (run row27686Orientation.signs 32 0x98b696758621762186b996a561a58193a9839873827396729571a621a94098409740914084a761a587a392a3a9832173a073a65376539143904363525371a341403132a0a940984084a743a7a2735273807387a175a1a471a051a341)) = box27686_8_gram861_run0 := by decide +kernel

private def box27686_8_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram861_run0.bind (run row27686Orientation.signs 14 0x98b696758621762186b996a561a58193a9839873827396729571a621))).map Grid.toRows)
private def box27686_8_gram861_run32 : Option (Grid 12) := box27686_8_gram861_run32Rows.map Grid.ofRows
private theorem box27686_8_gram861_run32_eq : (box27686_8_gram861_run0.bind (run row27686Orientation.signs 14 0x98b696758621762186b996a561a58193a9839873827396729571a621)) = box27686_8_gram861_run32 := by decide +kernel

private theorem box27686_8_gram861_run : box27686_8_gram859_right.bind (run row27686Orientation.signs 46 0x98b696758621762186b996a561a58193a9839873827396729571a621a94098409740914084a761a587a392a3a9832173a073a65376539143904363525371a341403132a0a940984084a743a7a2735273807387a175a1a471a051a341) = box27686_8_gram861_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696758621762186b996a561a58193a9839873827396729571a621a94098409740914084a761a587a392a3a9832173a073a65376539143904363525371a341403132a0a940984084a743a7a2735273807387a175a1a471a051a341 box27686_8_gram861_run0_eq (box27686_8_gram861_run32_eq)

def box27686_8_gram861 : Tree 12 := .close 46 0x98b696758621762186b996a561a58193a9839873827396729571a621a94098409740914084a761a587a392a3a9832173a073a65376539143904363525371a341403132a0a940984084a743a7a2735273807387a175a1a471a051a341
private theorem box27686_8_gram861_checked : box27686_8_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram859_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram861_run (by decide +kernel)

def box27686_8_gram859 : Tree 12 := .split 17 0x6372974076a2a273537140313270a07350739753954375a1a471a371537143717031 1 10 (146842405722272) box27686_8_gram860 box27686_8_gram861
private theorem box27686_8_gram859_checked : box27686_8_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram859_run box27686_8_gram859_left_eq box27686_8_gram859_right_eq box27686_8_gram860_checked box27686_8_gram861_checked

def box27686_8_gram855 : Tree 12 := .split 0 0x0 1 7 (-76512878925349) box27686_8_gram856 box27686_8_gram859
private theorem box27686_8_gram855_checked : box27686_8_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram855_run box27686_8_gram855_left_eq box27686_8_gram855_right_eq box27686_8_gram856_checked box27686_8_gram859_checked

private def box27686_8_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram854_right.bind (run row27686Orientation.signs 4 0x5073975370313270))).map Grid.toRows)
private def box27686_8_gram862_run0 : Option (Grid 12) := box27686_8_gram862_run0Rows.map Grid.ofRows
private theorem box27686_8_gram862_run0_eq : (box27686_8_gram854_right.bind (run row27686Orientation.signs 4 0x5073975370313270)) = box27686_8_gram862_run0 := by decide +kernel

private theorem box27686_8_gram862_run : box27686_8_gram854_right.bind (run row27686Orientation.signs 4 0x5073975370313270) = box27686_8_gram862_run0 :=
  box27686_8_gram862_run0_eq

private def box27686_8_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram862_run0 0 0 1 7 (-76512878925349) false).map Grid.toRows)
private def box27686_8_gram862_left : Option (Grid 12) := box27686_8_gram862_leftRows.map Grid.ofRows
private theorem box27686_8_gram862_left_eq : splitChild? row27686Orientation.signs box27686_8_gram862_run0 0 0 1 7 (-76512878925349) false = box27686_8_gram862_left := by decide +kernel

private def box27686_8_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram862_run0 0 0 1 7 (-76512878925349) true).map Grid.toRows)
private def box27686_8_gram862_right : Option (Grid 12) := box27686_8_gram862_rightRows.map Grid.ofRows
private theorem box27686_8_gram862_right_eq : splitChild? row27686Orientation.signs box27686_8_gram862_run0 0 0 1 7 (-76512878925349) true = box27686_8_gram862_right := by decide +kernel

private def box27686_8_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram862_left.bind (run row27686Orientation.signs 32 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a9409840974084a7a675a375a17587a380a352732173a073637275a1a47154715371a351a0517051503140313270a375a1757653637275a16371537143713271705175317031))).map Grid.toRows)
private def box27686_8_gram863_run0 : Option (Grid 12) := box27686_8_gram863_run0Rows.map Grid.ofRows
private theorem box27686_8_gram863_run0_eq : (box27686_8_gram862_left.bind (run row27686Orientation.signs 32 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a9409840974084a7a675a375a17587a380a352732173a073637275a1a47154715371a351a0517051503140313270a375a1757653637275a16371537143713271705175317031)) = box27686_8_gram863_run0 := by decide +kernel

private def box27686_8_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram863_run0.bind (run row27686Orientation.signs 32 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a94098409740))).map Grid.toRows)
private def box27686_8_gram863_run32 : Option (Grid 12) := box27686_8_gram863_run32Rows.map Grid.ofRows
private theorem box27686_8_gram863_run32_eq : (box27686_8_gram863_run0.bind (run row27686Orientation.signs 32 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a94098409740)) = box27686_8_gram863_run32 := by decide +kernel

private def box27686_8_gram863_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram863_run32.bind (run row27686Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27686_8_gram863_run64 : Option (Grid 12) := box27686_8_gram863_run64Rows.map Grid.ofRows
private theorem box27686_8_gram863_run64_eq : (box27686_8_gram863_run32.bind (run row27686Orientation.signs 1 0xa174)) = box27686_8_gram863_run64 := by decide +kernel

private theorem box27686_8_gram863_run : box27686_8_gram862_left.bind (run row27686Orientation.signs 65 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a9409840974084a7a675a375a17587a380a352732173a073637275a1a47154715371a351a0517051503140313270a375a1757653637275a16371537143713271705175317031) = box27686_8_gram863_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a9409840974084a7a675a375a17587a380a352732173a073637275a1a47154715371a351a0517051503140313270a375a1757653637275a16371537143713271705175317031 box27686_8_gram863_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a94098409740 box27686_8_gram863_run32_eq (box27686_8_gram863_run64_eq))

def box27686_8_gram863 : Tree 12 := .close 65 0xa174a493a983a382826182a03270a94086b961a5a37598a396a390a38193a9839873a2738073a6539143635275a1a4715371a3514351a05170513270a9409840974084a7a675a375a17587a380a352732173a073637275a1a47154715371a351a0517051503140313270a375a1757653637275a16371537143713271705175317031
private theorem box27686_8_gram863_checked : box27686_8_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram862_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram863_run (by decide +kernel)

private def box27686_8_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram862_right.bind (run row27686Orientation.signs 6 0x503140313270537143717031))).map Grid.toRows)
private def box27686_8_gram864_run0 : Option (Grid 12) := box27686_8_gram864_run0Rows.map Grid.ofRows
private theorem box27686_8_gram864_run0_eq : (box27686_8_gram862_right.bind (run row27686Orientation.signs 6 0x503140313270537143717031)) = box27686_8_gram864_run0 := by decide +kernel

private theorem box27686_8_gram864_run : box27686_8_gram862_right.bind (run row27686Orientation.signs 6 0x503140313270537143717031) = box27686_8_gram864_run0 :=
  box27686_8_gram864_run0_eq

private def box27686_8_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram864_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram864_left : Option (Grid 12) := box27686_8_gram864_leftRows.map Grid.ofRows
private theorem box27686_8_gram864_left_eq : splitChild? row27686Orientation.signs box27686_8_gram864_run0 0 0 1 10 (146842405722272) false = box27686_8_gram864_left := by decide +kernel

private def box27686_8_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram864_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram864_right : Option (Grid 12) := box27686_8_gram864_rightRows.map Grid.ofRows
private theorem box27686_8_gram864_right_eq : splitChild? row27686Orientation.signs box27686_8_gram864_run0 0 0 1 10 (146842405722272) true = box27686_8_gram864_right := by decide +kernel

private def box27686_8_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram864_left.bind (run row27686Orientation.signs 32 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1874154314031a62184a092a032a021a0a94043a784938193a983a273a051a3415031403198a03270a9408073914354715371705143a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram865_run0 : Option (Grid 12) := box27686_8_gram865_run0Rows.map Grid.ofRows
private theorem box27686_8_gram865_run0_eq : (box27686_8_gram864_left.bind (run row27686Orientation.signs 32 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1874154314031a62184a092a032a021a0a94043a784938193a983a273a051a3415031403198a03270a9408073914354715371705143a787a375a1a471a371a051)) = box27686_8_gram865_run0 := by decide +kernel

private def box27686_8_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram865_run0.bind (run row27686Orientation.signs 28 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1))).map Grid.toRows)
private def box27686_8_gram865_run32 : Option (Grid 12) := box27686_8_gram865_run32Rows.map Grid.ofRows
private theorem box27686_8_gram865_run32_eq : (box27686_8_gram865_run0.bind (run row27686Orientation.signs 28 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1)) = box27686_8_gram865_run32 := by decide +kernel

private theorem box27686_8_gram865_run : box27686_8_gram864_left.bind (run row27686Orientation.signs 60 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1874154314031a62184a092a032a021a0a94043a784938193a983a273a051a3415031403198a03270a9408073914354715371705143a787a375a1a471a371a051) = box27686_8_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1874154314031a62184a092a032a021a0a94043a784938193a983a273a051a3415031403198a03270a9408073914354715371705143a787a375a1a471a371a051 box27686_8_gram865_run0_eq (box27686_8_gram865_run32_eq)

def box27686_8_gram865 : Tree 12 := .close 60 0x9765978387a19671762196b861a58193917376929672a621862198409740954082a761a590a3849381939783a273827380739543914387a1874154314031a62184a092a032a021a0a94043a784938193a983a273a051a3415031403198a03270a9408073914354715371705143a787a375a1a471a371a051
private theorem box27686_8_gram865_checked : box27686_8_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram865_run (by decide +kernel)

private def box27686_8_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram864_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a94098409740213043a732a761a587a38493a273807391435371a451a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram866_run0 : Option (Grid 12) := box27686_8_gram866_run0Rows.map Grid.ofRows
private theorem box27686_8_gram866_run0_eq : (box27686_8_gram864_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a94098409740213043a732a761a587a38493a273807391435371a451a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a371a051)) = box27686_8_gram866_run0 := by decide +kernel

private def box27686_8_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram866_run0.bind (run row27686Orientation.signs 27 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a940))).map Grid.toRows)
private def box27686_8_gram866_run32 : Option (Grid 12) := box27686_8_gram866_run32Rows.map Grid.ofRows
private theorem box27686_8_gram866_run32_eq : (box27686_8_gram866_run0.bind (run row27686Orientation.signs 27 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a940)) = box27686_8_gram866_run32 := by decide +kernel

private theorem box27686_8_gram866_run : box27686_8_gram864_right.bind (run row27686Orientation.signs 59 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a94098409740213043a732a761a587a38493a273807391435371a451a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a371a051) = box27686_8_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a94098409740213043a732a761a587a38493a273807391435371a451a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a371a051 box27686_8_gram866_run0_eq (box27686_8_gram866_run32_eq)

def box27686_8_gram866 : Tree 12 := .close 59 0x96b898b696718621762198409740213086b984a782a732a796a561a587a384938193827380739543914390439571a351a62132a0a94098409740213043a732a761a587a38493a273807391435371a451a34154314031a62132a09840213084a743a732a761a5a67587a3a27375a154a1a471a371a051
private theorem box27686_8_gram866_checked : box27686_8_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram866_run (by decide +kernel)

def box27686_8_gram864 : Tree 12 := .split 6 0x503140313270537143717031 1 10 (146842405722272) box27686_8_gram865 box27686_8_gram866
private theorem box27686_8_gram864_checked : box27686_8_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram862_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram864_run box27686_8_gram864_left_eq box27686_8_gram864_right_eq box27686_8_gram865_checked box27686_8_gram866_checked

def box27686_8_gram862 : Tree 12 := .split 4 0x5073975370313270 1 7 (-76512878925349) box27686_8_gram863 box27686_8_gram864
private theorem box27686_8_gram862_checked : box27686_8_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram862_run box27686_8_gram862_left_eq box27686_8_gram862_right_eq box27686_8_gram863_checked box27686_8_gram864_checked

def box27686_8_gram854 : Tree 12 := .split 3 0x923061a575a1 3 7 (72908962913483) box27686_8_gram855 box27686_8_gram862
private theorem box27686_8_gram854_checked : box27686_8_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram846_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram854_run box27686_8_gram854_left_eq box27686_8_gram854_right_eq box27686_8_gram855_checked box27686_8_gram862_checked

def box27686_8_gram846 : Tree 12 := .split 6 0x95414351a941a47154717031 1 10 (135120817922785) box27686_8_gram847 box27686_8_gram854
private theorem box27686_8_gram846_checked : box27686_8_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram838_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram846_run box27686_8_gram846_left_eq box27686_8_gram846_right_eq box27686_8_gram847_checked box27686_8_gram854_checked

def box27686_8_gram838 : Tree 12 := .split 0 0x0 1 7 (-88234466724836) box27686_8_gram839 box27686_8_gram846
theorem box27686_8_gram838_checked : box27686_8_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram837_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram838_run box27686_8_gram838_left_eq box27686_8_gram838_right_eq box27686_8_gram839_checked box27686_8_gram846_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
