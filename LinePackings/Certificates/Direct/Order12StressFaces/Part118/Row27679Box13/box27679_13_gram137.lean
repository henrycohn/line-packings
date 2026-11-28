module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram53_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_13_gram137_run0 : Option (Grid 12) := box27679_13_gram137_run0Rows.map Grid.ofRows
private theorem box27679_13_gram137_run0_eq : (box27679_13_gram53_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_13_gram137_run0 := by decide +kernel

private theorem box27679_13_gram137_run : box27679_13_gram53_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_13_gram137_run0 :=
  box27679_13_gram137_run0_eq

private def box27679_13_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram137_run0 0 0 1 7 (-123413268923427) false).map Grid.toRows)
private def box27679_13_gram137_left : Option (Grid 12) := box27679_13_gram137_leftRows.map Grid.ofRows
private theorem box27679_13_gram137_left_eq : splitChild? row27679Orientation.signs box27679_13_gram137_run0 0 0 1 7 (-123413268923427) false = box27679_13_gram137_left := by decide +kernel

private def box27679_13_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram137_run0 0 0 1 7 (-123413268923427) true).map Grid.toRows)
private def box27679_13_gram137_right : Option (Grid 12) := box27679_13_gram137_rightRows.map Grid.ofRows
private theorem box27679_13_gram137_right_eq : splitChild? row27679Orientation.signs box27679_13_gram137_run0 0 0 1 7 (-123413268923427) true = box27679_13_gram137_right := by decide +kernel

private def box27679_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram137_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_13_gram138_run0 : Option (Grid 12) := box27679_13_gram138_run0Rows.map Grid.ofRows
private theorem box27679_13_gram138_run0_eq : (box27679_13_gram137_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_13_gram138_run0 := by decide +kernel

private theorem box27679_13_gram138_run : box27679_13_gram137_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_13_gram138_run0 :=
  box27679_13_gram138_run0_eq

def box27679_13_gram138 : Tree 12 := .close 1 0x4173
private theorem box27679_13_gram138_checked : box27679_13_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram137_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram138_run (by decide +kernel)

private theorem box27679_13_gram139_run : box27679_13_gram137_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram137_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram137_right

private def box27679_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram137_right 0 0 1 7 (-110224646830560) false).map Grid.toRows)
private def box27679_13_gram139_left : Option (Grid 12) := box27679_13_gram139_leftRows.map Grid.ofRows
private theorem box27679_13_gram139_left_eq : splitChild? row27679Orientation.signs box27679_13_gram137_right 0 0 1 7 (-110224646830560) false = box27679_13_gram139_left := by decide +kernel

private def box27679_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram137_right 0 0 1 7 (-110224646830560) true).map Grid.toRows)
private def box27679_13_gram139_right : Option (Grid 12) := box27679_13_gram139_rightRows.map Grid.ofRows
private theorem box27679_13_gram139_right_eq : splitChild? row27679Orientation.signs box27679_13_gram137_right 0 0 1 7 (-110224646830560) true = box27679_13_gram139_right := by decide +kernel

private def box27679_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram139_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_13_gram140_run0 : Option (Grid 12) := box27679_13_gram140_run0Rows.map Grid.ofRows
private theorem box27679_13_gram140_run0_eq : (box27679_13_gram139_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_13_gram140_run0 := by decide +kernel

private theorem box27679_13_gram140_run : box27679_13_gram139_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_13_gram140_run0 :=
  box27679_13_gram140_run0_eq

def box27679_13_gram140 : Tree 12 := .close 1 0x4173
private theorem box27679_13_gram140_checked : box27679_13_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram140_run (by decide +kernel)

private def box27679_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram139_right.bind (run row27679Orientation.signs 9 0xb0839043804370314031b783547143717341))).map Grid.toRows)
private def box27679_13_gram141_run0 : Option (Grid 12) := box27679_13_gram141_run0Rows.map Grid.ofRows
private theorem box27679_13_gram141_run0_eq : (box27679_13_gram139_right.bind (run row27679Orientation.signs 9 0xb0839043804370314031b783547143717341)) = box27679_13_gram141_run0 := by decide +kernel

private theorem box27679_13_gram141_run : box27679_13_gram139_right.bind (run row27679Orientation.signs 9 0xb0839043804370314031b783547143717341) = box27679_13_gram141_run0 :=
  box27679_13_gram141_run0_eq

private def box27679_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram141_run0 0 0 3 4 (171660794193917) false).map Grid.toRows)
private def box27679_13_gram141_left : Option (Grid 12) := box27679_13_gram141_leftRows.map Grid.ofRows
private theorem box27679_13_gram141_left_eq : splitChild? row27679Orientation.signs box27679_13_gram141_run0 0 0 3 4 (171660794193917) false = box27679_13_gram141_left := by decide +kernel

private def box27679_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram141_run0 0 0 3 4 (171660794193917) true).map Grid.toRows)
private def box27679_13_gram141_right : Option (Grid 12) := box27679_13_gram141_rightRows.map Grid.ofRows
private theorem box27679_13_gram141_right_eq : splitChild? row27679Orientation.signs box27679_13_gram141_run0 0 0 3 4 (171660794193917) true = box27679_13_gram141_right := by decide +kernel

private def box27679_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram141_left.bind (run row27679Orientation.signs 32 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084b5715471b790b490b19075bab084b57175bab184b790b490b510b184b08476329731b4903270b084b1938193847398439143904380437043504154314031b490))).map Grid.toRows)
private def box27679_13_gram142_run0 : Option (Grid 12) := box27679_13_gram142_run0Rows.map Grid.ofRows
private theorem box27679_13_gram142_run0_eq : (box27679_13_gram141_left.bind (run row27679Orientation.signs 32 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084b5715471b790b490b19075bab084b57175bab184b790b490b510b184b08476329731b4903270b084b1938193847398439143904380437043504154314031b490)) = box27679_13_gram142_run0 := by decide +kernel

private def box27679_13_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram142_run0.bind (run row27679Orientation.signs 32 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084))).map Grid.toRows)
private def box27679_13_gram142_run32 : Option (Grid 12) := box27679_13_gram142_run32Rows.map Grid.ofRows
private theorem box27679_13_gram142_run32_eq : (box27679_13_gram142_run0.bind (run row27679Orientation.signs 32 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084)) = box27679_13_gram142_run32 := by decide +kernel

private def box27679_13_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram142_run32.bind (run row27679Orientation.signs 8 0x75bab5845471854175bab58454718541))).map Grid.toRows)
private def box27679_13_gram142_run64 : Option (Grid 12) := box27679_13_gram142_run64Rows.map Grid.ofRows
private theorem box27679_13_gram142_run64_eq : (box27679_13_gram142_run32.bind (run row27679Orientation.signs 8 0x75bab5845471854175bab58454718541)) = box27679_13_gram142_run64 := by decide +kernel

private theorem box27679_13_gram142_run : box27679_13_gram141_left.bind (run row27679Orientation.signs 72 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084b5715471b790b490b19075bab084b57175bab184b790b490b510b184b08476329731b4903270b084b1938193847398439143904380437043504154314031b490) = box27679_13_gram142_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084b5715471b790b490b19075bab084b57175bab184b790b490b510b184b08476329731b4903270b084b1938193847398439143904380437043504154314031b490 box27679_13_gram142_run0_eq (run_from_eq row27679Orientation.signs 32 8 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084 box27679_13_gram142_run32_eq (box27679_13_gram142_run64_eq))

private def box27679_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram142_run64 0 0 1 7 (-103630335784127) false).map Grid.toRows)
private def box27679_13_gram142_left : Option (Grid 12) := box27679_13_gram142_leftRows.map Grid.ofRows
private theorem box27679_13_gram142_left_eq : splitChild? row27679Orientation.signs box27679_13_gram142_run64 0 0 1 7 (-103630335784127) false = box27679_13_gram142_left := by decide +kernel

private def box27679_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram142_run64 0 0 1 7 (-103630335784127) true).map Grid.toRows)
private def box27679_13_gram142_right : Option (Grid 12) := box27679_13_gram142_rightRows.map Grid.ofRows
private theorem box27679_13_gram142_right_eq : splitChild? row27679Orientation.signs box27679_13_gram142_run64 0 0 1 7 (-103630335784127) true = box27679_13_gram142_right := by decide +kernel

private def box27679_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram142_left.bind (run row27679Orientation.signs 29 0x7352327075bab5a775965296b5849273527376329571857154717031b790b490327075bab584b084b79384739743857154717341973175317031))).map Grid.toRows)
private def box27679_13_gram143_run0 : Option (Grid 12) := box27679_13_gram143_run0Rows.map Grid.ofRows
private theorem box27679_13_gram143_run0_eq : (box27679_13_gram142_left.bind (run row27679Orientation.signs 29 0x7352327075bab5a775965296b5849273527376329571857154717031b790b490327075bab584b084b79384739743857154717341973175317031)) = box27679_13_gram143_run0 := by decide +kernel

private theorem box27679_13_gram143_run : box27679_13_gram142_left.bind (run row27679Orientation.signs 29 0x7352327075bab5a775965296b5849273527376329571857154717031b790b490327075bab584b084b79384739743857154717341973175317031) = box27679_13_gram143_run0 :=
  box27679_13_gram143_run0_eq

def box27679_13_gram143 : Tree 12 := .close 29 0x7352327075bab5a775965296b5849273527376329571857154717031b790b490327075bab584b084b79384739743857154717341973175317031
private theorem box27679_13_gram143_checked : box27679_13_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram143_run (by decide +kernel)

private def box27679_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram142_right.bind (run row27679Orientation.signs 32 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b0849273527376329571857154715371b790b4903270974075ba6397b584b08476327532857154717031b790b490327075ba63975296b584b0848473927352739743957185715471734197317031))).map Grid.toRows)
private def box27679_13_gram144_run0 : Option (Grid 12) := box27679_13_gram144_run0Rows.map Grid.ofRows
private theorem box27679_13_gram144_run0_eq : (box27679_13_gram142_right.bind (run row27679Orientation.signs 32 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b0849273527376329571857154715371b790b4903270974075ba6397b584b08476327532857154717031b790b490327075ba63975296b584b0848473927352739743957185715471734197317031)) = box27679_13_gram144_run0 := by decide +kernel

private def box27679_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram144_run0.bind (run row27679Orientation.signs 32 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471))).map Grid.toRows)
private def box27679_13_gram144_run32 : Option (Grid 12) := box27679_13_gram144_run32Rows.map Grid.ofRows
private theorem box27679_13_gram144_run32_eq : (box27679_13_gram144_run0.bind (run row27679Orientation.signs 32 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471)) = box27679_13_gram144_run32 := by decide +kernel

private def box27679_13_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram144_run32.bind (run row27679Orientation.signs 7 0x70437352537175bab5a75296b584))).map Grid.toRows)
private def box27679_13_gram144_run64 : Option (Grid 12) := box27679_13_gram144_run64Rows.map Grid.ofRows
private theorem box27679_13_gram144_run64_eq : (box27679_13_gram144_run32.bind (run row27679Orientation.signs 7 0x70437352537175bab5a75296b584)) = box27679_13_gram144_run64 := by decide +kernel

private theorem box27679_13_gram144_run : box27679_13_gram142_right.bind (run row27679Orientation.signs 71 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b0849273527376329571857154715371b790b4903270974075ba6397b584b08476327532857154717031b790b490327075ba63975296b584b0848473927352739743957185715471734197317031) = box27679_13_gram144_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b0849273527376329571857154715371b790b4903270974075ba6397b584b08476327532857154717031b790b490327075ba63975296b584b0848473927352739743957185715471734197317031 box27679_13_gram144_run0_eq (run_from_eq row27679Orientation.signs 32 7 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471 box27679_13_gram144_run32_eq (box27679_13_gram144_run64_eq))

def box27679_13_gram144 : Tree 12 := .close 71 0x70437352537175bab5a75296b584527375329571857154715371b790b49075bab5a75296b584b084527375329571857154715371b790b49075ba75965296b584b0849273527376329571857154715371b790b4903270974075ba6397b584b08476327532857154717031b790b490327075ba63975296b584b0848473927352739743957185715471734197317031
private theorem box27679_13_gram144_checked : box27679_13_gram144.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram144_run (by decide +kernel)

def box27679_13_gram142 : Tree 12 := .split 72 0x75bab5845471854175bab58454718541b790b49075bab584b08454718541b49075bab584b08454718541b49075bab58454718541b79075bab584b08454718541b49075bab58454718541b79075bab084b5715471b790b490b19075bab084b57175bab184b790b490b510b184b08476329731b4903270b084b1938193847398439143904380437043504154314031b490 1 7 (-103630335784127) box27679_13_gram143 box27679_13_gram144
private theorem box27679_13_gram142_checked : box27679_13_gram142.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram142_run box27679_13_gram142_left_eq box27679_13_gram142_right_eq box27679_13_gram143_checked box27679_13_gram144_checked

private def box27679_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram141_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram145_run0 : Option (Grid 12) := box27679_13_gram145_run0Rows.map Grid.ofRows
private theorem box27679_13_gram145_run0_eq : (box27679_13_gram141_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram145_run0 := by decide +kernel

private theorem box27679_13_gram145_run : box27679_13_gram141_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram145_run0 :=
  box27679_13_gram145_run0_eq

def box27679_13_gram145 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram145_checked : box27679_13_gram145.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram145_run (by decide +kernel)

def box27679_13_gram141 : Tree 12 := .split 9 0xb0839043804370314031b783547143717341 3 4 (171660794193917) box27679_13_gram142 box27679_13_gram145
private theorem box27679_13_gram141_checked : box27679_13_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram139_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram141_run box27679_13_gram141_left_eq box27679_13_gram141_right_eq box27679_13_gram142_checked box27679_13_gram145_checked

def box27679_13_gram139 : Tree 12 := .split 0 0x0 1 7 (-110224646830560) box27679_13_gram140 box27679_13_gram141
private theorem box27679_13_gram139_checked : box27679_13_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram137_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram139_run box27679_13_gram139_left_eq box27679_13_gram139_right_eq box27679_13_gram140_checked box27679_13_gram141_checked

def box27679_13_gram137 : Tree 12 := .split 1 0xb384 1 7 (-123413268923427) box27679_13_gram138 box27679_13_gram139
theorem box27679_13_gram137_checked : box27679_13_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram137_run box27679_13_gram137_left_eq box27679_13_gram137_right_eq box27679_13_gram138_checked box27679_13_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
