module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box11.Bounds

/-! # Gram checks for row 21991 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21991_11_gram4_run : box21991_11_gram0_right.bind (run row21991Orientation.signs 0 0x0) = box21991_11_gram0_right :=
  run_from_zero row21991Orientation.signs 0 box21991_11_gram0_right

private def box21991_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram0_right 0 0 0 8 (149106522651880) false).map Grid.toRows)
private def box21991_11_gram4_left : Option (Grid 12) := box21991_11_gram4_leftRows.map Grid.ofRows
private theorem box21991_11_gram4_left_eq : splitChild? row21991Orientation.signs box21991_11_gram0_right 0 0 0 8 (149106522651880) false = box21991_11_gram4_left := by decide +kernel

private def box21991_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram0_right 0 0 0 8 (149106522651880) true).map Grid.toRows)
private def box21991_11_gram4_right : Option (Grid 12) := box21991_11_gram4_rightRows.map Grid.ofRows
private theorem box21991_11_gram4_right_eq : splitChild? row21991Orientation.signs box21991_11_gram0_right 0 0 0 8 (149106522651880) true = box21991_11_gram4_right := by decide +kernel

private def box21991_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram4_left.bind (run row21991Orientation.signs 2 0x82a7a253))).map Grid.toRows)
private def box21991_11_gram5_run0 : Option (Grid 12) := box21991_11_gram5_run0Rows.map Grid.ofRows
private theorem box21991_11_gram5_run0_eq : (box21991_11_gram4_left.bind (run row21991Orientation.signs 2 0x82a7a253)) = box21991_11_gram5_run0 := by decide +kernel

private theorem box21991_11_gram5_run : box21991_11_gram4_left.bind (run row21991Orientation.signs 2 0x82a7a253) = box21991_11_gram5_run0 :=
  box21991_11_gram5_run0_eq

private def box21991_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram5_run0 0 0 0 7 (171578379865676) false).map Grid.toRows)
private def box21991_11_gram5_left : Option (Grid 12) := box21991_11_gram5_leftRows.map Grid.ofRows
private theorem box21991_11_gram5_left_eq : splitChild? row21991Orientation.signs box21991_11_gram5_run0 0 0 0 7 (171578379865676) false = box21991_11_gram5_left := by decide +kernel

private def box21991_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram5_run0 0 0 0 7 (171578379865676) true).map Grid.toRows)
private def box21991_11_gram5_right : Option (Grid 12) := box21991_11_gram5_rightRows.map Grid.ofRows
private theorem box21991_11_gram5_right_eq : splitChild? row21991Orientation.signs box21991_11_gram5_run0 0 0 0 7 (171578379865676) true = box21991_11_gram5_right := by decide +kernel

private def box21991_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram5_left.bind (run row21991Orientation.signs 21 0x215380518130805181303210805181308051813021538051813080518130321080512180813080518130))).map Grid.toRows)
private def box21991_11_gram6_run0 : Option (Grid 12) := box21991_11_gram6_run0Rows.map Grid.ofRows
private theorem box21991_11_gram6_run0_eq : (box21991_11_gram5_left.bind (run row21991Orientation.signs 21 0x215380518130805181303210805181308051813021538051813080518130321080512180813080518130)) = box21991_11_gram6_run0 := by decide +kernel

private theorem box21991_11_gram6_run : box21991_11_gram5_left.bind (run row21991Orientation.signs 21 0x215380518130805181303210805181308051813021538051813080518130321080512180813080518130) = box21991_11_gram6_run0 :=
  box21991_11_gram6_run0_eq

private def box21991_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram6_run0 0 0 0 8 (121078930204689) false).map Grid.toRows)
private def box21991_11_gram6_left : Option (Grid 12) := box21991_11_gram6_leftRows.map Grid.ofRows
private theorem box21991_11_gram6_left_eq : splitChild? row21991Orientation.signs box21991_11_gram6_run0 0 0 0 8 (121078930204689) false = box21991_11_gram6_left := by decide +kernel

private def box21991_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram6_run0 0 0 0 8 (121078930204689) true).map Grid.toRows)
private def box21991_11_gram6_right : Option (Grid 12) := box21991_11_gram6_rightRows.map Grid.ofRows
private theorem box21991_11_gram6_right_eq : splitChild? row21991Orientation.signs box21991_11_gram6_run0 0 0 0 8 (121078930204689) true = box21991_11_gram6_right := by decide +kernel

private def box21991_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram6_left.bind (run row21991Orientation.signs 4 0x1032325121808210))).map Grid.toRows)
private def box21991_11_gram7_run0 : Option (Grid 12) := box21991_11_gram7_run0Rows.map Grid.ofRows
private theorem box21991_11_gram7_run0_eq : (box21991_11_gram6_left.bind (run row21991Orientation.signs 4 0x1032325121808210)) = box21991_11_gram7_run0 := by decide +kernel

private theorem box21991_11_gram7_run : box21991_11_gram6_left.bind (run row21991Orientation.signs 4 0x1032325121808210) = box21991_11_gram7_run0 :=
  box21991_11_gram7_run0_eq

def box21991_11_gram7 : Tree 12 := .close 4 0x1032325121808210
private theorem box21991_11_gram7_checked : box21991_11_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram7_run (by decide +kernel)

private def box21991_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram6_right.bind (run row21991Orientation.signs 20 0x841040969083607276b094a0b6909840b075908394609840b087a087b08390835081408198408130))).map Grid.toRows)
private def box21991_11_gram8_run0 : Option (Grid 12) := box21991_11_gram8_run0Rows.map Grid.ofRows
private theorem box21991_11_gram8_run0_eq : (box21991_11_gram6_right.bind (run row21991Orientation.signs 20 0x841040969083607276b094a0b6909840b075908394609840b087a087b08390835081408198408130)) = box21991_11_gram8_run0 := by decide +kernel

private theorem box21991_11_gram8_run : box21991_11_gram6_right.bind (run row21991Orientation.signs 20 0x841040969083607276b094a0b6909840b075908394609840b087a087b08390835081408198408130) = box21991_11_gram8_run0 :=
  box21991_11_gram8_run0_eq

def box21991_11_gram8 : Tree 12 := .close 20 0x841040969083607276b094a0b6909840b075908394609840b087a087b08390835081408198408130
private theorem box21991_11_gram8_checked : box21991_11_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram8_run (by decide +kernel)

def box21991_11_gram6 : Tree 12 := .split 21 0x215380518130805181303210805181308051813021538051813080518130321080512180813080518130 0 8 (121078930204689) box21991_11_gram7 box21991_11_gram8
private theorem box21991_11_gram6_checked : box21991_11_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box21991_11_gram6_run box21991_11_gram6_left_eq box21991_11_gram6_right_eq box21991_11_gram7_checked box21991_11_gram8_checked

private def box21991_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram5_right.bind (run row21991Orientation.signs 21 0x215380518130321080518130805181302153805181308051813080518130805181303210805121808130))).map Grid.toRows)
private def box21991_11_gram9_run0 : Option (Grid 12) := box21991_11_gram9_run0Rows.map Grid.ofRows
private theorem box21991_11_gram9_run0_eq : (box21991_11_gram5_right.bind (run row21991Orientation.signs 21 0x215380518130321080518130805181302153805181308051813080518130805181303210805121808130)) = box21991_11_gram9_run0 := by decide +kernel

private theorem box21991_11_gram9_run : box21991_11_gram5_right.bind (run row21991Orientation.signs 21 0x215380518130321080518130805181302153805181308051813080518130805181303210805121808130) = box21991_11_gram9_run0 :=
  box21991_11_gram9_run0_eq

private def box21991_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram9_run0 0 0 0 8 (121078930204689) false).map Grid.toRows)
private def box21991_11_gram9_left : Option (Grid 12) := box21991_11_gram9_leftRows.map Grid.ofRows
private theorem box21991_11_gram9_left_eq : splitChild? row21991Orientation.signs box21991_11_gram9_run0 0 0 0 8 (121078930204689) false = box21991_11_gram9_left := by decide +kernel

private def box21991_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram9_run0 0 0 0 8 (121078930204689) true).map Grid.toRows)
private def box21991_11_gram9_right : Option (Grid 12) := box21991_11_gram9_rightRows.map Grid.ofRows
private theorem box21991_11_gram9_right_eq : splitChild? row21991Orientation.signs box21991_11_gram9_run0 0 0 0 8 (121078930204689) true = box21991_11_gram9_right := by decide +kernel

private def box21991_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram9_left.bind (run row21991Orientation.signs 4 0x1032325121808210))).map Grid.toRows)
private def box21991_11_gram10_run0 : Option (Grid 12) := box21991_11_gram10_run0Rows.map Grid.ofRows
private theorem box21991_11_gram10_run0_eq : (box21991_11_gram9_left.bind (run row21991Orientation.signs 4 0x1032325121808210)) = box21991_11_gram10_run0 := by decide +kernel

private theorem box21991_11_gram10_run : box21991_11_gram9_left.bind (run row21991Orientation.signs 4 0x1032325121808210) = box21991_11_gram10_run0 :=
  box21991_11_gram10_run0_eq

def box21991_11_gram10 : Tree 12 := .close 4 0x1032325121808210
private theorem box21991_11_gram10_checked : box21991_11_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram10_run (by decide +kernel)

private def box21991_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram9_right.bind (run row21991Orientation.signs 29 0x97b89460321076a49083215398403210215394a0a690946032109083215398403210215394605310a08774859083548150814081218098408130))).map Grid.toRows)
private def box21991_11_gram11_run0 : Option (Grid 12) := box21991_11_gram11_run0Rows.map Grid.ofRows
private theorem box21991_11_gram11_run0_eq : (box21991_11_gram9_right.bind (run row21991Orientation.signs 29 0x97b89460321076a49083215398403210215394a0a690946032109083215398403210215394605310a08774859083548150814081218098408130)) = box21991_11_gram11_run0 := by decide +kernel

private theorem box21991_11_gram11_run : box21991_11_gram9_right.bind (run row21991Orientation.signs 29 0x97b89460321076a49083215398403210215394a0a690946032109083215398403210215394605310a08774859083548150814081218098408130) = box21991_11_gram11_run0 :=
  box21991_11_gram11_run0_eq

private def box21991_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram11_run0 0 0 0 7 (190084464897158) false).map Grid.toRows)
private def box21991_11_gram11_left : Option (Grid 12) := box21991_11_gram11_leftRows.map Grid.ofRows
private theorem box21991_11_gram11_left_eq : splitChild? row21991Orientation.signs box21991_11_gram11_run0 0 0 0 7 (190084464897158) false = box21991_11_gram11_left := by decide +kernel

private def box21991_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram11_run0 0 0 0 7 (190084464897158) true).map Grid.toRows)
private def box21991_11_gram11_right : Option (Grid 12) := box21991_11_gram11_rightRows.map Grid.ofRows
private theorem box21991_11_gram11_right_eq : splitChild? row21991Orientation.signs box21991_11_gram11_run0 0 0 0 7 (190084464897158) true = box21991_11_gram11_right := by decide +kernel

private def box21991_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram11_left.bind (run row21991Orientation.signs 7 0xa69494a09460a640a08760727690))).map Grid.toRows)
private def box21991_11_gram12_run0 : Option (Grid 12) := box21991_11_gram12_run0Rows.map Grid.ofRows
private theorem box21991_11_gram12_run0_eq : (box21991_11_gram11_left.bind (run row21991Orientation.signs 7 0xa69494a09460a640a08760727690)) = box21991_11_gram12_run0 := by decide +kernel

private theorem box21991_11_gram12_run : box21991_11_gram11_left.bind (run row21991Orientation.signs 7 0xa69494a09460a640a08760727690) = box21991_11_gram12_run0 :=
  box21991_11_gram12_run0_eq

def box21991_11_gram12 : Tree 12 := .close 7 0xa69494a09460a640a08760727690
private theorem box21991_11_gram12_checked : box21991_11_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram12_run (by decide +kernel)

private def box21991_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram11_right.bind (run row21991Orientation.signs 32 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a13082103210a3b873b8b3874296b37521a492a390a394a0a240a130a3b873b8b3874296b37592a390a3a27394a0a3b873b8b387a087b37590834281738082709840))).map Grid.toRows)
private def box21991_11_gram13_run0 : Option (Grid 12) := box21991_11_gram13_run0Rows.map Grid.ofRows
private theorem box21991_11_gram13_run0_eq : (box21991_11_gram11_right.bind (run row21991Orientation.signs 32 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a13082103210a3b873b8b3874296b37521a492a390a394a0a240a130a3b873b8b3874296b37592a390a3a27394a0a3b873b8b387a087b37590834281738082709840)) = box21991_11_gram13_run0 := by decide +kernel

private def box21991_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram13_run0.bind (run row21991Orientation.signs 19 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a130))).map Grid.toRows)
private def box21991_11_gram13_run32 : Option (Grid 12) := box21991_11_gram13_run32Rows.map Grid.ofRows
private theorem box21991_11_gram13_run32_eq : (box21991_11_gram13_run0.bind (run row21991Orientation.signs 19 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a130)) = box21991_11_gram13_run32 := by decide +kernel

private theorem box21991_11_gram13_run : box21991_11_gram11_right.bind (run row21991Orientation.signs 51 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a13082103210a3b873b8b3874296b37521a492a390a394a0a240a130a3b873b8b3874296b37592a390a3a27394a0a3b873b8b387a087b37590834281738082709840) = box21991_11_gram13_run32 :=
  run_from_eq row21991Orientation.signs 32 19 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a13082103210a3b873b8b3874296b37521a492a390a394a0a240a130a3b873b8b3874296b37592a390a3a27394a0a3b873b8b387a087b37590834281738082709840 box21991_11_gram13_run0_eq (box21991_11_gram13_run32_eq)

def box21991_11_gram13 : Tree 12 := .close 51 0x73a8a382a342428184214321a2408210321073b84296b37521a492a343a2428194a0a240a13082103210a3b873b8b3874296b37521a492a390a394a0a240a130a3b873b8b3874296b37592a390a3a27394a0a3b873b8b387a087b37590834281738082709840
private theorem box21991_11_gram13_checked : box21991_11_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram13_run (by decide +kernel)

def box21991_11_gram11 : Tree 12 := .split 29 0x97b89460321076a49083215398403210215394a0a690946032109083215398403210215394605310a08774859083548150814081218098408130 0 7 (190084464897158) box21991_11_gram12 box21991_11_gram13
private theorem box21991_11_gram11_checked : box21991_11_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram11_run box21991_11_gram11_left_eq box21991_11_gram11_right_eq box21991_11_gram12_checked box21991_11_gram13_checked

def box21991_11_gram9 : Tree 12 := .split 21 0x215380518130321080518130805181302153805181308051813080518130805181303210805121808130 0 8 (121078930204689) box21991_11_gram10 box21991_11_gram11
private theorem box21991_11_gram9_checked : box21991_11_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram9_run box21991_11_gram9_left_eq box21991_11_gram9_right_eq box21991_11_gram10_checked box21991_11_gram11_checked

def box21991_11_gram5 : Tree 12 := .split 2 0x82a7a253 0 7 (171578379865676) box21991_11_gram6 box21991_11_gram9
private theorem box21991_11_gram5_checked : box21991_11_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_11_gram5_run box21991_11_gram5_left_eq box21991_11_gram5_right_eq box21991_11_gram6_checked box21991_11_gram9_checked

private theorem box21991_11_gram14_run : box21991_11_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_11_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_11_gram4_right

private def box21991_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram4_right 0 0 0 7 (171578379865676) false).map Grid.toRows)
private def box21991_11_gram14_left : Option (Grid 12) := box21991_11_gram14_leftRows.map Grid.ofRows
private theorem box21991_11_gram14_left_eq : splitChild? row21991Orientation.signs box21991_11_gram4_right 0 0 0 7 (171578379865676) false = box21991_11_gram14_left := by decide +kernel

private def box21991_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram4_right 0 0 0 7 (171578379865676) true).map Grid.toRows)
private def box21991_11_gram14_right : Option (Grid 12) := box21991_11_gram14_rightRows.map Grid.ofRows
private theorem box21991_11_gram14_right_eq : splitChild? row21991Orientation.signs box21991_11_gram4_right 0 0 0 7 (171578379865676) true = box21991_11_gram14_right := by decide +kernel

private def box21991_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram14_left.bind (run row21991Orientation.signs 1 0xb075))).map Grid.toRows)
private def box21991_11_gram15_run0 : Option (Grid 12) := box21991_11_gram15_run0Rows.map Grid.ofRows
private theorem box21991_11_gram15_run0_eq : (box21991_11_gram14_left.bind (run row21991Orientation.signs 1 0xb075)) = box21991_11_gram15_run0 := by decide +kernel

private theorem box21991_11_gram15_run : box21991_11_gram14_left.bind (run row21991Orientation.signs 1 0xb075) = box21991_11_gram15_run0 :=
  box21991_11_gram15_run0_eq

private def box21991_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram15_run0 0 0 0 8 (178848536290260) false).map Grid.toRows)
private def box21991_11_gram15_left : Option (Grid 12) := box21991_11_gram15_leftRows.map Grid.ofRows
private theorem box21991_11_gram15_left_eq : splitChild? row21991Orientation.signs box21991_11_gram15_run0 0 0 0 8 (178848536290260) false = box21991_11_gram15_left := by decide +kernel

private def box21991_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram15_run0 0 0 0 8 (178848536290260) true).map Grid.toRows)
private def box21991_11_gram15_right : Option (Grid 12) := box21991_11_gram15_rightRows.map Grid.ofRows
private theorem box21991_11_gram15_right_eq : splitChild? row21991Orientation.signs box21991_11_gram15_run0 0 0 0 8 (178848536290260) true = box21991_11_gram15_right := by decide +kernel

private def box21991_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram15_left.bind (run row21991Orientation.signs 12 0xa09690a4a0949460a640607276b0b690b087a08790839840))).map Grid.toRows)
private def box21991_11_gram16_run0 : Option (Grid 12) := box21991_11_gram16_run0Rows.map Grid.ofRows
private theorem box21991_11_gram16_run0_eq : (box21991_11_gram15_left.bind (run row21991Orientation.signs 12 0xa09690a4a0949460a640607276b0b690b087a08790839840)) = box21991_11_gram16_run0 := by decide +kernel

private theorem box21991_11_gram16_run : box21991_11_gram15_left.bind (run row21991Orientation.signs 12 0xa09690a4a0949460a640607276b0b690b087a08790839840) = box21991_11_gram16_run0 :=
  box21991_11_gram16_run0_eq

def box21991_11_gram16 : Tree 12 := .close 12 0xa09690a4a0949460a640607276b0b690b087a08790839840
private theorem box21991_11_gram16_checked : box21991_11_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram16_run (by decide +kernel)

private def box21991_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram15_right.bind (run row21991Orientation.signs 17 0x60bab0a7a0b6b076a094b690a6909460a64090a3607276b094a0b690b640b087a087))).map Grid.toRows)
private def box21991_11_gram17_run0 : Option (Grid 12) := box21991_11_gram17_run0Rows.map Grid.ofRows
private theorem box21991_11_gram17_run0_eq : (box21991_11_gram15_right.bind (run row21991Orientation.signs 17 0x60bab0a7a0b6b076a094b690a6909460a64090a3607276b094a0b690b640b087a087)) = box21991_11_gram17_run0 := by decide +kernel

private theorem box21991_11_gram17_run : box21991_11_gram15_right.bind (run row21991Orientation.signs 17 0x60bab0a7a0b6b076a094b690a6909460a64090a3607276b094a0b690b640b087a087) = box21991_11_gram17_run0 :=
  box21991_11_gram17_run0_eq

def box21991_11_gram17 : Tree 12 := .close 17 0x60bab0a7a0b6b076a094b690a6909460a64090a3607276b094a0b690b640b087a087
private theorem box21991_11_gram17_checked : box21991_11_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram17_run (by decide +kernel)

def box21991_11_gram15 : Tree 12 := .split 1 0xb075 0 8 (178848536290260) box21991_11_gram16 box21991_11_gram17
private theorem box21991_11_gram15_checked : box21991_11_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box21991_11_gram15_run box21991_11_gram15_left_eq box21991_11_gram15_right_eq box21991_11_gram16_checked box21991_11_gram17_checked

private def box21991_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram14_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b075))).map Grid.toRows)
private def box21991_11_gram18_run0 : Option (Grid 12) := box21991_11_gram18_run0Rows.map Grid.ofRows
private theorem box21991_11_gram18_run0_eq : (box21991_11_gram14_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b075)) = box21991_11_gram18_run0 := by decide +kernel

private theorem box21991_11_gram18_run : box21991_11_gram14_right.bind (run row21991Orientation.signs 4 0xb6a9a690a087b075) = box21991_11_gram18_run0 :=
  box21991_11_gram18_run0_eq

private def box21991_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram18_run0 0 0 0 8 (178848536290260) false).map Grid.toRows)
private def box21991_11_gram18_left : Option (Grid 12) := box21991_11_gram18_leftRows.map Grid.ofRows
private theorem box21991_11_gram18_left_eq : splitChild? row21991Orientation.signs box21991_11_gram18_run0 0 0 0 8 (178848536290260) false = box21991_11_gram18_left := by decide +kernel

private def box21991_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram18_run0 0 0 0 8 (178848536290260) true).map Grid.toRows)
private def box21991_11_gram18_right : Option (Grid 12) := box21991_11_gram18_rightRows.map Grid.ofRows
private theorem box21991_11_gram18_right_eq : splitChild? row21991Orientation.signs box21991_11_gram18_run0 0 0 0 8 (178848536290260) true = box21991_11_gram18_right := by decide +kernel

private def box21991_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram18_left.bind (run row21991Orientation.signs 4 0x9083984090839840))).map Grid.toRows)
private def box21991_11_gram19_run0 : Option (Grid 12) := box21991_11_gram19_run0Rows.map Grid.ofRows
private theorem box21991_11_gram19_run0_eq : (box21991_11_gram18_left.bind (run row21991Orientation.signs 4 0x9083984090839840)) = box21991_11_gram19_run0 := by decide +kernel

private theorem box21991_11_gram19_run : box21991_11_gram18_left.bind (run row21991Orientation.signs 4 0x9083984090839840) = box21991_11_gram19_run0 :=
  box21991_11_gram19_run0_eq

private def box21991_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram19_run0 0 0 0 7 (190084464897158) false).map Grid.toRows)
private def box21991_11_gram19_left : Option (Grid 12) := box21991_11_gram19_leftRows.map Grid.ofRows
private theorem box21991_11_gram19_left_eq : splitChild? row21991Orientation.signs box21991_11_gram19_run0 0 0 0 7 (190084464897158) false = box21991_11_gram19_left := by decide +kernel

private def box21991_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram19_run0 0 0 0 7 (190084464897158) true).map Grid.toRows)
private def box21991_11_gram19_right : Option (Grid 12) := box21991_11_gram19_rightRows.map Grid.ofRows
private theorem box21991_11_gram19_right_eq : splitChild? row21991Orientation.signs box21991_11_gram19_run0 0 0 0 7 (190084464897158) true = box21991_11_gram19_right := by decide +kernel

private def box21991_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram19_left.bind (run row21991Orientation.signs 32 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a16071306130631097ba74a973a963a961a4a06490a363a0a690a9609460a13097ba74baa09490a397b094a0a690b490a9609460a64090a3607276b0b4a0b690a690b087a0877380))).map Grid.toRows)
private def box21991_11_gram20_run0 : Option (Grid 12) := box21991_11_gram20_run0Rows.map Grid.ofRows
private theorem box21991_11_gram20_run0_eq : (box21991_11_gram19_left.bind (run row21991Orientation.signs 32 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a16071306130631097ba74a973a963a961a4a06490a363a0a690a9609460a13097ba74baa09490a397b094a0a690b490a9609460a64090a3607276b0b4a0b690a690b087a0877380)) = box21991_11_gram20_run0 := by decide +kernel

private def box21991_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram20_run0.bind (run row21991Orientation.signs 19 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a160713061306310))).map Grid.toRows)
private def box21991_11_gram20_run32 : Option (Grid 12) := box21991_11_gram20_run32Rows.map Grid.ofRows
private theorem box21991_11_gram20_run32_eq : (box21991_11_gram20_run0.bind (run row21991Orientation.signs 19 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a160713061306310)) = box21991_11_gram20_run32 := by decide +kernel

private theorem box21991_11_gram20_run : box21991_11_gram19_left.bind (run row21991Orientation.signs 51 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a16071306130631097ba74a973a963a961a4a06490a363a0a690a9609460a13097ba74baa09490a397b094a0a690b490a9609460a64090a3607276b0b4a0b690a690b087a0877380) = box21991_11_gram20_run32 :=
  run_from_eq row21991Orientation.signs 32 19 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a16071306130631097ba74a973a963a961a4a06490a363a0a690a9609460a13097ba74baa09490a397b094a0a690b490a9609460a64090a3607276b0b4a0b690a690b087a0877380 box21991_11_gram20_run0_eq (box21991_11_gram20_run32_eq)

def box21991_11_gram20 : Tree 12 := .close 51 0x9051916095b791b7b17571a461a4a194a16490a39163a6907490a9609460a16071306130631097ba74a973a963a961a4a06490a363a0a690a9609460a13097ba74baa09490a397b094a0a690b490a9609460a64090a3607276b0b4a0b690a690b087a0877380
private theorem box21991_11_gram20_checked : box21991_11_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram20_run (by decide +kernel)

private def box21991_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram19_right.bind (run row21991Orientation.signs 5 0x86a490a3a640a0877320))).map Grid.toRows)
private def box21991_11_gram21_run0 : Option (Grid 12) := box21991_11_gram21_run0Rows.map Grid.ofRows
private theorem box21991_11_gram21_run0_eq : (box21991_11_gram19_right.bind (run row21991Orientation.signs 5 0x86a490a3a640a0877320)) = box21991_11_gram21_run0 := by decide +kernel

private theorem box21991_11_gram21_run : box21991_11_gram19_right.bind (run row21991Orientation.signs 5 0x86a490a3a640a0877320) = box21991_11_gram21_run0 :=
  box21991_11_gram21_run0_eq

private def box21991_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram21_run0 0 0 0 8 (163977529471070) false).map Grid.toRows)
private def box21991_11_gram21_left : Option (Grid 12) := box21991_11_gram21_leftRows.map Grid.ofRows
private theorem box21991_11_gram21_left_eq : splitChild? row21991Orientation.signs box21991_11_gram21_run0 0 0 0 8 (163977529471070) false = box21991_11_gram21_left := by decide +kernel

private def box21991_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram21_run0 0 0 0 8 (163977529471070) true).map Grid.toRows)
private def box21991_11_gram21_right : Option (Grid 12) := box21991_11_gram21_rightRows.map Grid.ofRows
private theorem box21991_11_gram21_right_eq : splitChild? row21991Orientation.signs box21991_11_gram21_run0 0 0 0 8 (163977529471070) true = box21991_11_gram21_right := by decide +kernel

private def box21991_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram21_left.bind (run row21991Orientation.signs 32 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296428194a092a09460a940a640a240213042964281403194a092a0a940a27343519460a3b873b8b387a087b3759083a25354814381408173803280827098408130))).map Grid.toRows)
private def box21991_11_gram22_run0 : Option (Grid 12) := box21991_11_gram22_run0Rows.map Grid.ofRows
private theorem box21991_11_gram22_run0_eq : (box21991_11_gram21_left.bind (run row21991Orientation.signs 32 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296428194a092a09460a940a640a240213042964281403194a092a0a940a27343519460a3b873b8b387a087b3759083a25354814381408173803280827098408130)) = box21991_11_gram22_run0 := by decide +kernel

private def box21991_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram22_run0.bind (run row21991Orientation.signs 32 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296))).map Grid.toRows)
private def box21991_11_gram22_run32 : Option (Grid 12) := box21991_11_gram22_run32Rows.map Grid.ofRows
private theorem box21991_11_gram22_run32_eq : (box21991_11_gram22_run0.bind (run row21991Orientation.signs 32 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296)) = box21991_11_gram22_run32 := by decide +kernel

private def box21991_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram22_run32.bind (run row21991Orientation.signs 22 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2))).map Grid.toRows)
private def box21991_11_gram22_run64 : Option (Grid 12) := box21991_11_gram22_run64Rows.map Grid.ofRows
private theorem box21991_11_gram22_run64_eq : (box21991_11_gram22_run32.bind (run row21991Orientation.signs 22 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2)) = box21991_11_gram22_run64 := by decide +kernel

private theorem box21991_11_gram22_run : box21991_11_gram21_left.bind (run row21991Orientation.signs 86 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296428194a092a09460a940a640a240213042964281403194a092a0a940a27343519460a3b873b8b387a087b3759083a25354814381408173803280827098408130) = box21991_11_gram22_run64 :=
  run_from_eq row21991Orientation.signs 32 54 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296428194a092a09460a940a640a240213042964281403194a092a0a940a27343519460a3b873b8b387a087b3759083a25354814381408173803280827098408130 box21991_11_gram22_run0_eq (run_from_eq row21991Orientation.signs 32 22 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296 box21991_11_gram22_run32_eq (box21991_11_gram22_run64_eq))

def box21991_11_gram22 : Tree 12 := .close 86 0xa382a3424281a241824184214321a190a9609160a64021303210429661a421a460a492a3914384a243a260a2a382a042428140314321a240a13021303210a3b8b3874296b37521a443a2428192a0a240a13021303210a3b873b8b3874296b375218492a0a690a940a2404296428194a092a09460a940a640a240213042964281403194a092a0a940a27343519460a3b873b8b387a087b3759083a25354814381408173803280827098408130
private theorem box21991_11_gram22_checked : box21991_11_gram22.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram22_run (by decide +kernel)

private def box21991_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram21_right.bind (run row21991Orientation.signs 18 0x2130a27332a061a490a3a27394a0b690a690a130a3b8b387b087a087b375738082308130))).map Grid.toRows)
private def box21991_11_gram23_run0 : Option (Grid 12) := box21991_11_gram23_run0Rows.map Grid.ofRows
private theorem box21991_11_gram23_run0_eq : (box21991_11_gram21_right.bind (run row21991Orientation.signs 18 0x2130a27332a061a490a3a27394a0b690a690a130a3b8b387b087a087b375738082308130)) = box21991_11_gram23_run0 := by decide +kernel

private theorem box21991_11_gram23_run : box21991_11_gram21_right.bind (run row21991Orientation.signs 18 0x2130a27332a061a490a3a27394a0b690a690a130a3b8b387b087a087b375738082308130) = box21991_11_gram23_run0 :=
  box21991_11_gram23_run0_eq

private def box21991_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram23_run0 0 0 0 7 (199337507412899) false).map Grid.toRows)
private def box21991_11_gram23_left : Option (Grid 12) := box21991_11_gram23_leftRows.map Grid.ofRows
private theorem box21991_11_gram23_left_eq : splitChild? row21991Orientation.signs box21991_11_gram23_run0 0 0 0 7 (199337507412899) false = box21991_11_gram23_left := by decide +kernel

private def box21991_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram23_run0 0 0 0 7 (199337507412899) true).map Grid.toRows)
private def box21991_11_gram23_right : Option (Grid 12) := box21991_11_gram23_rightRows.map Grid.ofRows
private theorem box21991_11_gram23_right_eq : splitChild? row21991Orientation.signs box21991_11_gram23_run0 0 0 0 7 (199337507412899) true = box21991_11_gram23_right := by decide +kernel

private def box21991_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram23_left.bind (run row21991Orientation.signs 32 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a27386a243a2a38286b1a9b061b0b6a086a0b4a094a032a0b690a690b4909460a640a1307130a3b8b387b087a0874296b375b17592a3a273607276b0738082707130))).map Grid.toRows)
private def box21991_11_gram24_run0 : Option (Grid 12) := box21991_11_gram24_run0Rows.map Grid.ofRows
private theorem box21991_11_gram24_run0_eq : (box21991_11_gram23_left.bind (run row21991Orientation.signs 32 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a27386a243a2a38286b1a9b061b0b6a086a0b4a094a032a0b690a690b4909460a640a1307130a3b8b387b087a0874296b375b17592a3a273607276b0738082707130)) = box21991_11_gram24_run0 := by decide +kernel

private def box21991_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram24_run0.bind (run row21991Orientation.signs 24 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a273))).map Grid.toRows)
private def box21991_11_gram24_run32 : Option (Grid 12) := box21991_11_gram24_run32Rows.map Grid.ofRows
private theorem box21991_11_gram24_run32_eq : (box21991_11_gram24_run0.bind (run row21991Orientation.signs 24 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a273)) = box21991_11_gram24_run32 := by decide +kernel

private theorem box21991_11_gram24_run : box21991_11_gram23_left.bind (run row21991Orientation.signs 56 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a27386a243a2a38286b1a9b061b0b6a086a0b4a094a032a0b690a690b4909460a640a1307130a3b8b387b087a0874296b375b17592a3a273607276b0738082707130) = box21991_11_gram24_run32 :=
  run_from_eq row21991Orientation.signs 32 24 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a27386a243a2a38286b1a9b061b0b6a086a0b4a094a032a0b690a690b4909460a640a1307130a3b8b387b087a0874296b375b17592a3a273607276b0738082707130 box21991_11_gram24_run0_eq (box21991_11_gram24_run32_eq)

def box21991_11_gram24 : Tree 12 := .close 56 0xa0424281a2618261a24182414031432161b0b690a690a1302130321084ba42962186b17586b461a4a16492a390a3a27386a243a2a38286b1a9b061b0b6a086a0b4a094a032a0b690a690b4909460a640a1307130a3b8b387b087a0874296b375b17592a3a273607276b0738082707130
private theorem box21991_11_gram24_checked : box21991_11_gram24.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram24_run (by decide +kernel)

private def box21991_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram23_right.bind (run row21991Orientation.signs 32 0xb06565825062605286b160b150b1b6816581862161b0b690b160213086102186b17561a490a3658286b186a032a0b690a690a640a1307130a3b8b387b087a087b375b17590a3a273a38273808270327071307320))).map Grid.toRows)
private def box21991_11_gram25_run0 : Option (Grid 12) := box21991_11_gram25_run0Rows.map Grid.ofRows
private theorem box21991_11_gram25_run0_eq : (box21991_11_gram23_right.bind (run row21991Orientation.signs 32 0xb06565825062605286b160b150b1b6816581862161b0b690b160213086102186b17561a490a3658286b186a032a0b690a690a640a1307130a3b8b387b087a087b375b17590a3a273a38273808270327071307320)) = box21991_11_gram25_run0 := by decide +kernel

private def box21991_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram25_run0.bind (run row21991Orientation.signs 10 0xb06565825062605286b160b150b1b68165818621))).map Grid.toRows)
private def box21991_11_gram25_run32 : Option (Grid 12) := box21991_11_gram25_run32Rows.map Grid.ofRows
private theorem box21991_11_gram25_run32_eq : (box21991_11_gram25_run0.bind (run row21991Orientation.signs 10 0xb06565825062605286b160b150b1b68165818621)) = box21991_11_gram25_run32 := by decide +kernel

private theorem box21991_11_gram25_run : box21991_11_gram23_right.bind (run row21991Orientation.signs 42 0xb06565825062605286b160b150b1b6816581862161b0b690b160213086102186b17561a490a3658286b186a032a0b690a690a640a1307130a3b8b387b087a087b375b17590a3a273a38273808270327071307320) = box21991_11_gram25_run32 :=
  run_from_eq row21991Orientation.signs 32 10 0xb06565825062605286b160b150b1b6816581862161b0b690b160213086102186b17561a490a3658286b186a032a0b690a690a640a1307130a3b8b387b087a087b375b17590a3a273a38273808270327071307320 box21991_11_gram25_run0_eq (box21991_11_gram25_run32_eq)

def box21991_11_gram25 : Tree 12 := .close 42 0xb06565825062605286b160b150b1b6816581862161b0b690b160213086102186b17561a490a3658286b186a032a0b690a690a640a1307130a3b8b387b087a087b375b17590a3a273a38273808270327071307320
private theorem box21991_11_gram25_checked : box21991_11_gram25.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram25_run (by decide +kernel)

def box21991_11_gram23 : Tree 12 := .split 18 0x2130a27332a061a490a3a27394a0b690a690a130a3b8b387b087a087b375738082308130 0 7 (199337507412899) box21991_11_gram24 box21991_11_gram25
private theorem box21991_11_gram23_checked : box21991_11_gram23.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram23_run box21991_11_gram23_left_eq box21991_11_gram23_right_eq box21991_11_gram24_checked box21991_11_gram25_checked

def box21991_11_gram21 : Tree 12 := .split 5 0x86a490a3a640a0877320 0 8 (163977529471070) box21991_11_gram22 box21991_11_gram23
private theorem box21991_11_gram21_checked : box21991_11_gram21.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram21_run box21991_11_gram21_left_eq box21991_11_gram21_right_eq box21991_11_gram22_checked box21991_11_gram23_checked

def box21991_11_gram19 : Tree 12 := .split 4 0x9083984090839840 0 7 (190084464897158) box21991_11_gram20 box21991_11_gram21
private theorem box21991_11_gram19_checked : box21991_11_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box21991_11_gram19_run box21991_11_gram19_left_eq box21991_11_gram19_right_eq box21991_11_gram20_checked box21991_11_gram21_checked

private def box21991_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram18_right.bind (run row21991Orientation.signs 4 0xb69090a3b0878230))).map Grid.toRows)
private def box21991_11_gram26_run0 : Option (Grid 12) := box21991_11_gram26_run0Rows.map Grid.ofRows
private theorem box21991_11_gram26_run0_eq : (box21991_11_gram18_right.bind (run row21991Orientation.signs 4 0xb69090a3b0878230)) = box21991_11_gram26_run0 := by decide +kernel

private theorem box21991_11_gram26_run : box21991_11_gram18_right.bind (run row21991Orientation.signs 4 0xb69090a3b0878230) = box21991_11_gram26_run0 :=
  box21991_11_gram26_run0_eq

private def box21991_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram26_run0 0 0 0 7 (190084464897158) false).map Grid.toRows)
private def box21991_11_gram26_left : Option (Grid 12) := box21991_11_gram26_leftRows.map Grid.ofRows
private theorem box21991_11_gram26_left_eq : splitChild? row21991Orientation.signs box21991_11_gram26_run0 0 0 0 7 (190084464897158) false = box21991_11_gram26_left := by decide +kernel

private def box21991_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram26_run0 0 0 0 7 (190084464897158) true).map Grid.toRows)
private def box21991_11_gram26_right : Option (Grid 12) := box21991_11_gram26_rightRows.map Grid.ofRows
private theorem box21991_11_gram26_right_eq : splitChild? row21991Orientation.signs box21991_11_gram26_run0 0 0 0 7 (190084464897158) true = box21991_11_gram26_right := by decide +kernel

private def box21991_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram26_left.bind (run row21991Orientation.signs 10 0x74bab49090a3b4a0b4609460b087a087607276b0))).map Grid.toRows)
private def box21991_11_gram27_run0 : Option (Grid 12) := box21991_11_gram27_run0Rows.map Grid.ofRows
private theorem box21991_11_gram27_run0_eq : (box21991_11_gram26_left.bind (run row21991Orientation.signs 10 0x74bab49090a3b4a0b4609460b087a087607276b0)) = box21991_11_gram27_run0 := by decide +kernel

private theorem box21991_11_gram27_run : box21991_11_gram26_left.bind (run row21991Orientation.signs 10 0x74bab49090a3b4a0b4609460b087a087607276b0) = box21991_11_gram27_run0 :=
  box21991_11_gram27_run0_eq

private def box21991_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram27_run0 0 0 0 8 (193719543109450) false).map Grid.toRows)
private def box21991_11_gram27_left : Option (Grid 12) := box21991_11_gram27_leftRows.map Grid.ofRows
private theorem box21991_11_gram27_left_eq : splitChild? row21991Orientation.signs box21991_11_gram27_run0 0 0 0 8 (193719543109450) false = box21991_11_gram27_left := by decide +kernel

private def box21991_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram27_run0 0 0 0 8 (193719543109450) true).map Grid.toRows)
private def box21991_11_gram27_right : Option (Grid 12) := box21991_11_gram27_rightRows.map Grid.ofRows
private theorem box21991_11_gram27_right_eq : splitChild? row21991Orientation.signs box21991_11_gram27_run0 0 0 0 8 (193719543109450) true = box21991_11_gram27_right := by decide +kernel

private def box21991_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram27_left.bind (run row21991Orientation.signs 30 0x31606130631063a9a3b8b39761a49762a9b097b0a6b092a0b690a96063b992a690a3a9b0a6b0b6a092a0b690a640a130b387a287b087a08773808270))).map Grid.toRows)
private def box21991_11_gram28_run0 : Option (Grid 12) := box21991_11_gram28_run0Rows.map Grid.ofRows
private theorem box21991_11_gram28_run0_eq : (box21991_11_gram27_left.bind (run row21991Orientation.signs 30 0x31606130631063a9a3b8b39761a49762a9b097b0a6b092a0b690a96063b992a690a3a9b0a6b0b6a092a0b690a640a130b387a287b087a08773808270)) = box21991_11_gram28_run0 := by decide +kernel

private theorem box21991_11_gram28_run : box21991_11_gram27_left.bind (run row21991Orientation.signs 30 0x31606130631063a9a3b8b39761a49762a9b097b0a6b092a0b690a96063b992a690a3a9b0a6b0b6a092a0b690a640a130b387a287b087a08773808270) = box21991_11_gram28_run0 :=
  box21991_11_gram28_run0_eq

def box21991_11_gram28 : Tree 12 := .close 30 0x31606130631063a9a3b8b39761a49762a9b097b0a6b092a0b690a96063b992a690a3a9b0a6b0b6a092a0b690a640a130b387a287b087a08773808270
private theorem box21991_11_gram28_checked : box21991_11_gram28.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram28_run (by decide +kernel)

private def box21991_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram27_right.bind (run row21991Orientation.signs 23 0x40212140421040b7428774b6428176b074b0b6a0b4a0b690b490a6402130321082a7a287b087a087218582308130))).map Grid.toRows)
private def box21991_11_gram29_run0 : Option (Grid 12) := box21991_11_gram29_run0Rows.map Grid.ofRows
private theorem box21991_11_gram29_run0_eq : (box21991_11_gram27_right.bind (run row21991Orientation.signs 23 0x40212140421040b7428774b6428176b074b0b6a0b4a0b690b490a6402130321082a7a287b087a087218582308130)) = box21991_11_gram29_run0 := by decide +kernel

private theorem box21991_11_gram29_run : box21991_11_gram27_right.bind (run row21991Orientation.signs 23 0x40212140421040b7428774b6428176b074b0b6a0b4a0b690b490a6402130321082a7a287b087a087218582308130) = box21991_11_gram29_run0 :=
  box21991_11_gram29_run0_eq

def box21991_11_gram29 : Tree 12 := .close 23 0x40212140421040b7428774b6428176b074b0b6a0b4a0b690b490a6402130321082a7a287b087a087218582308130
private theorem box21991_11_gram29_checked : box21991_11_gram29.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram29_run (by decide +kernel)

def box21991_11_gram27 : Tree 12 := .split 10 0x74bab49090a3b4a0b4609460b087a087607276b0 0 8 (193719543109450) box21991_11_gram28 box21991_11_gram29
private theorem box21991_11_gram27_checked : box21991_11_gram27.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box21991_11_gram27_run box21991_11_gram27_left_eq box21991_11_gram27_right_eq box21991_11_gram28_checked box21991_11_gram29_checked

private def box21991_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram26_right.bind (run row21991Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21991_11_gram30_run0 : Option (Grid 12) := box21991_11_gram30_run0Rows.map Grid.ofRows
private theorem box21991_11_gram30_run0_eq : (box21991_11_gram26_right.bind (run row21991Orientation.signs 1 0x7320)) = box21991_11_gram30_run0 := by decide +kernel

private theorem box21991_11_gram30_run : box21991_11_gram26_right.bind (run row21991Orientation.signs 1 0x7320) = box21991_11_gram30_run0 :=
  box21991_11_gram30_run0_eq

private def box21991_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram30_run0 0 0 0 8 (193719543109450) false).map Grid.toRows)
private def box21991_11_gram30_left : Option (Grid 12) := box21991_11_gram30_leftRows.map Grid.ofRows
private theorem box21991_11_gram30_left_eq : splitChild? row21991Orientation.signs box21991_11_gram30_run0 0 0 0 8 (193719543109450) false = box21991_11_gram30_left := by decide +kernel

private def box21991_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_11_gram30_run0 0 0 0 8 (193719543109450) true).map Grid.toRows)
private def box21991_11_gram30_right : Option (Grid 12) := box21991_11_gram30_rightRows.map Grid.ofRows
private theorem box21991_11_gram30_right_eq : splitChild? row21991Orientation.signs box21991_11_gram30_run0 0 0 0 8 (193719543109450) true = box21991_11_gram30_right := by decide +kernel

private def box21991_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram30_left.bind (run row21991Orientation.signs 32 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b842962185b37592a343a24231403194a04381403190a343a27532428132a02130a3b84296b37592a3a382753294a032a0a3b8b387a287b087a087b375738082708130))).map Grid.toRows)
private def box21991_11_gram31_run0 : Option (Grid 12) := box21991_11_gram31_run0Rows.map Grid.ofRows
private theorem box21991_11_gram31_run0_eq : (box21991_11_gram30_left.bind (run row21991Orientation.signs 32 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b842962185b37592a343a24231403194a04381403190a343a27532428132a02130a3b84296b37592a3a382753294a032a0a3b8b387a287b087a087b375738082708130)) = box21991_11_gram31_run0 := by decide +kernel

private def box21991_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram31_run0.bind (run row21991Orientation.signs 32 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b84296))).map Grid.toRows)
private def box21991_11_gram31_run32 : Option (Grid 12) := box21991_11_gram31_run32Rows.map Grid.ofRows
private theorem box21991_11_gram31_run32_eq : (box21991_11_gram31_run0.bind (run row21991Orientation.signs 32 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b84296)) = box21991_11_gram31_run32 := by decide +kernel

private def box21991_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram31_run32.bind (run row21991Orientation.signs 10 0xa382a342428182418421432132a08240213084ba))).map Grid.toRows)
private def box21991_11_gram31_run64 : Option (Grid 12) := box21991_11_gram31_run64Rows.map Grid.ofRows
private theorem box21991_11_gram31_run64_eq : (box21991_11_gram31_run32.bind (run row21991Orientation.signs 10 0xa382a342428182418421432132a08240213084ba)) = box21991_11_gram31_run64 := by decide +kernel

private theorem box21991_11_gram31_run : box21991_11_gram30_left.bind (run row21991Orientation.signs 74 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b842962185b37592a343a24231403194a04381403190a343a27532428132a02130a3b84296b37592a3a382753294a032a0a3b8b387a287b087a087b375738082708130) = box21991_11_gram31_run64 :=
  run_from_eq row21991Orientation.signs 32 42 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b842962185b37592a343a24231403194a04381403190a343a27532428132a02130a3b84296b37592a3a382753294a032a0a3b8b387a287b087a087b375738082708130 box21991_11_gram31_run0_eq (run_from_eq row21991Orientation.signs 32 10 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b84296 box21991_11_gram31_run32_eq (box21991_11_gram31_run64_eq))

def box21991_11_gram31 : Tree 12 := .close 74 0xa382a342428182418421432132a08240213084ba429621a4a09492a3a38240314321b4a094a032a0b4909460a940429643a2a042a13242314031432194a094602130429692a390a343a2403194a032a0a3b842962185b37592a343a24231403194a04381403190a343a27532428132a02130a3b84296b37592a3a382753294a032a0a3b8b387a287b087a087b375738082708130
private theorem box21991_11_gram31_checked : box21991_11_gram31.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box21991_11_gram31_run (by decide +kernel)

private def box21991_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_11_gram30_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_11_gram32_run0 : Option (Grid 12) := box21991_11_gram32_run0Rows.map Grid.ofRows
private theorem box21991_11_gram32_run0_eq : (box21991_11_gram30_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_11_gram32_run0 := by decide +kernel

private theorem box21991_11_gram32_run : box21991_11_gram30_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_11_gram32_run0 :=
  box21991_11_gram32_run0_eq

def box21991_11_gram32 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_11_gram32_checked : box21991_11_gram32.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box21991_11_gram32_run (by decide +kernel)

def box21991_11_gram30 : Tree 12 := .split 1 0x7320 0 8 (193719543109450) box21991_11_gram31 box21991_11_gram32
private theorem box21991_11_gram30_checked : box21991_11_gram30.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram30_run box21991_11_gram30_left_eq box21991_11_gram30_right_eq box21991_11_gram31_checked box21991_11_gram32_checked

def box21991_11_gram26 : Tree 12 := .split 4 0xb69090a3b0878230 0 7 (190084464897158) box21991_11_gram27 box21991_11_gram30
private theorem box21991_11_gram26_checked : box21991_11_gram26.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram26_run box21991_11_gram26_left_eq box21991_11_gram26_right_eq box21991_11_gram27_checked box21991_11_gram30_checked

def box21991_11_gram18 : Tree 12 := .split 4 0xb6a9a690a087b075 0 8 (178848536290260) box21991_11_gram19 box21991_11_gram26
private theorem box21991_11_gram18_checked : box21991_11_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram18_run box21991_11_gram18_left_eq box21991_11_gram18_right_eq box21991_11_gram19_checked box21991_11_gram26_checked

def box21991_11_gram14 : Tree 12 := .split 0 0x0 0 7 (171578379865676) box21991_11_gram15 box21991_11_gram18
private theorem box21991_11_gram14_checked : box21991_11_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram14_run box21991_11_gram14_left_eq box21991_11_gram14_right_eq box21991_11_gram15_checked box21991_11_gram18_checked

def box21991_11_gram4 : Tree 12 := .split 0 0x0 0 8 (149106522651880) box21991_11_gram5 box21991_11_gram14
theorem box21991_11_gram4_checked : box21991_11_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_11_gram4_run box21991_11_gram4_left_eq box21991_11_gram4_right_eq box21991_11_gram5_checked box21991_11_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
