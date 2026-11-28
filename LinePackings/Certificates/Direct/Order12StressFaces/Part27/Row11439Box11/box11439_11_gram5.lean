module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box11.Bounds

/-! # Gram checks for row 11439 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_11_gram5_run : box11439_11_gram4_left.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram4_left :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram4_left

private def box11439_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram4_left 0 0 3 5 (-70761308236843) false).map Grid.toRows)
private def box11439_11_gram5_left : Option (Grid 12) := box11439_11_gram5_leftRows.map Grid.ofRows
private theorem box11439_11_gram5_left_eq : splitChild? row11439Orientation.signs box11439_11_gram4_left 0 0 3 5 (-70761308236843) false = box11439_11_gram5_left := by decide +kernel

private def box11439_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram4_left 0 0 3 5 (-70761308236843) true).map Grid.toRows)
private def box11439_11_gram5_right : Option (Grid 12) := box11439_11_gram5_rightRows.map Grid.ofRows
private theorem box11439_11_gram5_right_eq : splitChild? row11439Orientation.signs box11439_11_gram4_left 0 0 3 5 (-70761308236843) true = box11439_11_gram5_right := by decide +kernel

private def box11439_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_11_gram6_run0 : Option (Grid 12) := box11439_11_gram6_run0Rows.map Grid.ofRows
private theorem box11439_11_gram6_run0_eq : (box11439_11_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_11_gram6_run0 := by decide +kernel

private theorem box11439_11_gram6_run : box11439_11_gram5_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_11_gram6_run0 :=
  box11439_11_gram6_run0_eq

private def box11439_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram6_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram6_left : Option (Grid 12) := box11439_11_gram6_leftRows.map Grid.ofRows
private theorem box11439_11_gram6_left_eq : splitChild? row11439Orientation.signs box11439_11_gram6_run0 0 0 0 5 (69560036748830) false = box11439_11_gram6_left := by decide +kernel

private def box11439_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram6_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram6_right : Option (Grid 12) := box11439_11_gram6_rightRows.map Grid.ofRows
private theorem box11439_11_gram6_right_eq : splitChild? row11439Orientation.signs box11439_11_gram6_run0 0 0 0 5 (69560036748830) true = box11439_11_gram6_right := by decide +kernel

private def box11439_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram6_left.bind (run row11439Orientation.signs 10 0x8732823181505120213032108230213032102150))).map Grid.toRows)
private def box11439_11_gram7_run0 : Option (Grid 12) := box11439_11_gram7_run0Rows.map Grid.ofRows
private theorem box11439_11_gram7_run0_eq : (box11439_11_gram6_left.bind (run row11439Orientation.signs 10 0x8732823181505120213032108230213032102150)) = box11439_11_gram7_run0 := by decide +kernel

private theorem box11439_11_gram7_run : box11439_11_gram6_left.bind (run row11439Orientation.signs 10 0x8732823181505120213032108230213032102150) = box11439_11_gram7_run0 :=
  box11439_11_gram7_run0_eq

private def box11439_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram7_run0 0 0 3 10 (-185380471069631) false).map Grid.toRows)
private def box11439_11_gram7_left : Option (Grid 12) := box11439_11_gram7_leftRows.map Grid.ofRows
private theorem box11439_11_gram7_left_eq : splitChild? row11439Orientation.signs box11439_11_gram7_run0 0 0 3 10 (-185380471069631) false = box11439_11_gram7_left := by decide +kernel

private def box11439_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram7_run0 0 0 3 10 (-185380471069631) true).map Grid.toRows)
private def box11439_11_gram7_right : Option (Grid 12) := box11439_11_gram7_rightRows.map Grid.ofRows
private theorem box11439_11_gram7_right_eq : splitChild? row11439Orientation.signs box11439_11_gram7_run0 0 0 3 10 (-185380471069631) true = box11439_11_gram7_right := by decide +kernel

private def box11439_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram7_left.bind (run row11439Orientation.signs 32 0x7032723170312150723071302130508771a570a5a17587a3a7835183a751a05185a051203210a15287327132a071a25182312130532051203210a15271327032a2712130321021505183a0738150708587a385a3a783a183a083))).map Grid.toRows)
private def box11439_11_gram8_run0 : Option (Grid 12) := box11439_11_gram8_run0Rows.map Grid.ofRows
private theorem box11439_11_gram8_run0_eq : (box11439_11_gram7_left.bind (run row11439Orientation.signs 32 0x7032723170312150723071302130508771a570a5a17587a3a7835183a751a05185a051203210a15287327132a071a25182312130532051203210a15271327032a2712130321021505183a0738150708587a385a3a783a183a083)) = box11439_11_gram8_run0 := by decide +kernel

private def box11439_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram8_run0.bind (run row11439Orientation.signs 13 0x7032723170312150723071302130508771a570a5a17587a3a783))).map Grid.toRows)
private def box11439_11_gram8_run32 : Option (Grid 12) := box11439_11_gram8_run32Rows.map Grid.ofRows
private theorem box11439_11_gram8_run32_eq : (box11439_11_gram8_run0.bind (run row11439Orientation.signs 13 0x7032723170312150723071302130508771a570a5a17587a3a783)) = box11439_11_gram8_run32 := by decide +kernel

private theorem box11439_11_gram8_run : box11439_11_gram7_left.bind (run row11439Orientation.signs 45 0x7032723170312150723071302130508771a570a5a17587a3a7835183a751a05185a051203210a15287327132a071a25182312130532051203210a15271327032a2712130321021505183a0738150708587a385a3a783a183a083) = box11439_11_gram8_run32 :=
  run_from_eq row11439Orientation.signs 32 13 0x7032723170312150723071302130508771a570a5a17587a3a7835183a751a05185a051203210a15287327132a071a25182312130532051203210a15271327032a2712130321021505183a0738150708587a385a3a783a183a083 box11439_11_gram8_run0_eq (box11439_11_gram8_run32_eq)

def box11439_11_gram8 : Tree 12 := .close 45 0x7032723170312150723071302130508771a570a5a17587a3a7835183a751a05185a051203210a15287327132a071a25182312130532051203210a15271327032a2712130321021505183a0738150708587a385a3a783a183a083
private theorem box11439_11_gram8_checked : box11439_11_gram8.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram8_run (by decide +kernel)

private def box11439_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram7_right.bind (run row11439Orientation.signs 21 0x52a1a25121305120321021a5a152a25121305120321021a55183a152a27181502130321085a3a783a183))).map Grid.toRows)
private def box11439_11_gram9_run0 : Option (Grid 12) := box11439_11_gram9_run0Rows.map Grid.ofRows
private theorem box11439_11_gram9_run0_eq : (box11439_11_gram7_right.bind (run row11439Orientation.signs 21 0x52a1a25121305120321021a5a152a25121305120321021a55183a152a27181502130321085a3a783a183)) = box11439_11_gram9_run0 := by decide +kernel

private theorem box11439_11_gram9_run : box11439_11_gram7_right.bind (run row11439Orientation.signs 21 0x52a1a25121305120321021a5a152a25121305120321021a55183a152a27181502130321085a3a783a183) = box11439_11_gram9_run0 :=
  box11439_11_gram9_run0_eq

def box11439_11_gram9 : Tree 12 := .close 21 0x52a1a25121305120321021a5a152a25121305120321021a55183a152a27181502130321085a3a783a183
private theorem box11439_11_gram9_checked : box11439_11_gram9.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram9_run (by decide +kernel)

def box11439_11_gram7 : Tree 12 := .split 10 0x8732823181505120213032108230213032102150 3 10 (-185380471069631) box11439_11_gram8 box11439_11_gram9
private theorem box11439_11_gram7_checked : box11439_11_gram7.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram7_run box11439_11_gram7_left_eq box11439_11_gram7_right_eq box11439_11_gram8_checked box11439_11_gram9_checked

private theorem box11439_11_gram10_run : box11439_11_gram6_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram6_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram6_right

private def box11439_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram6_right 0 0 3 10 (-185380471069631) false).map Grid.toRows)
private def box11439_11_gram10_left : Option (Grid 12) := box11439_11_gram10_leftRows.map Grid.ofRows
private theorem box11439_11_gram10_left_eq : splitChild? row11439Orientation.signs box11439_11_gram6_right 0 0 3 10 (-185380471069631) false = box11439_11_gram10_left := by decide +kernel

private def box11439_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram6_right 0 0 3 10 (-185380471069631) true).map Grid.toRows)
private def box11439_11_gram10_right : Option (Grid 12) := box11439_11_gram10_rightRows.map Grid.ofRows
private theorem box11439_11_gram10_right_eq : splitChild? row11439Orientation.signs box11439_11_gram6_right 0 0 3 10 (-185380471069631) true = box11439_11_gram10_right := by decide +kernel

private def box11439_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram10_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_11_gram11_run0 : Option (Grid 12) := box11439_11_gram11_run0Rows.map Grid.ofRows
private theorem box11439_11_gram11_run0_eq : (box11439_11_gram10_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_11_gram11_run0 := by decide +kernel

private theorem box11439_11_gram11_run : box11439_11_gram10_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_11_gram11_run0 :=
  box11439_11_gram11_run0_eq

private def box11439_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram11_run0 0 0 3 5 (-93393977152715) false).map Grid.toRows)
private def box11439_11_gram11_left : Option (Grid 12) := box11439_11_gram11_leftRows.map Grid.ofRows
private theorem box11439_11_gram11_left_eq : splitChild? row11439Orientation.signs box11439_11_gram11_run0 0 0 3 5 (-93393977152715) false = box11439_11_gram11_left := by decide +kernel

private def box11439_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram11_run0 0 0 3 5 (-93393977152715) true).map Grid.toRows)
private def box11439_11_gram11_right : Option (Grid 12) := box11439_11_gram11_rightRows.map Grid.ofRows
private theorem box11439_11_gram11_right_eq : splitChild? row11439Orientation.signs box11439_11_gram11_run0 0 0 3 5 (-93393977152715) true = box11439_11_gram11_right := by decide +kernel

private def box11439_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram11_left.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_11_gram12_run0 : Option (Grid 12) := box11439_11_gram12_run0Rows.map Grid.ofRows
private theorem box11439_11_gram12_run0_eq : (box11439_11_gram11_left.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_11_gram12_run0 := by decide +kernel

private theorem box11439_11_gram12_run : box11439_11_gram11_left.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_11_gram12_run0 :=
  box11439_11_gram12_run0_eq

def box11439_11_gram12 : Tree 12 := .close 2 0xa3858530
private theorem box11439_11_gram12_checked : box11439_11_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram12_run (by decide +kernel)

private def box11439_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram11_right.bind (run row11439Orientation.signs 13 0x5183215081305183607281505183708387538053815085a35183))).map Grid.toRows)
private def box11439_11_gram13_run0 : Option (Grid 12) := box11439_11_gram13_run0Rows.map Grid.ofRows
private theorem box11439_11_gram13_run0_eq : (box11439_11_gram11_right.bind (run row11439Orientation.signs 13 0x5183215081305183607281505183708387538053815085a35183)) = box11439_11_gram13_run0 := by decide +kernel

private theorem box11439_11_gram13_run : box11439_11_gram11_right.bind (run row11439Orientation.signs 13 0x5183215081305183607281505183708387538053815085a35183) = box11439_11_gram13_run0 :=
  box11439_11_gram13_run0_eq

private def box11439_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram13_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram13_left : Option (Grid 12) := box11439_11_gram13_leftRows.map Grid.ofRows
private theorem box11439_11_gram13_left_eq : splitChild? row11439Orientation.signs box11439_11_gram13_run0 0 0 0 5 (91592069920696) false = box11439_11_gram13_left := by decide +kernel

private def box11439_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram13_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram13_right : Option (Grid 12) := box11439_11_gram13_rightRows.map Grid.ofRows
private theorem box11439_11_gram13_right_eq : splitChild? row11439Orientation.signs box11439_11_gram13_run0 0 0 0 5 (91592069920696) true = box11439_11_gram13_right := by decide +kernel

private def box11439_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram13_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a486536532643242502130321063a56452653263a16571a2714031432140214250213061205120321060324031432140212130321063a5a1834350215021303210))).map Grid.toRows)
private def box11439_11_gram14_run0 : Option (Grid 12) := box11439_11_gram14_run0Rows.map Grid.ofRows
private theorem box11439_11_gram14_run0_eq : (box11439_11_gram13_left.bind (run row11439Orientation.signs 32 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a486536532643242502130321063a56452653263a16571a2714031432140214250213061205120321060324031432140212130321063a5a1834350215021303210)) = box11439_11_gram14_run0 := by decide +kernel

private def box11439_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram14_run0.bind (run row11439Orientation.signs 27 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a4))).map Grid.toRows)
private def box11439_11_gram14_run32 : Option (Grid 12) := box11439_11_gram14_run32Rows.map Grid.ofRows
private theorem box11439_11_gram14_run32_eq : (box11439_11_gram14_run0.bind (run row11439Orientation.signs 27 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a4)) = box11439_11_gram14_run32 := by decide +kernel

private theorem box11439_11_gram14_run : box11439_11_gram13_left.bind (run row11439Orientation.signs 59 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a486536532643242502130321063a56452653263a16571a2714031432140214250213061205120321060324031432140212130321063a5a1834350215021303210) = box11439_11_gram14_run32 :=
  run_from_eq row11439Orientation.signs 32 27 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a486536532643242502130321063a56452653263a16571a2714031432140214250213061205120321060324031432140212130321063a5a1834350215021303210 box11439_11_gram14_run0_eq (box11439_11_gram14_run32_eq)

def box11439_11_gram14 : Tree 12 := .close 59 0x3182813282312130321082a6218386502130321082a6218365826032865082a663a48653658265326432603282314321321082a663a486536532643242502130321063a56452653263a16571a2714031432140214250213061205120321060324031432140212130321063a5a1834350215021303210
private theorem box11439_11_gram14_checked : box11439_11_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram14_run (by decide +kernel)

private def box11439_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_11_gram15_run0 : Option (Grid 12) := box11439_11_gram15_run0Rows.map Grid.ofRows
private theorem box11439_11_gram15_run0_eq : (box11439_11_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_11_gram15_run0 := by decide +kernel

private theorem box11439_11_gram15_run : box11439_11_gram13_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_11_gram15_run0 :=
  box11439_11_gram15_run0_eq

def box11439_11_gram15 : Tree 12 := .close 2 0xa3858530
private theorem box11439_11_gram15_checked : box11439_11_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram15_run (by decide +kernel)

def box11439_11_gram13 : Tree 12 := .split 13 0x5183215081305183607281505183708387538053815085a35183 0 5 (91592069920696) box11439_11_gram14 box11439_11_gram15
private theorem box11439_11_gram13_checked : box11439_11_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram13_run box11439_11_gram13_left_eq box11439_11_gram13_right_eq box11439_11_gram14_checked box11439_11_gram15_checked

def box11439_11_gram11 : Tree 12 := .split 1 0x85a3 3 5 (-93393977152715) box11439_11_gram12 box11439_11_gram13
private theorem box11439_11_gram11_checked : box11439_11_gram11.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram11_run box11439_11_gram11_left_eq box11439_11_gram11_right_eq box11439_11_gram12_checked box11439_11_gram13_checked

private def box11439_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram10_right.bind (run row11439Orientation.signs 4 0x708393a887a385a3))).map Grid.toRows)
private def box11439_11_gram16_run0 : Option (Grid 12) := box11439_11_gram16_run0Rows.map Grid.ofRows
private theorem box11439_11_gram16_run0_eq : (box11439_11_gram10_right.bind (run row11439Orientation.signs 4 0x708393a887a385a3)) = box11439_11_gram16_run0 := by decide +kernel

private theorem box11439_11_gram16_run : box11439_11_gram10_right.bind (run row11439Orientation.signs 4 0x708393a887a385a3) = box11439_11_gram16_run0 :=
  box11439_11_gram16_run0_eq

private def box11439_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram16_run0 0 0 3 5 (-93393977152715) false).map Grid.toRows)
private def box11439_11_gram16_left : Option (Grid 12) := box11439_11_gram16_leftRows.map Grid.ofRows
private theorem box11439_11_gram16_left_eq : splitChild? row11439Orientation.signs box11439_11_gram16_run0 0 0 3 5 (-93393977152715) false = box11439_11_gram16_left := by decide +kernel

private def box11439_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram16_run0 0 0 3 5 (-93393977152715) true).map Grid.toRows)
private def box11439_11_gram16_right : Option (Grid 12) := box11439_11_gram16_rightRows.map Grid.ofRows
private theorem box11439_11_gram16_right_eq : splitChild? row11439Orientation.signs box11439_11_gram16_run0 0 0 3 5 (-93393977152715) true = box11439_11_gram16_right := by decide +kernel

private def box11439_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram16_left.bind (run row11439Orientation.signs 8 0xa08585a3a0835083a073a75380538530))).map Grid.toRows)
private def box11439_11_gram17_run0 : Option (Grid 12) := box11439_11_gram17_run0Rows.map Grid.ofRows
private theorem box11439_11_gram17_run0_eq : (box11439_11_gram16_left.bind (run row11439Orientation.signs 8 0xa08585a3a0835083a073a75380538530)) = box11439_11_gram17_run0 := by decide +kernel

private theorem box11439_11_gram17_run : box11439_11_gram16_left.bind (run row11439Orientation.signs 8 0xa08585a3a0835083a073a75380538530) = box11439_11_gram17_run0 :=
  box11439_11_gram17_run0_eq

def box11439_11_gram17 : Tree 12 := .close 8 0xa08585a3a0835083a073a75380538530
private theorem box11439_11_gram17_checked : box11439_11_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram17_run (by decide +kernel)

private def box11439_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram16_right.bind (run row11439Orientation.signs 20 0x40a12150a1835183a0836072823081307083a073875380533270815085a351838073a75387537053))).map Grid.toRows)
private def box11439_11_gram18_run0 : Option (Grid 12) := box11439_11_gram18_run0Rows.map Grid.ofRows
private theorem box11439_11_gram18_run0_eq : (box11439_11_gram16_right.bind (run row11439Orientation.signs 20 0x40a12150a1835183a0836072823081307083a073875380533270815085a351838073a75387537053)) = box11439_11_gram18_run0 := by decide +kernel

private theorem box11439_11_gram18_run : box11439_11_gram16_right.bind (run row11439Orientation.signs 20 0x40a12150a1835183a0836072823081307083a073875380533270815085a351838073a75387537053) = box11439_11_gram18_run0 :=
  box11439_11_gram18_run0_eq

private def box11439_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram18_run0 0 0 0 5 (89702232192030) false).map Grid.toRows)
private def box11439_11_gram18_left : Option (Grid 12) := box11439_11_gram18_leftRows.map Grid.ofRows
private theorem box11439_11_gram18_left_eq : splitChild? row11439Orientation.signs box11439_11_gram18_run0 0 0 0 5 (89702232192030) false = box11439_11_gram18_left := by decide +kernel

private def box11439_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram18_run0 0 0 0 5 (89702232192030) true).map Grid.toRows)
private def box11439_11_gram18_right : Option (Grid 12) := box11439_11_gram18_rightRows.map Grid.ofRows
private theorem box11439_11_gram18_right_eq : splitChild? row11439Orientation.signs box11439_11_gram18_run0 0 0 0 5 (89702232192030) true = box11439_11_gram18_right := by decide +kernel

private def box11439_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram18_left.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453a25382536532743264326571432192804250a15021306420612051203210905463a140a182314021213061203210a05380536172a052a2714250215021303210))).map Grid.toRows)
private def box11439_11_gram19_run0 : Option (Grid 12) := box11439_11_gram19_run0Rows.map Grid.ofRows
private theorem box11439_11_gram19_run0_eq : (box11439_11_gram18_left.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453a25382536532743264326571432192804250a15021306420612051203210905463a140a182314021213061203210a05380536172a052a2714250215021303210)) = box11439_11_gram19_run0 := by decide +kernel

private def box11439_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram19_run0.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453))).map Grid.toRows)
private def box11439_11_gram19_run32 : Option (Grid 12) := box11439_11_gram19_run32Rows.map Grid.ofRows
private theorem box11439_11_gram19_run32_eq : (box11439_11_gram19_run0.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453)) = box11439_11_gram19_run32 := by decide +kernel

private def box11439_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram19_run32.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a1))).map Grid.toRows)
private def box11439_11_gram19_run64 : Option (Grid 12) := box11439_11_gram19_run64Rows.map Grid.ofRows
private theorem box11439_11_gram19_run64_eq : (box11439_11_gram19_run32.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a1)) = box11439_11_gram19_run64 := by decide +kernel

private def box11439_11_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram19_run64.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a08650213051203210))).map Grid.toRows)
private def box11439_11_gram19_run96 : Option (Grid 12) := box11439_11_gram19_run96Rows.map Grid.ofRows
private theorem box11439_11_gram19_run96_eq : (box11439_11_gram19_run64.bind (run row11439Orientation.signs 32 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a08650213051203210)) = box11439_11_gram19_run96 := by decide +kernel

private def box11439_11_gram19_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram19_run96.bind (run row11439Orientation.signs 6 0x926392439382638263a142a1))).map Grid.toRows)
private def box11439_11_gram19_run128 : Option (Grid 12) := box11439_11_gram19_run128Rows.map Grid.ofRows
private theorem box11439_11_gram19_run128_eq : (box11439_11_gram19_run96.bind (run row11439Orientation.signs 6 0x926392439382638263a142a1)) = box11439_11_gram19_run128 := by decide +kernel

private theorem box11439_11_gram19_run : box11439_11_gram18_left.bind (run row11439Orientation.signs 134 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453a25382536532743264326571432192804250a15021306420612051203210905463a140a182314021213061203210a05380536172a052a2714250215021303210) = box11439_11_gram19_run128 :=
  run_from_eq row11439Orientation.signs 32 102 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453a25382536532743264326571432192804250a15021306420612051203210905463a140a182314021213061203210a05380536172a052a2714250215021303210 box11439_11_gram19_run0_eq (run_from_eq row11439Orientation.signs 32 70 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453 box11439_11_gram19_run32_eq (run_from_eq row11439Orientation.signs 32 38 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a1 box11439_11_gram19_run64_eq (run_from_eq row11439Orientation.signs 32 6 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a08650213051203210 box11439_11_gram19_run96_eq (box11439_11_gram19_run128_eq))))

def box11439_11_gram19 : Tree 12 := .close 134 0x926392439382638263a142a1823143216150213061205120321082a6928551832183926396534253954386a26582938263826082a152953285326032a2518231432185a0865021305120321063a860a892b682a6b276a47563a421837453924365829382a152a251a05143218650425021305120321060a882a6807392436582a152653264327032603276a140a1a2518231432140218650425021305120321060a882a6a47563a4865374536582a15265326432603240a1a251823143218650213051203210a47563a47453a25382536532743264326571432192804250a15021306420612051203210905463a140a182314021213061203210a05380536172a052a2714250215021303210
private theorem box11439_11_gram19_checked : box11439_11_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram19_run (by decide +kernel)

private def box11439_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram18_right.bind (run row11439Orientation.signs 6 0x80a5a0838053a052a2718530))).map Grid.toRows)
private def box11439_11_gram20_run0 : Option (Grid 12) := box11439_11_gram20_run0Rows.map Grid.ofRows
private theorem box11439_11_gram20_run0_eq : (box11439_11_gram18_right.bind (run row11439Orientation.signs 6 0x80a5a0838053a052a2718530)) = box11439_11_gram20_run0 := by decide +kernel

private theorem box11439_11_gram20_run : box11439_11_gram18_right.bind (run row11439Orientation.signs 6 0x80a5a0838053a052a2718530) = box11439_11_gram20_run0 :=
  box11439_11_gram20_run0_eq

def box11439_11_gram20 : Tree 12 := .close 6 0x80a5a0838053a052a2718530
private theorem box11439_11_gram20_checked : box11439_11_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram20_run (by decide +kernel)

def box11439_11_gram18 : Tree 12 := .split 20 0x40a12150a1835183a0836072823081307083a073875380533270815085a351838073a75387537053 0 5 (89702232192030) box11439_11_gram19 box11439_11_gram20
private theorem box11439_11_gram18_checked : box11439_11_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram18_run box11439_11_gram18_left_eq box11439_11_gram18_right_eq box11439_11_gram19_checked box11439_11_gram20_checked

def box11439_11_gram16 : Tree 12 := .split 4 0x708393a887a385a3 3 5 (-93393977152715) box11439_11_gram17 box11439_11_gram18
private theorem box11439_11_gram16_checked : box11439_11_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram16_run box11439_11_gram16_left_eq box11439_11_gram16_right_eq box11439_11_gram17_checked box11439_11_gram18_checked

def box11439_11_gram10 : Tree 12 := .split 0 0x0 3 10 (-185380471069631) box11439_11_gram11 box11439_11_gram16
private theorem box11439_11_gram10_checked : box11439_11_gram10.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram10_run box11439_11_gram10_left_eq box11439_11_gram10_right_eq box11439_11_gram11_checked box11439_11_gram16_checked

def box11439_11_gram6 : Tree 12 := .split 2 0x85a34253 0 5 (69560036748830) box11439_11_gram7 box11439_11_gram10
private theorem box11439_11_gram6_checked : box11439_11_gram6.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram6_run box11439_11_gram6_left_eq box11439_11_gram6_right_eq box11439_11_gram7_checked box11439_11_gram10_checked

private theorem box11439_11_gram21_run : box11439_11_gram5_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram5_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram5_right

private def box11439_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram5_right 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11439_11_gram21_left : Option (Grid 12) := box11439_11_gram21_leftRows.map Grid.ofRows
private theorem box11439_11_gram21_left_eq : splitChild? row11439Orientation.signs box11439_11_gram5_right 0 0 0 5 (69560036748830) false = box11439_11_gram21_left := by decide +kernel

private def box11439_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram5_right 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11439_11_gram21_right : Option (Grid 12) := box11439_11_gram21_rightRows.map Grid.ofRows
private theorem box11439_11_gram21_right_eq : splitChild? row11439Orientation.signs box11439_11_gram5_right 0 0 0 5 (69560036748830) true = box11439_11_gram21_right := by decide +kernel

private def box11439_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram21_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_11_gram22_run0 : Option (Grid 12) := box11439_11_gram22_run0Rows.map Grid.ofRows
private theorem box11439_11_gram22_run0_eq : (box11439_11_gram21_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_11_gram22_run0 := by decide +kernel

private theorem box11439_11_gram22_run : box11439_11_gram21_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_11_gram22_run0 :=
  box11439_11_gram22_run0_eq

def box11439_11_gram22 : Tree 12 := .close 3 0x312021505130
private theorem box11439_11_gram22_checked : box11439_11_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram22_run (by decide +kernel)

private theorem box11439_11_gram23_run : box11439_11_gram21_right.bind (run row11439Orientation.signs 0 0x0) = box11439_11_gram21_right :=
  run_from_zero row11439Orientation.signs 0 box11439_11_gram21_right

private def box11439_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram21_right 0 0 3 10 (-185380471069631) false).map Grid.toRows)
private def box11439_11_gram23_left : Option (Grid 12) := box11439_11_gram23_leftRows.map Grid.ofRows
private theorem box11439_11_gram23_left_eq : splitChild? row11439Orientation.signs box11439_11_gram21_right 0 0 3 10 (-185380471069631) false = box11439_11_gram23_left := by decide +kernel

private def box11439_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram21_right 0 0 3 10 (-185380471069631) true).map Grid.toRows)
private def box11439_11_gram23_right : Option (Grid 12) := box11439_11_gram23_rightRows.map Grid.ofRows
private theorem box11439_11_gram23_right_eq : splitChild? row11439Orientation.signs box11439_11_gram21_right 0 0 3 10 (-185380471069631) true = box11439_11_gram23_right := by decide +kernel

private def box11439_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram24_run0 : Option (Grid 12) := box11439_11_gram24_run0Rows.map Grid.ofRows
private theorem box11439_11_gram24_run0_eq : (box11439_11_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram24_run0 := by decide +kernel

private theorem box11439_11_gram24_run : box11439_11_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram24_run0 :=
  box11439_11_gram24_run0_eq

def box11439_11_gram24 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram24_checked : box11439_11_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram24_run (by decide +kernel)

private def box11439_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram23_right.bind (run row11439Orientation.signs 7 0x6072a27676a5708387a385a3a753))).map Grid.toRows)
private def box11439_11_gram25_run0 : Option (Grid 12) := box11439_11_gram25_run0Rows.map Grid.ofRows
private theorem box11439_11_gram25_run0_eq : (box11439_11_gram23_right.bind (run row11439Orientation.signs 7 0x6072a27676a5708387a385a3a753)) = box11439_11_gram25_run0 := by decide +kernel

private theorem box11439_11_gram25_run : box11439_11_gram23_right.bind (run row11439Orientation.signs 7 0x6072a27676a5708387a385a3a753) = box11439_11_gram25_run0 :=
  box11439_11_gram25_run0_eq

private def box11439_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram25_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11439_11_gram25_left : Option (Grid 12) := box11439_11_gram25_leftRows.map Grid.ofRows
private theorem box11439_11_gram25_left_eq : splitChild? row11439Orientation.signs box11439_11_gram25_run0 0 0 0 5 (91592069920696) false = box11439_11_gram25_left := by decide +kernel

private def box11439_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram25_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11439_11_gram25_right : Option (Grid 12) := box11439_11_gram25_rightRows.map Grid.ofRows
private theorem box11439_11_gram25_right_eq : splitChild? row11439Orientation.signs box11439_11_gram25_run0 0 0 0 5 (91592069920696) true = box11439_11_gram25_right := by decide +kernel

private def box11439_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram25_left.bind (run row11439Orientation.signs 32 0x9263964392439382638292418231432121502130321092b682a663a493845183865384534253914364324321213053203210b27663a585a342536452653243218150213053205120321063a5425343214250213032104051215051305120))).map Grid.toRows)
private def box11439_11_gram26_run0 : Option (Grid 12) := box11439_11_gram26_run0Rows.map Grid.ofRows
private theorem box11439_11_gram26_run0_eq : (box11439_11_gram25_left.bind (run row11439Orientation.signs 32 0x9263964392439382638292418231432121502130321092b682a663a493845183865384534253914364324321213053203210b27663a585a342536452653243218150213053205120321063a5425343214250213032104051215051305120)) = box11439_11_gram26_run0 := by decide +kernel

private def box11439_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram26_run0.bind (run row11439Orientation.signs 15 0x9263964392439382638292418231432121502130321092b682a663a49384))).map Grid.toRows)
private def box11439_11_gram26_run32 : Option (Grid 12) := box11439_11_gram26_run32Rows.map Grid.ofRows
private theorem box11439_11_gram26_run32_eq : (box11439_11_gram26_run0.bind (run row11439Orientation.signs 15 0x9263964392439382638292418231432121502130321092b682a663a49384)) = box11439_11_gram26_run32 := by decide +kernel

private theorem box11439_11_gram26_run : box11439_11_gram25_left.bind (run row11439Orientation.signs 47 0x9263964392439382638292418231432121502130321092b682a663a493845183865384534253914364324321213053203210b27663a585a342536452653243218150213053205120321063a5425343214250213032104051215051305120) = box11439_11_gram26_run32 :=
  run_from_eq row11439Orientation.signs 32 15 0x9263964392439382638292418231432121502130321092b682a663a493845183865384534253914364324321213053203210b27663a585a342536452653243218150213053205120321063a5425343214250213032104051215051305120 box11439_11_gram26_run0_eq (box11439_11_gram26_run32_eq)

def box11439_11_gram26 : Tree 12 := .close 47 0x9263964392439382638292418231432121502130321092b682a663a493845183865384534253914364324321213053203210b27663a585a342536452653243218150213053205120321063a5425343214250213032104051215051305120
private theorem box11439_11_gram26_checked : box11439_11_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram26_run (by decide +kernel)

private def box11439_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram25_right.bind (run row11439Orientation.signs 20 0x617276a1617276a161a3a18381702130612080737032827132508150823021303210a05221505130))).map Grid.toRows)
private def box11439_11_gram27_run0 : Option (Grid 12) := box11439_11_gram27_run0Rows.map Grid.ofRows
private theorem box11439_11_gram27_run0_eq : (box11439_11_gram25_right.bind (run row11439Orientation.signs 20 0x617276a1617276a161a3a18381702130612080737032827132508150823021303210a05221505130)) = box11439_11_gram27_run0 := by decide +kernel

private theorem box11439_11_gram27_run : box11439_11_gram25_right.bind (run row11439Orientation.signs 20 0x617276a1617276a161a3a18381702130612080737032827132508150823021303210a05221505130) = box11439_11_gram27_run0 :=
  box11439_11_gram27_run0_eq

private def box11439_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram27_run0 0 0 3 5 (-49386135925245) false).map Grid.toRows)
private def box11439_11_gram27_left : Option (Grid 12) := box11439_11_gram27_leftRows.map Grid.ofRows
private theorem box11439_11_gram27_left_eq : splitChild? row11439Orientation.signs box11439_11_gram27_run0 0 0 3 5 (-49386135925245) false = box11439_11_gram27_left := by decide +kernel

private def box11439_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_11_gram27_run0 0 0 3 5 (-49386135925245) true).map Grid.toRows)
private def box11439_11_gram27_right : Option (Grid 12) := box11439_11_gram27_rightRows.map Grid.ofRows
private theorem box11439_11_gram27_right_eq : splitChild? row11439Orientation.signs box11439_11_gram27_run0 0 0 3 5 (-49386135925245) true = box11439_11_gram27_right := by decide +kernel

private def box11439_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram27_left.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130))).map Grid.toRows)
private def box11439_11_gram28_run0 : Option (Grid 12) := box11439_11_gram28_run0Rows.map Grid.ofRows
private theorem box11439_11_gram28_run0_eq : (box11439_11_gram27_left.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130)) = box11439_11_gram28_run0 := by decide +kernel

private def box11439_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram28_run0.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a48653653264326032))).map Grid.toRows)
private def box11439_11_gram28_run32 : Option (Grid 12) := box11439_11_gram28_run32Rows.map Grid.ofRows
private theorem box11439_11_gram28_run32_eq : (box11439_11_gram28_run0.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a48653653264326032)) = box11439_11_gram28_run32 := by decide +kernel

private def box11439_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram28_run32.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250))).map Grid.toRows)
private def box11439_11_gram28_run64 : Option (Grid 12) := box11439_11_gram28_run64Rows.map Grid.ofRows
private theorem box11439_11_gram28_run64_eq : (box11439_11_gram28_run32.bind (run row11439Orientation.signs 32 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250)) = box11439_11_gram28_run64 := by decide +kernel

private def box11439_11_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram28_run64.bind (run row11439Orientation.signs 8 0x21802130321082a68052218086508130))).map Grid.toRows)
private def box11439_11_gram28_run96 : Option (Grid 12) := box11439_11_gram28_run96Rows.map Grid.ofRows
private theorem box11439_11_gram28_run96_eq : (box11439_11_gram28_run64.bind (run row11439Orientation.signs 8 0x21802130321082a68052218086508130)) = box11439_11_gram28_run96 := by decide +kernel

private theorem box11439_11_gram28_run : box11439_11_gram27_left.bind (run row11439Orientation.signs 104 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130) = box11439_11_gram28_run96 :=
  run_from_eq row11439Orientation.signs 32 72 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130 box11439_11_gram28_run0_eq (run_from_eq row11439Orientation.signs 32 40 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a48653653264326032 box11439_11_gram28_run32_eq (run_from_eq row11439Orientation.signs 32 8 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250 box11439_11_gram28_run64_eq (box11439_11_gram28_run96_eq)))

def box11439_11_gram28 : Tree 12 := .close 104 0x21802130321082a68052218086508130213085206520321060a882a62183a08350828052605286a065a0321060a882a62183a0838052605286a065a0321060a882a6a0838052605286a065a086508250213085206520321060a882a6a083865380526532603265a063a860a882a663a4a0838653805265326432603265a02130321060a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130
private theorem box11439_11_gram28_checked : box11439_11_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_11_gram28_run (by decide +kernel)

private def box11439_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_11_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_11_gram29_run0 : Option (Grid 12) := box11439_11_gram29_run0Rows.map Grid.ofRows
private theorem box11439_11_gram29_run0_eq : (box11439_11_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_11_gram29_run0 := by decide +kernel

private theorem box11439_11_gram29_run : box11439_11_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_11_gram29_run0 :=
  box11439_11_gram29_run0_eq

def box11439_11_gram29 : Tree 12 := .close 2 0xa076a753
private theorem box11439_11_gram29_checked : box11439_11_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_11_gram29_run (by decide +kernel)

def box11439_11_gram27 : Tree 12 := .split 20 0x617276a1617276a161a3a18381702130612080737032827132508150823021303210a05221505130 3 5 (-49386135925245) box11439_11_gram28 box11439_11_gram29
private theorem box11439_11_gram27_checked : box11439_11_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram27_run box11439_11_gram27_left_eq box11439_11_gram27_right_eq box11439_11_gram28_checked box11439_11_gram29_checked

def box11439_11_gram25 : Tree 12 := .split 7 0x6072a27676a5708387a385a3a753 0 5 (91592069920696) box11439_11_gram26 box11439_11_gram27
private theorem box11439_11_gram25_checked : box11439_11_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram25_run box11439_11_gram25_left_eq box11439_11_gram25_right_eq box11439_11_gram26_checked box11439_11_gram27_checked

def box11439_11_gram23 : Tree 12 := .split 0 0x0 3 10 (-185380471069631) box11439_11_gram24 box11439_11_gram25
private theorem box11439_11_gram23_checked : box11439_11_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram23_run box11439_11_gram23_left_eq box11439_11_gram23_right_eq box11439_11_gram24_checked box11439_11_gram25_checked

def box11439_11_gram21 : Tree 12 := .split 0 0x0 0 5 (69560036748830) box11439_11_gram22 box11439_11_gram23
private theorem box11439_11_gram21_checked : box11439_11_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11439_11_gram21_run box11439_11_gram21_left_eq box11439_11_gram21_right_eq box11439_11_gram22_checked box11439_11_gram23_checked

def box11439_11_gram5 : Tree 12 := .split 0 0x0 3 5 (-70761308236843) box11439_11_gram6 box11439_11_gram21
theorem box11439_11_gram5_checked : box11439_11_gram5.checkToFrom row11439Orientation.signs (fun _ => false) box11439_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11439_11_gram5_run box11439_11_gram5_left_eq box11439_11_gram5_right_eq box11439_11_gram6_checked box11439_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
