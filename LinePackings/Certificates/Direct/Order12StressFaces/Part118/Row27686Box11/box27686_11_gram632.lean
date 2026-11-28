module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram632_run : box27686_11_gram631_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram631_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram631_left

private def box27686_11_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram631_left 0 0 1 7 (-42833702452091) false).map Grid.toRows)
private def box27686_11_gram632_left : Option (Grid 12) := box27686_11_gram632_leftRows.map Grid.ofRows
private theorem box27686_11_gram632_left_eq : splitChild? row27686Orientation.signs box27686_11_gram631_left 0 0 1 7 (-42833702452091) false = box27686_11_gram632_left := by decide +kernel

private def box27686_11_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram631_left 0 0 1 7 (-42833702452091) true).map Grid.toRows)
private def box27686_11_gram632_right : Option (Grid 12) := box27686_11_gram632_rightRows.map Grid.ofRows
private theorem box27686_11_gram632_right_eq : splitChild? row27686Orientation.signs box27686_11_gram631_left 0 0 1 7 (-42833702452091) true = box27686_11_gram632_right := by decide +kernel

private def box27686_11_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram632_left.bind (run row27686Orientation.signs 22 0xa1877184817487a1874184909810718491748174978384a1a48140818490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_11_gram633_run0 : Option (Grid 12) := box27686_11_gram633_run0Rows.map Grid.ofRows
private theorem box27686_11_gram633_run0_eq : (box27686_11_gram632_left.bind (run row27686Orientation.signs 22 0xa1877184817487a1874184909810718491748174978384a1a48140818490984084a7807387a1a47184717031)) = box27686_11_gram633_run0 := by decide +kernel

private theorem box27686_11_gram633_run : box27686_11_gram632_left.bind (run row27686Orientation.signs 22 0xa1877184817487a1874184909810718491748174978384a1a48140818490984084a7807387a1a47184717031) = box27686_11_gram633_run0 :=
  box27686_11_gram633_run0_eq

def box27686_11_gram633 : Tree 12 := .close 22 0xa1877184817487a1874184909810718491748174978384a1a48140818490984084a7807387a1a47184717031
private theorem box27686_11_gram633_checked : box27686_11_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram633_run (by decide +kernel)

private def box27686_11_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram632_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_11_gram634_run0 : Option (Grid 12) := box27686_11_gram634_run0Rows.map Grid.ofRows
private theorem box27686_11_gram634_run0_eq : (box27686_11_gram632_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_11_gram634_run0 := by decide +kernel

private theorem box27686_11_gram634_run : box27686_11_gram632_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_11_gram634_run0 :=
  box27686_11_gram634_run0_eq

private def box27686_11_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram634_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram634_left : Option (Grid 12) := box27686_11_gram634_leftRows.map Grid.ofRows
private theorem box27686_11_gram634_left_eq : splitChild? row27686Orientation.signs box27686_11_gram634_run0 0 0 1 10 (42833702452090) false = box27686_11_gram634_left := by decide +kernel

private def box27686_11_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram634_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram634_right : Option (Grid 12) := box27686_11_gram634_rightRows.map Grid.ofRows
private theorem box27686_11_gram634_right_eq : splitChild? row27686Orientation.signs box27686_11_gram634_run0 0 0 1 10 (42833702452090) true = box27686_11_gram634_right := by decide +kernel

private def box27686_11_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram634_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_11_gram635_run0 : Option (Grid 12) := box27686_11_gram635_run0Rows.map Grid.ofRows
private theorem box27686_11_gram635_run0_eq : (box27686_11_gram634_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_11_gram635_run0 := by decide +kernel

private theorem box27686_11_gram635_run : box27686_11_gram634_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_11_gram635_run0 :=
  box27686_11_gram635_run0_eq

private def box27686_11_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram635_run0 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram635_left : Option (Grid 12) := box27686_11_gram635_leftRows.map Grid.ofRows
private theorem box27686_11_gram635_left_eq : splitChild? row27686Orientation.signs box27686_11_gram635_run0 0 0 3 7 (73918615040905) false = box27686_11_gram635_left := by decide +kernel

private def box27686_11_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram635_run0 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram635_right : Option (Grid 12) := box27686_11_gram635_rightRows.map Grid.ofRows
private theorem box27686_11_gram635_right_eq : splitChild? row27686Orientation.signs box27686_11_gram635_run0 0 0 3 7 (73918615040905) true = box27686_11_gram635_right := by decide +kernel

private def box27686_11_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram635_left.bind (run row27686Orientation.signs 14 0x4081849098302130321084a7817321738073637287a1817376537031))).map Grid.toRows)
private def box27686_11_gram636_run0 : Option (Grid 12) := box27686_11_gram636_run0Rows.map Grid.ofRows
private theorem box27686_11_gram636_run0_eq : (box27686_11_gram635_left.bind (run row27686Orientation.signs 14 0x4081849098302130321084a7817321738073637287a1817376537031)) = box27686_11_gram636_run0 := by decide +kernel

private theorem box27686_11_gram636_run : box27686_11_gram635_left.bind (run row27686Orientation.signs 14 0x4081849098302130321084a7817321738073637287a1817376537031) = box27686_11_gram636_run0 :=
  box27686_11_gram636_run0_eq

private def box27686_11_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram636_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram636_left : Option (Grid 12) := box27686_11_gram636_leftRows.map Grid.ofRows
private theorem box27686_11_gram636_left_eq : splitChild? row27686Orientation.signs box27686_11_gram636_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram636_left := by decide +kernel

private def box27686_11_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram636_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram636_right : Option (Grid 12) := box27686_11_gram636_rightRows.map Grid.ofRows
private theorem box27686_11_gram636_right_eq : splitChild? row27686Orientation.signs box27686_11_gram636_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram636_right := by decide +kernel

private def box27686_11_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram636_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_11_gram637_run0 : Option (Grid 12) := box27686_11_gram637_run0Rows.map Grid.ofRows
private theorem box27686_11_gram637_run0_eq : (box27686_11_gram636_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031)) = box27686_11_gram637_run0 := by decide +kernel

private theorem box27686_11_gram637_run : box27686_11_gram636_left.bind (run row27686Orientation.signs 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031) = box27686_11_gram637_run0 :=
  box27686_11_gram637_run0_eq

def box27686_11_gram637 : Tree 12 := .close 15 0x81748493817387a1438143718490438781748173807387a184a1a4717031
private theorem box27686_11_gram637_checked : box27686_11_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram637_run (by decide +kernel)

private def box27686_11_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram636_right.bind (run row27686Orientation.signs 32 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5527381738073a6536372607287a184a1408154715371854175418490984021303210b3a8817321738073765387a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_11_gram638_run0 : Option (Grid 12) := box27686_11_gram638_run0Rows.map Grid.ofRows
private theorem box27686_11_gram638_run0_eq : (box27686_11_gram636_right.bind (run row27686Orientation.signs 32 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5527381738073a6536372607287a184a1408154715371854175418490984021303210b3a8817321738073765387a175a184a1a4715471a3715371407175417031)) = box27686_11_gram638_run0 := by decide +kernel

private def box27686_11_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram638_run0.bind (run row27686Orientation.signs 24 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5))).map Grid.toRows)
private def box27686_11_gram638_run32 : Option (Grid 12) := box27686_11_gram638_run32Rows.map Grid.ofRows
private theorem box27686_11_gram638_run32_eq : (box27686_11_gram638_run0.bind (run row27686Orientation.signs 24 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5)) = box27686_11_gram638_run32 := by decide +kernel

private theorem box27686_11_gram638_run : box27686_11_gram636_right.bind (run row27686Orientation.signs 56 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5527381738073a6536372607287a184a1408154715371854175418490984021303210b3a8817321738073765387a175a184a1a4715471a3715371407175417031) = box27686_11_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5527381738073a6536372607287a184a1408154715371854175418490984021303210b3a8817321738073765387a175a184a1a4715471a3715371407175417031 box27686_11_gram638_run0_eq (box27686_11_gram638_run32_eq)

def box27686_11_gram638 : Tree 12 := .close 56 0x82b6b2858273b253b35285415321849098402130321082b6b5865286b2838573827387a184a1408186402130321064a5527381738073a6536372607287a184a1408154715371854175418490984021303210b3a8817321738073765387a175a184a1a4715471a3715371407175417031
private theorem box27686_11_gram638_checked : box27686_11_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram638_run (by decide +kernel)

def box27686_11_gram636 : Tree 12 := .split 14 0x4081849098302130321084a7817321738073637287a1817376537031 1 7 (-31178645585804) box27686_11_gram637 box27686_11_gram638
private theorem box27686_11_gram636_checked : box27686_11_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram636_run box27686_11_gram636_left_eq box27686_11_gram636_right_eq box27686_11_gram637_checked box27686_11_gram638_checked

private def box27686_11_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram635_right.bind (run row27686Orientation.signs 13 0x849098302130321084a781738073637287a12130217376536372))).map Grid.toRows)
private def box27686_11_gram639_run0 : Option (Grid 12) := box27686_11_gram639_run0Rows.map Grid.ofRows
private theorem box27686_11_gram639_run0_eq : (box27686_11_gram635_right.bind (run row27686Orientation.signs 13 0x849098302130321084a781738073637287a12130217376536372)) = box27686_11_gram639_run0 := by decide +kernel

private theorem box27686_11_gram639_run : box27686_11_gram635_right.bind (run row27686Orientation.signs 13 0x849098302130321084a781738073637287a12130217376536372) = box27686_11_gram639_run0 :=
  box27686_11_gram639_run0_eq

private def box27686_11_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram639_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram639_left : Option (Grid 12) := box27686_11_gram639_leftRows.map Grid.ofRows
private theorem box27686_11_gram639_left_eq : splitChild? row27686Orientation.signs box27686_11_gram639_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram639_left := by decide +kernel

private def box27686_11_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram639_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram639_right : Option (Grid 12) := box27686_11_gram639_rightRows.map Grid.ofRows
private theorem box27686_11_gram639_right_eq : splitChild? row27686Orientation.signs box27686_11_gram639_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram639_right := by decide +kernel

private def box27686_11_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram639_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_11_gram640_run0 : Option (Grid 12) := box27686_11_gram640_run0Rows.map Grid.ofRows
private theorem box27686_11_gram640_run0_eq : (box27686_11_gram639_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031)) = box27686_11_gram640_run0 := by decide +kernel

private theorem box27686_11_gram640_run : box27686_11_gram639_left.bind (run row27686Orientation.signs 12 0x8174817387a18490984081748173807387a184a1a4717031) = box27686_11_gram640_run0 :=
  box27686_11_gram640_run0_eq

def box27686_11_gram640 : Tree 12 := .close 12 0x8174817387a18490984081748173807387a184a1a4717031
private theorem box27686_11_gram640_checked : box27686_11_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram640_run (by decide +kernel)

private def box27686_11_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram639_right.bind (run row27686Orientation.signs 32 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a653765363726072408186402130321064a58073a65376536372607287a184a154715371849021303210b3a881732173765387a175a18571a471a3715371407175417031))).map Grid.toRows)
private def box27686_11_gram641_run0 : Option (Grid 12) := box27686_11_gram641_run0Rows.map Grid.ofRows
private theorem box27686_11_gram641_run0_eq : (box27686_11_gram639_right.bind (run row27686Orientation.signs 32 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a653765363726072408186402130321064a58073a65376536372607287a184a154715371849021303210b3a881732173765387a175a18571a471a3715371407175417031)) = box27686_11_gram641_run0 := by decide +kernel

private def box27686_11_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram641_run0.bind (run row27686Orientation.signs 32 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a6537653))).map Grid.toRows)
private def box27686_11_gram641_run32 : Option (Grid 12) := box27686_11_gram641_run32Rows.map Grid.ofRows
private theorem box27686_11_gram641_run32_eq : (box27686_11_gram641_run0.bind (run row27686Orientation.signs 32 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a6537653)) = box27686_11_gram641_run32 := by decide +kernel

private def box27686_11_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram641_run32.bind (run row27686Orientation.signs 4 0x328782b6b2858673))).map Grid.toRows)
private def box27686_11_gram641_run64 : Option (Grid 12) := box27686_11_gram641_run64Rows.map Grid.ofRows
private theorem box27686_11_gram641_run64_eq : (box27686_11_gram641_run32.bind (run row27686Orientation.signs 4 0x328782b6b2858673)) = box27686_11_gram641_run64 := by decide +kernel

private theorem box27686_11_gram641_run : box27686_11_gram639_right.bind (run row27686Orientation.signs 68 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a653765363726072408186402130321064a58073a65376536372607287a184a154715371849021303210b3a881732173765387a175a18571a471a3715371407175417031) = box27686_11_gram641_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a653765363726072408186402130321064a58073a65376536372607287a184a154715371849021303210b3a881732173765387a175a18571a471a3715371407175417031 box27686_11_gram641_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a6537653 box27686_11_gram641_run32_eq (box27686_11_gram641_run64_eq))

def box27686_11_gram641 : Tree 12 := .close 68 0x328782b6b28586738273b2536372763287a163703210638782b6b5865286b25360727632854184906370984086402130321063a86087b586528664a58573827352738173a653765363726072408186402130321064a58073a65376536372607287a184a154715371849021303210b3a881732173765387a175a18571a471a3715371407175417031
private theorem box27686_11_gram641_checked : box27686_11_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram641_run (by decide +kernel)

def box27686_11_gram639 : Tree 12 := .split 13 0x849098302130321084a781738073637287a12130217376536372 1 7 (-31178645585804) box27686_11_gram640 box27686_11_gram641
private theorem box27686_11_gram639_checked : box27686_11_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram639_run box27686_11_gram639_left_eq box27686_11_gram639_right_eq box27686_11_gram640_checked box27686_11_gram641_checked

def box27686_11_gram635 : Tree 12 := .split 2 0x75a1a471 3 7 (73918615040905) box27686_11_gram636 box27686_11_gram639
private theorem box27686_11_gram635_checked : box27686_11_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram635_run box27686_11_gram635_left_eq box27686_11_gram635_right_eq box27686_11_gram636_checked box27686_11_gram639_checked

private theorem box27686_11_gram642_run : box27686_11_gram634_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram634_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram634_right

private def box27686_11_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram634_right 0 0 3 7 (73918615040905) false).map Grid.toRows)
private def box27686_11_gram642_left : Option (Grid 12) := box27686_11_gram642_leftRows.map Grid.ofRows
private theorem box27686_11_gram642_left_eq : splitChild? row27686Orientation.signs box27686_11_gram634_right 0 0 3 7 (73918615040905) false = box27686_11_gram642_left := by decide +kernel

private def box27686_11_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram634_right 0 0 3 7 (73918615040905) true).map Grid.toRows)
private def box27686_11_gram642_right : Option (Grid 12) := box27686_11_gram642_rightRows.map Grid.ofRows
private theorem box27686_11_gram642_right_eq : splitChild? row27686Orientation.signs box27686_11_gram634_right 0 0 3 7 (73918615040905) true = box27686_11_gram642_right := by decide +kernel

private def box27686_11_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram642_left.bind (run row27686Orientation.signs 10 0x97839830632032102173807387a1213081737031))).map Grid.toRows)
private def box27686_11_gram643_run0 : Option (Grid 12) := box27686_11_gram643_run0Rows.map Grid.ofRows
private theorem box27686_11_gram643_run0_eq : (box27686_11_gram642_left.bind (run row27686Orientation.signs 10 0x97839830632032102173807387a1213081737031)) = box27686_11_gram643_run0 := by decide +kernel

private theorem box27686_11_gram643_run : box27686_11_gram642_left.bind (run row27686Orientation.signs 10 0x97839830632032102173807387a1213081737031) = box27686_11_gram643_run0 :=
  box27686_11_gram643_run0_eq

private def box27686_11_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram643_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram643_left : Option (Grid 12) := box27686_11_gram643_leftRows.map Grid.ofRows
private theorem box27686_11_gram643_left_eq : splitChild? row27686Orientation.signs box27686_11_gram643_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram643_left := by decide +kernel

private def box27686_11_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram643_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram643_right : Option (Grid 12) := box27686_11_gram643_rightRows.map Grid.ofRows
private theorem box27686_11_gram643_right_eq : splitChild? row27686Orientation.signs box27686_11_gram643_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram643_right := by decide +kernel

private def box27686_11_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram643_left.bind (run row27686Orientation.signs 20 0x81748493817387a143717194819397839183817387a19871973143a791749173817387a1a471a371))).map Grid.toRows)
private def box27686_11_gram644_run0 : Option (Grid 12) := box27686_11_gram644_run0Rows.map Grid.ofRows
private theorem box27686_11_gram644_run0_eq : (box27686_11_gram643_left.bind (run row27686Orientation.signs 20 0x81748493817387a143717194819397839183817387a19871973143a791749173817387a1a471a371)) = box27686_11_gram644_run0 := by decide +kernel

private theorem box27686_11_gram644_run : box27686_11_gram643_left.bind (run row27686Orientation.signs 20 0x81748493817387a143717194819397839183817387a19871973143a791749173817387a1a471a371) = box27686_11_gram644_run0 :=
  box27686_11_gram644_run0_eq

def box27686_11_gram644 : Tree 12 := .close 20 0x81748493817387a143717194819397839183817387a19871973143a791749173817387a1a471a371
private theorem box27686_11_gram644_checked : box27686_11_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram644_run (by decide +kernel)

private def box27686_11_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram643_right.bind (run row27686Orientation.signs 22 0x5273213032102130321086722130632032108273765363726072857153712130321081732173765375a17031))).map Grid.toRows)
private def box27686_11_gram645_run0 : Option (Grid 12) := box27686_11_gram645_run0Rows.map Grid.ofRows
private theorem box27686_11_gram645_run0_eq : (box27686_11_gram643_right.bind (run row27686Orientation.signs 22 0x5273213032102130321086722130632032108273765363726072857153712130321081732173765375a17031)) = box27686_11_gram645_run0 := by decide +kernel

private theorem box27686_11_gram645_run : box27686_11_gram643_right.bind (run row27686Orientation.signs 22 0x5273213032102130321086722130632032108273765363726072857153712130321081732173765375a17031) = box27686_11_gram645_run0 :=
  box27686_11_gram645_run0_eq

private def box27686_11_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram645_run0 0 0 1 10 (54488759318377) false).map Grid.toRows)
private def box27686_11_gram645_left : Option (Grid 12) := box27686_11_gram645_leftRows.map Grid.ofRows
private theorem box27686_11_gram645_left_eq : splitChild? row27686Orientation.signs box27686_11_gram645_run0 0 0 1 10 (54488759318377) false = box27686_11_gram645_left := by decide +kernel

private def box27686_11_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram645_run0 0 0 1 10 (54488759318377) true).map Grid.toRows)
private def box27686_11_gram645_right : Option (Grid 12) := box27686_11_gram645_rightRows.map Grid.ofRows
private theorem box27686_11_gram645_right_eq : splitChild? row27686Orientation.signs box27686_11_gram645_run0 0 0 1 10 (54488759318377) true = box27686_11_gram645_right := by decide +kernel

private def box27686_11_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram645_left.bind (run row27686Orientation.signs 21 0x8265867385738273527352636352763287a1537163a886a5a68585735273a653635285a175a152a1a371))).map Grid.toRows)
private def box27686_11_gram646_run0 : Option (Grid 12) := box27686_11_gram646_run0Rows.map Grid.ofRows
private theorem box27686_11_gram646_run0_eq : (box27686_11_gram645_left.bind (run row27686Orientation.signs 21 0x8265867385738273527352636352763287a1537163a886a5a68585735273a653635285a175a152a1a371)) = box27686_11_gram646_run0 := by decide +kernel

private theorem box27686_11_gram646_run : box27686_11_gram645_left.bind (run row27686Orientation.signs 21 0x8265867385738273527352636352763287a1537163a886a5a68585735273a653635285a175a152a1a371) = box27686_11_gram646_run0 :=
  box27686_11_gram646_run0_eq

def box27686_11_gram646 : Tree 12 := .close 21 0x8265867385738273527352636352763287a1537163a886a5a68585735273a653635285a175a152a1a371
private theorem box27686_11_gram646_checked : box27686_11_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram646_run (by decide +kernel)

private def box27686_11_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram645_right.bind (run row27686Orientation.signs 30 0x8265867382735273526385626352763287a186715371762163a886a561a5a68582658573827352738173a6537653635287a185a175a152a1a371a271))).map Grid.toRows)
private def box27686_11_gram647_run0 : Option (Grid 12) := box27686_11_gram647_run0Rows.map Grid.ofRows
private theorem box27686_11_gram647_run0_eq : (box27686_11_gram645_right.bind (run row27686Orientation.signs 30 0x8265867382735273526385626352763287a186715371762163a886a561a5a68582658573827352738173a6537653635287a185a175a152a1a371a271)) = box27686_11_gram647_run0 := by decide +kernel

private theorem box27686_11_gram647_run : box27686_11_gram645_right.bind (run row27686Orientation.signs 30 0x8265867382735273526385626352763287a186715371762163a886a561a5a68582658573827352738173a6537653635287a185a175a152a1a371a271) = box27686_11_gram647_run0 :=
  box27686_11_gram647_run0_eq

def box27686_11_gram647 : Tree 12 := .close 30 0x8265867382735273526385626352763287a186715371762163a886a561a5a68582658573827352738173a6537653635287a185a175a152a1a371a271
private theorem box27686_11_gram647_checked : box27686_11_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram647_run (by decide +kernel)

def box27686_11_gram645 : Tree 12 := .split 22 0x5273213032102130321086722130632032108273765363726072857153712130321081732173765375a17031 1 10 (54488759318377) box27686_11_gram646 box27686_11_gram647
private theorem box27686_11_gram645_checked : box27686_11_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram645_run box27686_11_gram645_left_eq box27686_11_gram645_right_eq box27686_11_gram646_checked box27686_11_gram647_checked

def box27686_11_gram643 : Tree 12 := .split 10 0x97839830632032102173807387a1213081737031 1 7 (-31178645585804) box27686_11_gram644 box27686_11_gram645
private theorem box27686_11_gram643_checked : box27686_11_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram643_run box27686_11_gram643_left_eq box27686_11_gram643_right_eq box27686_11_gram644_checked box27686_11_gram645_checked

private def box27686_11_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram642_right.bind (run row27686Orientation.signs 6 0x978398303210217380737031))).map Grid.toRows)
private def box27686_11_gram648_run0 : Option (Grid 12) := box27686_11_gram648_run0Rows.map Grid.ofRows
private theorem box27686_11_gram648_run0_eq : (box27686_11_gram642_right.bind (run row27686Orientation.signs 6 0x978398303210217380737031)) = box27686_11_gram648_run0 := by decide +kernel

private theorem box27686_11_gram648_run : box27686_11_gram642_right.bind (run row27686Orientation.signs 6 0x978398303210217380737031) = box27686_11_gram648_run0 :=
  box27686_11_gram648_run0_eq

private def box27686_11_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram648_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram648_left : Option (Grid 12) := box27686_11_gram648_leftRows.map Grid.ofRows
private theorem box27686_11_gram648_left_eq : splitChild? row27686Orientation.signs box27686_11_gram648_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram648_left := by decide +kernel

private def box27686_11_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram648_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram648_right : Option (Grid 12) := box27686_11_gram648_rightRows.map Grid.ofRows
private theorem box27686_11_gram648_right_eq : splitChild? row27686Orientation.signs box27686_11_gram648_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram648_right := by decide +kernel

private def box27686_11_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram648_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a19871973143a791749173817387a1a471a371))).map Grid.toRows)
private def box27686_11_gram649_run0 : Option (Grid 12) := box27686_11_gram649_run0Rows.map Grid.ofRows
private theorem box27686_11_gram649_run0_eq : (box27686_11_gram648_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a19871973143a791749173817387a1a471a371)) = box27686_11_gram649_run0 := by decide +kernel

private theorem box27686_11_gram649_run : box27686_11_gram648_left.bind (run row27686Orientation.signs 22 0x81748493817387a19871437171949174819397839183817387a19871973143a791749173817387a1a471a371) = box27686_11_gram649_run0 :=
  box27686_11_gram649_run0_eq

def box27686_11_gram649 : Tree 12 := .close 22 0x81748493817387a19871437171949174819397839183817387a19871973143a791749173817387a1a471a371
private theorem box27686_11_gram649_checked : box27686_11_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram649_run (by decide +kernel)

private def box27686_11_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram648_right.bind (run row27686Orientation.signs 27 0x60727653632032106072213032102130321084738173765387a153718490439021306320321043a78173217375a1a471847140717031))).map Grid.toRows)
private def box27686_11_gram650_run0 : Option (Grid 12) := box27686_11_gram650_run0Rows.map Grid.ofRows
private theorem box27686_11_gram650_run0_eq : (box27686_11_gram648_right.bind (run row27686Orientation.signs 27 0x60727653632032106072213032102130321084738173765387a153718490439021306320321043a78173217375a1a471847140717031)) = box27686_11_gram650_run0 := by decide +kernel

private theorem box27686_11_gram650_run : box27686_11_gram648_right.bind (run row27686Orientation.signs 27 0x60727653632032106072213032102130321084738173765387a153718490439021306320321043a78173217375a1a471847140717031) = box27686_11_gram650_run0 :=
  box27686_11_gram650_run0_eq

private def box27686_11_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram650_run0 0 0 1 10 (54488759318377) false).map Grid.toRows)
private def box27686_11_gram650_left : Option (Grid 12) := box27686_11_gram650_leftRows.map Grid.ofRows
private theorem box27686_11_gram650_left_eq : splitChild? row27686Orientation.signs box27686_11_gram650_run0 0 0 1 10 (54488759318377) false = box27686_11_gram650_left := by decide +kernel

private def box27686_11_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram650_run0 0 0 1 10 (54488759318377) true).map Grid.toRows)
private def box27686_11_gram650_right : Option (Grid 12) := box27686_11_gram650_rightRows.map Grid.ofRows
private theorem box27686_11_gram650_right_eq : splitChild? row27686Orientation.signs box27686_11_gram650_run0 0 0 1 10 (54488759318377) true = box27686_11_gram650_right := by decide +kernel

private def box27686_11_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram650_left.bind (run row27686Orientation.signs 31 0x706276516031638761876175763287a163a8a68585738173a653635287a185a15371864064a58573527381738073a65387a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_11_gram651_run0 : Option (Grid 12) := box27686_11_gram651_run0Rows.map Grid.ofRows
private theorem box27686_11_gram651_run0_eq : (box27686_11_gram650_left.bind (run row27686Orientation.signs 31 0x706276516031638761876175763287a163a8a68585738173a653635287a185a15371864064a58573527381738073a65387a175a184a154a1a471a3716320)) = box27686_11_gram651_run0 := by decide +kernel

private theorem box27686_11_gram651_run : box27686_11_gram650_left.bind (run row27686Orientation.signs 31 0x706276516031638761876175763287a163a8a68585738173a653635287a185a15371864064a58573527381738073a65387a175a184a154a1a471a3716320) = box27686_11_gram651_run0 :=
  box27686_11_gram651_run0_eq

def box27686_11_gram651 : Tree 12 := .close 31 0x706276516031638761876175763287a163a8a68585738173a653635287a185a15371864064a58573527381738073a65387a175a184a154a1a471a3716320
private theorem box27686_11_gram651_checked : box27686_11_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram651_run (by decide +kernel)

private def box27686_11_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram650_right.bind (run row27686Orientation.signs 24 0x5286857686758273763287a185a163a886a5a685857352738173a653635287a185a1857153715273817387a175a1a371))).map Grid.toRows)
private def box27686_11_gram652_run0 : Option (Grid 12) := box27686_11_gram652_run0Rows.map Grid.ofRows
private theorem box27686_11_gram652_run0_eq : (box27686_11_gram650_right.bind (run row27686Orientation.signs 24 0x5286857686758273763287a185a163a886a5a685857352738173a653635287a185a1857153715273817387a175a1a371)) = box27686_11_gram652_run0 := by decide +kernel

private theorem box27686_11_gram652_run : box27686_11_gram650_right.bind (run row27686Orientation.signs 24 0x5286857686758273763287a185a163a886a5a685857352738173a653635287a185a1857153715273817387a175a1a371) = box27686_11_gram652_run0 :=
  box27686_11_gram652_run0_eq

def box27686_11_gram652 : Tree 12 := .close 24 0x5286857686758273763287a185a163a886a5a685857352738173a653635287a185a1857153715273817387a175a1a371
private theorem box27686_11_gram652_checked : box27686_11_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram650_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram652_run (by decide +kernel)

def box27686_11_gram650 : Tree 12 := .split 27 0x60727653632032106072213032102130321084738173765387a153718490439021306320321043a78173217375a1a471847140717031 1 10 (54488759318377) box27686_11_gram651 box27686_11_gram652
private theorem box27686_11_gram650_checked : box27686_11_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram648_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram650_run box27686_11_gram650_left_eq box27686_11_gram650_right_eq box27686_11_gram651_checked box27686_11_gram652_checked

def box27686_11_gram648 : Tree 12 := .split 6 0x978398303210217380737031 1 7 (-31178645585804) box27686_11_gram649 box27686_11_gram650
private theorem box27686_11_gram648_checked : box27686_11_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram648_run box27686_11_gram648_left_eq box27686_11_gram648_right_eq box27686_11_gram649_checked box27686_11_gram650_checked

def box27686_11_gram642 : Tree 12 := .split 0 0x0 3 7 (73918615040905) box27686_11_gram643 box27686_11_gram648
private theorem box27686_11_gram642_checked : box27686_11_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram642_run box27686_11_gram642_left_eq box27686_11_gram642_right_eq box27686_11_gram643_checked box27686_11_gram648_checked

def box27686_11_gram634 : Tree 12 := .split 2 0x32707031 1 10 (42833702452090) box27686_11_gram635 box27686_11_gram642
private theorem box27686_11_gram634_checked : box27686_11_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram634_run box27686_11_gram634_left_eq box27686_11_gram634_right_eq box27686_11_gram635_checked box27686_11_gram642_checked

def box27686_11_gram632 : Tree 12 := .split 0 0x0 1 7 (-42833702452091) box27686_11_gram633 box27686_11_gram634
theorem box27686_11_gram632_checked : box27686_11_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram632_run box27686_11_gram632_left_eq box27686_11_gram632_right_eq box27686_11_gram633_checked box27686_11_gram634_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
