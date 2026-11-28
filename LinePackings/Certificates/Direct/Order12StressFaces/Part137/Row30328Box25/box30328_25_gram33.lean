module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram33_run : box30328_25_gram32_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram32_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram32_left

private def box30328_25_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram32_left 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram33_left : Option (Grid 12) := box30328_25_gram33_leftRows.map Grid.ofRows
private theorem box30328_25_gram33_left_eq : splitChild? row30328Orientation.signs box30328_25_gram32_left 0 0 5 7 (-188082736438698) false = box30328_25_gram33_left := by decide +kernel

private def box30328_25_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram32_left 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram33_right : Option (Grid 12) := box30328_25_gram33_rightRows.map Grid.ofRows
private theorem box30328_25_gram33_right_eq : splitChild? row30328Orientation.signs box30328_25_gram32_left 0 0 5 7 (-188082736438698) true = box30328_25_gram33_right := by decide +kernel

private def box30328_25_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram33_left.bind (run row30328Orientation.signs 9 0xa0723270721071a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram34_run0 : Option (Grid 12) := box30328_25_gram34_run0Rows.map Grid.ofRows
private theorem box30328_25_gram34_run0_eq : (box30328_25_gram33_left.bind (run row30328Orientation.signs 9 0xa0723270721071a5a8b572b5a1b5b2a5ba75)) = box30328_25_gram34_run0 := by decide +kernel

private theorem box30328_25_gram34_run : box30328_25_gram33_left.bind (run row30328Orientation.signs 9 0xa0723270721071a5a8b572b5a1b5b2a5ba75) = box30328_25_gram34_run0 :=
  box30328_25_gram34_run0_eq

private def box30328_25_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram34_run0 0 0 0 5 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram34_left : Option (Grid 12) := box30328_25_gram34_leftRows.map Grid.ofRows
private theorem box30328_25_gram34_left_eq : splitChild? row30328Orientation.signs box30328_25_gram34_run0 0 0 0 5 (106521794291261) false = box30328_25_gram34_left := by decide +kernel

private def box30328_25_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram34_run0 0 0 0 5 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram34_right : Option (Grid 12) := box30328_25_gram34_rightRows.map Grid.ofRows
private theorem box30328_25_gram34_right_eq : splitChild? row30328Orientation.signs box30328_25_gram34_run0 0 0 0 5 (106521794291261) true = box30328_25_gram34_right := by decide +kernel

private def box30328_25_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram34_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7b071b3a0b073a372a072a051b3a03270712031207210b3a772b571a5a372a172a072b052b27132707120721072b571a5b271a051a12071207210b0a54251a0512150))).map Grid.toRows)
private def box30328_25_gram35_run0 : Option (Grid 12) := box30328_25_gram35_run0Rows.map Grid.ofRows
private theorem box30328_25_gram35_run0_eq : (box30328_25_gram34_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a0a372321031b7b071b3a0b073a372a072a051b3a03270712031207210b3a772b571a5a372a172a072b052b27132707120721072b571a5b271a051a12071207210b0a54251a0512150)) = box30328_25_gram35_run0 := by decide +kernel

private def box30328_25_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram35_run0.bind (run row30328Orientation.signs 7 0x53b731b7b3a0a372321031b7b071))).map Grid.toRows)
private def box30328_25_gram35_run32 : Option (Grid 12) := box30328_25_gram35_run32Rows.map Grid.ofRows
private theorem box30328_25_gram35_run32_eq : (box30328_25_gram35_run0.bind (run row30328Orientation.signs 7 0x53b731b7b3a0a372321031b7b071)) = box30328_25_gram35_run32 := by decide +kernel

private theorem box30328_25_gram35_run : box30328_25_gram34_left.bind (run row30328Orientation.signs 39 0x53b731b7b3a0a372321031b7b071b3a0b073a372a072a051b3a03270712031207210b3a772b571a5a372a172a072b052b27132707120721072b571a5b271a051a12071207210b0a54251a0512150) = box30328_25_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x53b731b7b3a0a372321031b7b071b3a0b073a372a072a051b3a03270712031207210b3a772b571a5a372a172a072b052b27132707120721072b571a5b271a051a12071207210b0a54251a0512150 box30328_25_gram35_run0_eq (box30328_25_gram35_run32_eq)

private def box30328_25_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram35_run32 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram35_left : Option (Grid 12) := box30328_25_gram35_leftRows.map Grid.ofRows
private theorem box30328_25_gram35_left_eq : splitChild? row30328Orientation.signs box30328_25_gram35_run32 0 0 0 7 (83839848594065) false = box30328_25_gram35_left := by decide +kernel

private def box30328_25_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram35_run32 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram35_right : Option (Grid 12) := box30328_25_gram35_rightRows.map Grid.ofRows
private theorem box30328_25_gram35_right_eq : splitChild? row30328Orientation.signs box30328_25_gram35_run32 0 0 0 7 (83839848594065) true = box30328_25_gram35_right := by decide +kernel

private def box30328_25_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram35_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_25_gram36_run0 : Option (Grid 12) := box30328_25_gram36_run0Rows.map Grid.ofRows
private theorem box30328_25_gram36_run0_eq : (box30328_25_gram35_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_25_gram36_run0 := by decide +kernel

private theorem box30328_25_gram36_run : box30328_25_gram35_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_25_gram36_run0 :=
  box30328_25_gram36_run0_eq

def box30328_25_gram36 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_25_gram36_checked : box30328_25_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram36_run (by decide +kernel)

private def box30328_25_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram35_right.bind (run row30328Orientation.signs 32 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a37280526532403163b8865382536532312063b843b882b68653637261727210321086baa853a372653265b0b3706370b2507130532031203210b073637260723170))).map Grid.toRows)
private def box30328_25_gram37_run0 : Option (Grid 12) := box30328_25_gram37_run0Rows.map Grid.ofRows
private theorem box30328_25_gram37_run0_eq : (box30328_25_gram35_right.bind (run row30328Orientation.signs 32 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a37280526532403163b8865382536532312063b843b882b68653637261727210321086baa853a372653265b0b3706370b2507130532031203210b073637260723170)) = box30328_25_gram37_run0 := by decide +kernel

private def box30328_25_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram37_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a372))).map Grid.toRows)
private def box30328_25_gram37_run32 : Option (Grid 12) := box30328_25_gram37_run32Rows.map Grid.ofRows
private theorem box30328_25_gram37_run32_eq : (box30328_25_gram37_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a372)) = box30328_25_gram37_run32 := by decide +kernel

private def box30328_25_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram37_run32.bind (run row30328Orientation.signs 14 0xa4324361423164a963b84263865343a24382a6326532a43264324271))).map Grid.toRows)
private def box30328_25_gram37_run64 : Option (Grid 12) := box30328_25_gram37_run64Rows.map Grid.ofRows
private theorem box30328_25_gram37_run64_eq : (box30328_25_gram37_run32.bind (run row30328Orientation.signs 14 0xa4324361423164a963b84263865343a24382a6326532a43264324271)) = box30328_25_gram37_run64 := by decide +kernel

private theorem box30328_25_gram37_run : box30328_25_gram35_right.bind (run row30328Orientation.signs 78 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a37280526532403163b8865382536532312063b843b882b68653637261727210321086baa853a372653265b0b3706370b2507130532031203210b073637260723170) = box30328_25_gram37_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a37280526532403163b8865382536532312063b843b882b68653637261727210321086baa853a372653265b0b3706370b2507130532031203210b073637260723170 box30328_25_gram37_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a372 box30328_25_gram37_run32_eq (box30328_25_gram37_run64_eq))

def box30328_25_gram37 : Tree 12 := .close 78 0xa4324361423164a963b84263865343a24382a6326532a432643242714231748064a943a24382a43242714231403174807483438280524271423163b843b8827674838653a253a3728732a6326532b41063b882b68653a2538053a37280526532403163b8865382536532312063b843b882b68653637261727210321086baa853a372653265b0b3706370b2507130532031203210b073637260723170
private theorem box30328_25_gram37_checked : box30328_25_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram37_run (by decide +kernel)

def box30328_25_gram35 : Tree 12 := .split 39 0x53b731b7b3a0a372321031b7b071b3a0b073a372a072a051b3a03270712031207210b3a772b571a5a372a172a072b052b27132707120721072b571a5b271a051a12071207210b0a54251a0512150 0 7 (83839848594065) box30328_25_gram36 box30328_25_gram37
private theorem box30328_25_gram35_checked : box30328_25_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram34_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram35_run box30328_25_gram35_left_eq box30328_25_gram35_right_eq box30328_25_gram36_checked box30328_25_gram37_checked

private def box30328_25_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram34_right.bind (run row30328Orientation.signs 32 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372a072b3a0a37032707120721072b571a5b0a5a072b05274b1b271a051a120712072b571a5a172a072b271721072b571a5b271a1207120312072104251a0512150))).map Grid.toRows)
private def box30328_25_gram38_run0 : Option (Grid 12) := box30328_25_gram38_run0Rows.map Grid.ofRows
private theorem box30328_25_gram38_run0_eq : (box30328_25_gram34_right.bind (run row30328Orientation.signs 32 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372a072b3a0a37032707120721072b571a5b0a5a072b05274b1b271a051a120712072b571a5a172a072b271721072b571a5b271a1207120312072104251a0512150)) = box30328_25_gram38_run0 := by decide +kernel

private def box30328_25_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram38_run0.bind (run row30328Orientation.signs 17 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372))).map Grid.toRows)
private def box30328_25_gram38_run32 : Option (Grid 12) := box30328_25_gram38_run32Rows.map Grid.ofRows
private theorem box30328_25_gram38_run32_eq : (box30328_25_gram38_run0.bind (run row30328Orientation.signs 17 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372)) = box30328_25_gram38_run32 := by decide +kernel

private theorem box30328_25_gram38_run : box30328_25_gram34_right.bind (run row30328Orientation.signs 49 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372a072b3a0a37032707120721072b571a5b0a5a072b05274b1b271a051a120712072b571a5a172a072b271721072b571a5b271a1207120312072104251a0512150) = box30328_25_gram38_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372a072b3a0a37032707120721072b571a5b0a5a072b05274b1b271a051a120712072b571a5a172a072b271721072b571a5b271a1207120312072104251a0512150 box30328_25_gram38_run0_eq (box30328_25_gram38_run32_eq)

private def box30328_25_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram38_run32 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram38_left : Option (Grid 12) := box30328_25_gram38_leftRows.map Grid.ofRows
private theorem box30328_25_gram38_left_eq : splitChild? row30328Orientation.signs box30328_25_gram38_run32 0 0 0 7 (83839848594065) false = box30328_25_gram38_left := by decide +kernel

private def box30328_25_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram38_run32 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram38_right : Option (Grid 12) := box30328_25_gram38_rightRows.map Grid.ofRows
private theorem box30328_25_gram38_right_eq : splitChild? row30328Orientation.signs box30328_25_gram38_run32 0 0 0 7 (83839848594065) true = box30328_25_gram38_right := by decide +kernel

private def box30328_25_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram38_left.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b674838653a2538253a37287326532423163b843b853b782b686536372a6b065b0ba70b3705320b410b210321053b7a6726172a0726072b0714031317071207210))).map Grid.toRows)
private def box30328_25_gram39_run0 : Option (Grid 12) := box30328_25_gram39_run0Rows.map Grid.ofRows
private theorem box30328_25_gram39_run0_eq : (box30328_25_gram38_left.bind (run row30328Orientation.signs 32 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b674838653a2538253a37287326532423163b843b853b782b686536372a6b065b0ba70b3705320b410b210321053b7a6726172a0726072b0714031317071207210)) = box30328_25_gram39_run0 := by decide +kernel

private def box30328_25_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram39_run0.bind (run row30328Orientation.signs 30 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b6))).map Grid.toRows)
private def box30328_25_gram39_run32 : Option (Grid 12) := box30328_25_gram39_run32Rows.map Grid.ofRows
private theorem box30328_25_gram39_run32_eq : (box30328_25_gram39_run0.bind (run row30328Orientation.signs 30 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b6)) = box30328_25_gram39_run32 := by decide +kernel

private theorem box30328_25_gram39_run : box30328_25_gram38_left.bind (run row30328Orientation.signs 62 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b674838653a2538253a37287326532423163b843b853b782b686536372a6b065b0ba70b3705320b410b210321053b7a6726172a0726072b0714031317071207210) = box30328_25_gram39_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b674838653a2538253a37287326532423163b843b853b782b686536372a6b065b0ba70b3705320b410b210321053b7a6726172a0726072b0714031317071207210 box30328_25_gram39_run0_eq (box30328_25_gram39_run32_eq)

def box30328_25_gram39 : Tree 12 := .close 62 0xa64343a2a372a342a432643242717461436164a963b8a2537482538286728732a4327432427182767483a2538253538243828672a3728732427182b674838653a2538253a37287326532423163b843b853b782b686536372a6b065b0ba70b3705320b410b210321053b7a6726172a0726072b0714031317071207210
private theorem box30328_25_gram39_checked : box30328_25_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram39_run (by decide +kernel)

private def box30328_25_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram38_right.bind (run row30328Orientation.signs 6 0x43b8b370b073b3a0a3723210))).map Grid.toRows)
private def box30328_25_gram40_run0 : Option (Grid 12) := box30328_25_gram40_run0Rows.map Grid.ofRows
private theorem box30328_25_gram40_run0_eq : (box30328_25_gram38_right.bind (run row30328Orientation.signs 6 0x43b8b370b073b3a0a3723210)) = box30328_25_gram40_run0 := by decide +kernel

private theorem box30328_25_gram40_run : box30328_25_gram38_right.bind (run row30328Orientation.signs 6 0x43b8b370b073b3a0a3723210) = box30328_25_gram40_run0 :=
  box30328_25_gram40_run0_eq

private def box30328_25_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram40_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram40_left : Option (Grid 12) := box30328_25_gram40_leftRows.map Grid.ofRows
private theorem box30328_25_gram40_left_eq : splitChild? row30328Orientation.signs box30328_25_gram40_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram40_left := by decide +kernel

private def box30328_25_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram40_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram40_right : Option (Grid 12) := box30328_25_gram40_rightRows.map Grid.ofRows
private theorem box30328_25_gram40_right_eq : splitChild? row30328Orientation.signs box30328_25_gram40_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram40_right := by decide +kernel

private def box30328_25_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram40_left.bind (run row30328Orientation.signs 32 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a25382538732653263b882b68653653263b88653a37265b063b865a286ba43b8a853a253a37263725320b410421032106072403131707120721053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_25_gram41_run0 : Option (Grid 12) := box30328_25_gram41_run0Rows.map Grid.ofRows
private theorem box30328_25_gram41_run0_eq : (box30328_25_gram40_left.bind (run row30328Orientation.signs 32 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a25382538732653263b882b68653653263b88653a37265b063b865a286ba43b8a853a253a37263725320b410421032106072403131707120721053b731b772b571a5ba75)) = box30328_25_gram41_run0 := by decide +kernel

private def box30328_25_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram41_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a2538253))).map Grid.toRows)
private def box30328_25_gram41_run32 : Option (Grid 12) := box30328_25_gram41_run32Rows.map Grid.ofRows
private theorem box30328_25_gram41_run32_eq : (box30328_25_gram41_run0.bind (run row30328Orientation.signs 32 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a2538253)) = box30328_25_gram41_run32 := by decide +kernel

private def box30328_25_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram41_run32.bind (run row30328Orientation.signs 7 0xa4324361423164a94263a25343a2))).map Grid.toRows)
private def box30328_25_gram41_run64 : Option (Grid 12) := box30328_25_gram41_run64Rows.map Grid.ofRows
private theorem box30328_25_gram41_run64_eq : (box30328_25_gram41_run32.bind (run row30328Orientation.signs 7 0xa4324361423164a94263a25343a2)) = box30328_25_gram41_run64 := by decide +kernel

private theorem box30328_25_gram41_run : box30328_25_gram40_left.bind (run row30328Orientation.signs 71 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a25382538732653263b882b68653653263b88653a37265b063b865a286ba43b8a853a253a37263725320b410421032106072403131707120721053b731b772b571a5ba75) = box30328_25_gram41_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a25382538732653263b882b68653653263b88653a37265b063b865a286ba43b8a853a253a37263725320b410421032106072403131707120721053b731b772b571a5ba75 box30328_25_gram41_run0_eq (run_from_eq row30328Orientation.signs 32 7 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a2538253 box30328_25_gram41_run32_eq (box30328_25_gram41_run64_eq))

def box30328_25_gram41 : Tree 12 := .close 71 0xa4324361423164a94263a25343a253824382a432643242714231748064a963b88276748380738653a2538253a4825382438261728052a8328732a6328532a43242714231827687657483a25382538732653263b882b68653653263b88653a37265b063b865a286ba43b8a853a253a37263725320b410421032106072403131707120721053b731b772b571a5ba75
private theorem box30328_25_gram41_checked : box30328_25_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram41_run (by decide +kernel)

private def box30328_25_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram40_right.bind (run row30328Orientation.signs 32 0x8750872085208276807672b576858765b265658380738563538286726372876287327632653263b882b686538253637265b0823053203210807387536072b07131707120721053b772b571a5))).map Grid.toRows)
private def box30328_25_gram42_run0 : Option (Grid 12) := box30328_25_gram42_run0Rows.map Grid.ofRows
private theorem box30328_25_gram42_run0_eq : (box30328_25_gram40_right.bind (run row30328Orientation.signs 32 0x8750872085208276807672b576858765b265658380738563538286726372876287327632653263b882b686538253637265b0823053203210807387536072b07131707120721053b772b571a5)) = box30328_25_gram42_run0 := by decide +kernel

private def box30328_25_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram42_run0.bind (run row30328Orientation.signs 6 0x8750872085208276807672b5))).map Grid.toRows)
private def box30328_25_gram42_run32 : Option (Grid 12) := box30328_25_gram42_run32Rows.map Grid.ofRows
private theorem box30328_25_gram42_run32_eq : (box30328_25_gram42_run0.bind (run row30328Orientation.signs 6 0x8750872085208276807672b5)) = box30328_25_gram42_run32 := by decide +kernel

private theorem box30328_25_gram42_run : box30328_25_gram40_right.bind (run row30328Orientation.signs 38 0x8750872085208276807672b576858765b265658380738563538286726372876287327632653263b882b686538253637265b0823053203210807387536072b07131707120721053b772b571a5) = box30328_25_gram42_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8750872085208276807672b576858765b265658380738563538286726372876287327632653263b882b686538253637265b0823053203210807387536072b07131707120721053b772b571a5 box30328_25_gram42_run0_eq (box30328_25_gram42_run32_eq)

def box30328_25_gram42 : Tree 12 := .close 38 0x8750872085208276807672b576858765b265658380738563538286726372876287327632653263b882b686538253637265b0823053203210807387536072b07131707120721053b772b571a5
private theorem box30328_25_gram42_checked : box30328_25_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram42_run (by decide +kernel)

def box30328_25_gram40 : Tree 12 := .split 6 0x43b8b370b073b3a0a3723210 5 7 (-198336643183669) box30328_25_gram41 box30328_25_gram42
private theorem box30328_25_gram40_checked : box30328_25_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram40_run box30328_25_gram40_left_eq box30328_25_gram40_right_eq box30328_25_gram41_checked box30328_25_gram42_checked

def box30328_25_gram38 : Tree 12 := .split 49 0x31b7b3a0a372321031b7b3a0a372321031b7b3a0a372321031b7b071b3a0b073a372a072b3a0a37032707120721072b571a5b0a5a072b05274b1b271a051a120712072b571a5a172a072b271721072b571a5b271a1207120312072104251a0512150 0 7 (83839848594065) box30328_25_gram39 box30328_25_gram40
private theorem box30328_25_gram38_checked : box30328_25_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram38_run box30328_25_gram38_left_eq box30328_25_gram38_right_eq box30328_25_gram39_checked box30328_25_gram40_checked

def box30328_25_gram34 : Tree 12 := .split 9 0xa0723270721071a5a8b572b5a1b5b2a5ba75 0 5 (106521794291261) box30328_25_gram35 box30328_25_gram38
private theorem box30328_25_gram34_checked : box30328_25_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram34_run box30328_25_gram34_left_eq box30328_25_gram34_right_eq box30328_25_gram35_checked box30328_25_gram38_checked

private def box30328_25_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram33_right.bind (run row30328Orientation.signs 28 0x70a5a075a072a05175b0b052b0715071712072b5b2712170b0a772b571a5b271a120721071a5a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram43_run0 : Option (Grid 12) := box30328_25_gram43_run0Rows.map Grid.ofRows
private theorem box30328_25_gram43_run0_eq : (box30328_25_gram33_right.bind (run row30328Orientation.signs 28 0x70a5a075a072a05175b0b052b0715071712072b5b2712170b0a772b571a5b271a120721071a5a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_25_gram43_run0 := by decide +kernel

private theorem box30328_25_gram43_run : box30328_25_gram33_right.bind (run row30328Orientation.signs 28 0x70a5a075a072a05175b0b052b0715071712072b5b2712170b0a772b571a5b271a120721071a5a072a0517120721072b5a1b5b2a571a5ba75) = box30328_25_gram43_run0 :=
  box30328_25_gram43_run0_eq

def box30328_25_gram43 : Tree 12 := .close 28 0x70a5a075a072a05175b0b052b0715071712072b5b2712170b0a772b571a5b271a120721071a5a072a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_25_gram43_checked : box30328_25_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram43_run (by decide +kernel)

def box30328_25_gram33 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram34 box30328_25_gram43
theorem box30328_25_gram33_checked : box30328_25_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram32_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram33_run box30328_25_gram33_left_eq box30328_25_gram33_right_eq box30328_25_gram34_checked box30328_25_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
