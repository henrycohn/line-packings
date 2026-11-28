module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box10458_13_gram40_run : box10458_13_gram18_right.bind (run row10458Orientation.signs 0 0x0) = box10458_13_gram18_right :=
  run_from_zero row10458Orientation.signs 0 box10458_13_gram18_right

private def box10458_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram18_right 0 0 3 4 (89080885270190) false).map Grid.toRows)
private def box10458_13_gram40_left : Option (Grid 12) := box10458_13_gram40_leftRows.map Grid.ofRows
private theorem box10458_13_gram40_left_eq : splitChild? row10458Orientation.signs box10458_13_gram18_right 0 0 3 4 (89080885270190) false = box10458_13_gram40_left := by decide +kernel

private def box10458_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram18_right 0 0 3 4 (89080885270190) true).map Grid.toRows)
private def box10458_13_gram40_right : Option (Grid 12) := box10458_13_gram40_rightRows.map Grid.ofRows
private theorem box10458_13_gram40_right_eq : splitChild? row10458Orientation.signs box10458_13_gram18_right 0 0 3 4 (89080885270190) true = box10458_13_gram40_right := by decide +kernel

private def box10458_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram40_left.bind (run row10458Orientation.signs 18 0xa3418231a098a7418241a0414270327021704210a1987183987390738743814370434031))).map Grid.toRows)
private def box10458_13_gram41_run0 : Option (Grid 12) := box10458_13_gram41_run0Rows.map Grid.ofRows
private theorem box10458_13_gram41_run0_eq : (box10458_13_gram40_left.bind (run row10458Orientation.signs 18 0xa3418231a098a7418241a0414270327021704210a1987183987390738743814370434031)) = box10458_13_gram41_run0 := by decide +kernel

private theorem box10458_13_gram41_run : box10458_13_gram40_left.bind (run row10458Orientation.signs 18 0xa3418231a098a7418241a0414270327021704210a1987183987390738743814370434031) = box10458_13_gram41_run0 :=
  box10458_13_gram41_run0_eq

private def box10458_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram41_run0 0 0 3 9 (-99479285667001) false).map Grid.toRows)
private def box10458_13_gram41_left : Option (Grid 12) := box10458_13_gram41_leftRows.map Grid.ofRows
private theorem box10458_13_gram41_left_eq : splitChild? row10458Orientation.signs box10458_13_gram41_run0 0 0 3 9 (-99479285667001) false = box10458_13_gram41_left := by decide +kernel

private def box10458_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram41_run0 0 0 3 9 (-99479285667001) true).map Grid.toRows)
private def box10458_13_gram41_right : Option (Grid 12) := box10458_13_gram41_rightRows.map Grid.ofRows
private theorem box10458_13_gram41_right_eq : splitChild? row10458Orientation.signs box10458_13_gram41_run0 0 0 3 9 (-99479285667001) true = box10458_13_gram41_right := by decide +kernel

private def box10458_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram41_left.bind (run row10458Orientation.signs 13 0xb0a6a043b3a860a8a397a741a1407183a0438290a39787939031))).map Grid.toRows)
private def box10458_13_gram42_run0 : Option (Grid 12) := box10458_13_gram42_run0Rows.map Grid.ofRows
private theorem box10458_13_gram42_run0_eq : (box10458_13_gram41_left.bind (run row10458Orientation.signs 13 0xb0a6a043b3a860a8a397a741a1407183a0438290a39787939031)) = box10458_13_gram42_run0 := by decide +kernel

private theorem box10458_13_gram42_run : box10458_13_gram41_left.bind (run row10458Orientation.signs 13 0xb0a6a043b3a860a8a397a741a1407183a0438290a39787939031) = box10458_13_gram42_run0 :=
  box10458_13_gram42_run0_eq

private def box10458_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram42_run0 0 0 3 4 (83117874011045) false).map Grid.toRows)
private def box10458_13_gram42_left : Option (Grid 12) := box10458_13_gram42_leftRows.map Grid.ofRows
private theorem box10458_13_gram42_left_eq : splitChild? row10458Orientation.signs box10458_13_gram42_run0 0 0 3 4 (83117874011045) false = box10458_13_gram42_left := by decide +kernel

private def box10458_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram42_run0 0 0 3 4 (83117874011045) true).map Grid.toRows)
private def box10458_13_gram42_right : Option (Grid 12) := box10458_13_gram42_rightRows.map Grid.ofRows
private theorem box10458_13_gram42_right_eq : splitChild? row10458Orientation.signs box10458_13_gram42_run0 0 0 3 4 (83117874011045) true = box10458_13_gram42_right := by decide +kernel

private def box10458_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram42_left.bind (run row10458Orientation.signs 32 0x312021b9b9a8b298b198928682b532b598a491a45374b9a385a354a3b2a37493a253a8438543a143827054a9b3a85397a29793a4a794a39495747493814380437043a3414031))).map Grid.toRows)
private def box10458_13_gram43_run0 : Option (Grid 12) := box10458_13_gram43_run0Rows.map Grid.ofRows
private theorem box10458_13_gram43_run0_eq : (box10458_13_gram42_left.bind (run row10458Orientation.signs 32 0x312021b9b9a8b298b198928682b532b598a491a45374b9a385a354a3b2a37493a253a8438543a143827054a9b3a85397a29793a4a794a39495747493814380437043a3414031)) = box10458_13_gram43_run0 := by decide +kernel

private def box10458_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram43_run0.bind (run row10458Orientation.signs 3 0x312021b9b9a8))).map Grid.toRows)
private def box10458_13_gram43_run32 : Option (Grid 12) := box10458_13_gram43_run32Rows.map Grid.ofRows
private theorem box10458_13_gram43_run32_eq : (box10458_13_gram43_run0.bind (run row10458Orientation.signs 3 0x312021b9b9a8)) = box10458_13_gram43_run32 := by decide +kernel

private theorem box10458_13_gram43_run : box10458_13_gram42_left.bind (run row10458Orientation.signs 35 0x312021b9b9a8b298b198928682b532b598a491a45374b9a385a354a3b2a37493a253a8438543a143827054a9b3a85397a29793a4a794a39495747493814380437043a3414031) = box10458_13_gram43_run32 :=
  run_from_eq row10458Orientation.signs 32 3 0x312021b9b9a8b298b198928682b532b598a491a45374b9a385a354a3b2a37493a253a8438543a143827054a9b3a85397a29793a4a794a39495747493814380437043a3414031 box10458_13_gram43_run0_eq (box10458_13_gram43_run32_eq)

def box10458_13_gram43 : Tree 12 := .close 35 0x312021b9b9a8b298b198928682b532b598a491a45374b9a385a354a3b2a37493a253a8438543a143827054a9b3a85397a29793a4a794a39495747493814380437043a3414031
private theorem box10458_13_gram43_checked : box10458_13_gram43.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram43_run (by decide +kernel)

private def box10458_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram42_right.bind (run row10458Orientation.signs 6 0xb084b4a380435043a3414031))).map Grid.toRows)
private def box10458_13_gram44_run0 : Option (Grid 12) := box10458_13_gram44_run0Rows.map Grid.ofRows
private theorem box10458_13_gram44_run0_eq : (box10458_13_gram42_right.bind (run row10458Orientation.signs 6 0xb084b4a380435043a3414031)) = box10458_13_gram44_run0 := by decide +kernel

private theorem box10458_13_gram44_run : box10458_13_gram42_right.bind (run row10458Orientation.signs 6 0xb084b4a380435043a3414031) = box10458_13_gram44_run0 :=
  box10458_13_gram44_run0_eq

private def box10458_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram44_run0 0 0 3 9 (-104489266211657) false).map Grid.toRows)
private def box10458_13_gram44_left : Option (Grid 12) := box10458_13_gram44_leftRows.map Grid.ofRows
private theorem box10458_13_gram44_left_eq : splitChild? row10458Orientation.signs box10458_13_gram44_run0 0 0 3 9 (-104489266211657) false = box10458_13_gram44_left := by decide +kernel

private def box10458_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram44_run0 0 0 3 9 (-104489266211657) true).map Grid.toRows)
private def box10458_13_gram44_right : Option (Grid 12) := box10458_13_gram44_rightRows.map Grid.ofRows
private theorem box10458_13_gram44_right_eq : splitChild? row10458Orientation.signs box10458_13_gram44_run0 0 0 3 9 (-104489266211657) true = box10458_13_gram44_right := by decide +kernel

private def box10458_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram44_left.bind (run row10458Orientation.signs 4 0x54a05340a043a397))).map Grid.toRows)
private def box10458_13_gram45_run0 : Option (Grid 12) := box10458_13_gram45_run0Rows.map Grid.ofRows
private theorem box10458_13_gram45_run0_eq : (box10458_13_gram44_left.bind (run row10458Orientation.signs 4 0x54a05340a043a397)) = box10458_13_gram45_run0 := by decide +kernel

private theorem box10458_13_gram45_run : box10458_13_gram44_left.bind (run row10458Orientation.signs 4 0x54a05340a043a397) = box10458_13_gram45_run0 :=
  box10458_13_gram45_run0_eq

private def box10458_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram45_run0 0 0 3 4 (86099379640617) false).map Grid.toRows)
private def box10458_13_gram45_left : Option (Grid 12) := box10458_13_gram45_leftRows.map Grid.ofRows
private theorem box10458_13_gram45_left_eq : splitChild? row10458Orientation.signs box10458_13_gram45_run0 0 0 3 4 (86099379640617) false = box10458_13_gram45_left := by decide +kernel

private def box10458_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram45_run0 0 0 3 4 (86099379640617) true).map Grid.toRows)
private def box10458_13_gram45_right : Option (Grid 12) := box10458_13_gram45_rightRows.map Grid.ofRows
private theorem box10458_13_gram45_right_eq : splitChild? row10458Orientation.signs box10458_13_gram45_run0 0 0 3 4 (86099379640617) true = box10458_13_gram45_right := by decide +kernel

private def box10458_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram45_left.bind (run row10458Orientation.signs 27 0x20b550a4b0845074b4a354a3b2a3a293a0437043b052b27174a9b3a8b198a394537491745074b9a3a7937493987381438043a3414031))).map Grid.toRows)
private def box10458_13_gram46_run0 : Option (Grid 12) := box10458_13_gram46_run0Rows.map Grid.ofRows
private theorem box10458_13_gram46_run0_eq : (box10458_13_gram45_left.bind (run row10458Orientation.signs 27 0x20b550a4b0845074b4a354a3b2a3a293a0437043b052b27174a9b3a8b198a394537491745074b9a3a7937493987381438043a3414031)) = box10458_13_gram46_run0 := by decide +kernel

private theorem box10458_13_gram46_run : box10458_13_gram45_left.bind (run row10458Orientation.signs 27 0x20b550a4b0845074b4a354a3b2a3a293a0437043b052b27174a9b3a8b198a394537491745074b9a3a7937493987381438043a3414031) = box10458_13_gram46_run0 :=
  box10458_13_gram46_run0_eq

def box10458_13_gram46 : Tree 12 := .close 27 0x20b550a4b0845074b4a354a3b2a3a293a0437043b052b27174a9b3a8b198a394537491745074b9a3a7937493987381438043a3414031
private theorem box10458_13_gram46_checked : box10458_13_gram46.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram46_run (by decide +kernel)

private def box10458_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram45_right.bind (run row10458Orientation.signs 32 0xb0a4b052b4a0b2a0ba80b480a840a240a0b8507454a3b05253745074b27154a04270534074a9b0a8b1985074b9a3a7937183987387438143a043804370435043a3414031))).map Grid.toRows)
private def box10458_13_gram47_run0 : Option (Grid 12) := box10458_13_gram47_run0Rows.map Grid.ofRows
private theorem box10458_13_gram47_run0_eq : (box10458_13_gram45_right.bind (run row10458Orientation.signs 32 0xb0a4b052b4a0b2a0ba80b480a840a240a0b8507454a3b05253745074b27154a04270534074a9b0a8b1985074b9a3a7937183987387438143a043804370435043a3414031)) = box10458_13_gram47_run0 := by decide +kernel

private def box10458_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram47_run0.bind (run row10458Orientation.signs 2 0xb0a4b052))).map Grid.toRows)
private def box10458_13_gram47_run32 : Option (Grid 12) := box10458_13_gram47_run32Rows.map Grid.ofRows
private theorem box10458_13_gram47_run32_eq : (box10458_13_gram47_run0.bind (run row10458Orientation.signs 2 0xb0a4b052)) = box10458_13_gram47_run32 := by decide +kernel

private theorem box10458_13_gram47_run : box10458_13_gram45_right.bind (run row10458Orientation.signs 34 0xb0a4b052b4a0b2a0ba80b480a840a240a0b8507454a3b05253745074b27154a04270534074a9b0a8b1985074b9a3a7937183987387438143a043804370435043a3414031) = box10458_13_gram47_run32 :=
  run_from_eq row10458Orientation.signs 32 2 0xb0a4b052b4a0b2a0ba80b480a840a240a0b8507454a3b05253745074b27154a04270534074a9b0a8b1985074b9a3a7937183987387438143a043804370435043a3414031 box10458_13_gram47_run0_eq (box10458_13_gram47_run32_eq)

def box10458_13_gram47 : Tree 12 := .close 34 0xb0a4b052b4a0b2a0ba80b480a840a240a0b8507454a3b05253745074b27154a04270534074a9b0a8b1985074b9a3a7937183987387438143a043804370435043a3414031
private theorem box10458_13_gram47_checked : box10458_13_gram47.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram47_run (by decide +kernel)

def box10458_13_gram45 : Tree 12 := .split 4 0x54a05340a043a397 3 4 (86099379640617) box10458_13_gram46 box10458_13_gram47
private theorem box10458_13_gram45_checked : box10458_13_gram45.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram45_run box10458_13_gram45_left_eq box10458_13_gram45_right_eq box10458_13_gram46_checked box10458_13_gram47_checked

private def box10458_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram44_right.bind (run row10458Orientation.signs 8 0x918398738743914343a993a4a3947493))).map Grid.toRows)
private def box10458_13_gram48_run0 : Option (Grid 12) := box10458_13_gram48_run0Rows.map Grid.ofRows
private theorem box10458_13_gram48_run0_eq : (box10458_13_gram44_right.bind (run row10458Orientation.signs 8 0x918398738743914343a993a4a3947493)) = box10458_13_gram48_run0 := by decide +kernel

private theorem box10458_13_gram48_run : box10458_13_gram44_right.bind (run row10458Orientation.signs 8 0x918398738743914343a993a4a3947493) = box10458_13_gram48_run0 :=
  box10458_13_gram48_run0_eq

def box10458_13_gram48 : Tree 12 := .close 8 0x918398738743914343a993a4a3947493
private theorem box10458_13_gram48_checked : box10458_13_gram48.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram48_run (by decide +kernel)

def box10458_13_gram44 : Tree 12 := .split 6 0xb084b4a380435043a3414031 3 9 (-104489266211657) box10458_13_gram45 box10458_13_gram48
private theorem box10458_13_gram44_checked : box10458_13_gram44.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram44_run box10458_13_gram44_left_eq box10458_13_gram44_right_eq box10458_13_gram45_checked box10458_13_gram48_checked

def box10458_13_gram42 : Tree 12 := .split 13 0xb0a6a043b3a860a8a397a741a1407183a0438290a39787939031 3 4 (83117874011045) box10458_13_gram43 box10458_13_gram44
private theorem box10458_13_gram42_checked : box10458_13_gram42.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram42_run box10458_13_gram42_left_eq box10458_13_gram42_right_eq box10458_13_gram43_checked box10458_13_gram44_checked

private def box10458_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram41_right.bind (run row10458Orientation.signs 3 0x907390439031))).map Grid.toRows)
private def box10458_13_gram49_run0 : Option (Grid 12) := box10458_13_gram49_run0Rows.map Grid.ofRows
private theorem box10458_13_gram49_run0_eq : (box10458_13_gram41_right.bind (run row10458Orientation.signs 3 0x907390439031)) = box10458_13_gram49_run0 := by decide +kernel

private theorem box10458_13_gram49_run : box10458_13_gram41_right.bind (run row10458Orientation.signs 3 0x907390439031) = box10458_13_gram49_run0 :=
  box10458_13_gram49_run0_eq

def box10458_13_gram49 : Tree 12 := .close 3 0x907390439031
private theorem box10458_13_gram49_checked : box10458_13_gram49.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram49_run (by decide +kernel)

def box10458_13_gram41 : Tree 12 := .split 18 0xa3418231a098a7418241a0414270327021704210a1987183987390738743814370434031 3 9 (-99479285667001) box10458_13_gram42 box10458_13_gram49
private theorem box10458_13_gram41_checked : box10458_13_gram41.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram41_run box10458_13_gram41_left_eq box10458_13_gram41_right_eq box10458_13_gram42_checked box10458_13_gram49_checked

private def box10458_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram40_right.bind (run row10458Orientation.signs 20 0xb183a183a341b3a8a397a741a098a197a741a341a0414210a1987183987390738743814370434031))).map Grid.toRows)
private def box10458_13_gram50_run0 : Option (Grid 12) := box10458_13_gram50_run0Rows.map Grid.ofRows
private theorem box10458_13_gram50_run0_eq : (box10458_13_gram40_right.bind (run row10458Orientation.signs 20 0xb183a183a341b3a8a397a741a098a197a741a341a0414210a1987183987390738743814370434031)) = box10458_13_gram50_run0 := by decide +kernel

private theorem box10458_13_gram50_run : box10458_13_gram40_right.bind (run row10458Orientation.signs 20 0xb183a183a341b3a8a397a741a098a197a741a341a0414210a1987183987390738743814370434031) = box10458_13_gram50_run0 :=
  box10458_13_gram50_run0_eq

private def box10458_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram50_run0 0 0 3 9 (-99479285667001) false).map Grid.toRows)
private def box10458_13_gram50_left : Option (Grid 12) := box10458_13_gram50_leftRows.map Grid.ofRows
private theorem box10458_13_gram50_left_eq : splitChild? row10458Orientation.signs box10458_13_gram50_run0 0 0 3 9 (-99479285667001) false = box10458_13_gram50_left := by decide +kernel

private def box10458_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram50_run0 0 0 3 9 (-99479285667001) true).map Grid.toRows)
private def box10458_13_gram50_right : Option (Grid 12) := box10458_13_gram50_rightRows.map Grid.ofRows
private theorem box10458_13_gram50_right_eq : splitChild? row10458Orientation.signs box10458_13_gram50_run0 0 0 3 9 (-99479285667001) true = box10458_13_gram50_right := by decide +kernel

private def box10458_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram50_left.bind (run row10458Orientation.signs 6 0xb0a660a89276a043b3a8a397))).map Grid.toRows)
private def box10458_13_gram51_run0 : Option (Grid 12) := box10458_13_gram51_run0Rows.map Grid.ofRows
private theorem box10458_13_gram51_run0_eq : (box10458_13_gram50_left.bind (run row10458Orientation.signs 6 0xb0a660a89276a043b3a8a397)) = box10458_13_gram51_run0 := by decide +kernel

private theorem box10458_13_gram51_run : box10458_13_gram50_left.bind (run row10458Orientation.signs 6 0xb0a660a89276a043b3a8a397) = box10458_13_gram51_run0 :=
  box10458_13_gram51_run0_eq

private def box10458_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram51_run0 0 0 3 4 (95043896529335) false).map Grid.toRows)
private def box10458_13_gram51_left : Option (Grid 12) := box10458_13_gram51_leftRows.map Grid.ofRows
private theorem box10458_13_gram51_left_eq : splitChild? row10458Orientation.signs box10458_13_gram51_run0 0 0 3 4 (95043896529335) false = box10458_13_gram51_left := by decide +kernel

private def box10458_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram51_run0 0 0 3 4 (95043896529335) true).map Grid.toRows)
private def box10458_13_gram51_right : Option (Grid 12) := box10458_13_gram51_rightRows.map Grid.ofRows
private theorem box10458_13_gram51_right_eq : splitChild? row10458Orientation.signs box10458_13_gram51_run0 0 0 3 4 (95043896529335) true = box10458_13_gram51_right := by decide +kernel

private def box10458_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram51_left.bind (run row10458Orientation.signs 11 0x60a890a4b084b4a387438143a04380435043a3414031))).map Grid.toRows)
private def box10458_13_gram52_run0 : Option (Grid 12) := box10458_13_gram52_run0Rows.map Grid.ofRows
private theorem box10458_13_gram52_run0_eq : (box10458_13_gram51_left.bind (run row10458Orientation.signs 11 0x60a890a4b084b4a387438143a04380435043a3414031)) = box10458_13_gram52_run0 := by decide +kernel

private theorem box10458_13_gram52_run : box10458_13_gram51_left.bind (run row10458Orientation.signs 11 0x60a890a4b084b4a387438143a04380435043a3414031) = box10458_13_gram52_run0 :=
  box10458_13_gram52_run0_eq

private def box10458_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram52_run0 0 0 3 9 (-104489266211657) false).map Grid.toRows)
private def box10458_13_gram52_left : Option (Grid 12) := box10458_13_gram52_leftRows.map Grid.ofRows
private theorem box10458_13_gram52_left_eq : splitChild? row10458Orientation.signs box10458_13_gram52_run0 0 0 3 9 (-104489266211657) false = box10458_13_gram52_left := by decide +kernel

private def box10458_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram52_run0 0 0 3 9 (-104489266211657) true).map Grid.toRows)
private def box10458_13_gram52_right : Option (Grid 12) := box10458_13_gram52_rightRows.map Grid.ofRows
private theorem box10458_13_gram52_right_eq : splitChild? row10458Orientation.signs box10458_13_gram52_run0 0 0 3 9 (-104489266211657) true = box10458_13_gram52_right := by decide +kernel

private def box10458_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram52_left.bind (run row10458Orientation.signs 13 0xb7913290b19891a490a4b9a37183a143a043a397879398739043))).map Grid.toRows)
private def box10458_13_gram53_run0 : Option (Grid 12) := box10458_13_gram53_run0Rows.map Grid.ofRows
private theorem box10458_13_gram53_run0_eq : (box10458_13_gram52_left.bind (run row10458Orientation.signs 13 0xb7913290b19891a490a4b9a37183a143a043a397879398739043)) = box10458_13_gram53_run0 := by decide +kernel

private theorem box10458_13_gram53_run : box10458_13_gram52_left.bind (run row10458Orientation.signs 13 0xb7913290b19891a490a4b9a37183a143a043a397879398739043) = box10458_13_gram53_run0 :=
  box10458_13_gram53_run0_eq

private def box10458_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram53_run0 0 0 3 4 (92062390899762) false).map Grid.toRows)
private def box10458_13_gram53_left : Option (Grid 12) := box10458_13_gram53_leftRows.map Grid.ofRows
private theorem box10458_13_gram53_left_eq : splitChild? row10458Orientation.signs box10458_13_gram53_run0 0 0 3 4 (92062390899762) false = box10458_13_gram53_left := by decide +kernel

private def box10458_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram53_run0 0 0 3 4 (92062390899762) true).map Grid.toRows)
private def box10458_13_gram53_right : Option (Grid 12) := box10458_13_gram53_rightRows.map Grid.ofRows
private theorem box10458_13_gram53_right_eq : splitChild? row10458Orientation.signs box10458_13_gram53_run0 0 0 3 4 (92062390899762) true = box10458_13_gram53_right := by decide +kernel

private def box10458_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram53_left.bind (run row10458Orientation.signs 28 0xa0b8ba75a793b052b791a840b740a0b8b18450747043b062b4a054a0b480a840a0b8b0a860a874938143a04380435043b062b27140312130))).map Grid.toRows)
private def box10458_13_gram54_run0 : Option (Grid 12) := box10458_13_gram54_run0Rows.map Grid.ofRows
private theorem box10458_13_gram54_run0_eq : (box10458_13_gram53_left.bind (run row10458Orientation.signs 28 0xa0b8ba75a793b052b791a840b740a0b8b18450747043b062b4a054a0b480a840a0b8b0a860a874938143a04380435043b062b27140312130)) = box10458_13_gram54_run0 := by decide +kernel

private theorem box10458_13_gram54_run : box10458_13_gram53_left.bind (run row10458Orientation.signs 28 0xa0b8ba75a793b052b791a840b740a0b8b18450747043b062b4a054a0b480a840a0b8b0a860a874938143a04380435043b062b27140312130) = box10458_13_gram54_run0 :=
  box10458_13_gram54_run0_eq

def box10458_13_gram54 : Tree 12 := .close 28 0xa0b8ba75a793b052b791a840b740a0b8b18450747043b062b4a054a0b480a840a0b8b0a860a874938143a04380435043b062b27140312130
private theorem box10458_13_gram54_checked : box10458_13_gram54.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram54_run (by decide +kernel)

private def box10458_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram53_right.bind (run row10458Orientation.signs 32 0xa042a2b042b0ba80b480a840b240b420a0b8b0a842b66493b062b2714231b4a063903290ba80b480a840a0b8b0a860a8b198718398438143a04390438043b062b27140312130))).map Grid.toRows)
private def box10458_13_gram55_run0 : Option (Grid 12) := box10458_13_gram55_run0Rows.map Grid.ofRows
private theorem box10458_13_gram55_run0_eq : (box10458_13_gram53_right.bind (run row10458Orientation.signs 32 0xa042a2b042b0ba80b480a840b240b420a0b8b0a842b66493b062b2714231b4a063903290ba80b480a840a0b8b0a860a8b198718398438143a04390438043b062b27140312130)) = box10458_13_gram55_run0 := by decide +kernel

private def box10458_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram55_run0.bind (run row10458Orientation.signs 3 0xa042a2b042b0))).map Grid.toRows)
private def box10458_13_gram55_run32 : Option (Grid 12) := box10458_13_gram55_run32Rows.map Grid.ofRows
private theorem box10458_13_gram55_run32_eq : (box10458_13_gram55_run0.bind (run row10458Orientation.signs 3 0xa042a2b042b0)) = box10458_13_gram55_run32 := by decide +kernel

private theorem box10458_13_gram55_run : box10458_13_gram53_right.bind (run row10458Orientation.signs 35 0xa042a2b042b0ba80b480a840b240b420a0b8b0a842b66493b062b2714231b4a063903290ba80b480a840a0b8b0a860a8b198718398438143a04390438043b062b27140312130) = box10458_13_gram55_run32 :=
  run_from_eq row10458Orientation.signs 32 3 0xa042a2b042b0ba80b480a840b240b420a0b8b0a842b66493b062b2714231b4a063903290ba80b480a840a0b8b0a860a8b198718398438143a04390438043b062b27140312130 box10458_13_gram55_run0_eq (box10458_13_gram55_run32_eq)

def box10458_13_gram55 : Tree 12 := .close 35 0xa042a2b042b0ba80b480a840b240b420a0b8b0a842b66493b062b2714231b4a063903290ba80b480a840a0b8b0a860a8b198718398438143a04390438043b062b27140312130
private theorem box10458_13_gram55_checked : box10458_13_gram55.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram55_run (by decide +kernel)

def box10458_13_gram53 : Tree 12 := .split 13 0xb7913290b19891a490a4b9a37183a143a043a397879398739043 3 4 (92062390899762) box10458_13_gram54 box10458_13_gram55
private theorem box10458_13_gram53_checked : box10458_13_gram53.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram53_run box10458_13_gram53_left_eq box10458_13_gram53_right_eq box10458_13_gram54_checked box10458_13_gram55_checked

private def box10458_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram52_right.bind (run row10458Orientation.signs 16 0x54a03290b1989276b9a3b79376937183a04363ba74a9b3a8a397a79387939873))).map Grid.toRows)
private def box10458_13_gram56_run0 : Option (Grid 12) := box10458_13_gram56_run0Rows.map Grid.ofRows
private theorem box10458_13_gram56_run0_eq : (box10458_13_gram52_right.bind (run row10458Orientation.signs 16 0x54a03290b1989276b9a3b79376937183a04363ba74a9b3a8a397a79387939873)) = box10458_13_gram56_run0 := by decide +kernel

private theorem box10458_13_gram56_run : box10458_13_gram52_right.bind (run row10458Orientation.signs 16 0x54a03290b1989276b9a3b79376937183a04363ba74a9b3a8a397a79387939873) = box10458_13_gram56_run0 :=
  box10458_13_gram56_run0_eq

private def box10458_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram56_run0 0 0 3 4 (92062390899762) false).map Grid.toRows)
private def box10458_13_gram56_left : Option (Grid 12) := box10458_13_gram56_leftRows.map Grid.ofRows
private theorem box10458_13_gram56_left_eq : splitChild? row10458Orientation.signs box10458_13_gram56_run0 0 0 3 4 (92062390899762) false = box10458_13_gram56_left := by decide +kernel

private def box10458_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram56_run0 0 0 3 4 (92062390899762) true).map Grid.toRows)
private def box10458_13_gram56_right : Option (Grid 12) := box10458_13_gram56_rightRows.map Grid.ofRows
private theorem box10458_13_gram56_right_eq : splitChild? row10458Orientation.signs box10458_13_gram56_run0 0 0 3 4 (92062390899762) true = box10458_13_gram56_right := by decide +kernel

private def box10458_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram56_left.bind (run row10458Orientation.signs 23 0x40b3b052b271b3a0b480b3a8b0a8b198b475a39450747493718387438143a043804370435043b062b27140312130))).map Grid.toRows)
private def box10458_13_gram57_run0 : Option (Grid 12) := box10458_13_gram57_run0Rows.map Grid.ofRows
private theorem box10458_13_gram57_run0_eq : (box10458_13_gram56_left.bind (run row10458Orientation.signs 23 0x40b3b052b271b3a0b480b3a8b0a8b198b475a39450747493718387438143a043804370435043b062b27140312130)) = box10458_13_gram57_run0 := by decide +kernel

private theorem box10458_13_gram57_run : box10458_13_gram56_left.bind (run row10458Orientation.signs 23 0x40b3b052b271b3a0b480b3a8b0a8b198b475a39450747493718387438143a043804370435043b062b27140312130) = box10458_13_gram57_run0 :=
  box10458_13_gram57_run0_eq

def box10458_13_gram57 : Tree 12 := .close 23 0x40b3b052b271b3a0b480b3a8b0a8b198b475a39450747493718387438143a043804370435043b062b27140312130
private theorem box10458_13_gram57_checked : box10458_13_gram57.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram57_run (by decide +kernel)

private def box10458_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram56_right.bind (run row10458Orientation.signs 32 0xb076b7a5ba94a793b4a0b980b480b940b740a340a0b8b984b062b271b4a0b480a840a0b8b0a860a8b19871839873907387438143a04380437043b062b27140312130))).map Grid.toRows)
private def box10458_13_gram58_run0 : Option (Grid 12) := box10458_13_gram58_run0Rows.map Grid.ofRows
private theorem box10458_13_gram58_run0_eq : (box10458_13_gram56_right.bind (run row10458Orientation.signs 32 0xb076b7a5ba94a793b4a0b980b480b940b740a340a0b8b984b062b271b4a0b480a840a0b8b0a860a8b19871839873907387438143a04380437043b062b27140312130)) = box10458_13_gram58_run0 := by decide +kernel

private def box10458_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram58_run0.bind (run row10458Orientation.signs 1 0xb076))).map Grid.toRows)
private def box10458_13_gram58_run32 : Option (Grid 12) := box10458_13_gram58_run32Rows.map Grid.ofRows
private theorem box10458_13_gram58_run32_eq : (box10458_13_gram58_run0.bind (run row10458Orientation.signs 1 0xb076)) = box10458_13_gram58_run32 := by decide +kernel

private theorem box10458_13_gram58_run : box10458_13_gram56_right.bind (run row10458Orientation.signs 33 0xb076b7a5ba94a793b4a0b980b480b940b740a340a0b8b984b062b271b4a0b480a840a0b8b0a860a8b19871839873907387438143a04380437043b062b27140312130) = box10458_13_gram58_run32 :=
  run_from_eq row10458Orientation.signs 32 1 0xb076b7a5ba94a793b4a0b980b480b940b740a340a0b8b984b062b271b4a0b480a840a0b8b0a860a8b19871839873907387438143a04380437043b062b27140312130 box10458_13_gram58_run0_eq (box10458_13_gram58_run32_eq)

def box10458_13_gram58 : Tree 12 := .close 33 0xb076b7a5ba94a793b4a0b980b480b940b740a340a0b8b984b062b271b4a0b480a840a0b8b0a860a8b19871839873907387438143a04380437043b062b27140312130
private theorem box10458_13_gram58_checked : box10458_13_gram58.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram58_run (by decide +kernel)

def box10458_13_gram56 : Tree 12 := .split 16 0x54a03290b1989276b9a3b79376937183a04363ba74a9b3a8a397a79387939873 3 4 (92062390899762) box10458_13_gram57 box10458_13_gram58
private theorem box10458_13_gram56_checked : box10458_13_gram56.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram56_run box10458_13_gram56_left_eq box10458_13_gram56_right_eq box10458_13_gram57_checked box10458_13_gram58_checked

def box10458_13_gram52 : Tree 12 := .split 11 0x60a890a4b084b4a387438143a04380435043a3414031 3 9 (-104489266211657) box10458_13_gram53 box10458_13_gram56
private theorem box10458_13_gram52_checked : box10458_13_gram52.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram52_run box10458_13_gram52_left_eq box10458_13_gram52_right_eq box10458_13_gram53_checked box10458_13_gram56_checked

private def box10458_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram51_right.bind (run row10458Orientation.signs 32 0x40b3b052504242b0b480b340b240b420b3a8b0a842b64231b4a0b480a840a0b8b0a8b084b062b2712130b0a66493b7916390329060a8b19891a490a4b9a3b4a3718398438743a1438143a04380435043a3414031))).map Grid.toRows)
private def box10458_13_gram59_run0 : Option (Grid 12) := box10458_13_gram59_run0Rows.map Grid.ofRows
private theorem box10458_13_gram59_run0_eq : (box10458_13_gram51_right.bind (run row10458Orientation.signs 32 0x40b3b052504242b0b480b340b240b420b3a8b0a842b64231b4a0b480a840a0b8b0a8b084b062b2712130b0a66493b7916390329060a8b19891a490a4b9a3b4a3718398438743a1438143a04380435043a3414031)) = box10458_13_gram59_run0 := by decide +kernel

private def box10458_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram59_run0.bind (run row10458Orientation.signs 10 0x40b3b052504242b0b480b340b240b420b3a8b0a8))).map Grid.toRows)
private def box10458_13_gram59_run32 : Option (Grid 12) := box10458_13_gram59_run32Rows.map Grid.ofRows
private theorem box10458_13_gram59_run32_eq : (box10458_13_gram59_run0.bind (run row10458Orientation.signs 10 0x40b3b052504242b0b480b340b240b420b3a8b0a8)) = box10458_13_gram59_run32 := by decide +kernel

private theorem box10458_13_gram59_run : box10458_13_gram51_right.bind (run row10458Orientation.signs 42 0x40b3b052504242b0b480b340b240b420b3a8b0a842b64231b4a0b480a840a0b8b0a8b084b062b2712130b0a66493b7916390329060a8b19891a490a4b9a3b4a3718398438743a1438143a04380435043a3414031) = box10458_13_gram59_run32 :=
  run_from_eq row10458Orientation.signs 32 10 0x40b3b052504242b0b480b340b240b420b3a8b0a842b64231b4a0b480a840a0b8b0a8b084b062b2712130b0a66493b7916390329060a8b19891a490a4b9a3b4a3718398438743a1438143a04380435043a3414031 box10458_13_gram59_run0_eq (box10458_13_gram59_run32_eq)

def box10458_13_gram59 : Tree 12 := .close 42 0x40b3b052504242b0b480b340b240b420b3a8b0a842b64231b4a0b480a840a0b8b0a8b084b062b2712130b0a66493b7916390329060a8b19891a490a4b9a3b4a3718398438743a1438143a04380435043a3414031
private theorem box10458_13_gram59_checked : box10458_13_gram59.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram59_run (by decide +kernel)

def box10458_13_gram51 : Tree 12 := .split 6 0xb0a660a89276a043b3a8a397 3 4 (95043896529335) box10458_13_gram52 box10458_13_gram59
private theorem box10458_13_gram51_checked : box10458_13_gram51.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram51_run box10458_13_gram51_left_eq box10458_13_gram51_right_eq box10458_13_gram52_checked box10458_13_gram59_checked

private def box10458_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram50_right.bind (run row10458Orientation.signs 8 0x9273329092733290b3a8a39790739031))).map Grid.toRows)
private def box10458_13_gram60_run0 : Option (Grid 12) := box10458_13_gram60_run0Rows.map Grid.ofRows
private theorem box10458_13_gram60_run0_eq : (box10458_13_gram50_right.bind (run row10458Orientation.signs 8 0x9273329092733290b3a8a39790739031)) = box10458_13_gram60_run0 := by decide +kernel

private theorem box10458_13_gram60_run : box10458_13_gram50_right.bind (run row10458Orientation.signs 8 0x9273329092733290b3a8a39790739031) = box10458_13_gram60_run0 :=
  box10458_13_gram60_run0_eq

private def box10458_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram60_run0 0 0 3 4 (95043896529335) false).map Grid.toRows)
private def box10458_13_gram60_left : Option (Grid 12) := box10458_13_gram60_leftRows.map Grid.ofRows
private theorem box10458_13_gram60_left_eq : splitChild? row10458Orientation.signs box10458_13_gram60_run0 0 0 3 4 (95043896529335) false = box10458_13_gram60_left := by decide +kernel

private def box10458_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram60_run0 0 0 3 4 (95043896529335) true).map Grid.toRows)
private def box10458_13_gram60_right : Option (Grid 12) := box10458_13_gram60_rightRows.map Grid.ofRows
private theorem box10458_13_gram60_right_eq : splitChild? row10458Orientation.signs box10458_13_gram60_run0 0 0 3 4 (95043896529335) true = box10458_13_gram60_right := by decide +kernel

private def box10458_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram60_left.bind (run row10458Orientation.signs 3 0xa34143a9a394))).map Grid.toRows)
private def box10458_13_gram61_run0 : Option (Grid 12) := box10458_13_gram61_run0Rows.map Grid.ofRows
private theorem box10458_13_gram61_run0_eq : (box10458_13_gram60_left.bind (run row10458Orientation.signs 3 0xa34143a9a394)) = box10458_13_gram61_run0 := by decide +kernel

private theorem box10458_13_gram61_run : box10458_13_gram60_left.bind (run row10458Orientation.signs 3 0xa34143a9a394) = box10458_13_gram61_run0 :=
  box10458_13_gram61_run0_eq

def box10458_13_gram61 : Tree 12 := .close 3 0xa34143a9a394
private theorem box10458_13_gram61_checked : box10458_13_gram61.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram61_run (by decide +kernel)

private def box10458_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram60_right.bind (run row10458Orientation.signs 32 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6b243b062b4a0b480a8406420a0b84296b2a3a243b062423132902130b0a8b084b2a39273a243423132902130b0a69273329060a890a4b4a3a0438043a3414031))).map Grid.toRows)
private def box10458_13_gram62_run0 : Option (Grid 12) := box10458_13_gram62_run0Rows.map Grid.ofRows
private theorem box10458_13_gram62_run0_eq : (box10458_13_gram60_right.bind (run row10458Orientation.signs 32 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6b243b062b4a0b480a8406420a0b84296b2a3a243b062423132902130b0a8b084b2a39273a243423132902130b0a69273329060a890a4b4a3a0438043a3414031)) = box10458_13_gram62_run0 := by decide +kernel

private def box10458_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram62_run0.bind (run row10458Orientation.signs 16 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6))).map Grid.toRows)
private def box10458_13_gram62_run32 : Option (Grid 12) := box10458_13_gram62_run32Rows.map Grid.ofRows
private theorem box10458_13_gram62_run32_eq : (box10458_13_gram62_run0.bind (run row10458Orientation.signs 16 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6)) = box10458_13_gram62_run32 := by decide +kernel

private theorem box10458_13_gram62_run : box10458_13_gram60_right.bind (run row10458Orientation.signs 48 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6b243b062b4a0b480a8406420a0b84296b2a3a243b062423132902130b0a8b084b2a39273a243423132902130b0a69273329060a890a4b4a3a0438043a3414031) = box10458_13_gram62_run32 :=
  run_from_eq row10458Orientation.signs 32 16 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6b243b062b4a0b480a8406420a0b84296b2a3a243b062423132902130b0a8b084b2a39273a243423132902130b0a69273329060a890a4b4a3a0438043a3414031 box10458_13_gram62_run0_eq (box10458_13_gram62_run32_eq)

def box10458_13_gram62 : Tree 12 := .close 48 0xb840b420b0a842b6b0624231b4a0b480ba40a840b24032406420a0b8b0a842b6b243b062b4a0b480a8406420a0b84296b2a3a243b062423132902130b0a8b084b2a39273a243423132902130b0a69273329060a890a4b4a3a0438043a3414031
private theorem box10458_13_gram62_checked : box10458_13_gram62.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram62_run (by decide +kernel)

def box10458_13_gram60 : Tree 12 := .split 8 0x9273329092733290b3a8a39790739031 3 4 (95043896529335) box10458_13_gram61 box10458_13_gram62
private theorem box10458_13_gram60_checked : box10458_13_gram60.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram60_run box10458_13_gram60_left_eq box10458_13_gram60_right_eq box10458_13_gram61_checked box10458_13_gram62_checked

def box10458_13_gram50 : Tree 12 := .split 20 0xb183a183a341b3a8a397a741a098a197a741a341a0414210a1987183987390738743814370434031 3 9 (-99479285667001) box10458_13_gram51 box10458_13_gram60
private theorem box10458_13_gram50_checked : box10458_13_gram50.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram50_run box10458_13_gram50_left_eq box10458_13_gram50_right_eq box10458_13_gram51_checked box10458_13_gram60_checked

def box10458_13_gram40 : Tree 12 := .split 0 0x0 3 4 (89080885270190) box10458_13_gram41 box10458_13_gram50
theorem box10458_13_gram40_checked : box10458_13_gram40.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram40_run box10458_13_gram40_left_eq box10458_13_gram40_right_eq box10458_13_gram41_checked box10458_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
