module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box10.Bounds

/-! # Gram checks for row 11104 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram0_right.bind (run row11104Orientation.signs 2 0x43658463))).map Grid.toRows)
private def box11104_10_gram60_run0 : Option (Grid 12) := box11104_10_gram60_run0Rows.map Grid.ofRows
private theorem box11104_10_gram60_run0_eq : (box11104_10_gram0_right.bind (run row11104Orientation.signs 2 0x43658463)) = box11104_10_gram60_run0 := by decide +kernel

private theorem box11104_10_gram60_run : box11104_10_gram0_right.bind (run row11104Orientation.signs 2 0x43658463) = box11104_10_gram60_run0 :=
  box11104_10_gram60_run0_eq

private def box11104_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram60_run0 0 0 3 4 (61668925136250) false).map Grid.toRows)
private def box11104_10_gram60_left : Option (Grid 12) := box11104_10_gram60_leftRows.map Grid.ofRows
private theorem box11104_10_gram60_left_eq : splitChild? row11104Orientation.signs box11104_10_gram60_run0 0 0 3 4 (61668925136250) false = box11104_10_gram60_left := by decide +kernel

private def box11104_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram60_run0 0 0 3 4 (61668925136250) true).map Grid.toRows)
private def box11104_10_gram60_right : Option (Grid 12) := box11104_10_gram60_rightRows.map Grid.ofRows
private theorem box11104_10_gram60_right_eq : splitChild? row11104Orientation.signs box11104_10_gram60_run0 0 0 3 4 (61668925136250) true = box11104_10_gram60_right := by decide +kernel

private def box11104_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram60_left.bind (run row11104Orientation.signs 5 0x32102130326484536543))).map Grid.toRows)
private def box11104_10_gram61_run0 : Option (Grid 12) := box11104_10_gram61_run0Rows.map Grid.ofRows
private theorem box11104_10_gram61_run0_eq : (box11104_10_gram60_left.bind (run row11104Orientation.signs 5 0x32102130326484536543)) = box11104_10_gram61_run0 := by decide +kernel

private theorem box11104_10_gram61_run : box11104_10_gram60_left.bind (run row11104Orientation.signs 5 0x32102130326484536543) = box11104_10_gram61_run0 :=
  box11104_10_gram61_run0_eq

private def box11104_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram61_run0 0 0 3 6 (136999267230297) false).map Grid.toRows)
private def box11104_10_gram61_left : Option (Grid 12) := box11104_10_gram61_leftRows.map Grid.ofRows
private theorem box11104_10_gram61_left_eq : splitChild? row11104Orientation.signs box11104_10_gram61_run0 0 0 3 6 (136999267230297) false = box11104_10_gram61_left := by decide +kernel

private def box11104_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram61_run0 0 0 3 6 (136999267230297) true).map Grid.toRows)
private def box11104_10_gram61_right : Option (Grid 12) := box11104_10_gram61_rightRows.map Grid.ofRows
private theorem box11104_10_gram61_right_eq : splitChild? row11104Orientation.signs box11104_10_gram61_run0 0 0 3 6 (136999267230297) true = box11104_10_gram61_right := by decide +kernel

private def box11104_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram61_left.bind (run row11104Orientation.signs 3 0x756272635163))).map Grid.toRows)
private def box11104_10_gram62_run0 : Option (Grid 12) := box11104_10_gram62_run0Rows.map Grid.ofRows
private theorem box11104_10_gram62_run0_eq : (box11104_10_gram61_left.bind (run row11104Orientation.signs 3 0x756272635163)) = box11104_10_gram62_run0 := by decide +kernel

private theorem box11104_10_gram62_run : box11104_10_gram61_left.bind (run row11104Orientation.signs 3 0x756272635163) = box11104_10_gram62_run0 :=
  box11104_10_gram62_run0_eq

private def box11104_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram62_run0 0 0 3 4 (43037322000250) false).map Grid.toRows)
private def box11104_10_gram62_left : Option (Grid 12) := box11104_10_gram62_leftRows.map Grid.ofRows
private theorem box11104_10_gram62_left_eq : splitChild? row11104Orientation.signs box11104_10_gram62_run0 0 0 3 4 (43037322000250) false = box11104_10_gram62_left := by decide +kernel

private def box11104_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram62_run0 0 0 3 4 (43037322000250) true).map Grid.toRows)
private def box11104_10_gram62_right : Option (Grid 12) := box11104_10_gram62_rightRows.map Grid.ofRows
private theorem box11104_10_gram62_right_eq : splitChild? row11104Orientation.signs box11104_10_gram62_run0 0 0 3 4 (43037322000250) true = box11104_10_gram62_right := by decide +kernel

private def box11104_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram62_left.bind (run row11104Orientation.signs 14 0x32107432213075bab5937263954375613240b3989364326465434031))).map Grid.toRows)
private def box11104_10_gram63_run0 : Option (Grid 12) := box11104_10_gram63_run0Rows.map Grid.ofRows
private theorem box11104_10_gram63_run0_eq : (box11104_10_gram62_left.bind (run row11104Orientation.signs 14 0x32107432213075bab5937263954375613240b3989364326465434031)) = box11104_10_gram63_run0 := by decide +kernel

private theorem box11104_10_gram63_run : box11104_10_gram62_left.bind (run row11104Orientation.signs 14 0x32107432213075bab5937263954375613240b3989364326465434031) = box11104_10_gram63_run0 :=
  box11104_10_gram63_run0_eq

private def box11104_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram63_run0 0 0 3 6 (124635654161988) false).map Grid.toRows)
private def box11104_10_gram63_left : Option (Grid 12) := box11104_10_gram63_leftRows.map Grid.ofRows
private theorem box11104_10_gram63_left_eq : splitChild? row11104Orientation.signs box11104_10_gram63_run0 0 0 3 6 (124635654161988) false = box11104_10_gram63_left := by decide +kernel

private def box11104_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_10_gram63_run0 0 0 3 6 (124635654161988) true).map Grid.toRows)
private def box11104_10_gram63_right : Option (Grid 12) := box11104_10_gram63_rightRows.map Grid.ofRows
private theorem box11104_10_gram63_right_eq : splitChild? row11104Orientation.signs box11104_10_gram63_run0 0 0 3 6 (124635654161988) true = box11104_10_gram63_right := by decide +kernel

private def box11104_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram63_left.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b453864350436052504254ba75b8b573657375638753b4538453504354ba75b853b8b493b483b673b5737563875375baa3b953b8b397a376a6749364b573876375637463726360436031))).map Grid.toRows)
private def box11104_10_gram64_run0 : Option (Grid 12) := box11104_10_gram64_run0Rows.map Grid.ofRows
private theorem box11104_10_gram64_run0_eq : (box11104_10_gram63_left.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b453864350436052504254ba75b8b573657375638753b4538453504354ba75b853b8b493b483b673b5737563875375baa3b953b8b397a376a6749364b573876375637463726360436031)) = box11104_10_gram64_run0 := by decide +kernel

private def box11104_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram64_run0.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b4538643504360525042))).map Grid.toRows)
private def box11104_10_gram64_run32 : Option (Grid 12) := box11104_10_gram64_run32Rows.map Grid.ofRows
private theorem box11104_10_gram64_run32_eq : (box11104_10_gram64_run0.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b4538643504360525042)) = box11104_10_gram64_run32 := by decide +kernel

private def box11104_10_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram64_run32.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a243504353625062))).map Grid.toRows)
private def box11104_10_gram64_run64 : Option (Grid 12) := box11104_10_gram64_run64Rows.map Grid.ofRows
private theorem box11104_10_gram64_run64_eq : (box11104_10_gram64_run32.bind (run row11104Orientation.signs 32 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a243504353625062)) = box11104_10_gram64_run64 := by decide +kernel

private def box11104_10_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram64_run64.bind (run row11104Orientation.signs 3 0x715371b2b1a2))).map Grid.toRows)
private def box11104_10_gram64_run96 : Option (Grid 12) := box11104_10_gram64_run96Rows.map Grid.ofRows
private theorem box11104_10_gram64_run96_eq : (box11104_10_gram64_run64.bind (run row11104Orientation.signs 3 0x715371b2b1a2)) = box11104_10_gram64_run96 := by decide +kernel

private theorem box11104_10_gram64_run : box11104_10_gram63_left.bind (run row11104Orientation.signs 99 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b453864350436052504254ba75b8b573657375638753b4538453504354ba75b853b8b493b483b673b5737563875375baa3b953b8b397a376a6749364b573876375637463726360436031) = box11104_10_gram64_run96 :=
  run_from_eq row11104Orientation.signs 32 67 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b453864350436052504254ba75b8b573657375638753b4538453504354ba75b853b8b493b483b673b5737563875375baa3b953b8b397a376a6749364b573876375637463726360436031 box11104_10_gram64_run0_eq (run_from_eq row11104Orientation.signs 32 35 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b4538643504360525042 box11104_10_gram64_run32_eq (run_from_eq row11104Orientation.signs 32 3 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a243504353625062 box11104_10_gram64_run64_eq (box11104_10_gram64_run96_eq)))

def box11104_10_gram64 : Tree 12 := .close 99 0x715371b2b1a2b17253626532b1325132b27172515170217032605120321053b8b1a6b376b2a5b685a254a154b183b573657375637263816370637153a643a24350435362506260526532a341517021703260321054baa397a154657370634063b45350435162506260522170512054ba75b8b5736573516370638753b453864350436052504254ba75b8b573657375638753b4538453504354ba75b853b8b493b483b673b5737563875375baa3b953b8b397a376a6749364b573876375637463726360436031
private theorem box11104_10_gram64_checked : box11104_10_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box11104_10_gram64_run (by decide +kernel)

private def box11104_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram63_right.bind (run row11104Orientation.signs 15 0xb685869465b3b673b5737563845353b8b398b3979364b573756384636543))).map Grid.toRows)
private def box11104_10_gram65_run0 : Option (Grid 12) := box11104_10_gram65_run0Rows.map Grid.ofRows
private theorem box11104_10_gram65_run0_eq : (box11104_10_gram63_right.bind (run row11104Orientation.signs 15 0xb685869465b3b673b5737563845353b8b398b3979364b573756384636543)) = box11104_10_gram65_run0 := by decide +kernel

private theorem box11104_10_gram65_run : box11104_10_gram63_right.bind (run row11104Orientation.signs 15 0xb685869465b3b673b5737563845353b8b398b3979364b573756384636543) = box11104_10_gram65_run0 :=
  box11104_10_gram65_run0_eq

def box11104_10_gram65 : Tree 12 := .close 15 0xb685869465b3b673b5737563845353b8b398b3979364b573756384636543
private theorem box11104_10_gram65_checked : box11104_10_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram65_run (by decide +kernel)

def box11104_10_gram63 : Tree 12 := .split 14 0x32107432213075bab5937263954375613240b3989364326465434031 3 6 (124635654161988) box11104_10_gram64 box11104_10_gram65
private theorem box11104_10_gram63_checked : box11104_10_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram63_run box11104_10_gram63_left_eq box11104_10_gram63_right_eq box11104_10_gram64_checked box11104_10_gram65_checked

private def box11104_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_10_gram66_run0 : Option (Grid 12) := box11104_10_gram66_run0Rows.map Grid.ofRows
private theorem box11104_10_gram66_run0_eq : (box11104_10_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_10_gram66_run0 := by decide +kernel

private theorem box11104_10_gram66_run : box11104_10_gram62_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_10_gram66_run0 :=
  box11104_10_gram66_run0_eq

def box11104_10_gram66 : Tree 12 := .close 3 0x432032644031
private theorem box11104_10_gram66_checked : box11104_10_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram66_run (by decide +kernel)

def box11104_10_gram62 : Tree 12 := .split 3 0x756272635163 3 4 (43037322000250) box11104_10_gram63 box11104_10_gram66
private theorem box11104_10_gram62_checked : box11104_10_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram62_run box11104_10_gram62_left_eq box11104_10_gram62_right_eq box11104_10_gram63_checked box11104_10_gram66_checked

private def box11104_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram61_right.bind (run row11104Orientation.signs 9 0x63b7b397b386b6858694b584936484636543))).map Grid.toRows)
private def box11104_10_gram67_run0 : Option (Grid 12) := box11104_10_gram67_run0Rows.map Grid.ofRows
private theorem box11104_10_gram67_run0_eq : (box11104_10_gram61_right.bind (run row11104Orientation.signs 9 0x63b7b397b386b6858694b584936484636543)) = box11104_10_gram67_run0 := by decide +kernel

private theorem box11104_10_gram67_run : box11104_10_gram61_right.bind (run row11104Orientation.signs 9 0x63b7b397b386b6858694b584936484636543) = box11104_10_gram67_run0 :=
  box11104_10_gram67_run0_eq

def box11104_10_gram67 : Tree 12 := .close 9 0x63b7b397b386b6858694b584936484636543
private theorem box11104_10_gram67_checked : box11104_10_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram67_run (by decide +kernel)

def box11104_10_gram61 : Tree 12 := .split 5 0x32102130326484536543 3 6 (136999267230297) box11104_10_gram62 box11104_10_gram67
private theorem box11104_10_gram61_checked : box11104_10_gram61.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box11104_10_gram61_run box11104_10_gram61_left_eq box11104_10_gram61_right_eq box11104_10_gram62_checked box11104_10_gram67_checked

private def box11104_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_10_gram60_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_10_gram68_run0 : Option (Grid 12) := box11104_10_gram68_run0Rows.map Grid.ofRows
private theorem box11104_10_gram68_run0_eq : (box11104_10_gram60_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_10_gram68_run0 := by decide +kernel

private theorem box11104_10_gram68_run : box11104_10_gram60_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_10_gram68_run0 :=
  box11104_10_gram68_run0_eq

def box11104_10_gram68 : Tree 12 := .close 3 0x432032644031
private theorem box11104_10_gram68_checked : box11104_10_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box11104_10_gram68_run (by decide +kernel)

def box11104_10_gram60 : Tree 12 := .split 2 0x43658463 3 4 (61668925136250) box11104_10_gram61 box11104_10_gram68
theorem box11104_10_gram60_checked : box11104_10_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_10_gram60_run box11104_10_gram60_left_eq box11104_10_gram60_right_eq box11104_10_gram61_checked box11104_10_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
