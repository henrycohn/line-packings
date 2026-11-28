module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram40_left.bind (run row27679Orientation.signs 2 0x64315431))).map Grid.toRows)
private def box27679_0_gram41_run0 : Option (Grid 12) := box27679_0_gram41_run0Rows.map Grid.ofRows
private theorem box27679_0_gram41_run0_eq : (box27679_0_gram40_left.bind (run row27679Orientation.signs 2 0x64315431)) = box27679_0_gram41_run0 := by decide +kernel

private theorem box27679_0_gram41_run : box27679_0_gram40_left.bind (run row27679Orientation.signs 2 0x64315431) = box27679_0_gram41_run0 :=
  box27679_0_gram41_run0_eq

private def box27679_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_run0 0 0 1 7 (-57815798851501) false).map Grid.toRows)
private def box27679_0_gram41_left : Option (Grid 12) := box27679_0_gram41_leftRows.map Grid.ofRows
private theorem box27679_0_gram41_left_eq : splitChild? row27679Orientation.signs box27679_0_gram41_run0 0 0 1 7 (-57815798851501) false = box27679_0_gram41_left := by decide +kernel

private def box27679_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_run0 0 0 1 7 (-57815798851501) true).map Grid.toRows)
private def box27679_0_gram41_right : Option (Grid 12) := box27679_0_gram41_rightRows.map Grid.ofRows
private theorem box27679_0_gram41_right_eq : splitChild? row27679Orientation.signs box27679_0_gram41_run0 0 0 1 7 (-57815798851501) true = box27679_0_gram41_right := by decide +kernel

private theorem box27679_0_gram42_run : box27679_0_gram41_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram41_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram41_left

private def box27679_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_left 0 0 3 4 (81613625512499) false).map Grid.toRows)
private def box27679_0_gram42_left : Option (Grid 12) := box27679_0_gram42_leftRows.map Grid.ofRows
private theorem box27679_0_gram42_left_eq : splitChild? row27679Orientation.signs box27679_0_gram41_left 0 0 3 4 (81613625512499) false = box27679_0_gram42_left := by decide +kernel

private def box27679_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_left 0 0 3 4 (81613625512499) true).map Grid.toRows)
private def box27679_0_gram42_right : Option (Grid 12) := box27679_0_gram42_rightRows.map Grid.ofRows
private theorem box27679_0_gram42_right_eq : splitChild? row27679Orientation.signs box27679_0_gram41_left 0 0 3 4 (81613625512499) true = box27679_0_gram42_right := by decide +kernel

private def box27679_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram42_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431))).map Grid.toRows)
private def box27679_0_gram43_run0 : Option (Grid 12) := box27679_0_gram43_run0Rows.map Grid.ofRows
private theorem box27679_0_gram43_run0_eq : (box27679_0_gram42_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431)) = box27679_0_gram43_run0 := by decide +kernel

private theorem box27679_0_gram43_run : box27679_0_gram42_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431) = box27679_0_gram43_run0 :=
  box27679_0_gram43_run0_eq

def box27679_0_gram43 : Tree 12 := .close 6 0x319663b4b384b64391436431
private theorem box27679_0_gram43_checked : box27679_0_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram43_run (by decide +kernel)

private def box27679_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram42_right.bind (run row27679Orientation.signs 6 0x9840b394b083914380434031))).map Grid.toRows)
private def box27679_0_gram44_run0 : Option (Grid 12) := box27679_0_gram44_run0Rows.map Grid.ofRows
private theorem box27679_0_gram44_run0_eq : (box27679_0_gram42_right.bind (run row27679Orientation.signs 6 0x9840b394b083914380434031)) = box27679_0_gram44_run0 := by decide +kernel

private theorem box27679_0_gram44_run : box27679_0_gram42_right.bind (run row27679Orientation.signs 6 0x9840b394b083914380434031) = box27679_0_gram44_run0 :=
  box27679_0_gram44_run0_eq

private def box27679_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram44_run0 0 0 1 7 (-79918759240297) false).map Grid.toRows)
private def box27679_0_gram44_left : Option (Grid 12) := box27679_0_gram44_leftRows.map Grid.ofRows
private theorem box27679_0_gram44_left_eq : splitChild? row27679Orientation.signs box27679_0_gram44_run0 0 0 1 7 (-79918759240297) false = box27679_0_gram44_left := by decide +kernel

private def box27679_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram44_run0 0 0 1 7 (-79918759240297) true).map Grid.toRows)
private def box27679_0_gram44_right : Option (Grid 12) := box27679_0_gram44_rightRows.map Grid.ofRows
private theorem box27679_0_gram44_right_eq : splitChild? row27679Orientation.signs box27679_0_gram44_run0 0 0 1 7 (-79918759240297) true = box27679_0_gram44_right := by decide +kernel

private def box27679_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram44_left.bind (run row27679Orientation.signs 2 0x97417541))).map Grid.toRows)
private def box27679_0_gram45_run0 : Option (Grid 12) := box27679_0_gram45_run0Rows.map Grid.ofRows
private theorem box27679_0_gram45_run0_eq : (box27679_0_gram44_left.bind (run row27679Orientation.signs 2 0x97417541)) = box27679_0_gram45_run0 := by decide +kernel

private theorem box27679_0_gram45_run : box27679_0_gram44_left.bind (run row27679Orientation.signs 2 0x97417541) = box27679_0_gram45_run0 :=
  box27679_0_gram45_run0_eq

private def box27679_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram45_run0 0 0 3 4 (102037574434657) false).map Grid.toRows)
private def box27679_0_gram45_left : Option (Grid 12) := box27679_0_gram45_leftRows.map Grid.ofRows
private theorem box27679_0_gram45_left_eq : splitChild? row27679Orientation.signs box27679_0_gram45_run0 0 0 3 4 (102037574434657) false = box27679_0_gram45_left := by decide +kernel

private def box27679_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram45_run0 0 0 3 4 (102037574434657) true).map Grid.toRows)
private def box27679_0_gram45_right : Option (Grid 12) := box27679_0_gram45_rightRows.map Grid.ofRows
private theorem box27679_0_gram45_right_eq : splitChild? row27679Orientation.signs box27679_0_gram45_run0 0 0 3 4 (102037574434657) true = box27679_0_gram45_right := by decide +kernel

private def box27679_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram45_left.bind (run row27679Orientation.signs 20 0xa17575a4a174a4535481a471a3b885a7a897a397a175b394b3848193756398439143754173415431))).map Grid.toRows)
private def box27679_0_gram46_run0 : Option (Grid 12) := box27679_0_gram46_run0Rows.map Grid.ofRows
private theorem box27679_0_gram46_run0_eq : (box27679_0_gram45_left.bind (run row27679Orientation.signs 20 0xa17575a4a174a4535481a471a3b885a7a897a397a175b394b3848193756398439143754173415431)) = box27679_0_gram46_run0 := by decide +kernel

private theorem box27679_0_gram46_run : box27679_0_gram45_left.bind (run row27679Orientation.signs 20 0xa17575a4a174a4535481a471a3b885a7a897a397a175b394b3848193756398439143754173415431) = box27679_0_gram46_run0 :=
  box27679_0_gram46_run0_eq

def box27679_0_gram46 : Tree 12 := .close 20 0xa17575a4a174a4535481a471a3b885a7a897a397a175b394b3848193756398439143754173415431
private theorem box27679_0_gram46_checked : box27679_0_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram46_run (by decide +kernel)

private def box27679_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram45_right.bind (run row27679Orientation.signs 32 0xa185a875a1758174a8547583845385435481a4718471534185a7a17575815481854185ba75baa8b781939843b543b781847154719841b384b184b19381937563984391437341))).map Grid.toRows)
private def box27679_0_gram47_run0 : Option (Grid 12) := box27679_0_gram47_run0Rows.map Grid.ofRows
private theorem box27679_0_gram47_run0_eq : (box27679_0_gram45_right.bind (run row27679Orientation.signs 32 0xa185a875a1758174a8547583845385435481a4718471534185a7a17575815481854185ba75baa8b781939843b543b781847154719841b384b184b19381937563984391437341)) = box27679_0_gram47_run0 := by decide +kernel

private def box27679_0_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram47_run0.bind (run row27679Orientation.signs 3 0xa185a875a175))).map Grid.toRows)
private def box27679_0_gram47_run32 : Option (Grid 12) := box27679_0_gram47_run32Rows.map Grid.ofRows
private theorem box27679_0_gram47_run32_eq : (box27679_0_gram47_run0.bind (run row27679Orientation.signs 3 0xa185a875a175)) = box27679_0_gram47_run32 := by decide +kernel

private theorem box27679_0_gram47_run : box27679_0_gram45_right.bind (run row27679Orientation.signs 35 0xa185a875a1758174a8547583845385435481a4718471534185a7a17575815481854185ba75baa8b781939843b543b781847154719841b384b184b19381937563984391437341) = box27679_0_gram47_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xa185a875a1758174a8547583845385435481a4718471534185a7a17575815481854185ba75baa8b781939843b543b781847154719841b384b184b19381937563984391437341 box27679_0_gram47_run0_eq (box27679_0_gram47_run32_eq)

def box27679_0_gram47 : Tree 12 := .close 35 0xa185a875a1758174a8547583845385435481a4718471534185a7a17575815481854185ba75baa8b781939843b543b781847154719841b384b184b19381937563984391437341
private theorem box27679_0_gram47_checked : box27679_0_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram47_run (by decide +kernel)

def box27679_0_gram45 : Tree 12 := .split 2 0x97417541 3 4 (102037574434657) box27679_0_gram46 box27679_0_gram47
private theorem box27679_0_gram45_checked : box27679_0_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram45_run box27679_0_gram45_left_eq box27679_0_gram45_right_eq box27679_0_gram46_checked box27679_0_gram47_checked

private theorem box27679_0_gram48_run : box27679_0_gram44_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram44_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram44_right

private def box27679_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram44_right 0 0 3 4 (102037574434657) false).map Grid.toRows)
private def box27679_0_gram48_left : Option (Grid 12) := box27679_0_gram48_leftRows.map Grid.ofRows
private theorem box27679_0_gram48_left_eq : splitChild? row27679Orientation.signs box27679_0_gram44_right 0 0 3 4 (102037574434657) false = box27679_0_gram48_left := by decide +kernel

private def box27679_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram44_right 0 0 3 4 (102037574434657) true).map Grid.toRows)
private def box27679_0_gram48_right : Option (Grid 12) := box27679_0_gram48_rightRows.map Grid.ofRows
private theorem box27679_0_gram48_right_eq : splitChild? row27679Orientation.signs box27679_0_gram44_right 0 0 3 4 (102037574434657) true = box27679_0_gram48_right := by decide +kernel

private def box27679_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram48_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b394b194b384b08481939143704154314031))).map Grid.toRows)
private def box27679_0_gram49_run0 : Option (Grid 12) := box27679_0_gram49_run0Rows.map Grid.ofRows
private theorem box27679_0_gram49_run0_eq : (box27679_0_gram48_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b394b194b384b08481939143704154314031)) = box27679_0_gram49_run0 := by decide +kernel

private theorem box27679_0_gram49_run : box27679_0_gram48_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b394b194b384b08481939143704154314031) = box27679_0_gram49_run0 :=
  box27679_0_gram49_run0_eq

def box27679_0_gram49 : Tree 12 := .close 18 0x54838543548185baa8b7b543b781b740b140b394b194b384b08481939143704154314031
private theorem box27679_0_gram49_checked : box27679_0_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram49_run (by decide +kernel)

private def box27679_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram48_right.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b96194819398536453b64375815481a87195717541534185baa187b5435043548185baa8b78653b543b78197418541b384b184b1938193984391434031))).map Grid.toRows)
private def box27679_0_gram50_run0 : Option (Grid 12) := box27679_0_gram50_run0Rows.map Grid.ofRows
private theorem box27679_0_gram50_run0_eq : (box27679_0_gram48_right.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b96194819398536453b64375815481a87195717541534185baa187b5435043548185baa8b78653b543b78197418541b384b184b1938193984391434031)) = box27679_0_gram50_run0 := by decide +kernel

private def box27679_0_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram50_run0.bind (run row27679Orientation.signs 8 0x40636453607276815481608170515341))).map Grid.toRows)
private def box27679_0_gram50_run32 : Option (Grid 12) := box27679_0_gram50_run32Rows.map Grid.ofRows
private theorem box27679_0_gram50_run32_eq : (box27679_0_gram50_run0.bind (run row27679Orientation.signs 8 0x40636453607276815481608170515341)) = box27679_0_gram50_run32 := by decide +kernel

private theorem box27679_0_gram50_run : box27679_0_gram48_right.bind (run row27679Orientation.signs 40 0x4063645360727681548160817051534185ba86b96194819398536453b64375815481a87195717541534185baa187b5435043548185baa8b78653b543b78197418541b384b184b1938193984391434031) = box27679_0_gram50_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x4063645360727681548160817051534185ba86b96194819398536453b64375815481a87195717541534185baa187b5435043548185baa8b78653b543b78197418541b384b184b1938193984391434031 box27679_0_gram50_run0_eq (box27679_0_gram50_run32_eq)

def box27679_0_gram50 : Tree 12 := .close 40 0x4063645360727681548160817051534185ba86b96194819398536453b64375815481a87195717541534185baa187b5435043548185baa8b78653b543b78197418541b384b184b1938193984391434031
private theorem box27679_0_gram50_checked : box27679_0_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram50_run (by decide +kernel)

def box27679_0_gram48 : Tree 12 := .split 0 0x0 3 4 (102037574434657) box27679_0_gram49 box27679_0_gram50
private theorem box27679_0_gram48_checked : box27679_0_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram48_run box27679_0_gram48_left_eq box27679_0_gram48_right_eq box27679_0_gram49_checked box27679_0_gram50_checked

def box27679_0_gram44 : Tree 12 := .split 6 0x9840b394b083914380434031 1 7 (-79918759240297) box27679_0_gram45 box27679_0_gram48
private theorem box27679_0_gram44_checked : box27679_0_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram44_run box27679_0_gram44_left_eq box27679_0_gram44_right_eq box27679_0_gram45_checked box27679_0_gram48_checked

def box27679_0_gram42 : Tree 12 := .split 0 0x0 3 4 (81613625512499) box27679_0_gram43 box27679_0_gram44
private theorem box27679_0_gram42_checked : box27679_0_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram42_run box27679_0_gram42_left_eq box27679_0_gram42_right_eq box27679_0_gram43_checked box27679_0_gram44_checked

private theorem box27679_0_gram51_run : box27679_0_gram41_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram41_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram41_right

private def box27679_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_right 0 0 3 4 (81613625512499) false).map Grid.toRows)
private def box27679_0_gram51_left : Option (Grid 12) := box27679_0_gram51_leftRows.map Grid.ofRows
private theorem box27679_0_gram51_left_eq : splitChild? row27679Orientation.signs box27679_0_gram41_right 0 0 3 4 (81613625512499) false = box27679_0_gram51_left := by decide +kernel

private def box27679_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram41_right 0 0 3 4 (81613625512499) true).map Grid.toRows)
private def box27679_0_gram51_right : Option (Grid 12) := box27679_0_gram51_rightRows.map Grid.ofRows
private theorem box27679_0_gram51_right_eq : splitChild? row27679Orientation.signs box27679_0_gram41_right 0 0 3 4 (81613625512499) true = box27679_0_gram51_right := by decide +kernel

private def box27679_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram51_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431))).map Grid.toRows)
private def box27679_0_gram52_run0 : Option (Grid 12) := box27679_0_gram52_run0Rows.map Grid.ofRows
private theorem box27679_0_gram52_run0_eq : (box27679_0_gram51_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431)) = box27679_0_gram52_run0 := by decide +kernel

private theorem box27679_0_gram52_run : box27679_0_gram51_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431) = box27679_0_gram52_run0 :=
  box27679_0_gram52_run0_eq

def box27679_0_gram52 : Tree 12 := .close 6 0x319663b4b384b64391436431
private theorem box27679_0_gram52_checked : box27679_0_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram52_run (by decide +kernel)

private def box27679_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram51_right.bind (run row27679Orientation.signs 6 0x81939840b394914380434031))).map Grid.toRows)
private def box27679_0_gram53_run0 : Option (Grid 12) := box27679_0_gram53_run0Rows.map Grid.ofRows
private theorem box27679_0_gram53_run0_eq : (box27679_0_gram51_right.bind (run row27679Orientation.signs 6 0x81939840b394914380434031)) = box27679_0_gram53_run0 := by decide +kernel

private theorem box27679_0_gram53_run : box27679_0_gram51_right.bind (run row27679Orientation.signs 6 0x81939840b394914380434031) = box27679_0_gram53_run0 :=
  box27679_0_gram53_run0_eq

private def box27679_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram53_run0 0 0 1 7 (-35712838462706) false).map Grid.toRows)
private def box27679_0_gram53_left : Option (Grid 12) := box27679_0_gram53_leftRows.map Grid.ofRows
private theorem box27679_0_gram53_left_eq : splitChild? row27679Orientation.signs box27679_0_gram53_run0 0 0 1 7 (-35712838462706) false = box27679_0_gram53_left := by decide +kernel

private def box27679_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram53_run0 0 0 1 7 (-35712838462706) true).map Grid.toRows)
private def box27679_0_gram53_right : Option (Grid 12) := box27679_0_gram53_rightRows.map Grid.ofRows
private theorem box27679_0_gram53_right_eq : splitChild? row27679Orientation.signs box27679_0_gram53_run0 0 0 1 7 (-35712838462706) true = box27679_0_gram53_right := by decide +kernel

private theorem box27679_0_gram54_run : box27679_0_gram53_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram53_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram53_left

private def box27679_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram53_left 0 0 3 4 (102037574434657) false).map Grid.toRows)
private def box27679_0_gram54_left : Option (Grid 12) := box27679_0_gram54_leftRows.map Grid.ofRows
private theorem box27679_0_gram54_left_eq : splitChild? row27679Orientation.signs box27679_0_gram53_left 0 0 3 4 (102037574434657) false = box27679_0_gram54_left := by decide +kernel

private def box27679_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram53_left 0 0 3 4 (102037574434657) true).map Grid.toRows)
private def box27679_0_gram54_right : Option (Grid 12) := box27679_0_gram54_rightRows.map Grid.ofRows
private theorem box27679_0_gram54_right_eq : splitChild? row27679Orientation.signs box27679_0_gram53_left 0 0 3 4 (102037574434657) true = box27679_0_gram54_right := by decide +kernel

private def box27679_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram54_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031))).map Grid.toRows)
private def box27679_0_gram55_run0 : Option (Grid 12) := box27679_0_gram55_run0Rows.map Grid.ofRows
private theorem box27679_0_gram55_run0_eq : (box27679_0_gram54_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031)) = box27679_0_gram55_run0 := by decide +kernel

private theorem box27679_0_gram55_run : box27679_0_gram54_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031) = box27679_0_gram55_run0 :=
  box27679_0_gram55_run0_eq

def box27679_0_gram55 : Tree 12 := .close 15 0x76207610607270627681608186b9819361939843b6439143804370414031
private theorem box27679_0_gram55_checked : box27679_0_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram55_run (by decide +kernel)

private def box27679_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram54_right.bind (run row27679Orientation.signs 32 0x7062768170816081805161806140861086b950848054985364536043607276815481854185ba86b9a8b764b381939843b643b5438043b781957184719741b384b184b193819361939843914370414031))).map Grid.toRows)
private def box27679_0_gram56_run0 : Option (Grid 12) := box27679_0_gram56_run0Rows.map Grid.ofRows
private theorem box27679_0_gram56_run0_eq : (box27679_0_gram54_right.bind (run row27679Orientation.signs 32 0x7062768170816081805161806140861086b950848054985364536043607276815481854185ba86b9a8b764b381939843b643b5438043b781957184719741b384b184b193819361939843914370414031)) = box27679_0_gram56_run0 := by decide +kernel

private def box27679_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram56_run0.bind (run row27679Orientation.signs 8 0x70627681708160818051618061408610))).map Grid.toRows)
private def box27679_0_gram56_run32 : Option (Grid 12) := box27679_0_gram56_run32Rows.map Grid.ofRows
private theorem box27679_0_gram56_run32_eq : (box27679_0_gram56_run0.bind (run row27679Orientation.signs 8 0x70627681708160818051618061408610)) = box27679_0_gram56_run32 := by decide +kernel

private theorem box27679_0_gram56_run : box27679_0_gram54_right.bind (run row27679Orientation.signs 40 0x7062768170816081805161806140861086b950848054985364536043607276815481854185ba86b9a8b764b381939843b643b5438043b781957184719741b384b184b193819361939843914370414031) = box27679_0_gram56_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x7062768170816081805161806140861086b950848054985364536043607276815481854185ba86b9a8b764b381939843b643b5438043b781957184719741b384b184b193819361939843914370414031 box27679_0_gram56_run0_eq (box27679_0_gram56_run32_eq)

def box27679_0_gram56 : Tree 12 := .close 40 0x7062768170816081805161806140861086b950848054985364536043607276815481854185ba86b9a8b764b381939843b643b5438043b781957184719741b384b184b193819361939843914370414031
private theorem box27679_0_gram56_checked : box27679_0_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram56_run (by decide +kernel)

def box27679_0_gram54 : Tree 12 := .split 0 0x0 3 4 (102037574434657) box27679_0_gram55 box27679_0_gram56
private theorem box27679_0_gram54_checked : box27679_0_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram54_run box27679_0_gram54_left_eq box27679_0_gram54_right_eq box27679_0_gram55_checked box27679_0_gram56_checked

private def box27679_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram53_right.bind (run row27679Orientation.signs 5 0x80434381843180318174))).map Grid.toRows)
private def box27679_0_gram57_run0 : Option (Grid 12) := box27679_0_gram57_run0Rows.map Grid.ofRows
private theorem box27679_0_gram57_run0_eq : (box27679_0_gram53_right.bind (run row27679Orientation.signs 5 0x80434381843180318174)) = box27679_0_gram57_run0 := by decide +kernel

private theorem box27679_0_gram57_run : box27679_0_gram53_right.bind (run row27679Orientation.signs 5 0x80434381843180318174) = box27679_0_gram57_run0 :=
  box27679_0_gram57_run0_eq

def box27679_0_gram57 : Tree 12 := .close 5 0x80434381843180318174
private theorem box27679_0_gram57_checked : box27679_0_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram57_run (by decide +kernel)

def box27679_0_gram53 : Tree 12 := .split 6 0x81939840b394914380434031 1 7 (-35712838462706) box27679_0_gram54 box27679_0_gram57
private theorem box27679_0_gram53_checked : box27679_0_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram51_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram53_run box27679_0_gram53_left_eq box27679_0_gram53_right_eq box27679_0_gram54_checked box27679_0_gram57_checked

def box27679_0_gram51 : Tree 12 := .split 0 0x0 3 4 (81613625512499) box27679_0_gram52 box27679_0_gram53
private theorem box27679_0_gram51_checked : box27679_0_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram51_run box27679_0_gram51_left_eq box27679_0_gram51_right_eq box27679_0_gram52_checked box27679_0_gram53_checked

def box27679_0_gram41 : Tree 12 := .split 2 0x64315431 1 7 (-57815798851501) box27679_0_gram42 box27679_0_gram51
theorem box27679_0_gram41_checked : box27679_0_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram41_run box27679_0_gram41_left_eq box27679_0_gram41_right_eq box27679_0_gram42_checked box27679_0_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
