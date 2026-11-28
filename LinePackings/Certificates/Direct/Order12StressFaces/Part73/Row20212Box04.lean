module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box20212_4_start : Option (Grid 12) := box20212_4_startRows.map Grid.ofRows
private theorem box20212_4_start_eq : (some (angleStart row20212Pattern row20212Cuts (205635062673177, 206004498580110))) = box20212_4_start := by decide +kernel

private def box20212_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_start.bind (run row20212Orientation.signs 20 0x40514321502192533240213042534321324021303210432121303210b6959385ba71214021303210))).map Grid.toRows)
private def box20212_4_gram0_run0 : Option (Grid 12) := box20212_4_gram0_run0Rows.map Grid.ofRows
private theorem box20212_4_gram0_run0_eq : (box20212_4_start.bind (run row20212Orientation.signs 20 0x40514321502192533240213042534321324021303210432121303210b6959385ba71214021303210)) = box20212_4_gram0_run0 := by decide +kernel

private theorem box20212_4_gram0_run : box20212_4_start.bind (run row20212Orientation.signs 20 0x40514321502192533240213042534321324021303210432121303210b6959385ba71214021303210) = box20212_4_gram0_run0 :=
  box20212_4_gram0_run0_eq

private def box20212_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_4_gram0_run0 0 0 5 6 (78398011756293) false).map Grid.toRows)
private def box20212_4_gram0_left : Option (Grid 12) := box20212_4_gram0_leftRows.map Grid.ofRows
private theorem box20212_4_gram0_left_eq : splitChild? row20212Orientation.signs box20212_4_gram0_run0 0 0 5 6 (78398011756293) false = box20212_4_gram0_left := by decide +kernel

private def box20212_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_4_gram0_run0 0 0 5 6 (78398011756293) true).map Grid.toRows)
private def box20212_4_gram0_right : Option (Grid 12) := box20212_4_gram0_rightRows.map Grid.ofRows
private theorem box20212_4_gram0_right_eq : splitChild? row20212Orientation.signs box20212_4_gram0_run0 0 0 5 6 (78398011756293) true = box20212_4_gram0_right := by decide +kernel

private def box20212_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram0_left.bind (run row20212Orientation.signs 32 0x9241214063209143605293429341b4214321502132402130425340514321502132402140213040514321502132402140213040514321502132402130425340514321502132402140213092658453425340514321502132402130))).map Grid.toRows)
private def box20212_4_gram1_run0 : Option (Grid 12) := box20212_4_gram1_run0Rows.map Grid.ofRows
private theorem box20212_4_gram1_run0_eq : (box20212_4_gram0_left.bind (run row20212Orientation.signs 32 0x9241214063209143605293429341b4214321502132402130425340514321502132402140213040514321502132402140213040514321502132402130425340514321502132402140213092658453425340514321502132402130)) = box20212_4_gram1_run0 := by decide +kernel

private def box20212_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram1_run0.bind (run row20212Orientation.signs 13 0x9241214063209143605293429341b42143215021324021304253))).map Grid.toRows)
private def box20212_4_gram1_run32 : Option (Grid 12) := box20212_4_gram1_run32Rows.map Grid.ofRows
private theorem box20212_4_gram1_run32_eq : (box20212_4_gram1_run0.bind (run row20212Orientation.signs 13 0x9241214063209143605293429341b42143215021324021304253)) = box20212_4_gram1_run32 := by decide +kernel

private theorem box20212_4_gram1_run : box20212_4_gram0_left.bind (run row20212Orientation.signs 45 0x9241214063209143605293429341b4214321502132402130425340514321502132402140213040514321502132402140213040514321502132402130425340514321502132402140213092658453425340514321502132402130) = box20212_4_gram1_run32 :=
  run_from_eq row20212Orientation.signs 32 13 0x9241214063209143605293429341b4214321502132402130425340514321502132402140213040514321502132402140213040514321502132402130425340514321502132402140213092658453425340514321502132402130 box20212_4_gram1_run0_eq (box20212_4_gram1_run32_eq)

private def box20212_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_4_gram1_run32 0 0 5 6 (48690782996989) false).map Grid.toRows)
private def box20212_4_gram1_left : Option (Grid 12) := box20212_4_gram1_leftRows.map Grid.ofRows
private theorem box20212_4_gram1_left_eq : splitChild? row20212Orientation.signs box20212_4_gram1_run32 0 0 5 6 (48690782996989) false = box20212_4_gram1_left := by decide +kernel

private def box20212_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_4_gram1_run32 0 0 5 6 (48690782996989) true).map Grid.toRows)
private def box20212_4_gram1_right : Option (Grid 12) := box20212_4_gram1_rightRows.map Grid.ofRows
private theorem box20212_4_gram1_right_eq : splitChild? row20212Orientation.signs box20212_4_gram1_run32 0 0 5 6 (48690782996989) true = box20212_4_gram1_right := by decide +kernel

private def box20212_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram1_left.bind (run row20212Orientation.signs 32 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b56194756372638043906291429042643276a17561605192416321849091656194906264326032639563a7a3429042a296a942a2b1b2a19241a2969143a942934292419143934292656152))).map Grid.toRows)
private def box20212_4_gram2_run0 : Option (Grid 12) := box20212_4_gram2_run0Rows.map Grid.ofRows
private theorem box20212_4_gram2_run0_eq : (box20212_4_gram1_left.bind (run row20212Orientation.signs 32 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b56194756372638043906291429042643276a17561605192416321849091656194906264326032639563a7a3429042a296a942a2b1b2a19241a2969143a942934292419143934292656152)) = box20212_4_gram2_run0 := by decide +kernel

private def box20212_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram2_run0.bind (run row20212Orientation.signs 32 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b561947563726380439062))).map Grid.toRows)
private def box20212_4_gram2_run32 : Option (Grid 12) := box20212_4_gram2_run32Rows.map Grid.ofRows
private theorem box20212_4_gram2_run32_eq : (box20212_4_gram2_run0.bind (run row20212Orientation.signs 32 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b561947563726380439062)) = box20212_4_gram2_run32 := by decide +kernel

private def box20212_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram2_run32.bind (run row20212Orientation.signs 27 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a1))).map Grid.toRows)
private def box20212_4_gram2_run64 : Option (Grid 12) := box20212_4_gram2_run64Rows.map Grid.ofRows
private theorem box20212_4_gram2_run64_eq : (box20212_4_gram2_run32.bind (run row20212Orientation.signs 27 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a1)) = box20212_4_gram2_run64 := by decide +kernel

private theorem box20212_4_gram2_run : box20212_4_gram1_left.bind (run row20212Orientation.signs 91 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b56194756372638043906291429042643276a17561605192416321849091656194906264326032639563a7a3429042a296a942a2b1b2a19241a2969143a942934292419143934292656152) = box20212_4_gram2_run64 :=
  run_from_eq row20212Orientation.signs 32 59 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b56194756372638043906291429042643276a17561605192416321849091656194906264326032639563a7a3429042a296a942a2b1b2a19241a2969143a942934292419143934292656152 box20212_4_gram2_run0_eq (run_from_eq row20212Orientation.signs 32 27 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b561947563726380439062 box20212_4_gram2_run32_eq (box20212_4_gram2_run64_eq))

def box20212_4_gram2 : Tree 12 := .close 91 0x71a6a17676b5b69561947563716361526532643276a16321b98063b775b6b695619480439062b3526152b05265326432713272b1b6a176a1605163218490b9806194b2737263804363729062b352b05290426432713272b176a1b2a1a26172616051b94192416321849072b56194756372638043906291429042643276a17561605192416321849091656194906264326032639563a7a3429042a296a942a2b1b2a19241a2969143a942934292419143934292656152
private theorem box20212_4_gram2_checked : box20212_4_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box20212_4_gram2_run (by decide +kernel)

private def box20212_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562))).map Grid.toRows)
private def box20212_4_gram3_run0 : Option (Grid 12) := box20212_4_gram3_run0Rows.map Grid.ofRows
private theorem box20212_4_gram3_run0_eq : (box20212_4_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562)) = box20212_4_gram3_run0 := by decide +kernel

private theorem box20212_4_gram3_run : box20212_4_gram1_right.bind (run row20212Orientation.signs 3 0x926592549562) = box20212_4_gram3_run0 :=
  box20212_4_gram3_run0_eq

def box20212_4_gram3 : Tree 12 := .close 3 0x926592549562
private theorem box20212_4_gram3_checked : box20212_4_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_4_gram3_run (by decide +kernel)

def box20212_4_gram1 : Tree 12 := .split 45 0x9241214063209143605293429341b4214321502132402130425340514321502132402140213040514321502132402140213040514321502132402130425340514321502132402140213092658453425340514321502132402130 5 6 (48690782996989) box20212_4_gram2 box20212_4_gram3
private theorem box20212_4_gram1_checked : box20212_4_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_4_gram1_run box20212_4_gram1_left_eq box20212_4_gram1_right_eq box20212_4_gram2_checked box20212_4_gram3_checked

private def box20212_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_4_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_4_gram4_run0 : Option (Grid 12) := box20212_4_gram4_run0Rows.map Grid.ofRows
private theorem box20212_4_gram4_run0_eq : (box20212_4_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_4_gram4_run0 := by decide +kernel

private theorem box20212_4_gram4_run : box20212_4_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_4_gram4_run0 :=
  box20212_4_gram4_run0_eq

def box20212_4_gram4 : Tree 12 := .close 1 0x9562
private theorem box20212_4_gram4_checked : box20212_4_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_4_gram4_run (by decide +kernel)

def box20212_4_gram0 : Tree 12 := .split 20 0x40514321502192533240213042534321324021303210432121303210b6959385ba71214021303210 5 6 (78398011756293) box20212_4_gram1 box20212_4_gram4
private theorem box20212_4_gram0_checked : box20212_4_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_4_start = true :=
  Tree.checkToFrom_split_eq box20212_4_gram0_run box20212_4_gram0_left_eq box20212_4_gram0_right_eq box20212_4_gram1_checked box20212_4_gram4_checked

def box20212_4 : CoherenceTree 12 := .box box20212_4_gram0

theorem box20212_4_checked : box20212_4.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box20212_4_gram0)
    box20212_4_start_eq box20212_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
