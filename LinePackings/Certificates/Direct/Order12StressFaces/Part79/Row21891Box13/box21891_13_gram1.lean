module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

/-! # Gram checks for row 21891 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram0_left.bind (run row21891Orientation.signs 28 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a0424351213054203210))).map Grid.toRows)
private def box21891_13_gram1_run0 : Option (Grid 12) := box21891_13_gram1_run0Rows.map Grid.ofRows
private theorem box21891_13_gram1_run0_eq : (box21891_13_gram0_left.bind (run row21891Orientation.signs 28 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a0424351213054203210)) = box21891_13_gram1_run0 := by decide +kernel

private theorem box21891_13_gram1_run : box21891_13_gram0_left.bind (run row21891Orientation.signs 28 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a0424351213054203210) = box21891_13_gram1_run0 :=
  box21891_13_gram1_run0_eq

private def box21891_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram1_run0 0 0 1 2 (86924766619247) false).map Grid.toRows)
private def box21891_13_gram1_left : Option (Grid 12) := box21891_13_gram1_leftRows.map Grid.ofRows
private theorem box21891_13_gram1_left_eq : splitChild? row21891Orientation.signs box21891_13_gram1_run0 0 0 1 2 (86924766619247) false = box21891_13_gram1_left := by decide +kernel

private def box21891_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram1_run0 0 0 1 2 (86924766619247) true).map Grid.toRows)
private def box21891_13_gram1_right : Option (Grid 12) := box21891_13_gram1_rightRows.map Grid.ofRows
private theorem box21891_13_gram1_right_eq : splitChild? row21891Orientation.signs box21891_13_gram1_run0 0 0 1 2 (86924766619247) true = box21891_13_gram1_right := by decide +kernel

private def box21891_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram1_left.bind (run row21891Orientation.signs 5 0xa240a051215350213210))).map Grid.toRows)
private def box21891_13_gram2_run0 : Option (Grid 12) := box21891_13_gram2_run0Rows.map Grid.ofRows
private theorem box21891_13_gram2_run0_eq : (box21891_13_gram1_left.bind (run row21891Orientation.signs 5 0xa240a051215350213210)) = box21891_13_gram2_run0 := by decide +kernel

private theorem box21891_13_gram2_run : box21891_13_gram1_left.bind (run row21891Orientation.signs 5 0xa240a051215350213210) = box21891_13_gram2_run0 :=
  box21891_13_gram2_run0_eq

private def box21891_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram2_run0 0 0 2 4 (-129520617830766) false).map Grid.toRows)
private def box21891_13_gram2_left : Option (Grid 12) := box21891_13_gram2_leftRows.map Grid.ofRows
private theorem box21891_13_gram2_left_eq : splitChild? row21891Orientation.signs box21891_13_gram2_run0 0 0 2 4 (-129520617830766) false = box21891_13_gram2_left := by decide +kernel

private def box21891_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram2_run0 0 0 2 4 (-129520617830766) true).map Grid.toRows)
private def box21891_13_gram2_right : Option (Grid 12) := box21891_13_gram2_rightRows.map Grid.ofRows
private theorem box21891_13_gram2_right_eq : splitChild? row21891Orientation.signs box21891_13_gram2_run0 0 0 2 4 (-129520617830766) true = box21891_13_gram2_right := by decide +kernel

private def box21891_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram2_left.bind (run row21891Orientation.signs 2 0x51a0a042))).map Grid.toRows)
private def box21891_13_gram3_run0 : Option (Grid 12) := box21891_13_gram3_run0Rows.map Grid.ofRows
private theorem box21891_13_gram3_run0_eq : (box21891_13_gram2_left.bind (run row21891Orientation.signs 2 0x51a0a042)) = box21891_13_gram3_run0 := by decide +kernel

private theorem box21891_13_gram3_run : box21891_13_gram2_left.bind (run row21891Orientation.signs 2 0x51a0a042) = box21891_13_gram3_run0 :=
  box21891_13_gram3_run0_eq

def box21891_13_gram3 : Tree 12 := .close 2 0x51a0a042
private theorem box21891_13_gram3_checked : box21891_13_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram3_run (by decide +kernel)

private def box21891_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram2_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_13_gram4_run0 : Option (Grid 12) := box21891_13_gram4_run0Rows.map Grid.ofRows
private theorem box21891_13_gram4_run0_eq : (box21891_13_gram2_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_13_gram4_run0 := by decide +kernel

private theorem box21891_13_gram4_run : box21891_13_gram2_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_13_gram4_run0 :=
  box21891_13_gram4_run0_eq

private def box21891_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram4_run0 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21891_13_gram4_left : Option (Grid 12) := box21891_13_gram4_leftRows.map Grid.ofRows
private theorem box21891_13_gram4_left_eq : splitChild? row21891Orientation.signs box21891_13_gram4_run0 0 0 1 2 (71708405539838) false = box21891_13_gram4_left := by decide +kernel

private def box21891_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram4_run0 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21891_13_gram4_right : Option (Grid 12) := box21891_13_gram4_rightRows.map Grid.ofRows
private theorem box21891_13_gram4_right_eq : splitChild? row21891Orientation.signs box21891_13_gram4_run0 0 0 1 2 (71708405539838) true = box21891_13_gram4_right := by decide +kernel

private def box21891_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram4_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_13_gram5_run0 : Option (Grid 12) := box21891_13_gram5_run0Rows.map Grid.ofRows
private theorem box21891_13_gram5_run0_eq : (box21891_13_gram4_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_13_gram5_run0 := by decide +kernel

private theorem box21891_13_gram5_run : box21891_13_gram4_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_13_gram5_run0 :=
  box21891_13_gram5_run0_eq

def box21891_13_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21891_13_gram5_checked : box21891_13_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram5_run (by decide +kernel)

private def box21891_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram4_right.bind (run row21891Orientation.signs 32 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021b6a9b2a671a4a960b6a9a674a2536072a732a3217021a96071a4a6747064a253a732a051a321a25365726072a342a14275327032a32173215321432170213210))).map Grid.toRows)
private def box21891_13_gram6_run0 : Option (Grid 12) := box21891_13_gram6_run0Rows.map Grid.ofRows
private theorem box21891_13_gram6_run0_eq : (box21891_13_gram4_right.bind (run row21891Orientation.signs 32 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021b6a9b2a671a4a960b6a9a674a2536072a732a3217021a96071a4a6747064a253a732a051a321a25365726072a342a14275327032a32173215321432170213210)) = box21891_13_gram6_run0 := by decide +kernel

private def box21891_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram6_run0.bind (run row21891Orientation.signs 32 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021))).map Grid.toRows)
private def box21891_13_gram6_run32 : Option (Grid 12) := box21891_13_gram6_run32Rows.map Grid.ofRows
private theorem box21891_13_gram6_run32_eq : (box21891_13_gram6_run0.bind (run row21891Orientation.signs 32 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021)) = box21891_13_gram6_run32 := by decide +kernel

private def box21891_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram6_run32.bind (run row21891Orientation.signs 31 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072))).map Grid.toRows)
private def box21891_13_gram6_run64 : Option (Grid 12) := box21891_13_gram6_run64Rows.map Grid.ofRows
private theorem box21891_13_gram6_run64_eq : (box21891_13_gram6_run32.bind (run row21891Orientation.signs 31 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072)) = box21891_13_gram6_run64 := by decide +kernel

private theorem box21891_13_gram6_run : box21891_13_gram4_right.bind (run row21891Orientation.signs 95 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021b6a9b2a671a4a960b6a9a674a2536072a732a3217021a96071a4a6747064a253a732a051a321a25365726072a342a14275327032a32173215321432170213210) = box21891_13_gram6_run64 :=
  run_from_eq row21891Orientation.signs 32 63 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021b6a9b2a671a4a960b6a9a674a2536072a732a3217021a96071a4a6747064a253a732a051a321a25365726072a342a14275327032a32173215321432170213210 box21891_13_gram6_run0_eq (run_from_eq row21891Orientation.signs 32 31 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021 box21891_13_gram6_run32_eq (box21891_13_gram6_run64_eq))

def box21891_13_gram6 : Tree 12 := .close 95 0x61306320612063b960b8b6a8b3a8a8b6b0a6867585a3b3a26072b690a86086ba85baa8b6b5a6b0a6b586b086a8217021b69086bab0a6b08671a4a6746072a732853286717021b69086bab2a6b0a6b083a25365a2b3a28271a821a321b690b2a6b0a671a4a674b083a253b3a261a2867261726072a73280328271a3217021b6a9b2a671a4a960b6a9a674a2536072a732a3217021a96071a4a6747064a253a732a051a321a25365726072a342a14275327032a32173215321432170213210
private theorem box21891_13_gram6_checked : box21891_13_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram6_run (by decide +kernel)

def box21891_13_gram4 : Tree 12 := .split 1 0x7642 1 2 (71708405539838) box21891_13_gram5 box21891_13_gram6
private theorem box21891_13_gram4_checked : box21891_13_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram4_run box21891_13_gram4_left_eq box21891_13_gram4_right_eq box21891_13_gram5_checked box21891_13_gram6_checked

def box21891_13_gram2 : Tree 12 := .split 5 0xa240a051215350213210 2 4 (-129520617830766) box21891_13_gram3 box21891_13_gram4
private theorem box21891_13_gram2_checked : box21891_13_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram2_run box21891_13_gram2_left_eq box21891_13_gram2_right_eq box21891_13_gram3_checked box21891_13_gram4_checked

private def box21891_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a73281328032703253718271a051a341823142314031a321732143215021a96021303210a253437260727642a342a142813271327032827182314231a321432121303210))).map Grid.toRows)
private def box21891_13_gram7_run0 : Option (Grid 12) := box21891_13_gram7_run0Rows.map Grid.ofRows
private theorem box21891_13_gram7_run0_eq : (box21891_13_gram1_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a73281328032703253718271a051a341823142314031a321732143215021a96021303210a253437260727642a342a142813271327032827182314231a321432121303210)) = box21891_13_gram7_run0 := by decide +kernel

private def box21891_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram7_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a7328132))).map Grid.toRows)
private def box21891_13_gram7_run32 : Option (Grid 12) := box21891_13_gram7_run32Rows.map Grid.ofRows
private theorem box21891_13_gram7_run32_eq : (box21891_13_gram7_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a7328132)) = box21891_13_gram7_run32 := by decide +kernel

private def box21891_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram7_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a26372437260727642))).map Grid.toRows)
private def box21891_13_gram7_run64 : Option (Grid 12) := box21891_13_gram7_run64Rows.map Grid.ofRows
private theorem box21891_13_gram7_run64_eq : (box21891_13_gram7_run32.bind (run row21891Orientation.signs 32 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a26372437260727642)) = box21891_13_gram7_run64 := by decide +kernel

private def box21891_13_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram7_run64.bind (run row21891Orientation.signs 6 0xb0a6b086a674869363726072))).map Grid.toRows)
private def box21891_13_gram7_run96 : Option (Grid 12) := box21891_13_gram7_run96Rows.map Grid.ofRows
private theorem box21891_13_gram7_run96_eq : (box21891_13_gram7_run64.bind (run row21891Orientation.signs 6 0xb0a6b086a674869363726072)) = box21891_13_gram7_run96 := by decide +kernel

private theorem box21891_13_gram7_run : box21891_13_gram1_right.bind (run row21891Orientation.signs 102 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a73281328032703253718271a051a341823142314031a321732143215021a96021303210a253437260727642a342a142813271327032827182314231a321432121303210) = box21891_13_gram7_run96 :=
  run_from_eq row21891Orientation.signs 32 70 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a73281328032703253718271a051a341823142314031a321732143215021a96021303210a253437260727642a342a142813271327032827182314231a321432121303210 box21891_13_gram7_run0_eq (run_from_eq row21891Orientation.signs 32 38 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a7328132 box21891_13_gram7_run32_eq (run_from_eq row21891Orientation.signs 32 6 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a26372437260727642 box21891_13_gram7_run64_eq (box21891_13_gram7_run96_eq)))

def box21891_13_gram7 : Tree 12 := .close 102 0xb0a6b086a6748693637260727642a732987186719761a051a3414231972173215021b69021309210321098bab0a671a470a4a674617470648693b0839163a253b3a261a263724372607276426142a832a732813253718271a051a34142314031a821732143215021a96021303210b6a9b2a671a470a4a67497647064a253437260727642a0427042a73281328032703253718271a051a341823142314031a321732143215021a96021303210a253437260727642a342a142813271327032827182314231a321432121303210
private theorem box21891_13_gram7_checked : box21891_13_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram7_run (by decide +kernel)

def box21891_13_gram1 : Tree 12 := .split 28 0xa240213032102153a142a051213032102153a14221303210215321303210b6a92153a341a960213032102153a142a0424351213054203210 1 2 (86924766619247) box21891_13_gram2 box21891_13_gram7
theorem box21891_13_gram1_checked : box21891_13_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram1_run box21891_13_gram1_left_eq box21891_13_gram1_right_eq box21891_13_gram2_checked box21891_13_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
