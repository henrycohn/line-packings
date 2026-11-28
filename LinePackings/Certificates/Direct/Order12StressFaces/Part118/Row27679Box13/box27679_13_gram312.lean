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
private def box27679_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram294_right.bind (run row27679Orientation.signs 3 0x819398439143))).map Grid.toRows)
private def box27679_13_gram312_run0 : Option (Grid 12) := box27679_13_gram312_run0Rows.map Grid.ofRows
private theorem box27679_13_gram312_run0_eq : (box27679_13_gram294_right.bind (run row27679Orientation.signs 3 0x819398439143)) = box27679_13_gram312_run0 := by decide +kernel

private theorem box27679_13_gram312_run : box27679_13_gram294_right.bind (run row27679Orientation.signs 3 0x819398439143) = box27679_13_gram312_run0 :=
  box27679_13_gram312_run0_eq

private def box27679_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram312_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
private def box27679_13_gram312_left : Option (Grid 12) := box27679_13_gram312_leftRows.map Grid.ofRows
private theorem box27679_13_gram312_left_eq : splitChild? row27679Orientation.signs box27679_13_gram312_run0 0 0 1 7 (-71028374999432) false = box27679_13_gram312_left := by decide +kernel

private def box27679_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram312_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
private def box27679_13_gram312_right : Option (Grid 12) := box27679_13_gram312_rightRows.map Grid.ofRows
private theorem box27679_13_gram312_right_eq : splitChild? row27679Orientation.signs box27679_13_gram312_run0 0 0 1 7 (-71028374999432) true = box27679_13_gram312_right := by decide +kernel

private def box27679_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram312_left.bind (run row27679Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27679_13_gram313_run0 : Option (Grid 12) := box27679_13_gram313_run0Rows.map Grid.ofRows
private theorem box27679_13_gram313_run0_eq : (box27679_13_gram312_left.bind (run row27679Orientation.signs 1 0x7031)) = box27679_13_gram313_run0 := by decide +kernel

private theorem box27679_13_gram313_run : box27679_13_gram312_left.bind (run row27679Orientation.signs 1 0x7031) = box27679_13_gram313_run0 :=
  box27679_13_gram313_run0_eq

private def box27679_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram313_run0 0 0 3 4 (159953672980457) false).map Grid.toRows)
private def box27679_13_gram313_left : Option (Grid 12) := box27679_13_gram313_leftRows.map Grid.ofRows
private theorem box27679_13_gram313_left_eq : splitChild? row27679Orientation.signs box27679_13_gram313_run0 0 0 3 4 (159953672980457) false = box27679_13_gram313_left := by decide +kernel

private def box27679_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram313_run0 0 0 3 4 (159953672980457) true).map Grid.toRows)
private def box27679_13_gram313_right : Option (Grid 12) := box27679_13_gram313_rightRows.map Grid.ofRows
private theorem box27679_13_gram313_right_eq : splitChild? row27679Orientation.signs box27679_13_gram313_run0 0 0 3 4 (159953672980457) true = box27679_13_gram313_right := by decide +kernel

private def box27679_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram313_left.bind (run row27679Orientation.signs 21 0x75a3a3415341a4715471a187a490a897a397a097974198313270a0878193984391439043734170414031))).map Grid.toRows)
private def box27679_13_gram314_run0 : Option (Grid 12) := box27679_13_gram314_run0Rows.map Grid.ofRows
private theorem box27679_13_gram314_run0_eq : (box27679_13_gram313_left.bind (run row27679Orientation.signs 21 0x75a3a3415341a4715471a187a490a897a397a097974198313270a0878193984391439043734170414031)) = box27679_13_gram314_run0 := by decide +kernel

private theorem box27679_13_gram314_run : box27679_13_gram313_left.bind (run row27679Orientation.signs 21 0x75a3a3415341a4715471a187a490a897a397a097974198313270a0878193984391439043734170414031) = box27679_13_gram314_run0 :=
  box27679_13_gram314_run0_eq

private def box27679_13_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram314_run0 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27679_13_gram314_left : Option (Grid 12) := box27679_13_gram314_leftRows.map Grid.ofRows
private theorem box27679_13_gram314_left_eq : splitChild? row27679Orientation.signs box27679_13_gram314_run0 0 0 1 7 (-75362983289142) false = box27679_13_gram314_left := by decide +kernel

private def box27679_13_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram314_run0 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27679_13_gram314_right : Option (Grid 12) := box27679_13_gram314_rightRows.map Grid.ofRows
private theorem box27679_13_gram314_right_eq : splitChild? row27679Orientation.signs box27679_13_gram314_run0 0 0 1 7 (-75362983289142) true = box27679_13_gram314_right := by decide +kernel

private def box27679_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram314_left.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387a1875296a16575a3a6737632a87195715471a371927032706197a387a16575a3a673756352637632534170313270a897a3976197a38776325471974173417041))).map Grid.toRows)
private def box27679_13_gram315_run0 : Option (Grid 12) := box27679_13_gram315_run0Rows.map Grid.ofRows
private theorem box27679_13_gram315_run0_eq : (box27679_13_gram314_left.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387a1875296a16575a3a6737632a87195715471a371927032706197a387a16575a3a673756352637632534170313270a897a3976197a38776325471974173417041)) = box27679_13_gram315_run0 := by decide +kernel

private def box27679_13_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_run0.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387))).map Grid.toRows)
private def box27679_13_gram315_run32 : Option (Grid 12) := box27679_13_gram315_run32Rows.map Grid.ofRows
private theorem box27679_13_gram315_run32_eq : (box27679_13_gram315_run0.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387)) = box27679_13_gram315_run32 := by decide +kernel

private def box27679_13_gram315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_run32.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341))).map Grid.toRows)
private def box27679_13_gram315_run64 : Option (Grid 12) := box27679_13_gram315_run64Rows.map Grid.ofRows
private theorem box27679_13_gram315_run64_eq : (box27679_13_gram315_run32.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341)) = box27679_13_gram315_run64 := by decide +kernel

private def box27679_13_gram315_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_run64.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296))).map Grid.toRows)
private def box27679_13_gram315_run96 : Option (Grid 12) := box27679_13_gram315_run96Rows.map Grid.ofRows
private theorem box27679_13_gram315_run96_eq : (box27679_13_gram315_run64.bind (run row27679Orientation.signs 32 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296)) = box27679_13_gram315_run96 := by decide +kernel

private def box27679_13_gram315_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_run96.bind (run row27679Orientation.signs 10 0x619761a5a67575a3765376327532a37153413270))).map Grid.toRows)
private def box27679_13_gram315_run128 : Option (Grid 12) := box27679_13_gram315_run128Rows.map Grid.ofRows
private theorem box27679_13_gram315_run128_eq : (box27679_13_gram315_run96.bind (run row27679Orientation.signs 10 0x619761a5a67575a3765376327532a37153413270)) = box27679_13_gram315_run128 := by decide +kernel

private theorem box27679_13_gram315_run : box27679_13_gram314_left.bind (run row27679Orientation.signs 138 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387a1875296a16575a3a6737632a87195715471a371927032706197a387a16575a3a673756352637632534170313270a897a3976197a38776325471974173417041) = box27679_13_gram315_run128 :=
  run_from_eq row27679Orientation.signs 32 106 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387a1875296a16575a3a6737632a87195715471a371927032706197a387a16575a3a673756352637632534170313270a897a3976197a38776325471974173417041 box27679_13_gram315_run0_eq (run_from_eq row27679Orientation.signs 32 74 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387 box27679_13_gram315_run32_eq (run_from_eq row27679Orientation.signs 32 42 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341 box27679_13_gram315_run64_eq (run_from_eq row27679Orientation.signs 32 10 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296 box27679_13_gram315_run96_eq (box27679_13_gram315_run128_eq))))

private def box27679_13_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram315_run128 0 0 3 4 (157576761745351) false).map Grid.toRows)
private def box27679_13_gram315_left : Option (Grid 12) := box27679_13_gram315_leftRows.map Grid.ofRows
private theorem box27679_13_gram315_left_eq : splitChild? row27679Orientation.signs box27679_13_gram315_run128 0 0 3 4 (157576761745351) false = box27679_13_gram315_left := by decide +kernel

private def box27679_13_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram315_run128 0 0 3 4 (157576761745351) true).map Grid.toRows)
private def box27679_13_gram315_right : Option (Grid 12) := box27679_13_gram315_rightRows.map Grid.ofRows
private theorem box27679_13_gram315_right_eq : splitChild? row27679Orientation.signs box27679_13_gram315_run128 0 0 3 4 (157576761745351) true = box27679_13_gram315_right := by decide +kernel

private def box27679_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_left.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031))).map Grid.toRows)
private def box27679_13_gram316_run0 : Option (Grid 12) := box27679_13_gram316_run0Rows.map Grid.ofRows
private theorem box27679_13_gram316_run0_eq : (box27679_13_gram315_left.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031)) = box27679_13_gram316_run0 := by decide +kernel

private theorem box27679_13_gram316_run : box27679_13_gram315_left.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031) = box27679_13_gram316_run0 :=
  box27679_13_gram316_run0_eq

def box27679_13_gram316 : Tree 12 := .close 7 0x1063637260727691976170414031
private theorem box27679_13_gram316_checked : box27679_13_gram316.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram315_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram316_run (by decide +kernel)

private def box27679_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram315_right.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031))).map Grid.toRows)
private def box27679_13_gram317_run0 : Option (Grid 12) := box27679_13_gram317_run0Rows.map Grid.ofRows
private theorem box27679_13_gram317_run0_eq : (box27679_13_gram315_right.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031)) = box27679_13_gram317_run0 := by decide +kernel

private theorem box27679_13_gram317_run : box27679_13_gram315_right.bind (run row27679Orientation.signs 7 0x1063637260727691976170414031) = box27679_13_gram317_run0 :=
  box27679_13_gram317_run0_eq

def box27679_13_gram317 : Tree 12 := .close 7 0x1063637260727691976170414031
private theorem box27679_13_gram317_checked : box27679_13_gram317.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram315_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram317_run (by decide +kernel)

def box27679_13_gram315 : Tree 12 := .split 138 0x619761a5a67575a3765376327532a37153413270a3b85296a17575a352737532a87195715471a37170515341504192703270a3b881a75296a17575a37532a87195715471a37170515341504192703270a3b85296a17575a352737532a87195715471a3717051534150415296a17575a35273753295715471a37153415296a16575a3a6735273753295715471a371637153715341529661a5a16575a3a673753295715471a3716371537153417596529661a5a16575a3a673527395715471a3715341a16575a3a67375325471a37153416197a387a1875296a16575a3a6737632a87195715471a371927032706197a387a16575a3a673756352637632534170313270a897a3976197a38776325471974173417041 3 4 (157576761745351) box27679_13_gram316 box27679_13_gram317
private theorem box27679_13_gram315_checked : box27679_13_gram315.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram314_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram315_run box27679_13_gram315_left_eq box27679_13_gram315_right_eq box27679_13_gram316_checked box27679_13_gram317_checked

private def box27679_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram314_right.bind (run row27679Orientation.signs 32 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5a165a6735273756376325471a371927032706197a387a187a087a16575a3a67375637632a871534170313270a897a3976197a387a17476325471974173417041))).map Grid.toRows)
private def box27679_13_gram318_run0 : Option (Grid 12) := box27679_13_gram318_run0Rows.map Grid.ofRows
private theorem box27679_13_gram318_run0_eq : (box27679_13_gram314_right.bind (run row27679Orientation.signs 32 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5a165a6735273756376325471a371927032706197a387a187a087a16575a3a67375637632a871534170313270a897a3976197a387a17476325471974173417041)) = box27679_13_gram318_run0 := by decide +kernel

private def box27679_13_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram318_run0.bind (run row27679Orientation.signs 32 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5))).map Grid.toRows)
private def box27679_13_gram318_run32 : Option (Grid 12) := box27679_13_gram318_run32Rows.map Grid.ofRows
private theorem box27679_13_gram318_run32_eq : (box27679_13_gram318_run0.bind (run row27679Orientation.signs 32 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5)) = box27679_13_gram318_run32 := by decide +kernel

private def box27679_13_gram318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram318_run32.bind (run row27679Orientation.signs 31 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a6735273))).map Grid.toRows)
private def box27679_13_gram318_run64 : Option (Grid 12) := box27679_13_gram318_run64Rows.map Grid.ofRows
private theorem box27679_13_gram318_run64_eq : (box27679_13_gram318_run32.bind (run row27679Orientation.signs 31 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a6735273)) = box27679_13_gram318_run64 := by decide +kernel

private theorem box27679_13_gram318_run : box27679_13_gram314_right.bind (run row27679Orientation.signs 95 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5a165a6735273756376325471a371927032706197a387a187a087a16575a3a67375637632a871534170313270a897a3976197a387a17476325471974173417041) = box27679_13_gram318_run64 :=
  run_from_eq row27679Orientation.signs 32 63 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5a165a6735273756376325471a371927032706197a387a187a087a16575a3a67375637632a871534170313270a897a3976197a387a17476325471974173417041 box27679_13_gram318_run0_eq (run_from_eq row27679Orientation.signs 32 31 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5 box27679_13_gram318_run32_eq (box27679_13_gram318_run64_eq))

def box27679_13_gram318 : Tree 12 := .close 95 0x509660727691957161a5609475a3a6737653a3716371534150416431a3b861a5a17575a3a6737532a8715471a3715341a3b861975296a16575a3a673527376537532a87195715471a37163715341529661a5a16575a3a67395715471a37163715341a3b861a5a16575a3a6737563a8715471a3716371534192a0619761a5a165a6735273756376325471a371927032706197a387a187a087a16575a3a67375637632a871534170313270a897a3976197a387a17476325471974173417041
private theorem box27679_13_gram318_checked : box27679_13_gram318.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram314_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram318_run (by decide +kernel)

def box27679_13_gram314 : Tree 12 := .split 21 0x75a3a3415341a4715471a187a490a897a397a097974198313270a0878193984391439043734170414031 1 7 (-75362983289142) box27679_13_gram315 box27679_13_gram318
private theorem box27679_13_gram314_checked : box27679_13_gram314.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram313_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram314_run box27679_13_gram314_left_eq box27679_13_gram314_right_eq box27679_13_gram315_checked box27679_13_gram318_checked

private def box27679_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram313_right.bind (run row27679Orientation.signs 18 0xa174a490a187a08776323270a897a0979741983170318193984391439043734170414031))).map Grid.toRows)
private def box27679_13_gram319_run0 : Option (Grid 12) := box27679_13_gram319_run0Rows.map Grid.ofRows
private theorem box27679_13_gram319_run0_eq : (box27679_13_gram313_right.bind (run row27679Orientation.signs 18 0xa174a490a187a08776323270a897a0979741983170318193984391439043734170414031)) = box27679_13_gram319_run0 := by decide +kernel

private theorem box27679_13_gram319_run : box27679_13_gram313_right.bind (run row27679Orientation.signs 18 0xa174a490a187a08776323270a897a0979741983170318193984391439043734170414031) = box27679_13_gram319_run0 :=
  box27679_13_gram319_run0_eq

private def box27679_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram319_run0 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27679_13_gram319_left : Option (Grid 12) := box27679_13_gram319_leftRows.map Grid.ofRows
private theorem box27679_13_gram319_left_eq : splitChild? row27679Orientation.signs box27679_13_gram319_run0 0 0 1 7 (-75362983289142) false = box27679_13_gram319_left := by decide +kernel

private def box27679_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram319_run0 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27679_13_gram319_right : Option (Grid 12) := box27679_13_gram319_rightRows.map Grid.ofRows
private theorem box27679_13_gram319_right_eq : splitChild? row27679Orientation.signs box27679_13_gram319_run0 0 0 1 7 (-75362983289142) true = box27679_13_gram319_right := by decide +kernel

private def box27679_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram319_left.bind (run row27679Orientation.signs 32 0x634164316490619061a560946493a67360727691a37163716431a3b861a5a165a673a871a3716371a3b8619761a5a165a6737632a871a371a34132706197a165a6737632a471a34170313270a3976197a187a871a471974173417041))).map Grid.toRows)
private def box27679_13_gram320_run0 : Option (Grid 12) := box27679_13_gram320_run0Rows.map Grid.ofRows
private theorem box27679_13_gram320_run0_eq : (box27679_13_gram319_left.bind (run row27679Orientation.signs 32 0x634164316490619061a560946493a67360727691a37163716431a3b861a5a165a673a871a3716371a3b8619761a5a165a6737632a871a371a34132706197a165a6737632a471a34170313270a3976197a187a871a471974173417041)) = box27679_13_gram320_run0 := by decide +kernel

private def box27679_13_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram320_run0.bind (run row27679Orientation.signs 14 0x634164316490619061a560946493a67360727691a37163716431a3b8))).map Grid.toRows)
private def box27679_13_gram320_run32 : Option (Grid 12) := box27679_13_gram320_run32Rows.map Grid.ofRows
private theorem box27679_13_gram320_run32_eq : (box27679_13_gram320_run0.bind (run row27679Orientation.signs 14 0x634164316490619061a560946493a67360727691a37163716431a3b8)) = box27679_13_gram320_run32 := by decide +kernel

private theorem box27679_13_gram320_run : box27679_13_gram319_left.bind (run row27679Orientation.signs 46 0x634164316490619061a560946493a67360727691a37163716431a3b861a5a165a673a871a3716371a3b8619761a5a165a6737632a871a371a34132706197a165a6737632a471a34170313270a3976197a187a871a471974173417041) = box27679_13_gram320_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x634164316490619061a560946493a67360727691a37163716431a3b861a5a165a673a871a3716371a3b8619761a5a165a6737632a871a371a34132706197a165a6737632a471a34170313270a3976197a187a871a471974173417041 box27679_13_gram320_run0_eq (box27679_13_gram320_run32_eq)

def box27679_13_gram320 : Tree 12 := .close 46 0x634164316490619061a560946493a67360727691a37163716431a3b861a5a165a673a871a3716371a3b8619761a5a165a6737632a871a371a34132706197a165a6737632a471a34170313270a3976197a187a871a471974173417041
private theorem box27679_13_gram320_checked : box27679_13_gram320.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram319_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram320_run (by decide +kernel)

private def box27679_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram319_right.bind (run row27679Orientation.signs 23 0x9761763161a5a6737632a3716371a341327061a5a165a67361737632a471a37170313270a397a187974173417041))).map Grid.toRows)
private def box27679_13_gram321_run0 : Option (Grid 12) := box27679_13_gram321_run0Rows.map Grid.ofRows
private theorem box27679_13_gram321_run0_eq : (box27679_13_gram319_right.bind (run row27679Orientation.signs 23 0x9761763161a5a6737632a3716371a341327061a5a165a67361737632a471a37170313270a397a187974173417041)) = box27679_13_gram321_run0 := by decide +kernel

private theorem box27679_13_gram321_run : box27679_13_gram319_right.bind (run row27679Orientation.signs 23 0x9761763161a5a6737632a3716371a341327061a5a165a67361737632a471a37170313270a397a187974173417041) = box27679_13_gram321_run0 :=
  box27679_13_gram321_run0_eq

def box27679_13_gram321 : Tree 12 := .close 23 0x9761763161a5a6737632a3716371a341327061a5a165a67361737632a471a37170313270a397a187974173417041
private theorem box27679_13_gram321_checked : box27679_13_gram321.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram319_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram321_run (by decide +kernel)

def box27679_13_gram319 : Tree 12 := .split 18 0xa174a490a187a08776323270a897a0979741983170318193984391439043734170414031 1 7 (-75362983289142) box27679_13_gram320 box27679_13_gram321
private theorem box27679_13_gram319_checked : box27679_13_gram319.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram313_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram319_run box27679_13_gram319_left_eq box27679_13_gram319_right_eq box27679_13_gram320_checked box27679_13_gram321_checked

def box27679_13_gram313 : Tree 12 := .split 1 0x7031 3 4 (159953672980457) box27679_13_gram314 box27679_13_gram319
private theorem box27679_13_gram313_checked : box27679_13_gram313.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram312_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram313_run box27679_13_gram313_left_eq box27679_13_gram313_right_eq box27679_13_gram314_checked box27679_13_gram319_checked

private def box27679_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram312_right.bind (run row27679Orientation.signs 7 0xa8b7a187b7817031a8b7b184b781))).map Grid.toRows)
private def box27679_13_gram322_run0 : Option (Grid 12) := box27679_13_gram322_run0Rows.map Grid.ofRows
private theorem box27679_13_gram322_run0_eq : (box27679_13_gram312_right.bind (run row27679Orientation.signs 7 0xa8b7a187b7817031a8b7b184b781)) = box27679_13_gram322_run0 := by decide +kernel

private theorem box27679_13_gram322_run : box27679_13_gram312_right.bind (run row27679Orientation.signs 7 0xa8b7a187b7817031a8b7b184b781) = box27679_13_gram322_run0 :=
  box27679_13_gram322_run0_eq

private def box27679_13_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram322_run0 0 0 3 4 (159953672980457) false).map Grid.toRows)
private def box27679_13_gram322_left : Option (Grid 12) := box27679_13_gram322_leftRows.map Grid.ofRows
private theorem box27679_13_gram322_left_eq : splitChild? row27679Orientation.signs box27679_13_gram322_run0 0 0 3 4 (159953672980457) false = box27679_13_gram322_left := by decide +kernel

private def box27679_13_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram322_run0 0 0 3 4 (159953672980457) true).map Grid.toRows)
private def box27679_13_gram322_right : Option (Grid 12) := box27679_13_gram322_rightRows.map Grid.ofRows
private theorem box27679_13_gram322_right_eq : splitChild? row27679Orientation.signs box27679_13_gram322_run0 0 0 3 4 (159953672980457) true = box27679_13_gram322_right := by decide +kernel

private def box27679_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram322_left.bind (run row27679Orientation.signs 9 0xa174a490a0979741a0879143904370414031))).map Grid.toRows)
private def box27679_13_gram323_run0 : Option (Grid 12) := box27679_13_gram323_run0Rows.map Grid.ofRows
private theorem box27679_13_gram323_run0_eq : (box27679_13_gram322_left.bind (run row27679Orientation.signs 9 0xa174a490a0979741a0879143904370414031)) = box27679_13_gram323_run0 := by decide +kernel

private theorem box27679_13_gram323_run : box27679_13_gram322_left.bind (run row27679Orientation.signs 9 0xa174a490a0979741a0879143904370414031) = box27679_13_gram323_run0 :=
  box27679_13_gram323_run0_eq

private def box27679_13_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram323_run0 0 0 1 7 (-66693766709722) false).map Grid.toRows)
private def box27679_13_gram323_left : Option (Grid 12) := box27679_13_gram323_leftRows.map Grid.ofRows
private theorem box27679_13_gram323_left_eq : splitChild? row27679Orientation.signs box27679_13_gram323_run0 0 0 1 7 (-66693766709722) false = box27679_13_gram323_left := by decide +kernel

private def box27679_13_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram323_run0 0 0 1 7 (-66693766709722) true).map Grid.toRows)
private def box27679_13_gram323_right : Option (Grid 12) := box27679_13_gram323_rightRows.map Grid.ofRows
private theorem box27679_13_gram323_right_eq : splitChild? row27679Orientation.signs box27679_13_gram323_run0 0 0 1 7 (-66693766709722) true = box27679_13_gram323_right := by decide +kernel

private def box27679_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram323_left.bind (run row27679Orientation.signs 32 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165a67361737632a4715471a3716371a341327061a5a16575a3a673617375637632a471a34153417031a4903270a397a097a187a087a971a8715471974173417041))).map Grid.toRows)
private def box27679_13_gram324_run0 : Option (Grid 12) := box27679_13_gram324_run0Rows.map Grid.ofRows
private theorem box27679_13_gram324_run0_eq : (box27679_13_gram323_left.bind (run row27679Orientation.signs 32 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165a67361737632a4715471a3716371a341327061a5a16575a3a673617375637632a471a34153417031a4903270a397a097a187a087a971a8715471974173417041)) = box27679_13_gram324_run0 := by decide +kernel

private def box27679_13_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram324_run0.bind (run row27679Orientation.signs 15 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165))).map Grid.toRows)
private def box27679_13_gram324_run32 : Option (Grid 12) := box27679_13_gram324_run32Rows.map Grid.ofRows
private theorem box27679_13_gram324_run32_eq : (box27679_13_gram324_run0.bind (run row27679Orientation.signs 15 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165)) = box27679_13_gram324_run32 := by decide +kernel

private theorem box27679_13_gram324_run : box27679_13_gram323_left.bind (run row27679Orientation.signs 47 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165a67361737632a4715471a3716371a341327061a5a16575a3a673617375637632a471a34153417031a4903270a397a097a187a087a971a8715471974173417041) = box27679_13_gram324_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165a67361737632a4715471a3716371a341327061a5a16575a3a673617375637632a471a34153417031a4903270a397a097a187a087a971a8715471974173417041 box27679_13_gram324_run0_eq (box27679_13_gram324_run32_eq)

def box27679_13_gram324 : Tree 12 := .close 47 0x70627691619761a56094a673765375a1a3716371a3415341643161a5a165a67361737632a4715471a3716371a341327061a5a16575a3a673617375637632a471a34153417031a4903270a397a097a187a087a971a8715471974173417041
private theorem box27679_13_gram324_checked : box27679_13_gram324.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram323_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram324_run (by decide +kernel)

private def box27679_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram323_right.bind (run row27679Orientation.signs 17 0x719661a5a67161a5a165a67361737632a3413270a397a187a871a471974173417041))).map Grid.toRows)
private def box27679_13_gram325_run0 : Option (Grid 12) := box27679_13_gram325_run0Rows.map Grid.ofRows
private theorem box27679_13_gram325_run0_eq : (box27679_13_gram323_right.bind (run row27679Orientation.signs 17 0x719661a5a67161a5a165a67361737632a3413270a397a187a871a471974173417041)) = box27679_13_gram325_run0 := by decide +kernel

private theorem box27679_13_gram325_run : box27679_13_gram323_right.bind (run row27679Orientation.signs 17 0x719661a5a67161a5a165a67361737632a3413270a397a187a871a471974173417041) = box27679_13_gram325_run0 :=
  box27679_13_gram325_run0_eq

def box27679_13_gram325 : Tree 12 := .close 17 0x719661a5a67161a5a165a67361737632a3413270a397a187a871a471974173417041
private theorem box27679_13_gram325_checked : box27679_13_gram325.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram323_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram325_run (by decide +kernel)

def box27679_13_gram323 : Tree 12 := .split 9 0xa174a490a0979741a0879143904370414031 1 7 (-66693766709722) box27679_13_gram324 box27679_13_gram325
private theorem box27679_13_gram323_checked : box27679_13_gram323.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram322_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram323_run box27679_13_gram323_left_eq box27679_13_gram323_right_eq box27679_13_gram324_checked box27679_13_gram325_checked

private def box27679_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram322_right.bind (run row27679Orientation.signs 32 0x75a3756353415471a36575a375635341a3b8a8715471a16575a3a67375635341a3b8a8715471a16575a3a673756353415471a34175a3617375637632a471a34153413270a39754719741703191437341))).map Grid.toRows)
private def box27679_13_gram326_run0 : Option (Grid 12) := box27679_13_gram326_run0Rows.map Grid.ofRows
private theorem box27679_13_gram326_run0_eq : (box27679_13_gram322_right.bind (run row27679Orientation.signs 32 0x75a3756353415471a36575a375635341a3b8a8715471a16575a3a67375635341a3b8a8715471a16575a3a673756353415471a34175a3617375637632a471a34153413270a39754719741703191437341)) = box27679_13_gram326_run0 := by decide +kernel

private def box27679_13_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram326_run0.bind (run row27679Orientation.signs 8 0x75a3756353415471a36575a375635341))).map Grid.toRows)
private def box27679_13_gram326_run32 : Option (Grid 12) := box27679_13_gram326_run32Rows.map Grid.ofRows
private theorem box27679_13_gram326_run32_eq : (box27679_13_gram326_run0.bind (run row27679Orientation.signs 8 0x75a3756353415471a36575a375635341)) = box27679_13_gram326_run32 := by decide +kernel

private theorem box27679_13_gram326_run : box27679_13_gram322_right.bind (run row27679Orientation.signs 40 0x75a3756353415471a36575a375635341a3b8a8715471a16575a3a67375635341a3b8a8715471a16575a3a673756353415471a34175a3617375637632a471a34153413270a39754719741703191437341) = box27679_13_gram326_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x75a3756353415471a36575a375635341a3b8a8715471a16575a3a67375635341a3b8a8715471a16575a3a673756353415471a34175a3617375637632a471a34153413270a39754719741703191437341 box27679_13_gram326_run0_eq (box27679_13_gram326_run32_eq)

private def box27679_13_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram326_run32 0 0 1 7 (-66693766709722) false).map Grid.toRows)
private def box27679_13_gram326_left : Option (Grid 12) := box27679_13_gram326_leftRows.map Grid.ofRows
private theorem box27679_13_gram326_left_eq : splitChild? row27679Orientation.signs box27679_13_gram326_run32 0 0 1 7 (-66693766709722) false = box27679_13_gram326_left := by decide +kernel

private def box27679_13_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram326_run32 0 0 1 7 (-66693766709722) true).map Grid.toRows)
private def box27679_13_gram326_right : Option (Grid 12) := box27679_13_gram326_rightRows.map Grid.ofRows
private theorem box27679_13_gram326_right_eq : splitChild? row27679Orientation.signs box27679_13_gram326_run32 0 0 1 7 (-66693766709722) true = box27679_13_gram326_right := by decide +kernel

private def box27679_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram326_left.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a187a365a673974173417031))).map Grid.toRows)
private def box27679_13_gram327_run0 : Option (Grid 12) := box27679_13_gram327_run0Rows.map Grid.ofRows
private theorem box27679_13_gram327_run0_eq : (box27679_13_gram326_left.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a187a365a673974173417031)) = box27679_13_gram327_run0 := by decide +kernel

private theorem box27679_13_gram327_run : box27679_13_gram326_left.bind (run row27679Orientation.signs 12 0x719661a5a6737632a3713270a187a365a673974173417031) = box27679_13_gram327_run0 :=
  box27679_13_gram327_run0_eq

def box27679_13_gram327 : Tree 12 := .close 12 0x719661a5a6737632a3713270a187a365a673974173417031
private theorem box27679_13_gram327_checked : box27679_13_gram327.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram326_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram327_run (by decide +kernel)

private def box27679_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram326_right.bind (run row27679Orientation.signs 9 0x71a57563763253413270a187547173417031))).map Grid.toRows)
private def box27679_13_gram328_run0 : Option (Grid 12) := box27679_13_gram328_run0Rows.map Grid.ofRows
private theorem box27679_13_gram328_run0_eq : (box27679_13_gram326_right.bind (run row27679Orientation.signs 9 0x71a57563763253413270a187547173417031)) = box27679_13_gram328_run0 := by decide +kernel

private theorem box27679_13_gram328_run : box27679_13_gram326_right.bind (run row27679Orientation.signs 9 0x71a57563763253413270a187547173417031) = box27679_13_gram328_run0 :=
  box27679_13_gram328_run0_eq

def box27679_13_gram328 : Tree 12 := .close 9 0x71a57563763253413270a187547173417031
private theorem box27679_13_gram328_checked : box27679_13_gram328.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram326_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram328_run (by decide +kernel)

def box27679_13_gram326 : Tree 12 := .split 40 0x75a3756353415471a36575a375635341a3b8a8715471a16575a3a67375635341a3b8a8715471a16575a3a673756353415471a34175a3617375637632a471a34153413270a39754719741703191437341 1 7 (-66693766709722) box27679_13_gram327 box27679_13_gram328
private theorem box27679_13_gram326_checked : box27679_13_gram326.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram322_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram326_run box27679_13_gram326_left_eq box27679_13_gram326_right_eq box27679_13_gram327_checked box27679_13_gram328_checked

def box27679_13_gram322 : Tree 12 := .split 7 0xa8b7a187b7817031a8b7b184b781 3 4 (159953672980457) box27679_13_gram323 box27679_13_gram326
private theorem box27679_13_gram322_checked : box27679_13_gram322.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram312_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram322_run box27679_13_gram322_left_eq box27679_13_gram322_right_eq box27679_13_gram323_checked box27679_13_gram326_checked

def box27679_13_gram312 : Tree 12 := .split 3 0x819398439143 1 7 (-71028374999432) box27679_13_gram313 box27679_13_gram322
theorem box27679_13_gram312_checked : box27679_13_gram312.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram294_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram312_run box27679_13_gram312_left_eq box27679_13_gram312_right_eq box27679_13_gram313_checked box27679_13_gram322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
