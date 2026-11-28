module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram16_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_2_gram22_run0 : Option (Grid 12) := box27658_2_gram22_run0Rows.map Grid.ofRows
private theorem box27658_2_gram22_run0_eq : (box27658_2_gram16_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_2_gram22_run0 := by decide +kernel

private theorem box27658_2_gram22_run : box27658_2_gram16_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_2_gram22_run0 :=
  box27658_2_gram22_run0_eq

private def box27658_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram22_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
private def box27658_2_gram22_left : Option (Grid 12) := box27658_2_gram22_leftRows.map Grid.ofRows
private theorem box27658_2_gram22_left_eq : splitChild? row27658Orientation.signs box27658_2_gram22_run0 0 0 0 7 (86682027774670) false = box27658_2_gram22_left := by decide +kernel

private def box27658_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram22_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
private def box27658_2_gram22_right : Option (Grid 12) := box27658_2_gram22_rightRows.map Grid.ofRows
private theorem box27658_2_gram22_right_eq : splitChild? row27658Orientation.signs box27658_2_gram22_run0 0 0 0 7 (86682027774670) true = box27658_2_gram22_right := by decide +kernel

private theorem box27658_2_gram23_run : box27658_2_gram22_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram22_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram22_left

private def box27658_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram22_left 0 0 1 7 (-116412361019357) false).map Grid.toRows)
private def box27658_2_gram23_left : Option (Grid 12) := box27658_2_gram23_leftRows.map Grid.ofRows
private theorem box27658_2_gram23_left_eq : splitChild? row27658Orientation.signs box27658_2_gram22_left 0 0 1 7 (-116412361019357) false = box27658_2_gram23_left := by decide +kernel

private def box27658_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram22_left 0 0 1 7 (-116412361019357) true).map Grid.toRows)
private def box27658_2_gram23_right : Option (Grid 12) := box27658_2_gram23_rightRows.map Grid.ofRows
private theorem box27658_2_gram23_right_eq : splitChild? row27658Orientation.signs box27658_2_gram22_left 0 0 1 7 (-116412361019357) true = box27658_2_gram23_right := by decide +kernel

private def box27658_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram23_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310))).map Grid.toRows)
private def box27658_2_gram24_run0 : Option (Grid 12) := box27658_2_gram24_run0Rows.map Grid.ofRows
private theorem box27658_2_gram24_run0_eq : (box27658_2_gram23_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310)) = box27658_2_gram24_run0 := by decide +kernel

private theorem box27658_2_gram24_run : box27658_2_gram23_left.bind (run row27658Orientation.signs 8 0x8541b384547143718071507143707310) = box27658_2_gram24_run0 :=
  box27658_2_gram24_run0_eq

private def box27658_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram24_run0 0 0 0 7 (74860611466206) false).map Grid.toRows)
private def box27658_2_gram24_left : Option (Grid 12) := box27658_2_gram24_leftRows.map Grid.ofRows
private theorem box27658_2_gram24_left_eq : splitChild? row27658Orientation.signs box27658_2_gram24_run0 0 0 0 7 (74860611466206) false = box27658_2_gram24_left := by decide +kernel

private def box27658_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram24_run0 0 0 0 7 (74860611466206) true).map Grid.toRows)
private def box27658_2_gram24_right : Option (Grid 12) := box27658_2_gram24_rightRows.map Grid.ofRows
private theorem box27658_2_gram24_right_eq : splitChild? row27658Orientation.signs box27658_2_gram24_run0 0 0 0 7 (74860611466206) true = box27658_2_gram24_right := by decide +kernel

private def box27658_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram24_left.bind (run row27658Orientation.signs 20 0x9740907350735341403143709740b54021306120b084b08380736073867276324031437032707310))).map Grid.toRows)
private def box27658_2_gram25_run0 : Option (Grid 12) := box27658_2_gram25_run0Rows.map Grid.ofRows
private theorem box27658_2_gram25_run0_eq : (box27658_2_gram24_left.bind (run row27658Orientation.signs 20 0x9740907350735341403143709740b54021306120b084b08380736073867276324031437032707310)) = box27658_2_gram25_run0 := by decide +kernel

private theorem box27658_2_gram25_run : box27658_2_gram24_left.bind (run row27658Orientation.signs 20 0x9740907350735341403143709740b54021306120b084b08380736073867276324031437032707310) = box27658_2_gram25_run0 :=
  box27658_2_gram25_run0_eq

private def box27658_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram25_run0 0 0 1 7 (-122621675638387) false).map Grid.toRows)
private def box27658_2_gram25_left : Option (Grid 12) := box27658_2_gram25_leftRows.map Grid.ofRows
private theorem box27658_2_gram25_left_eq : splitChild? row27658Orientation.signs box27658_2_gram25_run0 0 0 1 7 (-122621675638387) false = box27658_2_gram25_left := by decide +kernel

private def box27658_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram25_run0 0 0 1 7 (-122621675638387) true).map Grid.toRows)
private def box27658_2_gram25_right : Option (Grid 12) := box27658_2_gram25_rightRows.map Grid.ofRows
private theorem box27658_2_gram25_right_eq : splitChild? row27658Orientation.signs box27658_2_gram25_run0 0 0 1 7 (-122621675638387) true = box27658_2_gram25_right := by decide +kernel

private def box27658_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram25_left.bind (run row27658Orientation.signs 32 0x6397b296b6a565737632954065ba6397907392709740b540b184b084b1939073915240515341403197409540a175b3849173907380737632547143718071507140314370927032707310))).map Grid.toRows)
private def box27658_2_gram26_run0 : Option (Grid 12) := box27658_2_gram26_run0Rows.map Grid.ofRows
private theorem box27658_2_gram26_run0_eq : (box27658_2_gram25_left.bind (run row27658Orientation.signs 32 0x6397b296b6a565737632954065ba6397907392709740b540b184b084b1939073915240515341403197409540a175b3849173907380737632547143718071507140314370927032707310)) = box27658_2_gram26_run0 := by decide +kernel

private def box27658_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram26_run0.bind (run row27658Orientation.signs 5 0x6397b296b6a565737632))).map Grid.toRows)
private def box27658_2_gram26_run32 : Option (Grid 12) := box27658_2_gram26_run32Rows.map Grid.ofRows
private theorem box27658_2_gram26_run32_eq : (box27658_2_gram26_run0.bind (run row27658Orientation.signs 5 0x6397b296b6a565737632)) = box27658_2_gram26_run32 := by decide +kernel

private theorem box27658_2_gram26_run : box27658_2_gram25_left.bind (run row27658Orientation.signs 37 0x6397b296b6a565737632954065ba6397907392709740b540b184b084b1939073915240515341403197409540a175b3849173907380737632547143718071507140314370927032707310) = box27658_2_gram26_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x6397b296b6a565737632954065ba6397907392709740b540b184b084b1939073915240515341403197409540a175b3849173907380737632547143718071507140314370927032707310 box27658_2_gram26_run0_eq (box27658_2_gram26_run32_eq)

private def box27658_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram26_run32 0 0 0 7 (68949903311974) false).map Grid.toRows)
private def box27658_2_gram26_left : Option (Grid 12) := box27658_2_gram26_leftRows.map Grid.ofRows
private theorem box27658_2_gram26_left_eq : splitChild? row27658Orientation.signs box27658_2_gram26_run32 0 0 0 7 (68949903311974) false = box27658_2_gram26_left := by decide +kernel

private def box27658_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram26_run32 0 0 0 7 (68949903311974) true).map Grid.toRows)
private def box27658_2_gram26_right : Option (Grid 12) := box27658_2_gram26_rightRows.map Grid.ofRows
private theorem box27658_2_gram26_right_eq : splitChild? row27658Orientation.signs box27658_2_gram26_run32 0 0 0 7 (68949903311974) true = box27658_2_gram26_right := by decide +kernel

private def box27658_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram26_left.bind (run row27658Orientation.signs 32 0xb5a6b6a565a3b593b683b352a3526532b281b261a26153418621a32182709540a3b96397a9b6b296b6a5a265a165b59390738073b352b15276326532613243718271527150714071a3515341b29043703270217097407310))).map Grid.toRows)
private def box27658_2_gram27_run0 : Option (Grid 12) := box27658_2_gram27_run0Rows.map Grid.ofRows
private theorem box27658_2_gram27_run0_eq : (box27658_2_gram26_left.bind (run row27658Orientation.signs 32 0xb5a6b6a565a3b593b683b352a3526532b281b261a26153418621a32182709540a3b96397a9b6b296b6a5a265a165b59390738073b352b15276326532613243718271527150714071a3515341b29043703270217097407310)) = box27658_2_gram27_run0 := by decide +kernel

private def box27658_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram27_run0.bind (run row27658Orientation.signs 12 0xb5a6b6a565a3b593b683b352a3526532b281b261a2615341))).map Grid.toRows)
private def box27658_2_gram27_run32 : Option (Grid 12) := box27658_2_gram27_run32Rows.map Grid.ofRows
private theorem box27658_2_gram27_run32_eq : (box27658_2_gram27_run0.bind (run row27658Orientation.signs 12 0xb5a6b6a565a3b593b683b352a3526532b281b261a2615341)) = box27658_2_gram27_run32 := by decide +kernel

private theorem box27658_2_gram27_run : box27658_2_gram26_left.bind (run row27658Orientation.signs 44 0xb5a6b6a565a3b593b683b352a3526532b281b261a26153418621a32182709540a3b96397a9b6b296b6a5a265a165b59390738073b352b15276326532613243718271527150714071a3515341b29043703270217097407310) = box27658_2_gram27_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xb5a6b6a565a3b593b683b352a3526532b281b261a26153418621a32182709540a3b96397a9b6b296b6a5a265a165b59390738073b352b15276326532613243718271527150714071a3515341b29043703270217097407310 box27658_2_gram27_run0_eq (box27658_2_gram27_run32_eq)

def box27658_2_gram27 : Tree 12 := .close 44 0xb5a6b6a565a3b593b683b352a3526532b281b261a26153418621a32182709540a3b96397a9b6b296b6a5a265a165b59390738073b352b15276326532613243718271527150714071a3515341b29043703270217097407310
private theorem box27658_2_gram27_checked : box27658_2_gram27.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram27_run (by decide +kernel)

private def box27658_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram26_right.bind (run row27658Orientation.signs 24 0xa763a753a3527632a2612130a3b96397a9b6b6a5a165b384657352736173763261324371a35153414370327097407310))).map Grid.toRows)
private def box27658_2_gram28_run0 : Option (Grid 12) := box27658_2_gram28_run0Rows.map Grid.ofRows
private theorem box27658_2_gram28_run0_eq : (box27658_2_gram26_right.bind (run row27658Orientation.signs 24 0xa763a753a3527632a2612130a3b96397a9b6b6a5a165b384657352736173763261324371a35153414370327097407310)) = box27658_2_gram28_run0 := by decide +kernel

private theorem box27658_2_gram28_run : box27658_2_gram26_right.bind (run row27658Orientation.signs 24 0xa763a753a3527632a2612130a3b96397a9b6b6a5a165b384657352736173763261324371a35153414370327097407310) = box27658_2_gram28_run0 :=
  box27658_2_gram28_run0_eq

def box27658_2_gram28 : Tree 12 := .close 24 0xa763a753a3527632a2612130a3b96397a9b6b6a5a165b384657352736173763261324371a35153414370327097407310
private theorem box27658_2_gram28_checked : box27658_2_gram28.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram28_run (by decide +kernel)

def box27658_2_gram26 : Tree 12 := .split 37 0x6397b296b6a565737632954065ba6397907392709740b540b184b084b1939073915240515341403197409540a175b3849173907380737632547143718071507140314370927032707310 0 7 (68949903311974) box27658_2_gram27 box27658_2_gram28
private theorem box27658_2_gram26_checked : box27658_2_gram26.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram26_run box27658_2_gram26_left_eq box27658_2_gram26_right_eq box27658_2_gram27_checked box27658_2_gram28_checked

private def box27658_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram25_right.bind (run row27658Orientation.signs 32 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073915265325341b29043709270a95097409540914065bab584b384b084907340518541974090738073a05285715471827152715071407140515021327021707310))).map Grid.toRows)
private def box27658_2_gram29_run0 : Option (Grid 12) := box27658_2_gram29_run0Rows.map Grid.ofRows
private theorem box27658_2_gram29_run0_eq : (box27658_2_gram25_right.bind (run row27658Orientation.signs 32 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073915265325341b29043709270a95097409540914065bab584b384b084907340518541974090738073a05285715471827152715071407140515021327021707310)) = box27658_2_gram29_run0 := by decide +kernel

private def box27658_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram29_run0.bind (run row27658Orientation.signs 29 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073))).map Grid.toRows)
private def box27658_2_gram29_run32 : Option (Grid 12) := box27658_2_gram29_run32Rows.map Grid.ofRows
private theorem box27658_2_gram29_run32_eq : (box27658_2_gram29_run0.bind (run row27658Orientation.signs 29 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073)) = box27658_2_gram29_run32 := by decide +kernel

private theorem box27658_2_gram29_run : box27658_2_gram25_right.bind (run row27658Orientation.signs 61 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073915265325341b29043709270a95097409540914065bab584b384b084907340518541974090738073a05285715471827152715071407140515021327021707310) = box27658_2_gram29_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073915265325341b29043709270a95097409540914065bab584b384b084907340518541974090738073a05285715471827152715071407140515021327021707310 box27658_2_gram29_run0_eq (box27658_2_gram29_run32_eq)

def box27658_2_gram29 : Tree 12 := .close 61 0xa2b1b281a296a952b152a152b2a1b28192709740b5409540a296b2a5b0a59073b152a152a0529270a95097409540b296a296b6a5b184b1939073915265325341b29043709270a95097409540914065bab584b384b084907340518541974090738073a05285715471827152715071407140515021327021707310
private theorem box27658_2_gram29_checked : box27658_2_gram29.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram29_run (by decide +kernel)

def box27658_2_gram25 : Tree 12 := .split 20 0x9740907350735341403143709740b54021306120b084b08380736073867276324031437032707310 1 7 (-122621675638387) box27658_2_gram26 box27658_2_gram29
private theorem box27658_2_gram25_checked : box27658_2_gram25.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram25_run box27658_2_gram25_left_eq box27658_2_gram25_right_eq box27658_2_gram26_checked box27658_2_gram29_checked

private def box27658_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram24_right.bind (run row27658Orientation.signs 25 0x65ba90739740b54090735073613240515341403197402130b084b08361736152763265324371807150714031437032707310))).map Grid.toRows)
private def box27658_2_gram30_run0 : Option (Grid 12) := box27658_2_gram30_run0Rows.map Grid.ofRows
private theorem box27658_2_gram30_run0_eq : (box27658_2_gram24_right.bind (run row27658Orientation.signs 25 0x65ba90739740b54090735073613240515341403197402130b084b08361736152763265324371807150714031437032707310)) = box27658_2_gram30_run0 := by decide +kernel

private theorem box27658_2_gram30_run : box27658_2_gram24_right.bind (run row27658Orientation.signs 25 0x65ba90739740b54090735073613240515341403197402130b084b08361736152763265324371807150714031437032707310) = box27658_2_gram30_run0 :=
  box27658_2_gram30_run0_eq

private def box27658_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram30_run0 0 0 1 7 (-122621675638387) false).map Grid.toRows)
private def box27658_2_gram30_left : Option (Grid 12) := box27658_2_gram30_leftRows.map Grid.ofRows
private theorem box27658_2_gram30_left_eq : splitChild? row27658Orientation.signs box27658_2_gram30_run0 0 0 1 7 (-122621675638387) false = box27658_2_gram30_left := by decide +kernel

private def box27658_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram30_run0 0 0 1 7 (-122621675638387) true).map Grid.toRows)
private def box27658_2_gram30_right : Option (Grid 12) := box27658_2_gram30_rightRows.map Grid.ofRows
private theorem box27658_2_gram30_right_eq : splitChild? row27658Orientation.signs box27658_2_gram30_run0 0 0 1 7 (-122621675638387) true = box27658_2_gram30_right := by decide +kernel

private def box27658_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram30_left.bind (run row27658Orientation.signs 26 0xa763a753a3527632a261a3515341a3b96397a9b6b6a5a165b584b384657352736173217376328571547143715341437032707310))).map Grid.toRows)
private def box27658_2_gram31_run0 : Option (Grid 12) := box27658_2_gram31_run0Rows.map Grid.ofRows
private theorem box27658_2_gram31_run0_eq : (box27658_2_gram30_left.bind (run row27658Orientation.signs 26 0xa763a753a3527632a261a3515341a3b96397a9b6b6a5a165b584b384657352736173217376328571547143715341437032707310)) = box27658_2_gram31_run0 := by decide +kernel

private theorem box27658_2_gram31_run : box27658_2_gram30_left.bind (run row27658Orientation.signs 26 0xa763a753a3527632a261a3515341a3b96397a9b6b6a5a165b584b384657352736173217376328571547143715341437032707310) = box27658_2_gram31_run0 :=
  box27658_2_gram31_run0_eq

def box27658_2_gram31 : Tree 12 := .close 26 0xa763a753a3527632a261a3515341a3b96397a9b6b6a5a165b584b384657352736173217376328571547143715341437032707310
private theorem box27658_2_gram31_checked : box27658_2_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram31_run (by decide +kernel)

private def box27658_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram30_right.bind (run row27658Orientation.signs 32 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540a3b96397a9b6b2a6a296b6a5b59390736532a35192709740954065baa9b6b6a5a165b593657352734051534150414031954065bab584b3848571547143715071))).map Grid.toRows)
private def box27658_2_gram32_run0 : Option (Grid 12) := box27658_2_gram32_run0Rows.map Grid.ofRows
private theorem box27658_2_gram32_run0_eq : (box27658_2_gram30_right.bind (run row27658Orientation.signs 32 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540a3b96397a9b6b2a6a296b6a5b59390736532a35192709740954065baa9b6b6a5a165b593657352734051534150414031954065bab584b3848571547143715071)) = box27658_2_gram32_run0 := by decide +kernel

private def box27658_2_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram32_run0.bind (run row27658Orientation.signs 19 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540))).map Grid.toRows)
private def box27658_2_gram32_run32 : Option (Grid 12) := box27658_2_gram32_run32Rows.map Grid.ofRows
private theorem box27658_2_gram32_run32_eq : (box27658_2_gram32_run0.bind (run row27658Orientation.signs 19 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540)) = box27658_2_gram32_run32 := by decide +kernel

private theorem box27658_2_gram32_run : box27658_2_gram30_right.bind (run row27658Orientation.signs 51 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540a3b96397a9b6b2a6a296b6a5b59390736532a35192709740954065baa9b6b6a5a165b593657352734051534150414031954065bab584b3848571547143715071) = box27658_2_gram32_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540a3b96397a9b6b2a6a296b6a5b59390736532a35192709740954065baa9b6b6a5a165b593657352734051534150414031954065bab584b3848571547143715071 box27658_2_gram32_run0_eq (box27658_2_gram32_run32_eq)

def box27658_2_gram32 : Tree 12 := .close 51 0x65a365737632a3b96397a9b6b6a5b3a5a36565a3b593b352a35276326532a321b29097409540a3b96397a9b6b2a6a296b6a5b59390736532a35192709740954065baa9b6b6a5a165b593657352734051534150414031954065bab584b3848571547143715071
private theorem box27658_2_gram32_checked : box27658_2_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram32_run (by decide +kernel)

def box27658_2_gram30 : Tree 12 := .split 25 0x65ba90739740b54090735073613240515341403197402130b084b08361736152763265324371807150714031437032707310 1 7 (-122621675638387) box27658_2_gram31 box27658_2_gram32
private theorem box27658_2_gram30_checked : box27658_2_gram30.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram30_run box27658_2_gram30_left_eq box27658_2_gram30_right_eq box27658_2_gram31_checked box27658_2_gram32_checked

def box27658_2_gram24 : Tree 12 := .split 8 0x8541b384547143718071507143707310 0 7 (74860611466206) box27658_2_gram25 box27658_2_gram30
private theorem box27658_2_gram24_checked : box27658_2_gram24.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram24_run box27658_2_gram24_left_eq box27658_2_gram24_right_eq box27658_2_gram25_checked box27658_2_gram30_checked

private def box27658_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram23_right.bind (run row27658Orientation.signs 4 0x9174854197405471))).map Grid.toRows)
private def box27658_2_gram33_run0 : Option (Grid 12) := box27658_2_gram33_run0Rows.map Grid.ofRows
private theorem box27658_2_gram33_run0_eq : (box27658_2_gram23_right.bind (run row27658Orientation.signs 4 0x9174854197405471)) = box27658_2_gram33_run0 := by decide +kernel

private theorem box27658_2_gram33_run : box27658_2_gram23_right.bind (run row27658Orientation.signs 4 0x9174854197405471) = box27658_2_gram33_run0 :=
  box27658_2_gram33_run0_eq

private def box27658_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram33_run0 0 0 0 7 (74860611466206) false).map Grid.toRows)
private def box27658_2_gram33_left : Option (Grid 12) := box27658_2_gram33_leftRows.map Grid.ofRows
private theorem box27658_2_gram33_left_eq : splitChild? row27658Orientation.signs box27658_2_gram33_run0 0 0 0 7 (74860611466206) false = box27658_2_gram33_left := by decide +kernel

private def box27658_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram33_run0 0 0 0 7 (74860611466206) true).map Grid.toRows)
private def box27658_2_gram33_right : Option (Grid 12) := box27658_2_gram33_rightRows.map Grid.ofRows
private theorem box27658_2_gram33_right_eq : splitChild? row27658Orientation.signs box27658_2_gram33_run0 0 0 0 7 (74860611466206) true = box27658_2_gram33_right := by decide +kernel

private def box27658_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram33_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b08476326532613240515321b5406120321081936073a0527632527150715021b2909870847082709170217097402130b0845074b0838073769240719270327097407310))).map Grid.toRows)
private def box27658_2_gram34_run0 : Option (Grid 12) := box27658_2_gram34_run0Rows.map Grid.ofRows
private theorem box27658_2_gram34_run0_eq : (box27658_2_gram33_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b08476326532613240515321b5406120321081936073a0527632527150715021b2909870847082709170217097402130b0845074b0838073769240719270327097407310)) = box27658_2_gram34_run0 := by decide +kernel

private def box27658_2_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram34_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b0847632))).map Grid.toRows)
private def box27658_2_gram34_run32 : Option (Grid 12) := box27658_2_gram34_run32Rows.map Grid.ofRows
private theorem box27658_2_gram34_run32_eq : (box27658_2_gram34_run0.bind (run row27658Orientation.signs 32 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b0847632)) = box27658_2_gram34_run32 := by decide +kernel

private def box27658_2_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram34_run32.bind (run row27658Orientation.signs 10 0xb186b176b6a5659395626352b15261528621b740))).map Grid.toRows)
private def box27658_2_gram34_run64 : Option (Grid 12) := box27658_2_gram34_run64Rows.map Grid.ofRows
private theorem box27658_2_gram34_run64_eq : (box27658_2_gram34_run32.bind (run row27658Orientation.signs 10 0xb186b176b6a5659395626352b15261528621b740)) = box27658_2_gram34_run64 := by decide +kernel

private theorem box27658_2_gram34_run : box27658_2_gram33_left.bind (run row27658Orientation.signs 74 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b08476326532613240515321b5406120321081936073a0527632527150715021b2909870847082709170217097402130b0845074b0838073769240719270327097407310) = box27658_2_gram34_run64 :=
  run_from_eq row27658Orientation.signs 32 42 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b08476326532613240515321b5406120321081936073a0527632527150715021b2909870847082709170217097402130b0845074b0838073769240719270327097407310 box27658_2_gram34_run0_eq (run_from_eq row27658Orientation.signs 32 10 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b0847632 box27658_2_gram34_run32_eq (box27658_2_gram34_run64_eq))

def box27658_2_gram34 : Tree 12 := .close 74 0xb186b176b6a5659395626352b15261528621b740b540954065ba86b9b296b6a5b0a56152b621b54065ba6197b296b0a5b184b08481939073b281b690987084709270b1709170b7409740b5406097b0a5b08476326532613240515321b5406120321081936073a0527632527150715021b2909870847082709170217097402130b0845074b0838073769240719270327097407310
private theorem box27658_2_gram34_checked : box27658_2_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram33_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram34_run (by decide +kernel)

private def box27658_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram33_right.bind (run row27658Orientation.signs 6 0xb38421308071437032707310))).map Grid.toRows)
private def box27658_2_gram35_run0 : Option (Grid 12) := box27658_2_gram35_run0Rows.map Grid.ofRows
private theorem box27658_2_gram35_run0_eq : (box27658_2_gram33_right.bind (run row27658Orientation.signs 6 0xb38421308071437032707310)) = box27658_2_gram35_run0 := by decide +kernel

private theorem box27658_2_gram35_run : box27658_2_gram33_right.bind (run row27658Orientation.signs 6 0xb38421308071437032707310) = box27658_2_gram35_run0 :=
  box27658_2_gram35_run0_eq

private def box27658_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram35_run0 0 0 1 7 (-110203046400327) false).map Grid.toRows)
private def box27658_2_gram35_left : Option (Grid 12) := box27658_2_gram35_leftRows.map Grid.ofRows
private theorem box27658_2_gram35_left_eq : splitChild? row27658Orientation.signs box27658_2_gram35_run0 0 0 1 7 (-110203046400327) false = box27658_2_gram35_left := by decide +kernel

private def box27658_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram35_run0 0 0 1 7 (-110203046400327) true).map Grid.toRows)
private def box27658_2_gram35_right : Option (Grid 12) := box27658_2_gram35_rightRows.map Grid.ofRows
private theorem box27658_2_gram35_right_eq : splitChild? row27658Orientation.signs box27658_2_gram35_run0 0 0 1 7 (-110203046400327) true = box27658_2_gram35_right := by decide +kernel

private def box27658_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram35_left.bind (run row27658Orientation.signs 32 0x6197b1842174b1939152927042709540b08491749053425140519740954065ba5287b584905350714051854153415041b5409540b384b084b0837632857184715471437182718071507140717310))).map Grid.toRows)
private def box27658_2_gram36_run0 : Option (Grid 12) := box27658_2_gram36_run0Rows.map Grid.ofRows
private theorem box27658_2_gram36_run0_eq : (box27658_2_gram35_left.bind (run row27658Orientation.signs 32 0x6197b1842174b1939152927042709540b08491749053425140519740954065ba5287b584905350714051854153415041b5409540b384b084b0837632857184715471437182718071507140717310)) = box27658_2_gram36_run0 := by decide +kernel

private def box27658_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram36_run0.bind (run row27658Orientation.signs 7 0x6197b1842174b193915292704270))).map Grid.toRows)
private def box27658_2_gram36_run32 : Option (Grid 12) := box27658_2_gram36_run32Rows.map Grid.ofRows
private theorem box27658_2_gram36_run32_eq : (box27658_2_gram36_run0.bind (run row27658Orientation.signs 7 0x6197b1842174b193915292704270)) = box27658_2_gram36_run32 := by decide +kernel

private theorem box27658_2_gram36_run : box27658_2_gram35_left.bind (run row27658Orientation.signs 39 0x6197b1842174b1939152927042709540b08491749053425140519740954065ba5287b584905350714051854153415041b5409540b384b084b0837632857184715471437182718071507140717310) = box27658_2_gram36_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x6197b1842174b1939152927042709540b08491749053425140519740954065ba5287b584905350714051854153415041b5409540b384b084b0837632857184715471437182718071507140717310 box27658_2_gram36_run0_eq (box27658_2_gram36_run32_eq)

private def box27658_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram36_run32 0 0 0 7 (80771319620438) false).map Grid.toRows)
private def box27658_2_gram36_left : Option (Grid 12) := box27658_2_gram36_leftRows.map Grid.ofRows
private theorem box27658_2_gram36_left_eq : splitChild? row27658Orientation.signs box27658_2_gram36_run32 0 0 0 7 (80771319620438) false = box27658_2_gram36_left := by decide +kernel

private def box27658_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram36_run32 0 0 0 7 (80771319620438) true).map Grid.toRows)
private def box27658_2_gram36_right : Option (Grid 12) := box27658_2_gram36_rightRows.map Grid.ofRows
private theorem box27658_2_gram36_right_eq : splitChild? row27658Orientation.signs box27658_2_gram36_run32 0 0 0 7 (80771319620438) true = box27658_2_gram36_right := by decide +kernel

private def box27658_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram36_left.bind (run row27658Orientation.signs 24 0x108381b2b152b261b6218270b296b6a5b584b28485738273807365326132b28182715271b29092703270217097407310))).map Grid.toRows)
private def box27658_2_gram37_run0 : Option (Grid 12) := box27658_2_gram37_run0Rows.map Grid.ofRows
private theorem box27658_2_gram37_run0_eq : (box27658_2_gram36_left.bind (run row27658Orientation.signs 24 0x108381b2b152b261b6218270b296b6a5b584b28485738273807365326132b28182715271b29092703270217097407310)) = box27658_2_gram37_run0 := by decide +kernel

private theorem box27658_2_gram37_run : box27658_2_gram36_left.bind (run row27658Orientation.signs 24 0x108381b2b152b261b6218270b296b6a5b584b28485738273807365326132b28182715271b29092703270217097407310) = box27658_2_gram37_run0 :=
  box27658_2_gram37_run0_eq

def box27658_2_gram37 : Tree 12 := .close 24 0x108381b2b152b261b6218270b296b6a5b584b28485738273807365326132b28182715271b29092703270217097407310
private theorem box27658_2_gram37_checked : box27658_2_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram37_run (by decide +kernel)

private def box27658_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram36_right.bind (run row27658Orientation.signs 20 0x52a6a2536532a3515341a3b96397a9b6b6a5b3847632653243715271534143703270217097407310))).map Grid.toRows)
private def box27658_2_gram38_run0 : Option (Grid 12) := box27658_2_gram38_run0Rows.map Grid.ofRows
private theorem box27658_2_gram38_run0_eq : (box27658_2_gram36_right.bind (run row27658Orientation.signs 20 0x52a6a2536532a3515341a3b96397a9b6b6a5b3847632653243715271534143703270217097407310)) = box27658_2_gram38_run0 := by decide +kernel

private theorem box27658_2_gram38_run : box27658_2_gram36_right.bind (run row27658Orientation.signs 20 0x52a6a2536532a3515341a3b96397a9b6b6a5b3847632653243715271534143703270217097407310) = box27658_2_gram38_run0 :=
  box27658_2_gram38_run0_eq

def box27658_2_gram38 : Tree 12 := .close 20 0x52a6a2536532a3515341a3b96397a9b6b6a5b3847632653243715271534143703270217097407310
private theorem box27658_2_gram38_checked : box27658_2_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram38_run (by decide +kernel)

def box27658_2_gram36 : Tree 12 := .split 39 0x6197b1842174b1939152927042709540b08491749053425140519740954065ba5287b584905350714051854153415041b5409540b384b084b0837632857184715471437182718071507140717310 0 7 (80771319620438) box27658_2_gram37 box27658_2_gram38
private theorem box27658_2_gram36_checked : box27658_2_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram36_run box27658_2_gram36_left_eq box27658_2_gram36_right_eq box27658_2_gram37_checked box27658_2_gram38_checked

private def box27658_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram35_right.bind (run row27658Orientation.signs 32 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053b15265326132b281827152714271507142515341b2909270b17021709740b540954021306120b0845074b0838073607376328471547143715071407132707310))).map Grid.toRows)
private def box27658_2_gram39_run0 : Option (Grid 12) := box27658_2_gram39_run0Rows.map Grid.ofRows
private theorem box27658_2_gram39_run0_eq : (box27658_2_gram35_right.bind (run row27658Orientation.signs 32 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053b15265326132b281827152714271507142515341b2909270b17021709740b540954021306120b0845074b0838073607376328471547143715071407132707310)) = box27658_2_gram39_run0 := by decide +kernel

private def box27658_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram39_run0.bind (run row27658Orientation.signs 28 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053))).map Grid.toRows)
private def box27658_2_gram39_run32 : Option (Grid 12) := box27658_2_gram39_run32Rows.map Grid.ofRows
private theorem box27658_2_gram39_run32_eq : (box27658_2_gram39_run0.bind (run row27658Orientation.signs 28 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053)) = box27658_2_gram39_run32 := by decide +kernel

private theorem box27658_2_gram39_run : box27658_2_gram35_right.bind (run row27658Orientation.signs 60 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053b15265326132b281827152714271507142515341b2909270b17021709740b540954021306120b0845074b0838073607376328471547143715071407132707310) = box27658_2_gram39_run32 :=
  run_from_eq row27658Orientation.signs 32 28 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053b15265326132b281827152714271507142515341b2909270b17021709740b540954021306120b0845074b0838073607376328471547143715071407132707310 box27658_2_gram39_run0_eq (box27658_2_gram39_run32_eq)

def box27658_2_gram39 : Tree 12 := .close 60 0x96539562635265bab621b690b54061976097b296b6a56094b284b08491749253905340515341927043509740b540954065ba6497b1849053b15265326132b281827152714271507142515341b2909270b17021709740b540954021306120b0845074b0838073607376328471547143715071407132707310
private theorem box27658_2_gram39_checked : box27658_2_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram39_run (by decide +kernel)

def box27658_2_gram35 : Tree 12 := .split 6 0xb38421308071437032707310 1 7 (-110203046400327) box27658_2_gram36 box27658_2_gram39
private theorem box27658_2_gram35_checked : box27658_2_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram35_run box27658_2_gram35_left_eq box27658_2_gram35_right_eq box27658_2_gram36_checked box27658_2_gram39_checked

def box27658_2_gram33 : Tree 12 := .split 4 0x9174854197405471 0 7 (74860611466206) box27658_2_gram34 box27658_2_gram35
private theorem box27658_2_gram33_checked : box27658_2_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram33_run box27658_2_gram33_left_eq box27658_2_gram33_right_eq box27658_2_gram34_checked box27658_2_gram35_checked

def box27658_2_gram23 : Tree 12 := .split 0 0x0 1 7 (-116412361019357) box27658_2_gram24 box27658_2_gram33
private theorem box27658_2_gram23_checked : box27658_2_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram23_run box27658_2_gram23_left_eq box27658_2_gram23_right_eq box27658_2_gram24_checked box27658_2_gram33_checked

private def box27658_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram22_right.bind (run row27658Orientation.signs 9 0xb083b3844350607376328071507132707310))).map Grid.toRows)
private def box27658_2_gram40_run0 : Option (Grid 12) := box27658_2_gram40_run0Rows.map Grid.ofRows
private theorem box27658_2_gram40_run0_eq : (box27658_2_gram22_right.bind (run row27658Orientation.signs 9 0xb083b3844350607376328071507132707310)) = box27658_2_gram40_run0 := by decide +kernel

private theorem box27658_2_gram40_run : box27658_2_gram22_right.bind (run row27658Orientation.signs 9 0xb083b3844350607376328071507132707310) = box27658_2_gram40_run0 :=
  box27658_2_gram40_run0_eq

private def box27658_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram40_run0 0 0 1 7 (-116412361019357) false).map Grid.toRows)
private def box27658_2_gram40_left : Option (Grid 12) := box27658_2_gram40_leftRows.map Grid.ofRows
private theorem box27658_2_gram40_left_eq : splitChild? row27658Orientation.signs box27658_2_gram40_run0 0 0 1 7 (-116412361019357) false = box27658_2_gram40_left := by decide +kernel

private def box27658_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram40_run0 0 0 1 7 (-116412361019357) true).map Grid.toRows)
private def box27658_2_gram40_right : Option (Grid 12) := box27658_2_gram40_rightRows.map Grid.ofRows
private theorem box27658_2_gram40_right_eq : splitChild? row27658Orientation.signs box27658_2_gram40_run0 0 0 1 7 (-116412361019357) true = box27658_2_gram40_right := by decide +kernel

private def box27658_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram40_left.bind (run row27658Orientation.signs 32 0xa263a253a352a261a3b9a9b6b6a5a165b38465735273763261324371a35153413270b5407310a165b084657361732173763254715371437180715071703132707310))).map Grid.toRows)
private def box27658_2_gram41_run0 : Option (Grid 12) := box27658_2_gram41_run0Rows.map Grid.ofRows
private theorem box27658_2_gram41_run0_eq : (box27658_2_gram40_left.bind (run row27658Orientation.signs 32 0xa263a253a352a261a3b9a9b6b6a5a165b38465735273763261324371a35153413270b5407310a165b084657361732173763254715371437180715071703132707310)) = box27658_2_gram41_run0 := by decide +kernel

private def box27658_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram41_run0.bind (run row27658Orientation.signs 1 0xa263))).map Grid.toRows)
private def box27658_2_gram41_run32 : Option (Grid 12) := box27658_2_gram41_run32Rows.map Grid.ofRows
private theorem box27658_2_gram41_run32_eq : (box27658_2_gram41_run0.bind (run row27658Orientation.signs 1 0xa263)) = box27658_2_gram41_run32 := by decide +kernel

private theorem box27658_2_gram41_run : box27658_2_gram40_left.bind (run row27658Orientation.signs 33 0xa263a253a352a261a3b9a9b6b6a5a165b38465735273763261324371a35153413270b5407310a165b084657361732173763254715371437180715071703132707310) = box27658_2_gram41_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xa263a253a352a261a3b9a9b6b6a5a165b38465735273763261324371a35153413270b5407310a165b084657361732173763254715371437180715071703132707310 box27658_2_gram41_run0_eq (box27658_2_gram41_run32_eq)

def box27658_2_gram41 : Tree 12 := .close 33 0xa263a253a352a261a3b9a9b6b6a5a165b38465735273763261324371a35153413270b5407310a165b084657361732173763254715371437180715071703132707310
private theorem box27658_2_gram41_checked : box27658_2_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram41_run (by decide +kernel)

private def box27658_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram40_right.bind (run row27658Orientation.signs 6 0x854140314350547143715071))).map Grid.toRows)
private def box27658_2_gram42_run0 : Option (Grid 12) := box27658_2_gram42_run0Rows.map Grid.ofRows
private theorem box27658_2_gram42_run0_eq : (box27658_2_gram40_right.bind (run row27658Orientation.signs 6 0x854140314350547143715071)) = box27658_2_gram42_run0 := by decide +kernel

private theorem box27658_2_gram42_run : box27658_2_gram40_right.bind (run row27658Orientation.signs 6 0x854140314350547143715071) = box27658_2_gram42_run0 :=
  box27658_2_gram42_run0_eq

private def box27658_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram42_run0 0 0 0 7 (98503444083134) false).map Grid.toRows)
private def box27658_2_gram42_left : Option (Grid 12) := box27658_2_gram42_leftRows.map Grid.ofRows
private theorem box27658_2_gram42_left_eq : splitChild? row27658Orientation.signs box27658_2_gram42_run0 0 0 0 7 (98503444083134) false = box27658_2_gram42_left := by decide +kernel

private def box27658_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram42_run0 0 0 0 7 (98503444083134) true).map Grid.toRows)
private def box27658_2_gram42_right : Option (Grid 12) := box27658_2_gram42_rightRows.map Grid.ofRows
private theorem box27658_2_gram42_right_eq : splitChild? row27658Orientation.signs box27658_2_gram42_run0 0 0 0 7 (98503444083134) true = box27658_2_gram42_right := by decide +kernel

private def box27658_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram42_left.bind (run row27658Orientation.signs 6 0xb5409540b084507332707310))).map Grid.toRows)
private def box27658_2_gram43_run0 : Option (Grid 12) := box27658_2_gram43_run0Rows.map Grid.ofRows
private theorem box27658_2_gram43_run0_eq : (box27658_2_gram42_left.bind (run row27658Orientation.signs 6 0xb5409540b084507332707310)) = box27658_2_gram43_run0 := by decide +kernel

private theorem box27658_2_gram43_run : box27658_2_gram42_left.bind (run row27658Orientation.signs 6 0xb5409540b084507332707310) = box27658_2_gram43_run0 :=
  box27658_2_gram43_run0_eq

private def box27658_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram43_run0 0 0 1 7 (-110203046400327) false).map Grid.toRows)
private def box27658_2_gram43_left : Option (Grid 12) := box27658_2_gram43_leftRows.map Grid.ofRows
private theorem box27658_2_gram43_left_eq : splitChild? row27658Orientation.signs box27658_2_gram43_run0 0 0 1 7 (-110203046400327) false = box27658_2_gram43_left := by decide +kernel

private def box27658_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram43_run0 0 0 1 7 (-110203046400327) true).map Grid.toRows)
private def box27658_2_gram43_right : Option (Grid 12) := box27658_2_gram43_rightRows.map Grid.ofRows
private theorem box27658_2_gram43_right_eq : splitChild? row27658Orientation.signs box27658_2_gram43_run0 0 0 1 7 (-110203046400327) true = box27658_2_gram43_right := by decide +kernel

private def box27658_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram43_left.bind (run row27658Orientation.signs 32 0xa26565a3a253a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384617321735073905376328571847154714371507153414031437032707310))).map Grid.toRows)
private def box27658_2_gram44_run0 : Option (Grid 12) := box27658_2_gram44_run0Rows.map Grid.ofRows
private theorem box27658_2_gram44_run0_eq : (box27658_2_gram43_left.bind (run row27658Orientation.signs 32 0xa26565a3a253a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384617321735073905376328571847154714371507153414031437032707310)) = box27658_2_gram44_run0 := by decide +kernel

private theorem box27658_2_gram44_run : box27658_2_gram43_left.bind (run row27658Orientation.signs 32 0xa26565a3a253a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384617321735073905376328571847154714371507153414031437032707310) = box27658_2_gram44_run0 :=
  box27658_2_gram44_run0_eq

def box27658_2_gram44 : Tree 12 := .close 32 0xa26565a3a253a351a3b9a9b6b6a5a165b5936573527361325341954065bab584b384617321735073905376328571847154714371507153414031437032707310
private theorem box27658_2_gram44_checked : box27658_2_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram44_run (by decide +kernel)

private def box27658_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram43_right.bind (run row27658Orientation.signs 32 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062b352a052b2a6a296b6a5b290927065ba6097a9b6b6a5b59390539740954065bab593905365329540b084527390535341504140319540b3848471547143715071))).map Grid.toRows)
private def box27658_2_gram45_run0 : Option (Grid 12) := box27658_2_gram45_run0Rows.map Grid.ofRows
private theorem box27658_2_gram45_run0_eq : (box27658_2_gram43_right.bind (run row27658Orientation.signs 32 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062b352a052b2a6a296b6a5b290927065ba6097a9b6b6a5b59390539740954065bab593905365329540b084527390535341504140319540b3848471547143715071)) = box27658_2_gram45_run0 := by decide +kernel

private def box27658_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram45_run0.bind (run row27658Orientation.signs 14 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062))).map Grid.toRows)
private def box27658_2_gram45_run32 : Option (Grid 12) := box27658_2_gram45_run32Rows.map Grid.ofRows
private theorem box27658_2_gram45_run32_eq : (box27658_2_gram45_run0.bind (run row27658Orientation.signs 14 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062)) = box27658_2_gram45_run32 := by decide +kernel

private theorem box27658_2_gram45_run : box27658_2_gram43_right.bind (run row27658Orientation.signs 46 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062b352a052b2a6a296b6a5b290927065ba6097a9b6b6a5b59390539740954065bab593905365329540b084527390535341504140319540b3848471547143715071) = box27658_2_gram45_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062b352a052b2a6a296b6a5b290927065ba6097a9b6b6a5b59390539740954065bab593905365329540b084527390535341504140319540b3848471547143715071 box27658_2_gram45_run0_eq (box27658_2_gram45_run32_eq)

def box27658_2_gram45 : Tree 12 := .close 46 0x65a3a352a3b9a9b6a296b6a5b593b352a950954065bab2a5b593a062b352a052b2a6a296b6a5b290927065ba6097a9b6b6a5b59390539740954065bab593905365329540b084527390535341504140319540b3848471547143715071
private theorem box27658_2_gram45_checked : box27658_2_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram45_run (by decide +kernel)

def box27658_2_gram43 : Tree 12 := .split 6 0xb5409540b084507332707310 1 7 (-110203046400327) box27658_2_gram44 box27658_2_gram45
private theorem box27658_2_gram43_checked : box27658_2_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram42_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram43_run box27658_2_gram43_left_eq box27658_2_gram43_right_eq box27658_2_gram44_checked box27658_2_gram45_checked

private def box27658_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram42_right.bind (run row27658Orientation.signs 32 0xa263a253a3525341a321a3b9a9b6b6a54375b5936532a261a35153419540a165b3846573527361732173763261324371507153415041403143703270617021707310))).map Grid.toRows)
private def box27658_2_gram46_run0 : Option (Grid 12) := box27658_2_gram46_run0Rows.map Grid.ofRows
private theorem box27658_2_gram46_run0_eq : (box27658_2_gram42_right.bind (run row27658Orientation.signs 32 0xa263a253a3525341a321a3b9a9b6b6a54375b5936532a261a35153419540a165b3846573527361732173763261324371507153415041403143703270617021707310)) = box27658_2_gram46_run0 := by decide +kernel

private def box27658_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram46_run0.bind (run row27658Orientation.signs 1 0xa263))).map Grid.toRows)
private def box27658_2_gram46_run32 : Option (Grid 12) := box27658_2_gram46_run32Rows.map Grid.ofRows
private theorem box27658_2_gram46_run32_eq : (box27658_2_gram46_run0.bind (run row27658Orientation.signs 1 0xa263)) = box27658_2_gram46_run32 := by decide +kernel

private theorem box27658_2_gram46_run : box27658_2_gram42_right.bind (run row27658Orientation.signs 33 0xa263a253a3525341a321a3b9a9b6b6a54375b5936532a261a35153419540a165b3846573527361732173763261324371507153415041403143703270617021707310) = box27658_2_gram46_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xa263a253a3525341a321a3b9a9b6b6a54375b5936532a261a35153419540a165b3846573527361732173763261324371507153415041403143703270617021707310 box27658_2_gram46_run0_eq (box27658_2_gram46_run32_eq)

def box27658_2_gram46 : Tree 12 := .close 33 0xa263a253a3525341a321a3b9a9b6b6a54375b5936532a261a35153419540a165b3846573527361732173763261324371507153415041403143703270617021707310
private theorem box27658_2_gram46_checked : box27658_2_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram46_run (by decide +kernel)

def box27658_2_gram42 : Tree 12 := .split 6 0x854140314350547143715071 0 7 (98503444083134) box27658_2_gram43 box27658_2_gram46
private theorem box27658_2_gram42_checked : box27658_2_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram42_run box27658_2_gram42_left_eq box27658_2_gram42_right_eq box27658_2_gram43_checked box27658_2_gram46_checked

def box27658_2_gram40 : Tree 12 := .split 9 0xb083b3844350607376328071507132707310 1 7 (-116412361019357) box27658_2_gram41 box27658_2_gram42
private theorem box27658_2_gram40_checked : box27658_2_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram40_run box27658_2_gram40_left_eq box27658_2_gram40_right_eq box27658_2_gram41_checked box27658_2_gram42_checked

def box27658_2_gram22 : Tree 12 := .split 1 0x5471 0 7 (86682027774670) box27658_2_gram23 box27658_2_gram40
theorem box27658_2_gram22_checked : box27658_2_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram22_run box27658_2_gram22_left_eq box27658_2_gram22_right_eq box27658_2_gram23_checked box27658_2_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
