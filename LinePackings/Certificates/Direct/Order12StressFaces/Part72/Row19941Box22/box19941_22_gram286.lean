module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram256_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051))).map Grid.toRows)
private def box19941_22_gram286_run0 : Option (Grid 12) := box19941_22_gram286_run0Rows.map Grid.ofRows
private theorem box19941_22_gram286_run0_eq : (box19941_22_gram256_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051)) = box19941_22_gram286_run0 := by decide +kernel

private theorem box19941_22_gram286_run : box19941_22_gram256_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051) = box19941_22_gram286_run0 :=
  box19941_22_gram286_run0_eq

private def box19941_22_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram286_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram286_left : Option (Grid 12) := box19941_22_gram286_leftRows.map Grid.ofRows
private theorem box19941_22_gram286_left_eq : splitChild? row19941Orientation.signs box19941_22_gram286_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram286_left := by decide +kernel

private def box19941_22_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram286_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram286_right : Option (Grid 12) := box19941_22_gram286_rightRows.map Grid.ofRows
private theorem box19941_22_gram286_right_eq : splitChild? row19941Orientation.signs box19941_22_gram286_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram286_right := by decide +kernel

private def box19941_22_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram286_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731))).map Grid.toRows)
private def box19941_22_gram287_run0 : Option (Grid 12) := box19941_22_gram287_run0Rows.map Grid.ofRows
private theorem box19941_22_gram287_run0_eq : (box19941_22_gram286_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731)) = box19941_22_gram287_run0 := by decide +kernel

private theorem box19941_22_gram287_run : box19941_22_gram286_left.bind (run row19941Orientation.signs 5 0xb073708187b381b3b731) = box19941_22_gram287_run0 :=
  box19941_22_gram287_run0_eq

private def box19941_22_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram287_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram287_left : Option (Grid 12) := box19941_22_gram287_leftRows.map Grid.ofRows
private theorem box19941_22_gram287_left_eq : splitChild? row19941Orientation.signs box19941_22_gram287_run0 0 0 4 11 (48313523612990) false = box19941_22_gram287_left := by decide +kernel

private def box19941_22_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram287_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram287_right : Option (Grid 12) := box19941_22_gram287_rightRows.map Grid.ofRows
private theorem box19941_22_gram287_right_eq : splitChild? row19941Orientation.signs box19941_22_gram287_run0 0 0 4 11 (48313523612990) true = box19941_22_gram287_right := by decide +kernel

private def box19941_22_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram287_left.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532a5b1b0415041a031403184b0a630a130632043baa8b3a0b3b7a360526532a341b0415041403165206320a04360524351a0515041a531403143baa2b5a1b454b1))).map Grid.toRows)
private def box19941_22_gram288_run0 : Option (Grid 12) := box19941_22_gram288_run0Rows.map Grid.ofRows
private theorem box19941_22_gram288_run0_eq : (box19941_22_gram287_left.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532a5b1b0415041a031403184b0a630a130632043baa8b3a0b3b7a360526532a341b0415041403165206320a04360524351a0515041a531403143baa2b5a1b454b1)) = box19941_22_gram288_run0 := by decide +kernel

private def box19941_22_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram288_run0.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532))).map Grid.toRows)
private def box19941_22_gram288_run32 : Option (Grid 12) := box19941_22_gram288_run32Rows.map Grid.ofRows
private theorem box19941_22_gram288_run32_eq : (box19941_22_gram288_run0.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532)) = box19941_22_gram288_run32 := by decide +kernel

private def box19941_22_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram288_run32.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062))).map Grid.toRows)
private def box19941_22_gram288_run64 : Option (Grid 12) := box19941_22_gram288_run64Rows.map Grid.ofRows
private theorem box19941_22_gram288_run64_eq : (box19941_22_gram288_run32.bind (run row19941Orientation.signs 32 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062)) = box19941_22_gram288_run64 := by decide +kernel

private def box19941_22_gram288_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram288_run64.bind (run row19941Orientation.signs 1 0xa0b3))).map Grid.toRows)
private def box19941_22_gram288_run96 : Option (Grid 12) := box19941_22_gram288_run96Rows.map Grid.ofRows
private theorem box19941_22_gram288_run96_eq : (box19941_22_gram288_run64.bind (run row19941Orientation.signs 1 0xa0b3)) = box19941_22_gram288_run96 := by decide +kernel

private theorem box19941_22_gram288_run : box19941_22_gram287_left.bind (run row19941Orientation.signs 97 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532a5b1b0415041a031403184b0a630a130632043baa8b3a0b3b7a360526532a341b0415041403165206320a04360524351a0515041a531403143baa2b5a1b454b1) = box19941_22_gram288_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532a5b1b0415041a031403184b0a630a130632043baa8b3a0b3b7a360526532a341b0415041403165206320a04360524351a0515041a531403143baa2b5a1b454b1 box19941_22_gram288_run0_eq (run_from_eq row19941Orientation.signs 32 33 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532 box19941_22_gram288_run32_eq (run_from_eq row19941Orientation.signs 32 1 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062 box19941_22_gram288_run64_eq (box19941_22_gram288_run96_eq)))

private def box19941_22_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram288_run96 0 0 1 11 (105357406632722) false).map Grid.toRows)
private def box19941_22_gram288_left : Option (Grid 12) := box19941_22_gram288_leftRows.map Grid.ofRows
private theorem box19941_22_gram288_left_eq : splitChild? row19941Orientation.signs box19941_22_gram288_run96 0 0 1 11 (105357406632722) false = box19941_22_gram288_left := by decide +kernel

private def box19941_22_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram288_run96 0 0 1 11 (105357406632722) true).map Grid.toRows)
private def box19941_22_gram288_right : Option (Grid 12) := box19941_22_gram288_rightRows.map Grid.ofRows
private theorem box19941_22_gram288_right_eq : splitChild? row19941Orientation.signs box19941_22_gram288_run96 0 0 1 11 (105357406632722) true = box19941_22_gram288_right := by decide +kernel

private def box19941_22_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram288_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a263653264b063b032a0a260b630a63060b4b654a0b3b0a3605254b150b1b051a03164b0b680a1306520))).map Grid.toRows)
private def box19941_22_gram289_run0 : Option (Grid 12) := box19941_22_gram289_run0Rows.map Grid.ofRows
private theorem box19941_22_gram289_run0_eq : (box19941_22_gram288_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a263653264b063b032a0a260b630a63060b4b654a0b3b0a3605254b150b1b051a03164b0b680a1306520)) = box19941_22_gram289_run0 := by decide +kernel

private theorem box19941_22_gram289_run : box19941_22_gram288_left.bind (run row19941Orientation.signs 26 0x429642b592659564b2a3a263653264b063b032a0a260b630a63060b4b654a0b3b0a3605254b150b1b051a03164b0b680a1306520) = box19941_22_gram289_run0 :=
  box19941_22_gram289_run0_eq

def box19941_22_gram289 : Tree 12 := .close 26 0x429642b592659564b2a3a263653264b063b032a0a260b630a63060b4b654a0b3b0a3605254b150b1b051a03164b0b680a1306520
private theorem box19941_22_gram289_checked : box19941_22_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram288_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram289_run (by decide +kernel)

private def box19941_22_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram288_right.bind (run row19941Orientation.signs 12 0xa031a360a1306320a1b4a0b3605250b1b051b341b0416520))).map Grid.toRows)
private def box19941_22_gram290_run0 : Option (Grid 12) := box19941_22_gram290_run0Rows.map Grid.ofRows
private theorem box19941_22_gram290_run0_eq : (box19941_22_gram288_right.bind (run row19941Orientation.signs 12 0xa031a360a1306320a1b4a0b3605250b1b051b341b0416520)) = box19941_22_gram290_run0 := by decide +kernel

private theorem box19941_22_gram290_run : box19941_22_gram288_right.bind (run row19941Orientation.signs 12 0xa031a360a1306320a1b4a0b3605250b1b051b341b0416520) = box19941_22_gram290_run0 :=
  box19941_22_gram290_run0_eq

def box19941_22_gram290 : Tree 12 := .close 12 0xa031a360a1306320a1b4a0b3605250b1b051b341b0416520
private theorem box19941_22_gram290_checked : box19941_22_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram288_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram290_run (by decide +kernel)

def box19941_22_gram288 : Tree 12 := .split 97 0xa0b350626052b05160b450b48694b0a380a35062b051a03184b064b0b680a13060b48694a0b3b0a380a35062b051a03184b064b0b680a13060b48694a0b380a35062b05160b45062a03184b064b0b680a13060b4869480a3a03184b064b0b6a7a630a13060b480a3a253b6719541a03164b0a1306320b6a79184a5b3615260526532a5b1b0415041a031403184b0a630a130632043baa8b3a0b3b7a360526532a341b0415041403165206320a04360524351a0515041a531403143baa2b5a1b454b1 1 11 (105357406632722) box19941_22_gram289 box19941_22_gram290
private theorem box19941_22_gram288_checked : box19941_22_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram287_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram288_run box19941_22_gram288_left_eq box19941_22_gram288_right_eq box19941_22_gram289_checked box19941_22_gram290_checked

private def box19941_22_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram287_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4))).map Grid.toRows)
private def box19941_22_gram291_run0 : Option (Grid 12) := box19941_22_gram291_run0Rows.map Grid.ofRows
private theorem box19941_22_gram291_run0_eq : (box19941_22_gram287_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4)) = box19941_22_gram291_run0 := by decide +kernel

private theorem box19941_22_gram291_run : box19941_22_gram287_right.bind (run row19941Orientation.signs 2 0xa2b5a5b4) = box19941_22_gram291_run0 :=
  box19941_22_gram291_run0_eq

private def box19941_22_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram291_run0 0 0 1 11 (105357406632722) false).map Grid.toRows)
private def box19941_22_gram291_left : Option (Grid 12) := box19941_22_gram291_leftRows.map Grid.ofRows
private theorem box19941_22_gram291_left_eq : splitChild? row19941Orientation.signs box19941_22_gram291_run0 0 0 1 11 (105357406632722) false = box19941_22_gram291_left := by decide +kernel

private def box19941_22_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram291_run0 0 0 1 11 (105357406632722) true).map Grid.toRows)
private def box19941_22_gram291_right : Option (Grid 12) := box19941_22_gram291_rightRows.map Grid.ofRows
private theorem box19941_22_gram291_right_eq : splitChild? row19941Orientation.signs box19941_22_gram291_run0 0 0 1 11 (105357406632722) true = box19941_22_gram291_right := by decide +kernel

private def box19941_22_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram291_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051))).map Grid.toRows)
private def box19941_22_gram292_run0 : Option (Grid 12) := box19941_22_gram292_run0Rows.map Grid.ofRows
private theorem box19941_22_gram292_run0_eq : (box19941_22_gram291_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051)) = box19941_22_gram292_run0 := by decide +kernel

private theorem box19941_22_gram292_run : box19941_22_gram291_left.bind (run row19941Orientation.signs 6 0x6571612074ba605250b1b051) = box19941_22_gram292_run0 :=
  box19941_22_gram292_run0_eq

private def box19941_22_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram292_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram292_left : Option (Grid 12) := box19941_22_gram292_leftRows.map Grid.ofRows
private theorem box19941_22_gram292_left_eq : splitChild? row19941Orientation.signs box19941_22_gram292_run0 0 0 4 11 (59722300216936) false = box19941_22_gram292_left := by decide +kernel

private def box19941_22_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram292_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram292_right : Option (Grid 12) := box19941_22_gram292_rightRows.map Grid.ofRows
private theorem box19941_22_gram292_right_eq : splitChild? row19941Orientation.signs box19941_22_gram292_run0 0 0 4 11 (59722300216936) true = box19941_22_gram292_right := by decide +kernel

private def box19941_22_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram292_left.bind (run row19941Orientation.signs 23 0xb6a7b754a632a63063207453a25360526532a3415041403184b0632070b44351a051403175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram293_run0 : Option (Grid 12) := box19941_22_gram293_run0Rows.map Grid.ofRows
private theorem box19941_22_gram293_run0_eq : (box19941_22_gram292_left.bind (run row19941Orientation.signs 23 0xb6a7b754a632a63063207453a25360526532a3415041403184b0632070b44351a051403175ba43baa5b4a1b454b1)) = box19941_22_gram293_run0 := by decide +kernel

private theorem box19941_22_gram293_run : box19941_22_gram292_left.bind (run row19941Orientation.signs 23 0xb6a7b754a632a63063207453a25360526532a3415041403184b0632070b44351a051403175ba43baa5b4a1b454b1) = box19941_22_gram293_run0 :=
  box19941_22_gram293_run0_eq

private def box19941_22_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram293_run0 0 0 3 11 (-105330522290386) false).map Grid.toRows)
private def box19941_22_gram293_left : Option (Grid 12) := box19941_22_gram293_leftRows.map Grid.ofRows
private theorem box19941_22_gram293_left_eq : splitChild? row19941Orientation.signs box19941_22_gram293_run0 0 0 3 11 (-105330522290386) false = box19941_22_gram293_left := by decide +kernel

private def box19941_22_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram293_run0 0 0 3 11 (-105330522290386) true).map Grid.toRows)
private def box19941_22_gram293_right : Option (Grid 12) := box19941_22_gram293_rightRows.map Grid.ofRows
private theorem box19941_22_gram293_right_eq : splitChild? row19941Orientation.signs box19941_22_gram293_run0 0 0 3 11 (-105330522290386) true = box19941_22_gram293_right := by decide +kernel

private def box19941_22_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram293_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062605292719761726184b063b07260612061b460b49174b654a8b370b3653263b19781a341b0415041403164b0612074ba43bab6a760b4918487b381b343b1b671b731))).map Grid.toRows)
private def box19941_22_gram294_run0 : Option (Grid 12) := box19941_22_gram294_run0Rows.map Grid.ofRows
private theorem box19941_22_gram294_run0_eq : (box19941_22_gram293_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062605292719761726184b063b07260612061b460b49174b654a8b370b3653263b19781a341b0415041403164b0612074ba43bab6a760b4918487b381b343b1b671b731)) = box19941_22_gram294_run0 := by decide +kernel

private def box19941_22_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram294_run0.bind (run row19941Orientation.signs 5 0x809480a3a06390626052))).map Grid.toRows)
private def box19941_22_gram294_run32 : Option (Grid 12) := box19941_22_gram294_run32Rows.map Grid.ofRows
private theorem box19941_22_gram294_run32_eq : (box19941_22_gram294_run0.bind (run row19941Orientation.signs 5 0x809480a3a06390626052)) = box19941_22_gram294_run32 := by decide +kernel

private theorem box19941_22_gram294_run : box19941_22_gram293_left.bind (run row19941Orientation.signs 37 0x809480a3a0639062605292719761726184b063b07260612061b460b49174b654a8b370b3653263b19781a341b0415041403164b0612074ba43bab6a760b4918487b381b343b1b671b731) = box19941_22_gram294_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x809480a3a0639062605292719761726184b063b07260612061b460b49174b654a8b370b3653263b19781a341b0415041403164b0612074ba43bab6a760b4918487b381b343b1b671b731 box19941_22_gram294_run0_eq (box19941_22_gram294_run32_eq)

def box19941_22_gram294 : Tree 12 := .close 37 0x809480a3a0639062605292719761726184b063b07260612061b460b49174b654a8b370b3653263b19781a341b0415041403164b0612074ba43bab6a760b4918487b381b343b1b671b731
private theorem box19941_22_gram294_checked : box19941_22_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram293_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram294_run (by decide +kernel)

private def box19941_22_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram293_right.bind (run row19941Orientation.signs 30 0xb0a3a073a36263b0b63063203210b6a721b560b4b253a253605265325341b04150414031b730a63021306320321043ba21b560b4a5b3a0b3b0a3b253))).map Grid.toRows)
private def box19941_22_gram295_run0 : Option (Grid 12) := box19941_22_gram295_run0Rows.map Grid.ofRows
private theorem box19941_22_gram295_run0_eq : (box19941_22_gram293_right.bind (run row19941Orientation.signs 30 0xb0a3a073a36263b0b63063203210b6a721b560b4b253a253605265325341b04150414031b730a63021306320321043ba21b560b4a5b3a0b3b0a3b253)) = box19941_22_gram295_run0 := by decide +kernel

private theorem box19941_22_gram295_run : box19941_22_gram293_right.bind (run row19941Orientation.signs 30 0xb0a3a073a36263b0b63063203210b6a721b560b4b253a253605265325341b04150414031b730a63021306320321043ba21b560b4a5b3a0b3b0a3b253) = box19941_22_gram295_run0 :=
  box19941_22_gram295_run0_eq

def box19941_22_gram295 : Tree 12 := .close 30 0xb0a3a073a36263b0b63063203210b6a721b560b4b253a253605265325341b04150414031b730a63021306320321043ba21b560b4a5b3a0b3b0a3b253
private theorem box19941_22_gram295_checked : box19941_22_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram293_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram295_run (by decide +kernel)

def box19941_22_gram293 : Tree 12 := .split 23 0xb6a7b754a632a63063207453a25360526532a3415041403184b0632070b44351a051403175ba43baa5b4a1b454b1 3 11 (-105330522290386) box19941_22_gram294 box19941_22_gram295
private theorem box19941_22_gram293_checked : box19941_22_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram292_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram293_run box19941_22_gram293_left_eq box19941_22_gram293_right_eq box19941_22_gram294_checked box19941_22_gram295_checked

private def box19941_22_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram292_right.bind (run row19941Orientation.signs 24 0xb6a7b754a653a2536052653250b1b341a341403184b06320b0734351a051703174ba43ba71baa5b475b4a1b470b454b1))).map Grid.toRows)
private def box19941_22_gram296_run0 : Option (Grid 12) := box19941_22_gram296_run0Rows.map Grid.ofRows
private theorem box19941_22_gram296_run0_eq : (box19941_22_gram292_right.bind (run row19941Orientation.signs 24 0xb6a7b754a653a2536052653250b1b341a341403184b06320b0734351a051703174ba43ba71baa5b475b4a1b470b454b1)) = box19941_22_gram296_run0 := by decide +kernel

private theorem box19941_22_gram296_run : box19941_22_gram292_right.bind (run row19941Orientation.signs 24 0xb6a7b754a653a2536052653250b1b341a341403184b06320b0734351a051703174ba43ba71baa5b475b4a1b470b454b1) = box19941_22_gram296_run0 :=
  box19941_22_gram296_run0_eq

private def box19941_22_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram296_run0 0 0 3 11 (-104478352040656) false).map Grid.toRows)
private def box19941_22_gram296_left : Option (Grid 12) := box19941_22_gram296_leftRows.map Grid.ofRows
private theorem box19941_22_gram296_left_eq : splitChild? row19941Orientation.signs box19941_22_gram296_run0 0 0 3 11 (-104478352040656) false = box19941_22_gram296_left := by decide +kernel

private def box19941_22_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram296_run0 0 0 3 11 (-104478352040656) true).map Grid.toRows)
private def box19941_22_gram296_right : Option (Grid 12) := box19941_22_gram296_rightRows.map Grid.ofRows
private theorem box19941_22_gram296_right_eq : splitChild? row19941Orientation.signs box19941_22_gram296_run0 0 0 3 11 (-104478352040656) true = box19941_22_gram296_right := by decide +kernel

private def box19941_22_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram296_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043bab6a761b460b4917487b370b3b0736052a63250b197816381b671b341a341403164b0a630612074ba43bab6a761b460b4918487b381b3b07343b1b671b73164b0))).map Grid.toRows)
private def box19941_22_gram297_run0 : Option (Grid 12) := box19941_22_gram297_run0Rows.map Grid.ofRows
private theorem box19941_22_gram297_run0_eq : (box19941_22_gram296_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043bab6a761b460b4917487b370b3b0736052a63250b197816381b671b341a341403164b0a630612074ba43bab6a761b460b4918487b381b3b07343b1b671b73164b0)) = box19941_22_gram297_run0 := by decide +kernel

private def box19941_22_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram297_run0.bind (run row19941Orientation.signs 30 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043ba))).map Grid.toRows)
private def box19941_22_gram297_run32 : Option (Grid 12) := box19941_22_gram297_run32Rows.map Grid.ofRows
private theorem box19941_22_gram297_run32_eq : (box19941_22_gram297_run0.bind (run row19941Orientation.signs 30 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043ba)) = box19941_22_gram297_run32 := by decide +kernel

private theorem box19941_22_gram297_run : box19941_22_gram296_left.bind (run row19941Orientation.signs 62 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043bab6a761b460b4917487b370b3b0736052a63250b197816381b671b341a341403164b0a630612074ba43bab6a761b460b4918487b381b3b07343b1b671b73164b0) = box19941_22_gram297_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043bab6a761b460b4917487b370b3b0736052a63250b197816381b671b341a341403164b0a630612074ba43bab6a761b460b4918487b381b3b07343b1b671b73164b0 box19941_22_gram297_run0_eq (box19941_22_gram297_run32_eq)

def box19941_22_gram297 : Tree 12 := .close 62 0x809480739062605292b150b1403184b0b98043bab26560b49174b65487b3b073807390626052653263b150b192719761b3419041403164b0612043bab6a761b460b4917487b370b3b0736052a63250b197816381b671b341a341403164b0a630612074ba43bab6a761b460b4918487b381b3b07343b1b671b73164b0
private theorem box19941_22_gram297_checked : box19941_22_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram296_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram297_run (by decide +kernel)

private def box19941_22_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram296_right.bind (run row19941Orientation.signs 31 0xa362a34163b0a2b3b2535362b632b6714351b2512130632061203210b6a721b5b754b25353626052a632603250b121306320321074ba21b575b4b073b253))).map Grid.toRows)
private def box19941_22_gram298_run0 : Option (Grid 12) := box19941_22_gram298_run0Rows.map Grid.ofRows
private theorem box19941_22_gram298_run0_eq : (box19941_22_gram296_right.bind (run row19941Orientation.signs 31 0xa362a34163b0a2b3b2535362b632b6714351b2512130632061203210b6a721b5b754b25353626052a632603250b121306320321074ba21b575b4b073b253)) = box19941_22_gram298_run0 := by decide +kernel

private theorem box19941_22_gram298_run : box19941_22_gram296_right.bind (run row19941Orientation.signs 31 0xa362a34163b0a2b3b2535362b632b6714351b2512130632061203210b6a721b5b754b25353626052a632603250b121306320321074ba21b575b4b073b253) = box19941_22_gram298_run0 :=
  box19941_22_gram298_run0_eq

def box19941_22_gram298 : Tree 12 := .close 31 0xa362a34163b0a2b3b2535362b632b6714351b2512130632061203210b6a721b5b754b25353626052a632603250b121306320321074ba21b575b4b073b253
private theorem box19941_22_gram298_checked : box19941_22_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram296_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram298_run (by decide +kernel)

def box19941_22_gram296 : Tree 12 := .split 24 0xb6a7b754a653a2536052653250b1b341a341403184b06320b0734351a051703174ba43ba71baa5b475b4a1b470b454b1 3 11 (-104478352040656) box19941_22_gram297 box19941_22_gram298
private theorem box19941_22_gram296_checked : box19941_22_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram292_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram296_run box19941_22_gram296_left_eq box19941_22_gram296_right_eq box19941_22_gram297_checked box19941_22_gram298_checked

def box19941_22_gram292 : Tree 12 := .split 6 0x6571612074ba605250b1b051 4 11 (59722300216936) box19941_22_gram293 box19941_22_gram296
private theorem box19941_22_gram292_checked : box19941_22_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram291_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram292_run box19941_22_gram292_left_eq box19941_22_gram292_right_eq box19941_22_gram293_checked box19941_22_gram296_checked

private def box19941_22_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram291_right.bind (run row19941Orientation.signs 32 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052b671b3415041403164b0612043bab6a7a653605265327081a051b341a341504140316520632074ba43baa5b4a1b481b3605254b143b150b1b051b341b731b031))).map Grid.toRows)
private def box19941_22_gram299_run0 : Option (Grid 12) := box19941_22_gram299_run0Rows.map Grid.ofRows
private theorem box19941_22_gram299_run0_eq : (box19941_22_gram291_right.bind (run row19941Orientation.signs 32 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052b671b3415041403164b0612043bab6a7a653605265327081a051b341a341504140316520632074ba43baa5b4a1b481b3605254b143b150b1b051b341b731b031)) = box19941_22_gram299_run0 := by decide +kernel

private def box19941_22_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram299_run0.bind (run row19941Orientation.signs 31 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052))).map Grid.toRows)
private def box19941_22_gram299_run32 : Option (Grid 12) := box19941_22_gram299_run32Rows.map Grid.ofRows
private theorem box19941_22_gram299_run32_eq : (box19941_22_gram299_run0.bind (run row19941Orientation.signs 31 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052)) = box19941_22_gram299_run32 := by decide +kernel

private theorem box19941_22_gram299_run : box19941_22_gram291_right.bind (run row19941Orientation.signs 63 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052b671b3415041403164b0612043bab6a7a653605265327081a051b341a341504140316520632074ba43baa5b4a1b481b3605254b143b150b1b051b341b731b031) = box19941_22_gram299_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052b671b3415041403164b0612043bab6a7a653605265327081a051b341a341504140316520632074ba43baa5b4a1b481b3605254b143b150b1b051b341b731b031 box19941_22_gram299_run0_eq (box19941_22_gram299_run32_eq)

private def box19941_22_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram299_run32 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram299_left : Option (Grid 12) := box19941_22_gram299_leftRows.map Grid.ofRows
private theorem box19941_22_gram299_left_eq : splitChild? row19941Orientation.signs box19941_22_gram299_run32 0 0 4 11 (59722300216936) false = box19941_22_gram299_left := by decide +kernel

private def box19941_22_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram299_run32 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram299_right : Option (Grid 12) := box19941_22_gram299_rightRows.map Grid.ofRows
private theorem box19941_22_gram299_right_eq : splitChild? row19941Orientation.signs box19941_22_gram299_run32 0 0 4 11 (59722300216936) true = box19941_22_gram299_right := by decide +kernel

private def box19941_22_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram299_left.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a65350626532b341a3415341403163b0b63043ba6375a5b475b4a1b460b4b6546052653254b143b150b16381b341b04164b06120))).map Grid.toRows)
private def box19941_22_gram300_run0 : Option (Grid 12) := box19941_22_gram300_run0Rows.map Grid.ofRows
private theorem box19941_22_gram300_run0_eq : (box19941_22_gram299_left.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a65350626532b341a3415341403163b0b63043ba6375a5b475b4a1b460b4b6546052653254b143b150b16381b341b04164b06120)) = box19941_22_gram300_run0 := by decide +kernel

private def box19941_22_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram300_run0.bind (run row19941Orientation.signs 1 0x2065))).map Grid.toRows)
private def box19941_22_gram300_run32 : Option (Grid 12) := box19941_22_gram300_run32Rows.map Grid.ofRows
private theorem box19941_22_gram300_run32_eq : (box19941_22_gram300_run0.bind (run row19941Orientation.signs 1 0x2065)) = box19941_22_gram300_run32 := by decide +kernel

private theorem box19941_22_gram300_run : box19941_22_gram299_left.bind (run row19941Orientation.signs 33 0x206560b450b4b6a365a3b0a3a063a65350626532b341a3415341403163b0b63043ba6375a5b475b4a1b460b4b6546052653254b143b150b16381b341b04164b06120) = box19941_22_gram300_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x206560b450b4b6a365a3b0a3a063a65350626532b341a3415341403163b0b63043ba6375a5b475b4a1b460b4b6546052653254b143b150b16381b341b04164b06120 box19941_22_gram300_run0_eq (box19941_22_gram300_run32_eq)

def box19941_22_gram300 : Tree 12 := .close 33 0x206560b450b4b6a365a3b0a3a063a65350626532b341a3415341403163b0b63043ba6375a5b475b4a1b460b4b6546052653254b143b150b16381b341b04164b06120
private theorem box19941_22_gram300_checked : box19941_22_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram299_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram300_run (by decide +kernel)

private def box19941_22_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram299_right.bind (run row19941Orientation.signs 26 0xa073a043a362a34163b0b630637575b460b4a2536052653263814351b341a3415341b0415041403174ba43baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_22_gram301_run0 : Option (Grid 12) := box19941_22_gram301_run0Rows.map Grid.ofRows
private theorem box19941_22_gram301_run0_eq : (box19941_22_gram299_right.bind (run row19941Orientation.signs 26 0xa073a043a362a34163b0b630637575b460b4a2536052653263814351b341a3415341b0415041403174ba43baa5b4a1b454b1b341)) = box19941_22_gram301_run0 := by decide +kernel

private theorem box19941_22_gram301_run : box19941_22_gram299_right.bind (run row19941Orientation.signs 26 0xa073a043a362a34163b0b630637575b460b4a2536052653263814351b341a3415341b0415041403174ba43baa5b4a1b454b1b341) = box19941_22_gram301_run0 :=
  box19941_22_gram301_run0_eq

def box19941_22_gram301 : Tree 12 := .close 26 0xa073a043a362a34163b0b630637575b460b4a2536052653263814351b341a3415341b0415041403174ba43baa5b4a1b454b1b341
private theorem box19941_22_gram301_checked : box19941_22_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram299_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram301_run (by decide +kernel)

def box19941_22_gram299 : Tree 12 := .split 63 0x61b460b4403164b043bab6a781b3b0736052b671b34150414031a630612043ba60b460526381b671b34150414031612043ba61b460b481b3a0b3b0736052b671b3415041403164b0612043bab6a7a653605265327081a051b341a341504140316520632074ba43baa5b4a1b481b3605254b143b150b1b051b341b731b031 4 11 (59722300216936) box19941_22_gram300 box19941_22_gram301
private theorem box19941_22_gram299_checked : box19941_22_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram291_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram299_run box19941_22_gram299_left_eq box19941_22_gram299_right_eq box19941_22_gram300_checked box19941_22_gram301_checked

def box19941_22_gram291 : Tree 12 := .split 2 0xa2b5a5b4 1 11 (105357406632722) box19941_22_gram292 box19941_22_gram299
private theorem box19941_22_gram291_checked : box19941_22_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram287_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram291_run box19941_22_gram291_left_eq box19941_22_gram291_right_eq box19941_22_gram292_checked box19941_22_gram299_checked

def box19941_22_gram287 : Tree 12 := .split 5 0xb073708187b381b3b731 4 11 (48313523612990) box19941_22_gram288 box19941_22_gram291
private theorem box19941_22_gram287_checked : box19941_22_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram287_run box19941_22_gram287_left_eq box19941_22_gram287_right_eq box19941_22_gram288_checked box19941_22_gram291_checked

private def box19941_22_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram286_right.bind (run row19941Orientation.signs 32 0x3120327663a5a5b4a5b372b3a653b253215353626532a3516320321021b5a5b3b2535362605250212130321021b5b2535362a5322130321021b5a2b3b25353626532213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_22_gram302_run0 : Option (Grid 12) := box19941_22_gram302_run0Rows.map Grid.ofRows
private theorem box19941_22_gram302_run0_eq : (box19941_22_gram286_right.bind (run row19941Orientation.signs 32 0x3120327663a5a5b4a5b372b3a653b253215353626532a3516320321021b5a5b3b2535362605250212130321021b5b2535362a5322130321021b5a2b3b25353626532213063203210a2b521b5b253)) = box19941_22_gram302_run0 := by decide +kernel

private def box19941_22_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram302_run0.bind (run row19941Orientation.signs 7 0x3120327663a5a5b4a5b372b3a653))).map Grid.toRows)
private def box19941_22_gram302_run32 : Option (Grid 12) := box19941_22_gram302_run32Rows.map Grid.ofRows
private theorem box19941_22_gram302_run32_eq : (box19941_22_gram302_run0.bind (run row19941Orientation.signs 7 0x3120327663a5a5b4a5b372b3a653)) = box19941_22_gram302_run32 := by decide +kernel

private theorem box19941_22_gram302_run : box19941_22_gram286_right.bind (run row19941Orientation.signs 39 0x3120327663a5a5b4a5b372b3a653b253215353626532a3516320321021b5a5b3b2535362605250212130321021b5b2535362a5322130321021b5a2b3b25353626532213063203210a2b521b5b253) = box19941_22_gram302_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x3120327663a5a5b4a5b372b3a653b253215353626532a3516320321021b5a5b3b2535362605250212130321021b5b2535362a5322130321021b5a2b3b25353626532213063203210a2b521b5b253 box19941_22_gram302_run0_eq (box19941_22_gram302_run32_eq)

def box19941_22_gram302 : Tree 12 := .close 39 0x3120327663a5a5b4a5b372b3a653b253215353626532a3516320321021b5a5b3b2535362605250212130321021b5b2535362a5322130321021b5a2b3b25353626532213063203210a2b521b5b253
private theorem box19941_22_gram302_checked : box19941_22_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram302_run (by decide +kernel)

def box19941_22_gram286 : Tree 12 := .split 6 0xa3414351a1b454b1b251b051 3 11 (-93948630028777) box19941_22_gram287 box19941_22_gram302
theorem box19941_22_gram286_checked : box19941_22_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram256_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram286_run box19941_22_gram286_left_eq box19941_22_gram286_right_eq box19941_22_gram287_checked box19941_22_gram302_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
