module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram154_run : box19941_26_gram153_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram153_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram153_left

private def box19941_26_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram153_left 0 0 1 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram154_left : Option (Grid 12) := box19941_26_gram154_leftRows.map Grid.ofRows
private theorem box19941_26_gram154_left_eq : splitChild? row19941Orientation.signs box19941_26_gram153_left 0 0 1 11 (95592158019744) false = box19941_26_gram154_left := by decide +kernel

private def box19941_26_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram153_left 0 0 1 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram154_right : Option (Grid 12) := box19941_26_gram154_rightRows.map Grid.ofRows
private theorem box19941_26_gram154_right_eq : splitChild? row19941Orientation.signs box19941_26_gram153_left 0 0 1 11 (95592158019744) true = box19941_26_gram154_right := by decide +kernel

private theorem box19941_26_gram155_run : box19941_26_gram154_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram154_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram154_left

private def box19941_26_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram154_left 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram155_left : Option (Grid 12) := box19941_26_gram155_leftRows.map Grid.ofRows
private theorem box19941_26_gram155_left_eq : splitChild? row19941Orientation.signs box19941_26_gram154_left 0 0 4 11 (50318914074800) false = box19941_26_gram155_left := by decide +kernel

private def box19941_26_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram154_left 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram155_right : Option (Grid 12) := box19941_26_gram155_rightRows.map Grid.ofRows
private theorem box19941_26_gram155_right_eq : splitChild? row19941Orientation.signs box19941_26_gram154_left 0 0 4 11 (50318914074800) true = box19941_26_gram155_right := by decide +kernel

private def box19941_26_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram155_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_26_gram156_run0 : Option (Grid 12) := box19941_26_gram156_run0Rows.map Grid.ofRows
private theorem box19941_26_gram156_run0_eq : (box19941_26_gram155_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_26_gram156_run0 := by decide +kernel

private theorem box19941_26_gram156_run : box19941_26_gram155_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_26_gram156_run0 :=
  box19941_26_gram156_run0_eq

private def box19941_26_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram156_run0 0 0 3 11 (-131608849248599) false).map Grid.toRows)
private def box19941_26_gram156_left : Option (Grid 12) := box19941_26_gram156_leftRows.map Grid.ofRows
private theorem box19941_26_gram156_left_eq : splitChild? row19941Orientation.signs box19941_26_gram156_run0 0 0 3 11 (-131608849248599) false = box19941_26_gram156_left := by decide +kernel

private def box19941_26_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram156_run0 0 0 3 11 (-131608849248599) true).map Grid.toRows)
private def box19941_26_gram156_right : Option (Grid 12) := box19941_26_gram156_rightRows.map Grid.ofRows
private theorem box19941_26_gram156_right_eq : splitChild? row19941Orientation.signs box19941_26_gram156_run0 0 0 3 11 (-131608849248599) true = box19941_26_gram156_right := by decide +kernel

private def box19941_26_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram156_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram157_run0 : Option (Grid 12) := box19941_26_gram157_run0Rows.map Grid.ofRows
private theorem box19941_26_gram157_run0_eq : (box19941_26_gram156_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram157_run0 := by decide +kernel

private theorem box19941_26_gram157_run : box19941_26_gram156_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram157_run0 :=
  box19941_26_gram157_run0_eq

def box19941_26_gram157 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram157_checked : box19941_26_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram156_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram157_run (by decide +kernel)

private def box19941_26_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram156_right.bind (run row19941Orientation.signs 7 0x657171838173b073708187b381b3))).map Grid.toRows)
private def box19941_26_gram158_run0 : Option (Grid 12) := box19941_26_gram158_run0Rows.map Grid.ofRows
private theorem box19941_26_gram158_run0_eq : (box19941_26_gram156_right.bind (run row19941Orientation.signs 7 0x657171838173b073708187b381b3)) = box19941_26_gram158_run0 := by decide +kernel

private theorem box19941_26_gram158_run : box19941_26_gram156_right.bind (run row19941Orientation.signs 7 0x657171838173b073708187b381b3) = box19941_26_gram158_run0 :=
  box19941_26_gram158_run0_eq

private def box19941_26_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram158_run0 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram158_left : Option (Grid 12) := box19941_26_gram158_leftRows.map Grid.ofRows
private theorem box19941_26_gram158_left_eq : splitChild? row19941Orientation.signs box19941_26_gram158_run0 0 0 1 11 (84273847033508) false = box19941_26_gram158_left := by decide +kernel

private def box19941_26_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram158_run0 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram158_right : Option (Grid 12) := box19941_26_gram158_rightRows.map Grid.ofRows
private theorem box19941_26_gram158_right_eq : splitChild? row19941Orientation.signs box19941_26_gram158_run0 0 0 1 11 (84273847033508) true = box19941_26_gram158_right := by decide +kernel

private def box19941_26_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram158_left.bind (run row19941Orientation.signs 15 0x6320a8b360526532a34165206320a2b56052a5b143b150b1b251b051b731))).map Grid.toRows)
private def box19941_26_gram159_run0 : Option (Grid 12) := box19941_26_gram159_run0Rows.map Grid.ofRows
private theorem box19941_26_gram159_run0_eq : (box19941_26_gram158_left.bind (run row19941Orientation.signs 15 0x6320a8b360526532a34165206320a2b56052a5b143b150b1b251b051b731)) = box19941_26_gram159_run0 := by decide +kernel

private theorem box19941_26_gram159_run : box19941_26_gram158_left.bind (run row19941Orientation.signs 15 0x6320a8b360526532a34165206320a2b56052a5b143b150b1b251b051b731) = box19941_26_gram159_run0 :=
  box19941_26_gram159_run0_eq

private def box19941_26_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram159_run0 0 0 4 11 (39000603088564) false).map Grid.toRows)
private def box19941_26_gram159_left : Option (Grid 12) := box19941_26_gram159_leftRows.map Grid.ofRows
private theorem box19941_26_gram159_left_eq : splitChild? row19941Orientation.signs box19941_26_gram159_run0 0 0 4 11 (39000603088564) false = box19941_26_gram159_left := by decide +kernel

private def box19941_26_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram159_run0 0 0 4 11 (39000603088564) true).map Grid.toRows)
private def box19941_26_gram159_right : Option (Grid 12) := box19941_26_gram159_rightRows.map Grid.ofRows
private theorem box19941_26_gram159_right_eq : splitChild? row19941Orientation.signs box19941_26_gram159_run0 0 0 4 11 (39000603088564) true = box19941_26_gram159_right := by decide +kernel

private def box19941_26_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram159_left.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b06320321043bab6a763a79184a8b384b3a1b370b3b7a387a380a32153a0436052a0b1a671b341a3415341b04150414031612043baa5b4a3b4a1b454b143b184b0))).map Grid.toRows)
private def box19941_26_gram160_run0 : Option (Grid 12) := box19941_26_gram160_run0Rows.map Grid.ofRows
private theorem box19941_26_gram160_run0_eq : (box19941_26_gram159_left.bind (run row19941Orientation.signs 32 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b06320321043bab6a763a79184a8b384b3a1b370b3b7a387a380a32153a0436052a0b1a671b341a3415341b04150414031612043baa5b4a3b4a1b454b143b184b0)) = box19941_26_gram160_run0 := by decide +kernel

private def box19941_26_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram160_run0.bind (run row19941Orientation.signs 24 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b0))).map Grid.toRows)
private def box19941_26_gram160_run32 : Option (Grid 12) := box19941_26_gram160_run32Rows.map Grid.ofRows
private theorem box19941_26_gram160_run32_eq : (box19941_26_gram160_run0.bind (run row19941Orientation.signs 24 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b0)) = box19941_26_gram160_run32 := by decide +kernel

private theorem box19941_26_gram160_run : box19941_26_gram159_left.bind (run row19941Orientation.signs 56 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b06320321043bab6a763a79184a8b384b3a1b370b3b7a387a380a32153a0436052a0b1a671b341a3415341b04150414031612043baa5b4a3b4a1b454b143b184b0) = box19941_26_gram160_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b06320321043bab6a763a79184a8b384b3a1b370b3b7a387a380a32153a0436052a0b1a671b341a3415341b04150414031612043baa5b4a3b4a1b454b143b184b0 box19941_26_gram160_run0_eq (box19941_26_gram160_run32_eq)

def box19941_26_gram160 : Tree 12 := .close 56 0x9084906284b092a08490a940907660b49084b0a380a3a253a043536260526532a5b197819041a0315031403184b064b06320321043bab6a763a79184a8b384b3a1b370b3b7a387a380a32153a0436052a0b1a671b341a3415341b04150414031612043baa5b4a3b4a1b454b143b184b0
private theorem box19941_26_gram160_checked : box19941_26_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram160_run (by decide +kernel)

private def box19941_26_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram159_right.bind (run row19941Orientation.signs 10 0xb6a7a632a253a671a051a3416120a5b4a1b454b1))).map Grid.toRows)
private def box19941_26_gram161_run0 : Option (Grid 12) := box19941_26_gram161_run0Rows.map Grid.ofRows
private theorem box19941_26_gram161_run0_eq : (box19941_26_gram159_right.bind (run row19941Orientation.signs 10 0xb6a7a632a253a671a051a3416120a5b4a1b454b1)) = box19941_26_gram161_run0 := by decide +kernel

private theorem box19941_26_gram161_run : box19941_26_gram159_right.bind (run row19941Orientation.signs 10 0xb6a7a632a253a671a051a3416120a5b4a1b454b1) = box19941_26_gram161_run0 :=
  box19941_26_gram161_run0_eq

private def box19941_26_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram161_run0 0 0 3 11 (-124918814620408) false).map Grid.toRows)
private def box19941_26_gram161_left : Option (Grid 12) := box19941_26_gram161_leftRows.map Grid.ofRows
private theorem box19941_26_gram161_left_eq : splitChild? row19941Orientation.signs box19941_26_gram161_run0 0 0 3 11 (-124918814620408) false = box19941_26_gram161_left := by decide +kernel

private def box19941_26_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram161_run0 0 0 3 11 (-124918814620408) true).map Grid.toRows)
private def box19941_26_gram161_right : Option (Grid 12) := box19941_26_gram161_rightRows.map Grid.ofRows
private theorem box19941_26_gram161_right_eq : splitChild? row19941Orientation.signs box19941_26_gram161_run0 0 0 3 11 (-124918814620408) true = box19941_26_gram161_right := by decide +kernel

private def box19941_26_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram161_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a05184b021306120321061b460b49184a8b371838173807372532153605250b19781b671a34153417531403184b064b021306120321043bab6a760b487b381b371b370b380a3b0732153a632a3b153b143b1a0b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram162_run0 : Option (Grid 12) := box19941_26_gram162_run0Rows.map Grid.ofRows
private theorem box19941_26_gram162_run0_eq : (box19941_26_gram161_left.bind (run row19941Orientation.signs 32 0x809480a39062927197617261a05184b021306120321061b460b49184a8b371838173807372532153605250b19781b671a34153417531403184b064b021306120321043bab6a760b487b381b371b370b380a3b0732153a632a3b153b143b1a0b1b671b731b031)) = box19941_26_gram162_run0 := by decide +kernel

private def box19941_26_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram162_run0.bind (run row19941Orientation.signs 19 0x809480a39062927197617261a05184b021306120321061b460b49184a8b37183817380737253))).map Grid.toRows)
private def box19941_26_gram162_run32 : Option (Grid 12) := box19941_26_gram162_run32Rows.map Grid.ofRows
private theorem box19941_26_gram162_run32_eq : (box19941_26_gram162_run0.bind (run row19941Orientation.signs 19 0x809480a39062927197617261a05184b021306120321061b460b49184a8b37183817380737253)) = box19941_26_gram162_run32 := by decide +kernel

private theorem box19941_26_gram162_run : box19941_26_gram161_left.bind (run row19941Orientation.signs 51 0x809480a39062927197617261a05184b021306120321061b460b49184a8b371838173807372532153605250b19781b671a34153417531403184b064b021306120321043bab6a760b487b381b371b370b380a3b0732153a632a3b153b143b1a0b1b671b731b031) = box19941_26_gram162_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x809480a39062927197617261a05184b021306120321061b460b49184a8b371838173807372532153605250b19781b671a34153417531403184b064b021306120321043bab6a760b487b381b371b370b380a3b0732153a632a3b153b143b1a0b1b671b731b031 box19941_26_gram162_run0_eq (box19941_26_gram162_run32_eq)

def box19941_26_gram162 : Tree 12 := .close 51 0x809480a39062927197617261a05184b021306120321061b460b49184a8b371838173807372532153605250b19781b671a34153417531403184b064b021306120321043bab6a760b487b381b371b370b380a3b0732153a632a3b153b143b1a0b1b671b731b031
private theorem box19941_26_gram162_checked : box19941_26_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram161_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram162_run (by decide +kernel)

private def box19941_26_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram161_right.bind (run row19941Orientation.signs 32 0x918471832153978184b021303210b6a760b4918480a38173b671a05184b064b0a6302130632061203210a0b460b42153605250b1b6715341403164b043baa8b387b381b3b073))).map Grid.toRows)
private def box19941_26_gram163_run0 : Option (Grid 12) := box19941_26_gram163_run0Rows.map Grid.ofRows
private theorem box19941_26_gram163_run0_eq : (box19941_26_gram161_right.bind (run row19941Orientation.signs 32 0x918471832153978184b021303210b6a760b4918480a38173b671a05184b064b0a6302130632061203210a0b460b42153605250b1b6715341403164b043baa8b387b381b3b073)) = box19941_26_gram163_run0 := by decide +kernel

private def box19941_26_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram163_run0.bind (run row19941Orientation.signs 3 0x918471832153))).map Grid.toRows)
private def box19941_26_gram163_run32 : Option (Grid 12) := box19941_26_gram163_run32Rows.map Grid.ofRows
private theorem box19941_26_gram163_run32_eq : (box19941_26_gram163_run0.bind (run row19941Orientation.signs 3 0x918471832153)) = box19941_26_gram163_run32 := by decide +kernel

private theorem box19941_26_gram163_run : box19941_26_gram161_right.bind (run row19941Orientation.signs 35 0x918471832153978184b021303210b6a760b4918480a38173b671a05184b064b0a6302130632061203210a0b460b42153605250b1b6715341403164b043baa8b387b381b3b073) = box19941_26_gram163_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x918471832153978184b021303210b6a760b4918480a38173b671a05184b064b0a6302130632061203210a0b460b42153605250b1b6715341403164b043baa8b387b381b3b073 box19941_26_gram163_run0_eq (box19941_26_gram163_run32_eq)

private def box19941_26_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram163_run32 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram163_left : Option (Grid 12) := box19941_26_gram163_leftRows.map Grid.ofRows
private theorem box19941_26_gram163_left_eq : splitChild? row19941Orientation.signs box19941_26_gram163_run32 0 0 1 11 (78614691540390) false = box19941_26_gram163_left := by decide +kernel

private def box19941_26_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram163_run32 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram163_right : Option (Grid 12) := box19941_26_gram163_rightRows.map Grid.ofRows
private theorem box19941_26_gram163_right_eq : splitChild? row19941Orientation.signs box19941_26_gram163_run32 0 0 1 11 (78614691540390) true = box19941_26_gram163_right := by decide +kernel

private def box19941_26_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram163_left.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b26586949184908480a321535062605265329781a05153419041403184b0a0b460b4a8b387b370b380a3a5b154b1a3b143b150b1b671b051b73164b0213061203210))).map Grid.toRows)
private def box19941_26_gram164_run0 : Option (Grid 12) := box19941_26_gram164_run0Rows.map Grid.ofRows
private theorem box19941_26_gram164_run0_eq : (box19941_26_gram163_left.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b26586949184908480a321535062605265329781a05153419041403184b0a0b460b4a8b387b370b380a3a5b154b1a3b143b150b1b671b051b73164b0213061203210)) = box19941_26_gram164_run0 := by decide +kernel

private def box19941_26_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram164_run0.bind (run row19941Orientation.signs 26 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b265))).map Grid.toRows)
private def box19941_26_gram164_run32 : Option (Grid 12) := box19941_26_gram164_run32Rows.map Grid.ofRows
private theorem box19941_26_gram164_run32_eq : (box19941_26_gram164_run0.bind (run row19941Orientation.signs 26 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b265)) = box19941_26_gram164_run32 := by decide +kernel

private theorem box19941_26_gram164_run : box19941_26_gram163_left.bind (run row19941Orientation.signs 58 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b26586949184908480a321535062605265329781a05153419041403184b0a0b460b4a8b387b370b380a3a5b154b1a3b143b150b1b671b051b73164b0213061203210) = box19941_26_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b26586949184908480a321535062605265329781a05153419041403184b0a0b460b4a8b387b370b380a3a5b154b1a3b143b150b1b671b051b73164b0213061203210 box19941_26_gram164_run0_eq (box19941_26_gram164_run32_eq)

def box19941_26_gram164 : Tree 12 := .close 58 0x8094906292b1b25184b0b980b94021303210b26560b4918490626052653292b16351b251b05184b0b980b6806180b9409076b26586949184908480a321535062605265329781a05153419041403184b0a0b460b4a8b387b370b380a3a5b154b1a3b143b150b1b671b051b73164b0213061203210
private theorem box19941_26_gram164_checked : box19941_26_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram163_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram164_run (by decide +kernel)

private def box19941_26_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram163_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062927197617261a3419041403184b063b061b0b630a6302130321043bab6a7a1b461b460b49184a8b381b3a0b380a37253215360526532a3b163b153b143b1a0b150b1b671b731b03164b06120))).map Grid.toRows)
private def box19941_26_gram165_run0 : Option (Grid 12) := box19941_26_gram165_run0Rows.map Grid.ofRows
private theorem box19941_26_gram165_run0_eq : (box19941_26_gram163_right.bind (run row19941Orientation.signs 32 0x809480a3a0639062927197617261a3419041403184b063b061b0b630a6302130321043bab6a7a1b461b460b49184a8b381b3a0b380a37253215360526532a3b163b153b143b1a0b150b1b671b731b03164b06120)) = box19941_26_gram165_run0 := by decide +kernel

private def box19941_26_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram165_run0.bind (run row19941Orientation.signs 10 0x809480a3a0639062927197617261a34190414031))).map Grid.toRows)
private def box19941_26_gram165_run32 : Option (Grid 12) := box19941_26_gram165_run32Rows.map Grid.ofRows
private theorem box19941_26_gram165_run32_eq : (box19941_26_gram165_run0.bind (run row19941Orientation.signs 10 0x809480a3a0639062927197617261a34190414031)) = box19941_26_gram165_run32 := by decide +kernel

private theorem box19941_26_gram165_run : box19941_26_gram163_right.bind (run row19941Orientation.signs 42 0x809480a3a0639062927197617261a3419041403184b063b061b0b630a6302130321043bab6a7a1b461b460b49184a8b381b3a0b380a37253215360526532a3b163b153b143b1a0b150b1b671b731b03164b06120) = box19941_26_gram165_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x809480a3a0639062927197617261a3419041403184b063b061b0b630a6302130321043bab6a7a1b461b460b49184a8b381b3a0b380a37253215360526532a3b163b153b143b1a0b150b1b671b731b03164b06120 box19941_26_gram165_run0_eq (box19941_26_gram165_run32_eq)

def box19941_26_gram165 : Tree 12 := .close 42 0x809480a3a0639062927197617261a3419041403184b063b061b0b630a6302130321043bab6a7a1b461b460b49184a8b381b3a0b380a37253215360526532a3b163b153b143b1a0b150b1b671b731b03164b06120
private theorem box19941_26_gram165_checked : box19941_26_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram163_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram165_run (by decide +kernel)

def box19941_26_gram163 : Tree 12 := .split 35 0x918471832153978184b021303210b6a760b4918480a38173b671a05184b064b0a6302130632061203210a0b460b42153605250b1b6715341403164b043baa8b387b381b3b073 1 11 (78614691540390) box19941_26_gram164 box19941_26_gram165
private theorem box19941_26_gram163_checked : box19941_26_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram163_run box19941_26_gram163_left_eq box19941_26_gram163_right_eq box19941_26_gram164_checked box19941_26_gram165_checked

def box19941_26_gram161 : Tree 12 := .split 10 0xb6a7a632a253a671a051a3416120a5b4a1b454b1 3 11 (-124918814620408) box19941_26_gram162 box19941_26_gram163
private theorem box19941_26_gram161_checked : box19941_26_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram161_run box19941_26_gram161_left_eq box19941_26_gram161_right_eq box19941_26_gram162_checked box19941_26_gram163_checked

def box19941_26_gram159 : Tree 12 := .split 15 0x6320a8b360526532a34165206320a2b56052a5b143b150b1b251b051b731 4 11 (39000603088564) box19941_26_gram160 box19941_26_gram161
private theorem box19941_26_gram159_checked : box19941_26_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram158_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram159_run box19941_26_gram159_left_eq box19941_26_gram159_right_eq box19941_26_gram160_checked box19941_26_gram161_checked

private def box19941_26_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram158_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram166_run0 : Option (Grid 12) := box19941_26_gram166_run0Rows.map Grid.ofRows
private theorem box19941_26_gram166_run0_eq : (box19941_26_gram158_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram166_run0 := by decide +kernel

private theorem box19941_26_gram166_run : box19941_26_gram158_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram166_run0 :=
  box19941_26_gram166_run0_eq

def box19941_26_gram166 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram166_checked : box19941_26_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram158_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram166_run (by decide +kernel)

def box19941_26_gram158 : Tree 12 := .split 7 0x657171838173b073708187b381b3 1 11 (84273847033508) box19941_26_gram159 box19941_26_gram166
private theorem box19941_26_gram158_checked : box19941_26_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram156_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram158_run box19941_26_gram158_left_eq box19941_26_gram158_right_eq box19941_26_gram159_checked box19941_26_gram166_checked

def box19941_26_gram156 : Tree 12 := .split 1 0xa1b4 3 11 (-131608849248599) box19941_26_gram157 box19941_26_gram158
private theorem box19941_26_gram156_checked : box19941_26_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram156_run box19941_26_gram156_left_eq box19941_26_gram156_right_eq box19941_26_gram157_checked box19941_26_gram158_checked

private def box19941_26_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram155_right.bind (run row19941Orientation.signs 6 0xb073708187b381b3b34143b1))).map Grid.toRows)
private def box19941_26_gram167_run0 : Option (Grid 12) := box19941_26_gram167_run0Rows.map Grid.ofRows
private theorem box19941_26_gram167_run0_eq : (box19941_26_gram155_right.bind (run row19941Orientation.signs 6 0xb073708187b381b3b34143b1)) = box19941_26_gram167_run0 := by decide +kernel

private theorem box19941_26_gram167_run : box19941_26_gram155_right.bind (run row19941Orientation.signs 6 0xb073708187b381b3b34143b1) = box19941_26_gram167_run0 :=
  box19941_26_gram167_run0_eq

private def box19941_26_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram167_run0 0 0 1 11 (84273847033508) false).map Grid.toRows)
private def box19941_26_gram167_left : Option (Grid 12) := box19941_26_gram167_leftRows.map Grid.ofRows
private theorem box19941_26_gram167_left_eq : splitChild? row19941Orientation.signs box19941_26_gram167_run0 0 0 1 11 (84273847033508) false = box19941_26_gram167_left := by decide +kernel

private def box19941_26_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram167_run0 0 0 1 11 (84273847033508) true).map Grid.toRows)
private def box19941_26_gram167_right : Option (Grid 12) := box19941_26_gram167_rightRows.map Grid.ofRows
private theorem box19941_26_gram167_right_eq : splitChild? row19941Orientation.signs box19941_26_gram167_run0 0 0 1 11 (84273847033508) true = box19941_26_gram167_right := by decide +kernel

private def box19941_26_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram167_left.bind (run row19941Orientation.signs 20 0x6052653250b16320b073605250b1b34170b4b07365714351612074ba605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_26_gram168_run0 : Option (Grid 12) := box19941_26_gram168_run0Rows.map Grid.ofRows
private theorem box19941_26_gram168_run0_eq : (box19941_26_gram167_left.bind (run row19941Orientation.signs 20 0x6052653250b16320b073605250b1b34170b4b07365714351612074ba605254b150b140b1b051b731)) = box19941_26_gram168_run0 := by decide +kernel

private theorem box19941_26_gram168_run : box19941_26_gram167_left.bind (run row19941Orientation.signs 20 0x6052653250b16320b073605250b1b34170b4b07365714351612074ba605254b150b140b1b051b731) = box19941_26_gram168_run0 :=
  box19941_26_gram168_run0_eq

private def box19941_26_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram168_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram168_left : Option (Grid 12) := box19941_26_gram168_leftRows.map Grid.ofRows
private theorem box19941_26_gram168_left_eq : splitChild? row19941Orientation.signs box19941_26_gram168_run0 0 0 4 11 (61637225061036) false = box19941_26_gram168_left := by decide +kernel

private def box19941_26_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram168_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram168_right : Option (Grid 12) := box19941_26_gram168_rightRows.map Grid.ofRows
private theorem box19941_26_gram168_right_eq : splitChild? row19941Orientation.signs box19941_26_gram168_run0 0 0 4 11 (61637225061036) true = box19941_26_gram168_right := by decide +kernel

private def box19941_26_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram168_left.bind (run row19941Orientation.signs 22 0x61b460b48173605264b1b671b6a7a653653250b1a34184b06320612071baa5b4a1b4b07354b143b140b1b341))).map Grid.toRows)
private def box19941_26_gram169_run0 : Option (Grid 12) := box19941_26_gram169_run0Rows.map Grid.ofRows
private theorem box19941_26_gram169_run0_eq : (box19941_26_gram168_left.bind (run row19941Orientation.signs 22 0x61b460b48173605264b1b671b6a7a653653250b1a34184b06320612071baa5b4a1b4b07354b143b140b1b341)) = box19941_26_gram169_run0 := by decide +kernel

private theorem box19941_26_gram169_run : box19941_26_gram168_left.bind (run row19941Orientation.signs 22 0x61b460b48173605264b1b671b6a7a653653250b1a34184b06320612071baa5b4a1b4b07354b143b140b1b341) = box19941_26_gram169_run0 :=
  box19941_26_gram169_run0_eq

private def box19941_26_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram169_run0 0 0 3 11 (-125187283533279) false).map Grid.toRows)
private def box19941_26_gram169_left : Option (Grid 12) := box19941_26_gram169_leftRows.map Grid.ofRows
private theorem box19941_26_gram169_left_eq : splitChild? row19941Orientation.signs box19941_26_gram169_run0 0 0 3 11 (-125187283533279) false = box19941_26_gram169_left := by decide +kernel

private def box19941_26_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram169_run0 0 0 3 11 (-125187283533279) true).map Grid.toRows)
private def box19941_26_gram169_right : Option (Grid 12) := box19941_26_gram169_rightRows.map Grid.ofRows
private theorem box19941_26_gram169_right_eq : splitChild? row19941Orientation.signs box19941_26_gram169_run0 0 0 3 11 (-125187283533279) true = box19941_26_gram169_right := by decide +kernel

private def box19941_26_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram169_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b021306120321074ba43ba71bab6a760b4918487b381b370b3b0732153a6b153b1b671b731b0316120))).map Grid.toRows)
private def box19941_26_gram170_run0 : Option (Grid 12) := box19941_26_gram170_run0Rows.map Grid.ofRows
private theorem box19941_26_gram170_run0_eq : (box19941_26_gram169_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b021306120321074ba43ba71bab6a760b4918487b381b370b3b0732153a6b153b1b671b731b0316120)) = box19941_26_gram170_run0 := by decide +kernel

private def box19941_26_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram170_run0.bind (run row19941Orientation.signs 17 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b3))).map Grid.toRows)
private def box19941_26_gram170_run32 : Option (Grid 12) := box19941_26_gram170_run32Rows.map Grid.ofRows
private theorem box19941_26_gram170_run32_eq : (box19941_26_gram170_run0.bind (run row19941Orientation.signs 17 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b3)) = box19941_26_gram170_run32 := by decide +kernel

private theorem box19941_26_gram170_run : box19941_26_gram169_left.bind (run row19941Orientation.signs 49 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b021306120321074ba43ba71bab6a760b4918487b381b370b3b0732153a6b153b1b671b731b0316120) = box19941_26_gram170_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b021306120321074ba43ba71bab6a760b4918487b381b370b3b0732153a6b153b1b671b731b0316120 box19941_26_gram170_run0_eq (box19941_26_gram170_run32_eq)

def box19941_26_gram170 : Tree 12 := .close 49 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b021306120321074ba43ba71bab6a760b4918487b381b370b3b0732153a6b153b1b671b731b0316120
private theorem box19941_26_gram170_checked : box19941_26_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram169_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram170_run (by decide +kernel)

private def box19941_26_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram169_right.bind (run row19941Orientation.signs 18 0xa630612060b4b6716120b6a7a630a05184b063208073605250b140b187b381b370b3b073))).map Grid.toRows)
private def box19941_26_gram171_run0 : Option (Grid 12) := box19941_26_gram171_run0Rows.map Grid.ofRows
private theorem box19941_26_gram171_run0_eq : (box19941_26_gram169_right.bind (run row19941Orientation.signs 18 0xa630612060b4b6716120b6a7a630a05184b063208073605250b140b187b381b370b3b073)) = box19941_26_gram171_run0 := by decide +kernel

private theorem box19941_26_gram171_run : box19941_26_gram169_right.bind (run row19941Orientation.signs 18 0xa630612060b4b6716120b6a7a630a05184b063208073605250b140b187b381b370b3b073) = box19941_26_gram171_run0 :=
  box19941_26_gram171_run0_eq

private def box19941_26_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram171_run0 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram171_left : Option (Grid 12) := box19941_26_gram171_leftRows.map Grid.ofRows
private theorem box19941_26_gram171_left_eq : splitChild? row19941Orientation.signs box19941_26_gram171_run0 0 0 1 11 (78614691540390) false = box19941_26_gram171_left := by decide +kernel

private def box19941_26_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram171_run0 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram171_right : Option (Grid 12) := box19941_26_gram171_rightRows.map Grid.ofRows
private theorem box19941_26_gram171_right_eq : splitChild? row19941Orientation.signs box19941_26_gram171_run0 0 0 1 11 (78614691540390) true = box19941_26_gram171_right := by decide +kernel

private def box19941_26_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram171_left.bind (run row19941Orientation.signs 32 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781b671904184b06180b6a761b460b4869491848173807364b1b671703184b0a630612071bab6a7a1b461b4a0b460b487b3605264b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_26_gram172_run0 : Option (Grid 12) := box19941_26_gram172_run0Rows.map Grid.ofRows
private theorem box19941_26_gram172_run0_eq : (box19941_26_gram171_left.bind (run row19941Orientation.signs 32 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781b671904184b06180b6a761b460b4869491848173807364b1b671703184b0a630612071bab6a7a1b461b4a0b460b487b3605264b150b140b1b671b251b051b731)) = box19941_26_gram172_run0 := by decide +kernel

private def box19941_26_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram172_run0.bind (run row19941Orientation.signs 30 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781))).map Grid.toRows)
private def box19941_26_gram172_run32 : Option (Grid 12) := box19941_26_gram172_run32Rows.map Grid.ofRows
private theorem box19941_26_gram172_run32_eq : (box19941_26_gram172_run0.bind (run row19941Orientation.signs 30 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781)) = box19941_26_gram172_run32 := by decide +kernel

private theorem box19941_26_gram172_run : box19941_26_gram171_left.bind (run row19941Orientation.signs 62 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781b671904184b06180b6a761b460b4869491848173807364b1b671703184b0a630612071bab6a7a1b461b4a0b460b487b3605264b150b140b1b671b251b051b731) = box19941_26_gram172_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781b671904184b06180b6a761b460b4869491848173807364b1b671703184b0a630612071bab6a7a1b461b4a0b460b487b3605264b150b140b1b671b251b051b731 box19941_26_gram172_run0_eq (box19941_26_gram172_run32_eq)

def box19941_26_gram172 : Tree 12 := .close 62 0x81308094906292b184b0b980b940b26560b49062653263b192b1b051b980b6806180b9409076b26560b486949184908450626052653264b163b19781b671904184b06180b6a761b460b4869491848173807364b1b671703184b0a630612071bab6a7a1b461b4a0b460b487b3605264b150b140b1b671b251b051b731
private theorem box19941_26_gram172_checked : box19941_26_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram172_run (by decide +kernel)

private def box19941_26_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram171_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26560b4b9749174807360529781904174ba918487b381b370b350b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram173_run0 : Option (Grid 12) := box19941_26_gram173_run0Rows.map Grid.ofRows
private theorem box19941_26_gram173_run0_eq : (box19941_26_gram171_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26560b4b9749174807360529781904174ba918487b381b370b350b140b1b671b251b731b031)) = box19941_26_gram173_run0 := by decide +kernel

private theorem box19941_26_gram173_run : box19941_26_gram171_right.bind (run row19941Orientation.signs 25 0x8094906292b184b0b9809076b26560b4b9749174807360529781904174ba918487b381b370b350b140b1b671b251b731b031) = box19941_26_gram173_run0 :=
  box19941_26_gram173_run0_eq

def box19941_26_gram173 : Tree 12 := .close 25 0x8094906292b184b0b9809076b26560b4b9749174807360529781904174ba918487b381b370b350b140b1b671b251b731b031
private theorem box19941_26_gram173_checked : box19941_26_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram173_run (by decide +kernel)

def box19941_26_gram171 : Tree 12 := .split 18 0xa630612060b4b6716120b6a7a630a05184b063208073605250b140b187b381b370b3b073 1 11 (78614691540390) box19941_26_gram172 box19941_26_gram173
private theorem box19941_26_gram171_checked : box19941_26_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram171_run box19941_26_gram171_left_eq box19941_26_gram171_right_eq box19941_26_gram172_checked box19941_26_gram173_checked

def box19941_26_gram169 : Tree 12 := .split 22 0x61b460b48173605264b1b671b6a7a653653250b1a34184b06320612071baa5b4a1b4b07354b143b140b1b341 3 11 (-125187283533279) box19941_26_gram170 box19941_26_gram171
private theorem box19941_26_gram169_checked : box19941_26_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram168_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram169_run box19941_26_gram169_left_eq box19941_26_gram169_right_eq box19941_26_gram170_checked box19941_26_gram171_checked

private def box19941_26_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram168_right.bind (run row19941Orientation.signs 32 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b464b1b671b6a78173a671a051703184b0612075ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_26_gram174_run0 : Option (Grid 12) := box19941_26_gram174_run0Rows.map Grid.ofRows
private theorem box19941_26_gram174_run0_eq : (box19941_26_gram168_right.bind (run row19941Orientation.signs 32 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b464b1b671b6a78173a671a051703184b0612075ba74ba71baa5b4a1b454b140b1)) = box19941_26_gram174_run0 := by decide +kernel

private def box19941_26_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram174_run0.bind (run row19941Orientation.signs 30 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1))).map Grid.toRows)
private def box19941_26_gram174_run32 : Option (Grid 12) := box19941_26_gram174_run32Rows.map Grid.ofRows
private theorem box19941_26_gram174_run32_eq : (box19941_26_gram174_run0.bind (run row19941Orientation.signs 30 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1)) = box19941_26_gram174_run32 := by decide +kernel

private theorem box19941_26_gram174_run : box19941_26_gram168_right.bind (run row19941Orientation.signs 62 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b464b1b671b6a78173a671a051703184b0612075ba74ba71baa5b4a1b454b140b1) = box19941_26_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b464b1b671b6a78173a671a051703184b0612075ba74ba71baa5b4a1b454b140b1 box19941_26_gram174_run0_eq (box19941_26_gram174_run32_eq)

private def box19941_26_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram174_run32 0 0 3 11 (-127830832760127) false).map Grid.toRows)
private def box19941_26_gram174_left : Option (Grid 12) := box19941_26_gram174_leftRows.map Grid.ofRows
private theorem box19941_26_gram174_left_eq : splitChild? row19941Orientation.signs box19941_26_gram174_run32 0 0 3 11 (-127830832760127) false = box19941_26_gram174_left := by decide +kernel

private def box19941_26_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram174_run32 0 0 3 11 (-127830832760127) true).map Grid.toRows)
private def box19941_26_gram174_right : Option (Grid 12) := box19941_26_gram174_rightRows.map Grid.ofRows
private theorem box19941_26_gram174_right_eq : splitChild? row19941Orientation.signs box19941_26_gram174_run32 0 0 3 11 (-127830832760127) true = box19941_26_gram174_right := by decide +kernel

private def box19941_26_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram174_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1b981b251403184b02130321060a7a675b265a0b460b49184b97487b384b381b380b3b07321536532a6b175b164b163b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram175_run0 : Option (Grid 12) := box19941_26_gram175_run0Rows.map Grid.ofRows
private theorem box19941_26_gram175_run0_eq : (box19941_26_gram174_left.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1b981b251403184b02130321060a7a675b265a0b460b49184b97487b384b381b380b3b07321536532a6b175b164b163b153b143b1b671b731b031)) = box19941_26_gram175_run0 := by decide +kernel

private def box19941_26_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram175_run0.bind (run row19941Orientation.signs 3 0x809480739062))).map Grid.toRows)
private def box19941_26_gram175_run32 : Option (Grid 12) := box19941_26_gram175_run32Rows.map Grid.ofRows
private theorem box19941_26_gram175_run32_eq : (box19941_26_gram175_run0.bind (run row19941Orientation.signs 3 0x809480739062)) = box19941_26_gram175_run32 := by decide +kernel

private theorem box19941_26_gram175_run : box19941_26_gram174_left.bind (run row19941Orientation.signs 35 0x809480739062605292b150b1b981b251403184b02130321060a7a675b265a0b460b49184b97487b384b381b380b3b07321536532a6b175b164b163b153b143b1b671b731b031) = box19941_26_gram175_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x809480739062605292b150b1b981b251403184b02130321060a7a675b265a0b460b49184b97487b384b381b380b3b07321536532a6b175b164b163b153b143b1b671b731b031 box19941_26_gram175_run0_eq (box19941_26_gram175_run32_eq)

def box19941_26_gram175 : Tree 12 := .close 35 0x809480739062605292b150b1b981b251403184b02130321060a7a675b265a0b460b49184b97487b384b381b380b3b07321536532a6b175b164b163b153b143b1b671b731b031
private theorem box19941_26_gram175_checked : box19941_26_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram175_run (by decide +kernel)

private def box19941_26_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram174_right.bind (run row19941Orientation.signs 6 0x84b0807340b187b381b3b073))).map Grid.toRows)
private def box19941_26_gram176_run0 : Option (Grid 12) := box19941_26_gram176_run0Rows.map Grid.ofRows
private theorem box19941_26_gram176_run0_eq : (box19941_26_gram174_right.bind (run row19941Orientation.signs 6 0x84b0807340b187b381b3b073)) = box19941_26_gram176_run0 := by decide +kernel

private theorem box19941_26_gram176_run : box19941_26_gram174_right.bind (run row19941Orientation.signs 6 0x84b0807340b187b381b3b073) = box19941_26_gram176_run0 :=
  box19941_26_gram176_run0_eq

private def box19941_26_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram176_run0 0 0 1 11 (78614691540390) false).map Grid.toRows)
private def box19941_26_gram176_left : Option (Grid 12) := box19941_26_gram176_leftRows.map Grid.ofRows
private theorem box19941_26_gram176_left_eq : splitChild? row19941Orientation.signs box19941_26_gram176_run0 0 0 1 11 (78614691540390) false = box19941_26_gram176_left := by decide +kernel

private def box19941_26_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram176_run0 0 0 1 11 (78614691540390) true).map Grid.toRows)
private def box19941_26_gram176_right : Option (Grid 12) := box19941_26_gram176_rightRows.map Grid.ofRows
private theorem box19941_26_gram176_right_eq : splitChild? row19941Orientation.signs box19941_26_gram176_run0 0 0 1 11 (78614691540390) true = box19941_26_gram176_right := by decide +kernel

private def box19941_26_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram176_left.bind (run row19941Orientation.signs 32 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230721074baa3b7b6a7a27660b4918487b3a65372536532a5b175b174b1b7a184b0637071ba42b5a1b461b4a0b4605264b154b1a3b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_26_gram177_run0 : Option (Grid 12) := box19941_26_gram177_run0Rows.map Grid.ofRows
private theorem box19941_26_gram177_run0_eq : (box19941_26_gram176_left.bind (run row19941Orientation.signs 32 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230721074baa3b7b6a7a27660b4918487b3a65372536532a5b175b174b1b7a184b0637071ba42b5a1b461b4a0b4605264b154b1a3b150b140b1b671b251b051b731)) = box19941_26_gram177_run0 := by decide +kernel

private def box19941_26_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram177_run0.bind (run row19941Orientation.signs 30 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230))).map Grid.toRows)
private def box19941_26_gram177_run32 : Option (Grid 12) := box19941_26_gram177_run32Rows.map Grid.ofRows
private theorem box19941_26_gram177_run32_eq : (box19941_26_gram177_run0.bind (run row19941Orientation.signs 30 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230)) = box19941_26_gram177_run32 := by decide +kernel

private theorem box19941_26_gram177_run : box19941_26_gram176_left.bind (run row19941Orientation.signs 62 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230721074baa3b7b6a7a27660b4918487b3a65372536532a5b175b174b1b7a184b0637071ba42b5a1b461b4a0b4605264b154b1a3b150b140b1b671b251b051b731) = box19941_26_gram177_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230721074baa3b7b6a7a27660b4918487b3a65372536532a5b175b174b1b7a184b0637071ba42b5a1b461b4a0b4605264b154b1a3b150b140b1b671b251b051b731 box19941_26_gram177_run0_eq (box19941_26_gram177_run32_eq)

def box19941_26_gram177 : Tree 12 := .close 62 0x9074906292a0a940974074baa276a0769076a675976560b495a49084a9749574a9648073a253653264b19781b671b7417541904161b0637072407230721074baa3b7b6a7a27660b4918487b3a65372536532a5b175b174b1b7a184b0637071ba42b5a1b461b4a0b4605264b154b1a3b150b140b1b671b251b051b731
private theorem box19941_26_gram177_checked : box19941_26_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram176_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram177_run (by decide +kernel)

private def box19941_26_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram176_right.bind (run row19941Orientation.signs 32 0x8094906284b092a0a0769076a0b460b49084a9648073a263a253a6b1a5b164b1a3b1b6a19781904184b063b061b0b630a276a1b461b460b4918487b381b36052a6b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram178_run0 : Option (Grid 12) := box19941_26_gram178_run0Rows.map Grid.ofRows
private theorem box19941_26_gram178_run0_eq : (box19941_26_gram176_right.bind (run row19941Orientation.signs 32 0x8094906284b092a0a0769076a0b460b49084a9648073a263a253a6b1a5b164b1a3b1b6a19781904184b063b061b0b630a276a1b461b460b4918487b381b36052a6b150b140b1b671b731b031)) = box19941_26_gram178_run0 := by decide +kernel

private def box19941_26_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram178_run0.bind (run row19941Orientation.signs 6 0x8094906284b092a0a0769076))).map Grid.toRows)
private def box19941_26_gram178_run32 : Option (Grid 12) := box19941_26_gram178_run32Rows.map Grid.ofRows
private theorem box19941_26_gram178_run32_eq : (box19941_26_gram178_run0.bind (run row19941Orientation.signs 6 0x8094906284b092a0a0769076)) = box19941_26_gram178_run32 := by decide +kernel

private theorem box19941_26_gram178_run : box19941_26_gram176_right.bind (run row19941Orientation.signs 38 0x8094906284b092a0a0769076a0b460b49084a9648073a263a253a6b1a5b164b1a3b1b6a19781904184b063b061b0b630a276a1b461b460b4918487b381b36052a6b150b140b1b671b731b031) = box19941_26_gram178_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8094906284b092a0a0769076a0b460b49084a9648073a263a253a6b1a5b164b1a3b1b6a19781904184b063b061b0b630a276a1b461b460b4918487b381b36052a6b150b140b1b671b731b031 box19941_26_gram178_run0_eq (box19941_26_gram178_run32_eq)

def box19941_26_gram178 : Tree 12 := .close 38 0x8094906284b092a0a0769076a0b460b49084a9648073a263a253a6b1a5b164b1a3b1b6a19781904184b063b061b0b630a276a1b461b460b4918487b381b36052a6b150b140b1b671b731b031
private theorem box19941_26_gram178_checked : box19941_26_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram176_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram178_run (by decide +kernel)

def box19941_26_gram176 : Tree 12 := .split 6 0x84b0807340b187b381b3b073 1 11 (78614691540390) box19941_26_gram177 box19941_26_gram178
private theorem box19941_26_gram176_checked : box19941_26_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram176_run box19941_26_gram176_left_eq box19941_26_gram176_right_eq box19941_26_gram177_checked box19941_26_gram178_checked

def box19941_26_gram174 : Tree 12 := .split 62 0xb6a7a6746152653264b16370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a760b4a6746152653264b1b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b464b1b671b6a78173a671a051703184b0612075ba74ba71baa5b4a1b454b140b1 3 11 (-127830832760127) box19941_26_gram175 box19941_26_gram176
private theorem box19941_26_gram174_checked : box19941_26_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram168_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram174_run box19941_26_gram174_left_eq box19941_26_gram174_right_eq box19941_26_gram175_checked box19941_26_gram176_checked

def box19941_26_gram168 : Tree 12 := .split 20 0x6052653250b16320b073605250b1b34170b4b07365714351612074ba605254b150b140b1b051b731 4 11 (61637225061036) box19941_26_gram169 box19941_26_gram174
private theorem box19941_26_gram168_checked : box19941_26_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram167_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram168_run box19941_26_gram168_left_eq box19941_26_gram168_right_eq box19941_26_gram169_checked box19941_26_gram174_checked

private def box19941_26_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram167_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram179_run0 : Option (Grid 12) := box19941_26_gram179_run0Rows.map Grid.ofRows
private theorem box19941_26_gram179_run0_eq : (box19941_26_gram167_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram179_run0 := by decide +kernel

private theorem box19941_26_gram179_run : box19941_26_gram167_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram179_run0 :=
  box19941_26_gram179_run0_eq

def box19941_26_gram179 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram179_checked : box19941_26_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram167_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram179_run (by decide +kernel)

def box19941_26_gram167 : Tree 12 := .split 6 0xb073708187b381b3b34143b1 1 11 (84273847033508) box19941_26_gram168 box19941_26_gram179
private theorem box19941_26_gram167_checked : box19941_26_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram167_run box19941_26_gram167_left_eq box19941_26_gram167_right_eq box19941_26_gram168_checked box19941_26_gram179_checked

def box19941_26_gram155 : Tree 12 := .split 0 0x0 4 11 (50318914074800) box19941_26_gram156 box19941_26_gram167
private theorem box19941_26_gram155_checked : box19941_26_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram155_run box19941_26_gram155_left_eq box19941_26_gram155_right_eq box19941_26_gram156_checked box19941_26_gram167_checked

private def box19941_26_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram154_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram180_run0 : Option (Grid 12) := box19941_26_gram180_run0Rows.map Grid.ofRows
private theorem box19941_26_gram180_run0_eq : (box19941_26_gram154_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram180_run0 := by decide +kernel

private theorem box19941_26_gram180_run : box19941_26_gram154_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram180_run0 :=
  box19941_26_gram180_run0_eq

def box19941_26_gram180 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram180_checked : box19941_26_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram180_run (by decide +kernel)

def box19941_26_gram154 : Tree 12 := .split 0 0x0 1 11 (95592158019744) box19941_26_gram155 box19941_26_gram180
theorem box19941_26_gram154_checked : box19941_26_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram154_run box19941_26_gram154_left_eq box19941_26_gram154_right_eq box19941_26_gram155_checked box19941_26_gram180_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
