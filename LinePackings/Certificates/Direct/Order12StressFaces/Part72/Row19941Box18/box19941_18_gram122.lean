module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram122_run : box19941_18_gram121_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram121_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram121_left

private def box19941_18_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram121_left 0 0 3 11 (-133890077091327) false).map Grid.toRows)
private def box19941_18_gram122_left : Option (Grid 12) := box19941_18_gram122_leftRows.map Grid.ofRows
private theorem box19941_18_gram122_left_eq : splitChild? row19941Orientation.signs box19941_18_gram121_left 0 0 3 11 (-133890077091327) false = box19941_18_gram122_left := by decide +kernel

private def box19941_18_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram121_left 0 0 3 11 (-133890077091327) true).map Grid.toRows)
private def box19941_18_gram122_right : Option (Grid 12) := box19941_18_gram122_rightRows.map Grid.ofRows
private theorem box19941_18_gram122_right_eq : splitChild? row19941Orientation.signs box19941_18_gram121_left 0 0 3 11 (-133890077091327) true = box19941_18_gram122_right := by decide +kernel

private def box19941_18_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram122_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram123_run0 : Option (Grid 12) := box19941_18_gram123_run0Rows.map Grid.ofRows
private theorem box19941_18_gram123_run0_eq : (box19941_18_gram122_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram123_run0 := by decide +kernel

private theorem box19941_18_gram123_run : box19941_18_gram122_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram123_run0 :=
  box19941_18_gram123_run0_eq

def box19941_18_gram123 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram123_checked : box19941_18_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram122_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram123_run (by decide +kernel)

private def box19941_18_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram122_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
private def box19941_18_gram124_run0 : Option (Grid 12) := box19941_18_gram124_run0Rows.map Grid.ofRows
private theorem box19941_18_gram124_run0_eq : (box19941_18_gram122_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_18_gram124_run0 := by decide +kernel

private theorem box19941_18_gram124_run : box19941_18_gram122_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_18_gram124_run0 :=
  box19941_18_gram124_run0_eq

private def box19941_18_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram124_run0 0 0 1 11 (80811193547057) false).map Grid.toRows)
private def box19941_18_gram124_left : Option (Grid 12) := box19941_18_gram124_leftRows.map Grid.ofRows
private theorem box19941_18_gram124_left_eq : splitChild? row19941Orientation.signs box19941_18_gram124_run0 0 0 1 11 (80811193547057) false = box19941_18_gram124_left := by decide +kernel

private def box19941_18_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram124_run0 0 0 1 11 (80811193547057) true).map Grid.toRows)
private def box19941_18_gram124_right : Option (Grid 12) := box19941_18_gram124_rightRows.map Grid.ofRows
private theorem box19941_18_gram124_right_eq : splitChild? row19941Orientation.signs box19941_18_gram124_run0 0 0 1 11 (80811193547057) true = box19941_18_gram124_right := by decide +kernel

private def box19941_18_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram124_left.bind (run row19941Orientation.signs 25 0x63206052653270b150b16320b0736052653270b150b1b07370b1435165206320a2b5a5b4b073605254b170b150b1b051b731))).map Grid.toRows)
private def box19941_18_gram125_run0 : Option (Grid 12) := box19941_18_gram125_run0Rows.map Grid.ofRows
private theorem box19941_18_gram125_run0_eq : (box19941_18_gram124_left.bind (run row19941Orientation.signs 25 0x63206052653270b150b16320b0736052653270b150b1b07370b1435165206320a2b5a5b4b073605254b170b150b1b051b731)) = box19941_18_gram125_run0 := by decide +kernel

private theorem box19941_18_gram125_run : box19941_18_gram124_left.bind (run row19941Orientation.signs 25 0x63206052653270b150b16320b0736052653270b150b1b07370b1435165206320a2b5a5b4b073605254b170b150b1b051b731) = box19941_18_gram125_run0 :=
  box19941_18_gram125_run0_eq

private def box19941_18_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram125_run0 0 0 4 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram125_left : Option (Grid 12) := box19941_18_gram125_leftRows.map Grid.ofRows
private theorem box19941_18_gram125_left_eq : splitChild? row19941Orientation.signs box19941_18_gram125_run0 0 0 4 11 (34816164198942) false = box19941_18_gram125_left := by decide +kernel

private def box19941_18_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram125_run0 0 0 4 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram125_right : Option (Grid 12) := box19941_18_gram125_rightRows.map Grid.ofRows
private theorem box19941_18_gram125_right_eq : splitChild? row19941Orientation.signs box19941_18_gram125_run0 0 0 4 11 (34816164198942) true = box19941_18_gram125_right := by decide +kernel

private def box19941_18_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram125_left.bind (run row19941Orientation.signs 32 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4a8b370b3b7a3b073a2532153605270b1b671b251a34153415041403164b0321043bab6a7b7a32153b671a6714351a051a34153414031612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_18_gram126_run0 : Option (Grid 12) := box19941_18_gram126_run0Rows.map Grid.ofRows
private theorem box19941_18_gram126_run0_eq : (box19941_18_gram125_left.bind (run row19941Orientation.signs 32 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4a8b370b3b7a3b073a2532153605270b1b671b251a34153415041403164b0321043bab6a7b7a32153b671a6714351a051a34153414031612043baa5b4a1b454b1)) = box19941_18_gram126_run0 := by decide +kernel

private def box19941_18_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram126_run0.bind (run row19941Orientation.signs 32 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4))).map Grid.toRows)
private def box19941_18_gram126_run32 : Option (Grid 12) := box19941_18_gram126_run32Rows.map Grid.ofRows
private theorem box19941_18_gram126_run32_eq : (box19941_18_gram126_run0.bind (run row19941Orientation.signs 32 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4)) = box19941_18_gram126_run32 := by decide +kernel

private def box19941_18_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram126_run32.bind (run row19941Orientation.signs 11 0x8094906292b184b08490b980b9402130b26560b49084))).map Grid.toRows)
private def box19941_18_gram126_run64 : Option (Grid 12) := box19941_18_gram126_run64Rows.map Grid.ofRows
private theorem box19941_18_gram126_run64_eq : (box19941_18_gram126_run32.bind (run row19941Orientation.signs 11 0x8094906292b184b08490b980b9402130b26560b49084)) = box19941_18_gram126_run64 := by decide +kernel

private theorem box19941_18_gram126_run : box19941_18_gram125_left.bind (run row19941Orientation.signs 75 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4a8b370b3b7a3b073a2532153605270b1b671b251a34153415041403164b0321043bab6a7b7a32153b671a6714351a051a34153414031612043baa5b4a1b454b1) = box19941_18_gram126_run64 :=
  run_from_eq row19941Orientation.signs 32 43 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4a8b370b3b7a3b073a2532153605270b1b671b251a34153415041403164b0321043bab6a7b7a32153b671a6714351a051a34153414031612043baa5b4a1b454b1 box19941_18_gram126_run0_eq (run_from_eq row19941Orientation.signs 32 11 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4 box19941_18_gram126_run32_eq (box19941_18_gram126_run64_eq))

def box19941_18_gram126 : Tree 12 := .close 75 0x8094906292b184b08490b980b9402130b26560b49084b054906250629031b680928660b4869493849184b65484b064b0b6a7b65482a380a3b073a0436052653250b1b671a671403164b063206120321043bab6a760b4a8b370b3b7a3b073a2532153605270b1b671b251a34153415041403164b0321043bab6a7b7a32153b671a6714351a051a34153414031612043baa5b4a1b454b1
private theorem box19941_18_gram126_checked : box19941_18_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram126_run (by decide +kernel)

private def box19941_18_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram125_right.bind (run row19941Orientation.signs 25 0xb671612060b4b6716120b6a760b4a632b6714031612043bab6a7a253a341a6534351a0519541a341a5b4a1b4918454b184b0))).map Grid.toRows)
private def box19941_18_gram127_run0 : Option (Grid 12) := box19941_18_gram127_run0Rows.map Grid.ofRows
private theorem box19941_18_gram127_run0_eq : (box19941_18_gram125_right.bind (run row19941Orientation.signs 25 0xb671612060b4b6716120b6a760b4a632b6714031612043bab6a7a253a341a6534351a0519541a341a5b4a1b4918454b184b0)) = box19941_18_gram127_run0 := by decide +kernel

private theorem box19941_18_gram127_run : box19941_18_gram125_right.bind (run row19941Orientation.signs 25 0xb671612060b4b6716120b6a760b4a632b6714031612043bab6a7a253a341a6534351a0519541a341a5b4a1b4918454b184b0) = box19941_18_gram127_run0 :=
  box19941_18_gram127_run0_eq

private def box19941_18_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram127_run0 0 0 3 11 (-124598771324736) false).map Grid.toRows)
private def box19941_18_gram127_left : Option (Grid 12) := box19941_18_gram127_leftRows.map Grid.ofRows
private theorem box19941_18_gram127_left_eq : splitChild? row19941Orientation.signs box19941_18_gram127_run0 0 0 3 11 (-124598771324736) false = box19941_18_gram127_left := by decide +kernel

private def box19941_18_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram127_run0 0 0 3 11 (-124598771324736) true).map Grid.toRows)
private def box19941_18_gram127_right : Option (Grid 12) := box19941_18_gram127_rightRows.map Grid.ofRows
private theorem box19941_18_gram127_right_eq : splitChild? row19941Orientation.signs box19941_18_gram127_run0 0 0 3 11 (-124598771324736) true = box19941_18_gram127_right := by decide +kernel

private def box19941_18_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram127_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b48694918480a39781b67184b064b06120b6a79184a8b380a371838173605250b140b1b671a34184b0a6306120a0b460b4a8b387b381b3b07343b170b1b671b731))).map Grid.toRows)
private def box19941_18_gram128_run0 : Option (Grid 12) := box19941_18_gram128_run0Rows.map Grid.ofRows
private theorem box19941_18_gram128_run0_eq : (box19941_18_gram127_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b48694918480a39781b67184b064b06120b6a79184a8b380a371838173605250b140b1b671a34184b0a6306120a0b460b4a8b387b381b3b07343b170b1b671b731)) = box19941_18_gram128_run0 := by decide +kernel

private def box19941_18_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram128_run0.bind (run row19941Orientation.signs 7 0x80949062927197617261618061b4))).map Grid.toRows)
private def box19941_18_gram128_run32 : Option (Grid 12) := box19941_18_gram128_run32Rows.map Grid.ofRows
private theorem box19941_18_gram128_run32_eq : (box19941_18_gram128_run0.bind (run row19941Orientation.signs 7 0x80949062927197617261618061b4)) = box19941_18_gram128_run32 := by decide +kernel

private theorem box19941_18_gram128_run : box19941_18_gram127_left.bind (run row19941Orientation.signs 39 0x80949062927197617261618061b48694918480a39781b67184b064b06120b6a79184a8b380a371838173605250b140b1b671a34184b0a6306120a0b460b4a8b387b381b3b07343b170b1b671b731) = box19941_18_gram128_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x80949062927197617261618061b48694918480a39781b67184b064b06120b6a79184a8b380a371838173605250b140b1b671a34184b0a6306120a0b460b4a8b387b381b3b07343b170b1b671b731 box19941_18_gram128_run0_eq (box19941_18_gram128_run32_eq)

def box19941_18_gram128 : Tree 12 := .close 39 0x80949062927197617261618061b48694918480a39781b67184b064b06120b6a79184a8b380a371838173605250b140b1b671a34184b0a6306120a0b460b4a8b387b381b3b07343b170b1b671b731
private theorem box19941_18_gram128_checked : box19941_18_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram127_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram128_run (by decide +kernel)

private def box19941_18_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram127_right.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7869480a36052653250b140b1a05184b064b0b680a6306320a0b460b4869480a3b073605250b140b1b671a05184b064b0612043ba60b450b4a8b3a0b370b3b073))).map Grid.toRows)
private def box19941_18_gram129_run0 : Option (Grid 12) := box19941_18_gram129_run0Rows.map Grid.ofRows
private theorem box19941_18_gram129_run0_eq : (box19941_18_gram127_right.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7869480a36052653250b140b1a05184b064b0b680a6306320a0b460b4869480a3b073605250b140b1b671a05184b064b0612043ba60b450b4a8b3a0b370b3b073)) = box19941_18_gram129_run0 := by decide +kernel

private def box19941_18_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram129_run0.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7))).map Grid.toRows)
private def box19941_18_gram129_run32 : Option (Grid 12) := box19941_18_gram129_run32Rows.map Grid.ofRows
private theorem box19941_18_gram129_run32_eq : (box19941_18_gram129_run0.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7)) = box19941_18_gram129_run32 := by decide +kernel

private def box19941_18_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram129_run32.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b3))).map Grid.toRows)
private def box19941_18_gram129_run64 : Option (Grid 12) := box19941_18_gram129_run64Rows.map Grid.ofRows
private theorem box19941_18_gram129_run64_eq : (box19941_18_gram129_run32.bind (run row19941Orientation.signs 32 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b3)) = box19941_18_gram129_run64 := by decide +kernel

private def box19941_18_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram129_run64.bind (run row19941Orientation.signs 6 0x908480a3a063a65353629062))).map Grid.toRows)
private def box19941_18_gram129_run96 : Option (Grid 12) := box19941_18_gram129_run96Rows.map Grid.ofRows
private theorem box19941_18_gram129_run96_eq : (box19941_18_gram129_run64.bind (run row19941Orientation.signs 6 0x908480a3a063a65353629062)) = box19941_18_gram129_run96 := by decide +kernel

private theorem box19941_18_gram129_run : box19941_18_gram127_right.bind (run row19941Orientation.signs 102 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7869480a36052653250b140b1a05184b064b0b680a6306320a0b460b4869480a3b073605250b140b1b671a05184b064b0612043ba60b450b4a8b3a0b370b3b073) = box19941_18_gram129_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7869480a36052653250b140b1a05184b064b0b680a6306320a0b460b4869480a3b073605250b140b1b671a05184b064b0612043ba60b450b4a8b3a0b370b3b073 box19941_18_gram129_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7 box19941_18_gram129_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b3 box19941_18_gram129_run64_eq (box19941_18_gram129_run96_eq)))

def box19941_18_gram129 : Tree 12 := .close 102 0x908480a3a063a6535362906240626052653242b150b192719761a3414031a8b084b064b063b043b07260b2402130321097a68496429621b5b265926560b486949184a9649564b65486b3a0b380b370b3b6a3b063a06360526532a6b140b19571b051a34184b064b063b043b061b0b630b05450626052635165206120b6a761b460b464b0b680a6306320b6a7869480a36052653250b140b1a05184b064b0b680a6306320a0b460b4869480a3b073605250b140b1b671a05184b064b0612043ba60b450b4a8b3a0b370b3b073
private theorem box19941_18_gram129_checked : box19941_18_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram127_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram129_run (by decide +kernel)

def box19941_18_gram127 : Tree 12 := .split 25 0xb671612060b4b6716120b6a760b4a632b6714031612043bab6a7a253a341a6534351a0519541a341a5b4a1b4918454b184b0 3 11 (-124598771324736) box19941_18_gram128 box19941_18_gram129
private theorem box19941_18_gram127_checked : box19941_18_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram127_run box19941_18_gram127_left_eq box19941_18_gram127_right_eq box19941_18_gram128_checked box19941_18_gram129_checked

def box19941_18_gram125 : Tree 12 := .split 25 0x63206052653270b150b16320b0736052653270b150b1b07370b1435165206320a2b5a5b4b073605254b170b150b1b051b731 4 11 (34816164198942) box19941_18_gram126 box19941_18_gram127
private theorem box19941_18_gram125_checked : box19941_18_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram125_run box19941_18_gram125_left_eq box19941_18_gram125_right_eq box19941_18_gram126_checked box19941_18_gram127_checked

private def box19941_18_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram124_right.bind (run row19941Orientation.signs 31 0x60b4b6a7a67164b0612060b4b6a7b671a67164b061206052653250b14031632043baa8b3a1b3b07360527081b671a3416520a1b481b343b150b1b051b731))).map Grid.toRows)
private def box19941_18_gram130_run0 : Option (Grid 12) := box19941_18_gram130_run0Rows.map Grid.ofRows
private theorem box19941_18_gram130_run0_eq : (box19941_18_gram124_right.bind (run row19941Orientation.signs 31 0x60b4b6a7a67164b0612060b4b6a7b671a67164b061206052653250b14031632043baa8b3a1b3b07360527081b671a3416520a1b481b343b150b1b051b731)) = box19941_18_gram130_run0 := by decide +kernel

private theorem box19941_18_gram130_run : box19941_18_gram124_right.bind (run row19941Orientation.signs 31 0x60b4b6a7a67164b0612060b4b6a7b671a67164b061206052653250b14031632043baa8b3a1b3b07360527081b671a3416520a1b481b343b150b1b051b731) = box19941_18_gram130_run0 :=
  box19941_18_gram130_run0_eq

private def box19941_18_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram130_run0 0 0 4 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram130_left : Option (Grid 12) := box19941_18_gram130_leftRows.map Grid.ofRows
private theorem box19941_18_gram130_left_eq : splitChild? row19941Orientation.signs box19941_18_gram130_run0 0 0 4 11 (34816164198942) false = box19941_18_gram130_left := by decide +kernel

private def box19941_18_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram130_run0 0 0 4 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram130_right : Option (Grid 12) := box19941_18_gram130_rightRows.map Grid.ofRows
private theorem box19941_18_gram130_right_eq : splitChild? row19941Orientation.signs box19941_18_gram130_run0 0 0 4 11 (34816164198942) true = box19941_18_gram130_right := by decide +kernel

private def box19941_18_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram130_left.bind (run row19941Orientation.signs 32 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a397a374a372a381a371a3b0a380a3a2532153a0436052b341a341534190415041a531a031403164b074ba43bab6a7a9b4a3b4a1b4918454b143b1a67184b06120))).map Grid.toRows)
private def box19941_18_gram131_run0 : Option (Grid 12) := box19941_18_gram131_run0Rows.map Grid.ofRows
private theorem box19941_18_gram131_run0_eq : (box19941_18_gram130_left.bind (run row19941Orientation.signs 32 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a397a374a372a381a371a3b0a380a3a2532153a0436052b341a341534190415041a531a031403164b074ba43bab6a7a9b4a3b4a1b4918454b143b1a67184b06120)) = box19941_18_gram131_run0 := by decide +kernel

private def box19941_18_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram131_run0.bind (run row19941Orientation.signs 21 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a3))).map Grid.toRows)
private def box19941_18_gram131_run32 : Option (Grid 12) := box19941_18_gram131_run32Rows.map Grid.ofRows
private theorem box19941_18_gram131_run32_eq : (box19941_18_gram131_run0.bind (run row19941Orientation.signs 21 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a3)) = box19941_18_gram131_run32 := by decide +kernel

private theorem box19941_18_gram131_run : box19941_18_gram130_left.bind (run row19941Orientation.signs 53 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a397a374a372a381a371a3b0a380a3a2532153a0436052b341a341534190415041a531a031403164b074ba43bab6a7a9b4a3b4a1b4918454b143b1a67184b06120) = box19941_18_gram131_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a397a374a372a381a371a3b0a380a3a2532153a0436052b341a341534190415041a531a031403164b074ba43bab6a7a9b4a3b4a1b4918454b143b1a67184b06120 box19941_18_gram131_run0_eq (box19941_18_gram131_run32_eq)

def box19941_18_gram131 : Tree 12 := .close 53 0x906490626052653290819271403164b063b0b6306320321043bab6a763a760b491a490a4a974a674b7a397a374a372a381a371a3b0a380a3a2532153a0436052b341a341534190415041a531a031403164b074ba43bab6a7a9b4a3b4a1b4918454b143b1a67184b06120
private theorem box19941_18_gram131_checked : box19941_18_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram131_run (by decide +kernel)

private def box19941_18_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram130_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184b65481b380a381736052653263b150b19781b34184b064b0612043bab6a7a630a0b460b49184a8b387b381b380a3b073a051b341a341403143bab6a7a5b4a1b454b1b671a67184b06120))).map Grid.toRows)
private def box19941_18_gram132_run0 : Option (Grid 12) := box19941_18_gram132_run0Rows.map Grid.ofRows
private theorem box19941_18_gram132_run0_eq : (box19941_18_gram130_right.bind (run row19941Orientation.signs 32 0x8094906292719761618061b460b486949184b65481b380a381736052653263b150b19781b34184b064b0612043bab6a7a630a0b460b49184a8b387b381b380a3b073a051b341a341403143bab6a7a5b4a1b454b1b671a67184b06120)) = box19941_18_gram132_run0 := by decide +kernel

private def box19941_18_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram132_run0.bind (run row19941Orientation.signs 14 0x8094906292719761618061b460b486949184b65481b380a381736052))).map Grid.toRows)
private def box19941_18_gram132_run32 : Option (Grid 12) := box19941_18_gram132_run32Rows.map Grid.ofRows
private theorem box19941_18_gram132_run32_eq : (box19941_18_gram132_run0.bind (run row19941Orientation.signs 14 0x8094906292719761618061b460b486949184b65481b380a381736052)) = box19941_18_gram132_run32 := by decide +kernel

private theorem box19941_18_gram132_run : box19941_18_gram130_right.bind (run row19941Orientation.signs 46 0x8094906292719761618061b460b486949184b65481b380a381736052653263b150b19781b34184b064b0612043bab6a7a630a0b460b49184a8b387b381b380a3b073a051b341a341403143bab6a7a5b4a1b454b1b671a67184b06120) = box19941_18_gram132_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x8094906292719761618061b460b486949184b65481b380a381736052653263b150b19781b34184b064b0612043bab6a7a630a0b460b49184a8b387b381b380a3b073a051b341a341403143bab6a7a5b4a1b454b1b671a67184b06120 box19941_18_gram132_run0_eq (box19941_18_gram132_run32_eq)

def box19941_18_gram132 : Tree 12 := .close 46 0x8094906292719761618061b460b486949184b65481b380a381736052653263b150b19781b34184b064b0612043bab6a7a630a0b460b49184a8b387b381b380a3b073a051b341a341403143bab6a7a5b4a1b454b1b671a67184b06120
private theorem box19941_18_gram132_checked : box19941_18_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram132_run (by decide +kernel)

def box19941_18_gram130 : Tree 12 := .split 31 0x60b4b6a7a67164b0612060b4b6a7b671a67164b061206052653250b14031632043baa8b3a1b3b07360527081b671a3416520a1b481b343b150b1b051b731 4 11 (34816164198942) box19941_18_gram131 box19941_18_gram132
private theorem box19941_18_gram130_checked : box19941_18_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram130_run box19941_18_gram130_left_eq box19941_18_gram130_right_eq box19941_18_gram131_checked box19941_18_gram132_checked

def box19941_18_gram124 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (80811193547057) box19941_18_gram125 box19941_18_gram130
private theorem box19941_18_gram124_checked : box19941_18_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram124_run box19941_18_gram124_left_eq box19941_18_gram124_right_eq box19941_18_gram125_checked box19941_18_gram130_checked

def box19941_18_gram122 : Tree 12 := .split 0 0x0 3 11 (-133890077091327) box19941_18_gram123 box19941_18_gram124
theorem box19941_18_gram122_checked : box19941_18_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram122_run box19941_18_gram122_left_eq box19941_18_gram122_right_eq box19941_18_gram123_checked box19941_18_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
