module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram80_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b051b731))).map Grid.toRows)
private def box19941_30_gram88_run0 : Option (Grid 12) := box19941_30_gram88_run0Rows.map Grid.ofRows
private theorem box19941_30_gram88_run0_eq : (box19941_30_gram80_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b051b731)) = box19941_30_gram88_run0 := by decide +kernel

private theorem box19941_30_gram88_run : box19941_30_gram80_right.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708181b3b051b731) = box19941_30_gram88_run0 :=
  box19941_30_gram88_run0_eq

private def box19941_30_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram88_run0 0 0 4 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram88_left : Option (Grid 12) := box19941_30_gram88_leftRows.map Grid.ofRows
private theorem box19941_30_gram88_left_eq : splitChild? row19941Orientation.signs box19941_30_gram88_run0 0 0 4 11 (41103732437500) false = box19941_30_gram88_left := by decide +kernel

private def box19941_30_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram88_run0 0 0 4 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram88_right : Option (Grid 12) := box19941_30_gram88_rightRows.map Grid.ofRows
private theorem box19941_30_gram88_right_eq : splitChild? row19941Orientation.signs box19941_30_gram88_run0 0 0 4 11 (41103732437500) true = box19941_30_gram88_right := by decide +kernel

private def box19941_30_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram88_left.bind (run row19941Orientation.signs 22 0xb65260526532b671b251503184b05341403121306320321043bab7a32153a341534143baa5b4a1b454b143b1))).map Grid.toRows)
private def box19941_30_gram89_run0 : Option (Grid 12) := box19941_30_gram89_run0Rows.map Grid.ofRows
private theorem box19941_30_gram89_run0_eq : (box19941_30_gram88_left.bind (run row19941Orientation.signs 22 0xb65260526532b671b251503184b05341403121306320321043bab7a32153a341534143baa5b4a1b454b143b1)) = box19941_30_gram89_run0 := by decide +kernel

private theorem box19941_30_gram89_run : box19941_30_gram88_left.bind (run row19941Orientation.signs 22 0xb65260526532b671b251503184b05341403121306320321043bab7a32153a341534143baa5b4a1b454b143b1) = box19941_30_gram89_run0 :=
  box19941_30_gram89_run0_eq

private def box19941_30_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram89_run0 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram89_left : Option (Grid 12) := box19941_30_gram89_leftRows.map Grid.ofRows
private theorem box19941_30_gram89_left_eq : splitChild? row19941Orientation.signs box19941_30_gram89_run0 0 0 3 11 (-125308936066737) false = box19941_30_gram89_left := by decide +kernel

private def box19941_30_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram89_run0 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram89_right : Option (Grid 12) := box19941_30_gram89_rightRows.map Grid.ofRows
private theorem box19941_30_gram89_right_eq : splitChild? row19941Orientation.signs box19941_30_gram89_run0 0 0 3 11 (-125308936066737) true = box19941_30_gram89_right := by decide +kernel

private def box19941_30_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram89_left.bind (run row19941Orientation.signs 32 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b064b0a630213063206120321043ba60b49184a8b387b384b3a1b381b3a0b370b3b7a3b0732153a04360526532a3b143b1b671b731b03164b02130632061203210))).map Grid.toRows)
private def box19941_30_gram90_run0 : Option (Grid 12) := box19941_30_gram90_run0Rows.map Grid.ofRows
private theorem box19941_30_gram90_run0_eq : (box19941_30_gram89_left.bind (run row19941Orientation.signs 32 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b064b0a630213063206120321043ba60b49184a8b387b384b3a1b381b3a0b370b3b7a3b0732153a04360526532a3b143b1b671b731b03164b02130632061203210)) = box19941_30_gram90_run0 := by decide +kernel

private def box19941_30_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram90_run0.bind (run row19941Orientation.signs 32 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b0))).map Grid.toRows)
private def box19941_30_gram90_run32 : Option (Grid 12) := box19941_30_gram90_run32Rows.map Grid.ofRows
private theorem box19941_30_gram90_run32_eq : (box19941_30_gram90_run0.bind (run row19941Orientation.signs 32 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b0)) = box19941_30_gram90_run32 := by decide +kernel

private def box19941_30_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram90_run32.bind (run row19941Orientation.signs 22 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a051534150314031))).map Grid.toRows)
private def box19941_30_gram90_run64 : Option (Grid 12) := box19941_30_gram90_run64Rows.map Grid.ofRows
private theorem box19941_30_gram90_run64_eq : (box19941_30_gram90_run32.bind (run row19941Orientation.signs 22 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a051534150314031)) = box19941_30_gram90_run64 := by decide +kernel

private theorem box19941_30_gram90_run : box19941_30_gram89_left.bind (run row19941Orientation.signs 86 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b064b0a630213063206120321043ba60b49184a8b387b384b3a1b381b3a0b370b3b7a3b0732153a04360526532a3b143b1b671b731b03164b02130632061203210) = box19941_30_gram90_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b064b0a630213063206120321043ba60b49184a8b387b384b3a1b381b3a0b370b3b7a3b0732153a04360526532a3b143b1b671b731b03164b02130632061203210 box19941_30_gram90_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b0 box19941_30_gram90_run32_eq (box19941_30_gram90_run64_eq))

def box19941_30_gram90 : Tree 12 := .close 86 0x90849062605292b1503184b08490b980b940b26560b4918480a39062605292b1b671b251a05153415031403184b064b0b9806180b9402130321043bab9a8b6a79076b26560b4869491849084a8b3b7a3b0a380a371838173215365329781b671a051a34153419041403184b064b0a630213063206120321043ba60b49184a8b387b384b3a1b381b3a0b370b3b7a3b0732153a04360526532a3b143b1b671b731b03164b02130632061203210
private theorem box19941_30_gram90_checked : box19941_30_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram90_run (by decide +kernel)

private def box19941_30_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram89_right.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043bab6a760b4718381732153b043a043b671a671a3415341403164b021306120321043ba60b487b3a1b381b3b7a32153b04360526532b67164b02130632061203210))).map Grid.toRows)
private def box19941_30_gram91_run0 : Option (Grid 12) := box19941_30_gram91_run0Rows.map Grid.ofRows
private theorem box19941_30_gram91_run0_eq : (box19941_30_gram89_right.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043bab6a760b4718381732153b043a043b671a671a3415341403164b021306120321043ba60b487b3a1b381b3b7a32153b04360526532b67164b02130632061203210)) = box19941_30_gram91_run0 := by decide +kernel

private def box19941_30_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram91_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043ba))).map Grid.toRows)
private def box19941_30_gram91_run32 : Option (Grid 12) := box19941_30_gram91_run32Rows.map Grid.ofRows
private theorem box19941_30_gram91_run32_eq : (box19941_30_gram91_run0.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043ba)) = box19941_30_gram91_run32 := by decide +kernel

private def box19941_30_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram91_run32.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130))).map Grid.toRows)
private def box19941_30_gram91_run64 : Option (Grid 12) := box19941_30_gram91_run64Rows.map Grid.ofRows
private theorem box19941_30_gram91_run64_eq : (box19941_30_gram91_run32.bind (run row19941Orientation.signs 32 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130)) = box19941_30_gram91_run64 := by decide +kernel

private def box19941_30_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram91_run64.bind (run row19941Orientation.signs 27 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b680))).map Grid.toRows)
private def box19941_30_gram91_run96 : Option (Grid 12) := box19941_30_gram91_run96Rows.map Grid.ofRows
private theorem box19941_30_gram91_run96_eq : (box19941_30_gram91_run64.bind (run row19941Orientation.signs 27 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b680)) = box19941_30_gram91_run96 := by decide +kernel

private theorem box19941_30_gram91_run : box19941_30_gram89_right.bind (run row19941Orientation.signs 123 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043bab6a760b4718381732153b043a043b671a671a3415341403164b021306120321043ba60b487b3a1b381b3b7a32153b04360526532b67164b02130632061203210) = box19941_30_gram91_run96 :=
  run_from_eq row19941Orientation.signs 32 91 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043bab6a760b4718381732153b043a043b671a671a3415341403164b021306120321043ba60b487b3a1b381b3b7a32153b04360526532b67164b02130632061203210 box19941_30_gram91_run0_eq (run_from_eq row19941Orientation.signs 32 59 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043ba box19941_30_gram91_run32_eq (run_from_eq row19941Orientation.signs 32 27 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130 box19941_30_gram91_run64_eq (box19941_30_gram91_run96_eq)))

def box19941_30_gram91 : Tree 12 := .close 123 0x809480a39062605292b1b25184b0b980b940213065203210b265a0b460b491849084a0b3b0a380a390625062b051923184b064b0b68060b4869493849184a0b380a3215350626052b05184b064b0213065203210b6a760b4a0b380a32153506260526532b05160b4a0b35062a671b051904164b02130632061203210b6a760b45062b671a67164b0213061203210b6a7a0b460b49184a8b384b3b7a3b04360526532b671a6715031403164b0213063206120321043bab6a760b4718381732153b043a043b671a671a3415341403164b021306120321043ba60b487b3a1b381b3b7a32153b04360526532b67164b02130632061203210
private theorem box19941_30_gram91_checked : box19941_30_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram91_run (by decide +kernel)

def box19941_30_gram89 : Tree 12 := .split 22 0xb65260526532b671b251503184b05341403121306320321043bab7a32153a341534143baa5b4a1b454b143b1 3 11 (-125308936066737) box19941_30_gram90 box19941_30_gram91
private theorem box19941_30_gram89_checked : box19941_30_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram89_run box19941_30_gram89_left_eq box19941_30_gram89_right_eq box19941_30_gram90_checked box19941_30_gram91_checked

private def box19941_30_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram88_right.bind (run row19941Orientation.signs 5 0xa051a2b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_30_gram92_run0 : Option (Grid 12) := box19941_30_gram92_run0Rows.map Grid.ofRows
private theorem box19941_30_gram92_run0_eq : (box19941_30_gram88_right.bind (run row19941Orientation.signs 5 0xa051a2b5a5b4a1b454b1)) = box19941_30_gram92_run0 := by decide +kernel

private theorem box19941_30_gram92_run : box19941_30_gram88_right.bind (run row19941Orientation.signs 5 0xa051a2b5a5b4a1b454b1) = box19941_30_gram92_run0 :=
  box19941_30_gram92_run0_eq

private def box19941_30_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram92_run0 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram92_left : Option (Grid 12) := box19941_30_gram92_leftRows.map Grid.ofRows
private theorem box19941_30_gram92_left_eq : splitChild? row19941Orientation.signs box19941_30_gram92_run0 0 0 3 11 (-125308936066737) false = box19941_30_gram92_left := by decide +kernel

private def box19941_30_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram92_run0 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram92_right : Option (Grid 12) := box19941_30_gram92_rightRows.map Grid.ofRows
private theorem box19941_30_gram92_right_eq : splitChild? row19941Orientation.signs box19941_30_gram92_run0 0 0 3 11 (-125308936066737) true = box19941_30_gram92_right := by decide +kernel

private def box19941_30_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram92_left.bind (run row19941Orientation.signs 14 0x6320a0b471838173b073605240b1a8b387b381b370b3a3b1b731b031))).map Grid.toRows)
private def box19941_30_gram93_run0 : Option (Grid 12) := box19941_30_gram93_run0Rows.map Grid.ofRows
private theorem box19941_30_gram93_run0_eq : (box19941_30_gram92_left.bind (run row19941Orientation.signs 14 0x6320a0b471838173b073605240b1a8b387b381b370b3a3b1b731b031)) = box19941_30_gram93_run0 := by decide +kernel

private theorem box19941_30_gram93_run : box19941_30_gram92_left.bind (run row19941Orientation.signs 14 0x6320a0b471838173b073605240b1a8b387b381b370b3a3b1b731b031) = box19941_30_gram93_run0 :=
  box19941_30_gram93_run0_eq

private def box19941_30_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram93_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram93_left : Option (Grid 12) := box19941_30_gram93_leftRows.map Grid.ofRows
private theorem box19941_30_gram93_left_eq : splitChild? row19941Orientation.signs box19941_30_gram93_run0 0 0 1 11 (69172133647245) false = box19941_30_gram93_left := by decide +kernel

private def box19941_30_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram93_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram93_right : Option (Grid 12) := box19941_30_gram93_rightRows.map Grid.ofRows
private theorem box19941_30_gram93_right_eq : splitChild? row19941Orientation.signs box19941_30_gram93_run0 0 0 1 11 (69172133647245) true = box19941_30_gram93_right := by decide +kernel

private def box19941_30_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram93_left.bind (run row19941Orientation.signs 32 0x60b464b021309781b6719041918480a32153a051534184b06120321043baa5b4a0b460b4a8b387b380a32153b6526052653254b1a3b153b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram94_run0 : Option (Grid 12) := box19941_30_gram94_run0Rows.map Grid.ofRows
private theorem box19941_30_gram94_run0_eq : (box19941_30_gram93_left.bind (run row19941Orientation.signs 32 0x60b464b021309781b6719041918480a32153a051534184b06120321043baa5b4a0b460b4a8b387b380a32153b6526052653254b1a3b153b1a0b150b140b1b671b251b731b031)) = box19941_30_gram94_run0 := by decide +kernel

private def box19941_30_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram94_run0.bind (run row19941Orientation.signs 3 0x60b464b02130))).map Grid.toRows)
private def box19941_30_gram94_run32 : Option (Grid 12) := box19941_30_gram94_run32Rows.map Grid.ofRows
private theorem box19941_30_gram94_run32_eq : (box19941_30_gram94_run0.bind (run row19941Orientation.signs 3 0x60b464b02130)) = box19941_30_gram94_run32 := by decide +kernel

private theorem box19941_30_gram94_run : box19941_30_gram93_left.bind (run row19941Orientation.signs 35 0x60b464b021309781b6719041918480a32153a051534184b06120321043baa5b4a0b460b4a8b387b380a32153b6526052653254b1a3b153b1a0b150b140b1b671b251b731b031) = box19941_30_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x60b464b021309781b6719041918480a32153a051534184b06120321043baa5b4a0b460b4a8b387b380a32153b6526052653254b1a3b153b1a0b150b140b1b671b251b731b031 box19941_30_gram94_run0_eq (box19941_30_gram94_run32_eq)

private def box19941_30_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram94_run32 0 0 4 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram94_left : Option (Grid 12) := box19941_30_gram94_leftRows.map Grid.ofRows
private theorem box19941_30_gram94_left_eq : splitChild? row19941Orientation.signs box19941_30_gram94_run32 0 0 4 11 (46717412679449) false = box19941_30_gram94_left := by decide +kernel

private def box19941_30_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram94_run32 0 0 4 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram94_right : Option (Grid 12) := box19941_30_gram94_rightRows.map Grid.ofRows
private theorem box19941_30_gram94_right_eq : splitChild? row19941Orientation.signs box19941_30_gram94_run32 0 0 4 11 (46717412679449) true = box19941_30_gram94_right := by decide +kernel

private def box19941_30_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram94_left.bind (run row19941Orientation.signs 32 0x4098809480a39062a05184b092a0a9409084a8b380a3a25390625062a3b192b192a1b251a051b94021309076a2b5b265a9b4a5b4a1b4a0b460b491849084653254b1b671b25184b0632061203210))).map Grid.toRows)
private def box19941_30_gram95_run0 : Option (Grid 12) := box19941_30_gram95_run0Rows.map Grid.ofRows
private theorem box19941_30_gram95_run0_eq : (box19941_30_gram94_left.bind (run row19941Orientation.signs 32 0x4098809480a39062a05184b092a0a9409084a8b380a3a25390625062a3b192b192a1b251a051b94021309076a2b5b265a9b4a5b4a1b4a0b460b491849084653254b1b671b25184b0632061203210)) = box19941_30_gram95_run0 := by decide +kernel

private def box19941_30_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram95_run0.bind (run row19941Orientation.signs 7 0x4098809480a39062a05184b092a0))).map Grid.toRows)
private def box19941_30_gram95_run32 : Option (Grid 12) := box19941_30_gram95_run32Rows.map Grid.ofRows
private theorem box19941_30_gram95_run32_eq : (box19941_30_gram95_run0.bind (run row19941Orientation.signs 7 0x4098809480a39062a05184b092a0)) = box19941_30_gram95_run32 := by decide +kernel

private theorem box19941_30_gram95_run : box19941_30_gram94_left.bind (run row19941Orientation.signs 39 0x4098809480a39062a05184b092a0a9409084a8b380a3a25390625062a3b192b192a1b251a051b94021309076a2b5b265a9b4a5b4a1b4a0b460b491849084653254b1b671b25184b0632061203210) = box19941_30_gram95_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x4098809480a39062a05184b092a0a9409084a8b380a3a25390625062a3b192b192a1b251a051b94021309076a2b5b265a9b4a5b4a1b4a0b460b491849084653254b1b671b25184b0632061203210 box19941_30_gram95_run0_eq (box19941_30_gram95_run32_eq)

def box19941_30_gram95 : Tree 12 := .close 39 0x4098809480a39062a05184b092a0a9409084a8b380a3a25390625062a3b192b192a1b251a051b94021309076a2b5b265a9b4a5b4a1b4a0b460b491849084653254b1b671b25184b0632061203210
private theorem box19941_30_gram95_checked : box19941_30_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram94_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram95_run (by decide +kernel)

private def box19941_30_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram94_right.bind (run row19941Orientation.signs 32 0x803181308094906284b092a0a94060b4908480a3a2539062a3b192b1b671b251a051534184b0b94021306120321043ba9076b265a5b4a1b4a0b460b4918490842153653254b140b1b67184b02130632061203210))).map Grid.toRows)
private def box19941_30_gram96_run0 : Option (Grid 12) := box19941_30_gram96_run0Rows.map Grid.ofRows
private theorem box19941_30_gram96_run0_eq : (box19941_30_gram94_right.bind (run row19941Orientation.signs 32 0x803181308094906284b092a0a94060b4908480a3a2539062a3b192b1b671b251a051534184b0b94021306120321043ba9076b265a5b4a1b4a0b460b4918490842153653254b140b1b67184b02130632061203210)) = box19941_30_gram96_run0 := by decide +kernel

private def box19941_30_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram96_run0.bind (run row19941Orientation.signs 10 0x803181308094906284b092a0a94060b4908480a3))).map Grid.toRows)
private def box19941_30_gram96_run32 : Option (Grid 12) := box19941_30_gram96_run32Rows.map Grid.ofRows
private theorem box19941_30_gram96_run32_eq : (box19941_30_gram96_run0.bind (run row19941Orientation.signs 10 0x803181308094906284b092a0a94060b4908480a3)) = box19941_30_gram96_run32 := by decide +kernel

private theorem box19941_30_gram96_run : box19941_30_gram94_right.bind (run row19941Orientation.signs 42 0x803181308094906284b092a0a94060b4908480a3a2539062a3b192b1b671b251a051534184b0b94021306120321043ba9076b265a5b4a1b4a0b460b4918490842153653254b140b1b67184b02130632061203210) = box19941_30_gram96_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x803181308094906284b092a0a94060b4908480a3a2539062a3b192b1b671b251a051534184b0b94021306120321043ba9076b265a5b4a1b4a0b460b4918490842153653254b140b1b67184b02130632061203210 box19941_30_gram96_run0_eq (box19941_30_gram96_run32_eq)

def box19941_30_gram96 : Tree 12 := .close 42 0x803181308094906284b092a0a94060b4908480a3a2539062a3b192b1b671b251a051534184b0b94021306120321043ba9076b265a5b4a1b4a0b460b4918490842153653254b140b1b67184b02130632061203210
private theorem box19941_30_gram96_checked : box19941_30_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram96_run (by decide +kernel)

def box19941_30_gram94 : Tree 12 := .split 35 0x60b464b021309781b6719041918480a32153a051534184b06120321043baa5b4a0b460b4a8b387b380a32153b6526052653254b1a3b153b1a0b150b140b1b671b251b731b031 4 11 (46717412679449) box19941_30_gram95 box19941_30_gram96
private theorem box19941_30_gram94_checked : box19941_30_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram93_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram94_run box19941_30_gram94_left_eq box19941_30_gram94_right_eq box19941_30_gram95_checked box19941_30_gram96_checked

private def box19941_30_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram93_right.bind (run row19941Orientation.signs 32 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a34153417531403184b064b021306120321043baa5b4a1b4a0b460b487b381b370b380a32153b6526052653254b1a3b153b143b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram97_run0 : Option (Grid 12) := box19941_30_gram97_run0Rows.map Grid.ofRows
private theorem box19941_30_gram97_run0_eq : (box19941_30_gram93_right.bind (run row19941Orientation.signs 32 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a34153417531403184b064b021306120321043baa5b4a1b4a0b460b487b381b370b380a32153b6526052653254b1a3b153b143b1a0b150b140b1b671b251b731b031)) = box19941_30_gram97_run0 := by decide +kernel

private def box19941_30_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram97_run0.bind (run row19941Orientation.signs 26 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a341))).map Grid.toRows)
private def box19941_30_gram97_run32 : Option (Grid 12) := box19941_30_gram97_run32Rows.map Grid.ofRows
private theorem box19941_30_gram97_run32_eq : (box19941_30_gram97_run0.bind (run row19941Orientation.signs 26 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a341)) = box19941_30_gram97_run32 := by decide +kernel

private theorem box19941_30_gram97_run : box19941_30_gram93_right.bind (run row19941Orientation.signs 58 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a34153417531403184b064b021306120321043baa5b4a1b4a0b460b487b381b370b380a32153b6526052653254b1a3b153b143b1a0b150b140b1b671b251b731b031) = box19941_30_gram97_run32 :=
  run_from_eq row19941Orientation.signs 32 26 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a34153417531403184b064b021306120321043baa5b4a1b4a0b460b487b381b370b380a32153b6526052653254b1a3b153b143b1a0b150b140b1b671b251b731b031 box19941_30_gram97_run0_eq (box19941_30_gram97_run32_eq)

def box19941_30_gram97 : Tree 12 := .close 58 0x809480a39062927197617261403184b021306120321043ba61b460b49184a8b37183807372532153b6529781b671b251a051a34153417531403184b064b021306120321043baa5b4a1b4a0b460b487b381b370b380a32153b6526052653254b1a3b153b143b1a0b150b140b1b671b251b731b031
private theorem box19941_30_gram97_checked : box19941_30_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram97_run (by decide +kernel)

def box19941_30_gram93 : Tree 12 := .split 14 0x6320a0b471838173b073605240b1a8b387b381b370b3a3b1b731b031 1 11 (69172133647245) box19941_30_gram94 box19941_30_gram97
private theorem box19941_30_gram93_checked : box19941_30_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram93_run box19941_30_gram93_left_eq box19941_30_gram93_right_eq box19941_30_gram94_checked box19941_30_gram97_checked

private def box19941_30_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram92_right.bind (run row19941Orientation.signs 9 0x6052653250b16320b0736052708143ba87b3))).map Grid.toRows)
private def box19941_30_gram98_run0 : Option (Grid 12) := box19941_30_gram98_run0Rows.map Grid.ofRows
private theorem box19941_30_gram98_run0_eq : (box19941_30_gram92_right.bind (run row19941Orientation.signs 9 0x6052653250b16320b0736052708143ba87b3)) = box19941_30_gram98_run0 := by decide +kernel

private theorem box19941_30_gram98_run : box19941_30_gram92_right.bind (run row19941Orientation.signs 9 0x6052653250b16320b0736052708143ba87b3) = box19941_30_gram98_run0 :=
  box19941_30_gram98_run0_eq

private def box19941_30_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram98_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram98_left : Option (Grid 12) := box19941_30_gram98_leftRows.map Grid.ofRows
private theorem box19941_30_gram98_left_eq : splitChild? row19941Orientation.signs box19941_30_gram98_run0 0 0 1 11 (69172133647245) false = box19941_30_gram98_left := by decide +kernel

private def box19941_30_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram98_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram98_right : Option (Grid 12) := box19941_30_gram98_rightRows.map Grid.ofRows
private theorem box19941_30_gram98_right_eq : splitChild? row19941Orientation.signs box19941_30_gram98_run0 0 0 1 11 (69172133647245) true = box19941_30_gram98_right := by decide +kernel

private def box19941_30_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram98_left.bind (run row19941Orientation.signs 32 0x653161b05360b64065406340b6306320321060b42153b6526052653253b1b6716351b251534164b061b02150b6526052653254b143b150b140b1b671b251b051b731b03163206120))).map Grid.toRows)
private def box19941_30_gram99_run0 : Option (Grid 12) := box19941_30_gram99_run0Rows.map Grid.ofRows
private theorem box19941_30_gram99_run0_eq : (box19941_30_gram98_left.bind (run row19941Orientation.signs 32 0x653161b05360b64065406340b6306320321060b42153b6526052653253b1b6716351b251534164b061b02150b6526052653254b143b150b140b1b671b251b051b731b03163206120)) = box19941_30_gram99_run0 := by decide +kernel

private def box19941_30_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram99_run0.bind (run row19941Orientation.signs 4 0x653161b05360b640))).map Grid.toRows)
private def box19941_30_gram99_run32 : Option (Grid 12) := box19941_30_gram99_run32Rows.map Grid.ofRows
private theorem box19941_30_gram99_run32_eq : (box19941_30_gram99_run0.bind (run row19941Orientation.signs 4 0x653161b05360b640)) = box19941_30_gram99_run32 := by decide +kernel

private theorem box19941_30_gram99_run : box19941_30_gram98_left.bind (run row19941Orientation.signs 36 0x653161b05360b64065406340b6306320321060b42153b6526052653253b1b6716351b251534164b061b02150b6526052653254b143b150b140b1b671b251b051b731b03163206120) = box19941_30_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x653161b05360b64065406340b6306320321060b42153b6526052653253b1b6716351b251534164b061b02150b6526052653254b143b150b140b1b671b251b051b731b03163206120 box19941_30_gram99_run0_eq (box19941_30_gram99_run32_eq)

def box19941_30_gram99 : Tree 12 := .close 36 0x653161b05360b64065406340b6306320321060b42153b6526052653253b1b6716351b251534164b061b02150b6526052653254b143b150b140b1b671b251b051b731b03163206120
private theorem box19941_30_gram99_checked : box19941_30_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram99_run (by decide +kernel)

private def box19941_30_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram98_right.bind (run row19941Orientation.signs 24 0x80a371838173a8b3a3b1a051a5b4a1b4a0b460b487b381b370b3b652605254b1a0b150b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_30_gram100_run0 : Option (Grid 12) := box19941_30_gram100_run0Rows.map Grid.ofRows
private theorem box19941_30_gram100_run0_eq : (box19941_30_gram98_right.bind (run row19941Orientation.signs 24 0x80a371838173a8b3a3b1a051a5b4a1b4a0b460b487b381b370b3b652605254b1a0b150b140b1b671b251b731b0316120)) = box19941_30_gram100_run0 := by decide +kernel

private theorem box19941_30_gram100_run : box19941_30_gram98_right.bind (run row19941Orientation.signs 24 0x80a371838173a8b3a3b1a051a5b4a1b4a0b460b487b381b370b3b652605254b1a0b150b140b1b671b251b731b0316120) = box19941_30_gram100_run0 :=
  box19941_30_gram100_run0_eq

private def box19941_30_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram100_run0 0 0 4 11 (46717412679449) false).map Grid.toRows)
private def box19941_30_gram100_left : Option (Grid 12) := box19941_30_gram100_leftRows.map Grid.ofRows
private theorem box19941_30_gram100_left_eq : splitChild? row19941Orientation.signs box19941_30_gram100_run0 0 0 4 11 (46717412679449) false = box19941_30_gram100_left := by decide +kernel

private def box19941_30_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram100_run0 0 0 4 11 (46717412679449) true).map Grid.toRows)
private def box19941_30_gram100_right : Option (Grid 12) := box19941_30_gram100_rightRows.map Grid.ofRows
private theorem box19941_30_gram100_right_eq : splitChild? row19941Orientation.signs box19941_30_gram100_run0 0 0 4 11 (46717412679449) true = box19941_30_gram100_right := by decide +kernel

private def box19941_30_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram100_left.bind (run row19941Orientation.signs 32 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b460b49084a8b3b7a3b0a380a321536532a3b19781b671a05153419041403164b0a63063206120321043baa5b4a3b4a1b460b49184215354b143b1b67184b064b0))).map Grid.toRows)
private def box19941_30_gram101_run0 : Option (Grid 12) := box19941_30_gram101_run0Rows.map Grid.ofRows
private theorem box19941_30_gram101_run0_eq : (box19941_30_gram100_left.bind (run row19941Orientation.signs 32 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b460b49084a8b3b7a3b0a380a321536532a3b19781b671a05153419041403164b0a63063206120321043baa5b4a3b4a1b460b49184215354b143b1b67184b064b0)) = box19941_30_gram101_run0 := by decide +kernel

private def box19941_30_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram101_run0.bind (run row19941Orientation.signs 32 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b4))).map Grid.toRows)
private def box19941_30_gram101_run32 : Option (Grid 12) := box19941_30_gram101_run32Rows.map Grid.ofRows
private theorem box19941_30_gram101_run32_eq : (box19941_30_gram101_run0.bind (run row19941Orientation.signs 32 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b4)) = box19941_30_gram101_run32 := by decide +kernel

private def box19941_30_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram101_run32.bind (run row19941Orientation.signs 5 0x908480a390626052a051))).map Grid.toRows)
private def box19941_30_gram101_run64 : Option (Grid 12) := box19941_30_gram101_run64Rows.map Grid.ofRows
private theorem box19941_30_gram101_run64_eq : (box19941_30_gram101_run32.bind (run row19941Orientation.signs 5 0x908480a390626052a051)) = box19941_30_gram101_run64 := by decide +kernel

private theorem box19941_30_gram101_run : box19941_30_gram100_left.bind (run row19941Orientation.signs 69 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b460b49084a8b3b7a3b0a380a321536532a3b19781b671a05153419041403164b0a63063206120321043baa5b4a3b4a1b460b49184215354b143b1b67184b064b0) = box19941_30_gram101_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b460b49084a8b3b7a3b0a380a321536532a3b19781b671a05153419041403164b0a63063206120321043baa5b4a3b4a1b460b49184215354b143b1b67184b064b0 box19941_30_gram101_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b4 box19941_30_gram101_run32_eq (box19941_30_gram101_run64_eq))

def box19941_30_gram101 : Tree 12 := .close 69 0x908480a390626052a051503184b092a08490a940652060b4b0a380a3a253906250626052653292b1b671b251a051534150314031b980b940213063206120321043bab6a79076b265a0b460b49084a8b3b7a3b0a380a321536532a3b19781b671a05153419041403164b0a63063206120321043baa5b4a3b4a1b460b49184215354b143b1b67184b064b0
private theorem box19941_30_gram101_checked : box19941_30_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram101_run (by decide +kernel)

private def box19941_30_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram100_right.bind (run row19941Orientation.signs 32 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b491849084a8b380a321536532a3b19781b671a0515341904184b0a630213063206120321043baa9b4a5b4a1b4a0b460b49184215364b154b140b1b67184b06120))).map Grid.toRows)
private def box19941_30_gram102_run0 : Option (Grid 12) := box19941_30_gram102_run0Rows.map Grid.ofRows
private theorem box19941_30_gram102_run0_eq : (box19941_30_gram100_right.bind (run row19941Orientation.signs 32 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b491849084a8b380a321536532a3b19781b671a0515341904184b0a630213063206120321043baa9b4a5b4a1b4a0b460b49184215364b154b140b1b67184b06120)) = box19941_30_gram102_run0 := by decide +kernel

private def box19941_30_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram102_run0.bind (run row19941Orientation.signs 25 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b4))).map Grid.toRows)
private def box19941_30_gram102_run32 : Option (Grid 12) := box19941_30_gram102_run32Rows.map Grid.ofRows
private theorem box19941_30_gram102_run32_eq : (box19941_30_gram102_run0.bind (run row19941Orientation.signs 25 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b4)) = box19941_30_gram102_run32 := by decide +kernel

private theorem box19941_30_gram102_run : box19941_30_gram100_right.bind (run row19941Orientation.signs 57 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b491849084a8b380a321536532a3b19781b671a0515341904184b0a630213063206120321043baa9b4a5b4a1b4a0b460b49184215364b154b140b1b67184b06120) = box19941_30_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b491849084a8b380a321536532a3b19781b671a0515341904184b0a630213063206120321043baa9b4a5b4a1b4a0b460b49184215364b154b140b1b67184b06120 box19941_30_gram102_run0_eq (box19941_30_gram102_run32_eq)

def box19941_30_gram102 : Tree 12 := .close 57 0xb841849081308094906284b092a060b4908480a3a253906292b1b251534184b0b980b9402130321043bab6a79076b26560b491849084a8b380a321536532a3b19781b671a0515341904184b0a630213063206120321043baa9b4a5b4a1b4a0b460b49184215364b154b140b1b67184b06120
private theorem box19941_30_gram102_checked : box19941_30_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram102_run (by decide +kernel)

def box19941_30_gram100 : Tree 12 := .split 24 0x80a371838173a8b3a3b1a051a5b4a1b4a0b460b487b381b370b3b652605254b1a0b150b140b1b671b251b731b0316120 4 11 (46717412679449) box19941_30_gram101 box19941_30_gram102
private theorem box19941_30_gram100_checked : box19941_30_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram98_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram100_run box19941_30_gram100_left_eq box19941_30_gram100_right_eq box19941_30_gram101_checked box19941_30_gram102_checked

def box19941_30_gram98 : Tree 12 := .split 9 0x6052653250b16320b0736052708143ba87b3 1 11 (69172133647245) box19941_30_gram99 box19941_30_gram100
private theorem box19941_30_gram98_checked : box19941_30_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram98_run box19941_30_gram98_left_eq box19941_30_gram98_right_eq box19941_30_gram99_checked box19941_30_gram100_checked

def box19941_30_gram92 : Tree 12 := .split 5 0xa051a2b5a5b4a1b454b1 3 11 (-125308936066737) box19941_30_gram93 box19941_30_gram98
private theorem box19941_30_gram92_checked : box19941_30_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram92_run box19941_30_gram92_left_eq box19941_30_gram92_right_eq box19941_30_gram93_checked box19941_30_gram98_checked

def box19941_30_gram88 : Tree 12 := .split 11 0x65716120605250b16571b0736153708181b3b051b731 4 11 (41103732437500) box19941_30_gram89 box19941_30_gram92
theorem box19941_30_gram88_checked : box19941_30_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram80_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram88_run box19941_30_gram88_left_eq box19941_30_gram88_right_eq box19941_30_gram89_checked box19941_30_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
