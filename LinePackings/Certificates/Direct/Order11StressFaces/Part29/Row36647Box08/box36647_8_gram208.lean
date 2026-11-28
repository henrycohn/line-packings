module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram207_left.bind (run row36647Orientation.signs 2 0x86946194))).map Grid.toRows)
private def box36647_8_gram208_run0 : Option (Grid 11) := box36647_8_gram208_run0Rows.map Grid.ofRows
private theorem box36647_8_gram208_run0_eq : (box36647_8_gram207_left.bind (run row36647Orientation.signs 2 0x86946194)) = box36647_8_gram208_run0 := by decide +kernel

private theorem box36647_8_gram208_run : box36647_8_gram207_left.bind (run row36647Orientation.signs 2 0x86946194) = box36647_8_gram208_run0 :=
  box36647_8_gram208_run0_eq

private def box36647_8_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram208_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram208_left : Option (Grid 11) := box36647_8_gram208_leftRows.map Grid.ofRows
private theorem box36647_8_gram208_left_eq : splitChild? row36647Orientation.signs box36647_8_gram208_run0 0 0 5 6 (172840822932959) false = box36647_8_gram208_left := by decide +kernel

private def box36647_8_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram208_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram208_right : Option (Grid 11) := box36647_8_gram208_rightRows.map Grid.ofRows
private theorem box36647_8_gram208_right_eq : splitChild? row36647Orientation.signs box36647_8_gram208_run0 0 0 5 6 (172840822932959) true = box36647_8_gram208_right := by decide +kernel

private def box36647_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram208_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box36647_8_gram209_run0 : Option (Grid 11) := box36647_8_gram209_run0Rows.map Grid.ofRows
private theorem box36647_8_gram209_run0_eq : (box36647_8_gram208_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_8_gram209_run0 := by decide +kernel

private theorem box36647_8_gram209_run : box36647_8_gram208_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_8_gram209_run0 :=
  box36647_8_gram209_run0_eq

private def box36647_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram209_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram209_left : Option (Grid 11) := box36647_8_gram209_leftRows.map Grid.ofRows
private theorem box36647_8_gram209_left_eq : splitChild? row36647Orientation.signs box36647_8_gram209_run0 0 0 4 5 (8743795089181) false = box36647_8_gram209_left := by decide +kernel

private def box36647_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram209_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram209_right : Option (Grid 11) := box36647_8_gram209_rightRows.map Grid.ofRows
private theorem box36647_8_gram209_right_eq : splitChild? row36647Orientation.signs box36647_8_gram209_run0 0 0 4 5 (8743795089181) true = box36647_8_gram209_right := by decide +kernel

private def box36647_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram209_left.bind (run row36647Orientation.signs 8 0x6052405142a6915481545062a0526052a4515041))).map Grid.toRows)
private def box36647_8_gram210_run0 : Option (Grid 11) := box36647_8_gram210_run0Rows.map Grid.ofRows
private theorem box36647_8_gram210_run0_eq : (box36647_8_gram209_left.bind (run row36647Orientation.signs 8 0x6052405142a6915481545062a0526052a4515041)) = box36647_8_gram210_run0 := by decide +kernel

private def box36647_8_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram210_run0.bind (run row36647Orientation.signs 2 0x60524051))).map Grid.toRows)
private def box36647_8_gram210_run8 : Option (Grid 11) := box36647_8_gram210_run8Rows.map Grid.ofRows
private theorem box36647_8_gram210_run8_eq : (box36647_8_gram210_run0.bind (run row36647Orientation.signs 2 0x60524051)) = box36647_8_gram210_run8 := by decide +kernel

private theorem box36647_8_gram210_run : box36647_8_gram209_left.bind (run row36647Orientation.signs 10 0x6052405142a6915481545062a0526052a4515041) = box36647_8_gram210_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6052405142a6915481545062a0526052a4515041 box36647_8_gram210_run0_eq (box36647_8_gram210_run8_eq)

private def box36647_8_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram210_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram210_left : Option (Grid 11) := box36647_8_gram210_leftRows.map Grid.ofRows
private theorem box36647_8_gram210_left_eq : splitChild? row36647Orientation.signs box36647_8_gram210_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram210_left := by decide +kernel

private def box36647_8_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram210_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram210_right : Option (Grid 11) := box36647_8_gram210_rightRows.map Grid.ofRows
private theorem box36647_8_gram210_right_eq : splitChild? row36647Orientation.signs box36647_8_gram210_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram210_right := by decide +kernel

private def box36647_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram210_left.bind (run row36647Orientation.signs 8 0x85a686a9985485a686a4a96481a6a465869461949564))).map Grid.toRows)
private def box36647_8_gram211_run0 : Option (Grid 11) := box36647_8_gram211_run0Rows.map Grid.ofRows
private theorem box36647_8_gram211_run0_eq : (box36647_8_gram210_left.bind (run row36647Orientation.signs 8 0x85a686a9985485a686a4a96481a6a465869461949564)) = box36647_8_gram211_run0 := by decide +kernel

private def box36647_8_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram211_run0.bind (run row36647Orientation.signs 3 0x85a686a99854))).map Grid.toRows)
private def box36647_8_gram211_run8 : Option (Grid 11) := box36647_8_gram211_run8Rows.map Grid.ofRows
private theorem box36647_8_gram211_run8_eq : (box36647_8_gram211_run0.bind (run row36647Orientation.signs 3 0x85a686a99854)) = box36647_8_gram211_run8 := by decide +kernel

private theorem box36647_8_gram211_run : box36647_8_gram210_left.bind (run row36647Orientation.signs 11 0x85a686a9985485a686a4a96481a6a465869461949564) = box36647_8_gram211_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a686a9985485a686a4a96481a6a465869461949564 box36647_8_gram211_run0_eq (box36647_8_gram211_run8_eq)

private def box36647_8_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram211_run8 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram211_left : Option (Grid 11) := box36647_8_gram211_leftRows.map Grid.ofRows
private theorem box36647_8_gram211_left_eq : splitChild? row36647Orientation.signs box36647_8_gram211_run8 0 0 5 6 (160217974637284) false = box36647_8_gram211_left := by decide +kernel

private def box36647_8_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram211_run8 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram211_right : Option (Grid 11) := box36647_8_gram211_rightRows.map Grid.ofRows
private theorem box36647_8_gram211_right_eq : splitChild? row36647Orientation.signs box36647_8_gram211_run8 0 0 5 6 (160217974637284) true = box36647_8_gram211_right := by decide +kernel

private def box36647_8_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram211_left.bind (run row36647Orientation.signs 8 0x86528542821085a681a68065859481949854865482549154215485a64265956486546154))).map Grid.toRows)
private def box36647_8_gram212_run0 : Option (Grid 11) := box36647_8_gram212_run0Rows.map Grid.ofRows
private theorem box36647_8_gram212_run0_eq : (box36647_8_gram211_left.bind (run row36647Orientation.signs 8 0x86528542821085a681a68065859481949854865482549154215485a64265956486546154)) = box36647_8_gram212_run0 := by decide +kernel

private def box36647_8_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram212_run0.bind (run row36647Orientation.signs 8 0x86528542821085a681a680658594819498548654))).map Grid.toRows)
private def box36647_8_gram212_run8 : Option (Grid 11) := box36647_8_gram212_run8Rows.map Grid.ofRows
private theorem box36647_8_gram212_run8_eq : (box36647_8_gram212_run0.bind (run row36647Orientation.signs 8 0x86528542821085a681a680658594819498548654)) = box36647_8_gram212_run8 := by decide +kernel

private def box36647_8_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram212_run8.bind (run row36647Orientation.signs 2 0x86528542))).map Grid.toRows)
private def box36647_8_gram212_run16 : Option (Grid 11) := box36647_8_gram212_run16Rows.map Grid.ofRows
private theorem box36647_8_gram212_run16_eq : (box36647_8_gram212_run8.bind (run row36647Orientation.signs 2 0x86528542)) = box36647_8_gram212_run16 := by decide +kernel

private theorem box36647_8_gram212_run : box36647_8_gram211_left.bind (run row36647Orientation.signs 18 0x86528542821085a681a68065859481949854865482549154215485a64265956486546154) = box36647_8_gram212_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x86528542821085a681a68065859481949854865482549154215485a64265956486546154 box36647_8_gram212_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x86528542821085a681a680658594819498548654 box36647_8_gram212_run8_eq (box36647_8_gram212_run16_eq))

def box36647_8_gram212 : Tree 11 := .close 18 0x86528542821085a681a68065859481949854865482549154215485a64265956486546154
private theorem box36647_8_gram212_checked : box36647_8_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram211_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram212_run (by decide +kernel)

private def box36647_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram211_right.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a521a5a465a26542659564506260528041))).map Grid.toRows)
private def box36647_8_gram213_run0 : Option (Grid 11) := box36647_8_gram213_run0Rows.map Grid.ofRows
private theorem box36647_8_gram213_run0_eq : (box36647_8_gram211_right.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a521a5a465a26542659564506260528041)) = box36647_8_gram213_run0 := by decide +kernel

private def box36647_8_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram213_run0.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a5))).map Grid.toRows)
private def box36647_8_gram213_run8 : Option (Grid 11) := box36647_8_gram213_run8Rows.map Grid.ofRows
private theorem box36647_8_gram213_run8_eq : (box36647_8_gram213_run0.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a5)) = box36647_8_gram213_run8 := by decide +kernel

private def box36647_8_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram213_run8.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a6))).map Grid.toRows)
private def box36647_8_gram213_run16 : Option (Grid 11) := box36647_8_gram213_run16Rows.map Grid.ofRows
private theorem box36647_8_gram213_run16_eq : (box36647_8_gram213_run8.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a6)) = box36647_8_gram213_run16 := by decide +kernel

private def box36647_8_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram213_run16.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6))).map Grid.toRows)
private def box36647_8_gram213_run24 : Option (Grid 11) := box36647_8_gram213_run24Rows.map Grid.ofRows
private theorem box36647_8_gram213_run24_eq : (box36647_8_gram213_run16.bind (run row36647Orientation.signs 8 0x8462865264528542821082a942a8a49885a681a6)) = box36647_8_gram213_run24 := by decide +kernel

private def box36647_8_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram213_run24.bind (run row36647Orientation.signs 2 0x84628652))).map Grid.toRows)
private def box36647_8_gram213_run32 : Option (Grid 11) := box36647_8_gram213_run32Rows.map Grid.ofRows
private theorem box36647_8_gram213_run32_eq : (box36647_8_gram213_run24.bind (run row36647Orientation.signs 2 0x84628652)) = box36647_8_gram213_run32 := by decide +kernel

private theorem box36647_8_gram213_run : box36647_8_gram211_right.bind (run row36647Orientation.signs 34 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a521a5a465a26542659564506260528041) = box36647_8_gram213_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a521a5a465a26542659564506260528041 box36647_8_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a5 box36647_8_gram213_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a6 box36647_8_gram213_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8462865264528542821082a942a8a49885a681a6 box36647_8_gram213_run24_eq (box36647_8_gram213_run32_eq))))

def box36647_8_gram213 : Tree 11 := .close 34 0x8462865264528542821082a942a8a49885a681a6a98686a59854815480548542821085a681a6865480548672405182a985a686a521a5a465a26542659564506260528041
private theorem box36647_8_gram213_checked : box36647_8_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram211_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram213_run (by decide +kernel)

def box36647_8_gram211 : Tree 11 := .split 11 0x85a686a9985485a686a4a96481a6a465869461949564 5 6 (160217974637284) box36647_8_gram212 box36647_8_gram213
private theorem box36647_8_gram211_checked : box36647_8_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram210_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram211_run box36647_8_gram211_left_eq box36647_8_gram211_right_eq box36647_8_gram212_checked box36647_8_gram213_checked

private def box36647_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram210_right.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a68065865485a686a42154a46542659564))).map Grid.toRows)
private def box36647_8_gram214_run0 : Option (Grid 11) := box36647_8_gram214_run0Rows.map Grid.ofRows
private theorem box36647_8_gram214_run0_eq : (box36647_8_gram210_right.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a68065865485a686a42154a46542659564)) = box36647_8_gram214_run0 := by decide +kernel

private def box36647_8_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run0.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a6))).map Grid.toRows)
private def box36647_8_gram214_run8 : Option (Grid 11) := box36647_8_gram214_run8Rows.map Grid.ofRows
private theorem box36647_8_gram214_run8_eq : (box36647_8_gram214_run0.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a6)) = box36647_8_gram214_run8 := by decide +kernel

private def box36647_8_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run8.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054))).map Grid.toRows)
private def box36647_8_gram214_run16 : Option (Grid 11) := box36647_8_gram214_run16Rows.map Grid.ofRows
private theorem box36647_8_gram214_run16_eq : (box36647_8_gram214_run8.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054)) = box36647_8_gram214_run16 := by decide +kernel

private def box36647_8_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run16.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542))).map Grid.toRows)
private def box36647_8_gram214_run24 : Option (Grid 11) := box36647_8_gram214_run24Rows.map Grid.ofRows
private theorem box36647_8_gram214_run24_eq : (box36647_8_gram214_run16.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542)) = box36647_8_gram214_run24 := by decide +kernel

private def box36647_8_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run24.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a650864285))).map Grid.toRows)
private def box36647_8_gram214_run32 : Option (Grid 11) := box36647_8_gram214_run32Rows.map Grid.ofRows
private theorem box36647_8_gram214_run32_eq : (box36647_8_gram214_run24.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a650864285)) = box36647_8_gram214_run32 := by decide +kernel

private def box36647_8_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run32.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a08490548054506286526052))).map Grid.toRows)
private def box36647_8_gram214_run40 : Option (Grid 11) := box36647_8_gram214_run40Rows.map Grid.ofRows
private theorem box36647_8_gram214_run40_eq : (box36647_8_gram214_run32.bind (run row36647Orientation.signs 8 0x65a0a098a98686a5a08490548054506286526052)) = box36647_8_gram214_run40 := by decide +kernel

private def box36647_8_gram214_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram214_run40.bind (run row36647Orientation.signs 2 0x65a0a098))).map Grid.toRows)
private def box36647_8_gram214_run48 : Option (Grid 11) := box36647_8_gram214_run48Rows.map Grid.ofRows
private theorem box36647_8_gram214_run48_eq : (box36647_8_gram214_run40.bind (run row36647Orientation.signs 2 0x65a0a098)) = box36647_8_gram214_run48 := by decide +kernel

private theorem box36647_8_gram214_run : box36647_8_gram210_right.bind (run row36647Orientation.signs 50 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a68065865485a686a42154a46542659564) = box36647_8_gram214_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a68065865485a686a42154a46542659564 box36647_8_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a6 box36647_8_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054 box36647_8_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542 box36647_8_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a650864285 box36647_8_gram214_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x65a0a098a98686a5a08490548054506286526052 box36647_8_gram214_run40_eq (box36647_8_gram214_run48_eq))))))

def box36647_8_gram214 : Tree 11 := .close 50 0x65a0a098a98686a5a0849054805450628652605240528542a0619041821085a65086428580659854865481542154506260528542821085a6508642858654825481548054821085a686548154805485a6865485a68065865485a686a42154a46542659564
private theorem box36647_8_gram214_checked : box36647_8_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram210_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram214_run (by decide +kernel)

def box36647_8_gram210 : Tree 11 := .split 10 0x6052405142a6915481545062a0526052a4515041 4 6 (-185463671228635) box36647_8_gram211 box36647_8_gram214
private theorem box36647_8_gram210_checked : box36647_8_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram210_run box36647_8_gram210_left_eq box36647_8_gram210_right_eq box36647_8_gram211_checked box36647_8_gram214_checked

private def box36647_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram209_right.bind (run row36647Orientation.signs 2 0x8154a052))).map Grid.toRows)
private def box36647_8_gram215_run0 : Option (Grid 11) := box36647_8_gram215_run0Rows.map Grid.ofRows
private theorem box36647_8_gram215_run0_eq : (box36647_8_gram209_right.bind (run row36647Orientation.signs 2 0x8154a052)) = box36647_8_gram215_run0 := by decide +kernel

private theorem box36647_8_gram215_run : box36647_8_gram209_right.bind (run row36647Orientation.signs 2 0x8154a052) = box36647_8_gram215_run0 :=
  box36647_8_gram215_run0_eq

private def box36647_8_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram215_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram215_left : Option (Grid 11) := box36647_8_gram215_leftRows.map Grid.ofRows
private theorem box36647_8_gram215_left_eq : splitChild? row36647Orientation.signs box36647_8_gram215_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram215_left := by decide +kernel

private def box36647_8_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram215_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram215_right : Option (Grid 11) := box36647_8_gram215_rightRows.map Grid.ofRows
private theorem box36647_8_gram215_right_eq : splitChild? row36647Orientation.signs box36647_8_gram215_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram215_right := by decide +kernel

private def box36647_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram215_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6a96442a6a46561949154a49686949564))).map Grid.toRows)
private def box36647_8_gram216_run0 : Option (Grid 11) := box36647_8_gram216_run0Rows.map Grid.ofRows
private theorem box36647_8_gram216_run0_eq : (box36647_8_gram215_left.bind (run row36647Orientation.signs 8 0x85a6867282a9985485a6a96442a6a46561949154a49686949564)) = box36647_8_gram216_run0 := by decide +kernel

private def box36647_8_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram216_run0.bind (run row36647Orientation.signs 5 0x85a6867282a9985485a6))).map Grid.toRows)
private def box36647_8_gram216_run8 : Option (Grid 11) := box36647_8_gram216_run8Rows.map Grid.ofRows
private theorem box36647_8_gram216_run8_eq : (box36647_8_gram216_run0.bind (run row36647Orientation.signs 5 0x85a6867282a9985485a6)) = box36647_8_gram216_run8 := by decide +kernel

private theorem box36647_8_gram216_run : box36647_8_gram215_left.bind (run row36647Orientation.signs 13 0x85a6867282a9985485a6a96442a6a46561949154a49686949564) = box36647_8_gram216_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a6867282a9985485a6a96442a6a46561949154a49686949564 box36647_8_gram216_run0_eq (box36647_8_gram216_run8_eq)

private def box36647_8_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram216_run8 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram216_left : Option (Grid 11) := box36647_8_gram216_leftRows.map Grid.ofRows
private theorem box36647_8_gram216_left_eq : splitChild? row36647Orientation.signs box36647_8_gram216_run8 0 0 5 6 (160217974637284) false = box36647_8_gram216_left := by decide +kernel

private def box36647_8_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram216_run8 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram216_right : Option (Grid 11) := box36647_8_gram216_rightRows.map Grid.ofRows
private theorem box36647_8_gram216_right_eq : splitChild? row36647Orientation.signs box36647_8_gram216_run8 0 0 5 6 (160217974637284) true = box36647_8_gram216_right := by decide +kernel

private def box36647_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram216_left.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251823082a985a621a6a265426595649854))).map Grid.toRows)
private def box36647_8_gram217_run0 : Option (Grid 11) := box36647_8_gram217_run0Rows.map Grid.ofRows
private theorem box36647_8_gram217_run0_eq : (box36647_8_gram216_left.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251823082a985a621a6a265426595649854)) = box36647_8_gram217_run0 := by decide +kernel

private def box36647_8_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram217_run0.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251))).map Grid.toRows)
private def box36647_8_gram217_run8 : Option (Grid 11) := box36647_8_gram217_run8Rows.map Grid.ofRows
private theorem box36647_8_gram217_run8_eq : (box36647_8_gram217_run0.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251)) = box36647_8_gram217_run8 := by decide +kernel

private def box36647_8_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram217_run8.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052))).map Grid.toRows)
private def box36647_8_gram217_run16 : Option (Grid 11) := box36647_8_gram217_run16Rows.map Grid.ofRows
private theorem box36647_8_gram217_run16_eq : (box36647_8_gram217_run8.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052)) = box36647_8_gram217_run16 := by decide +kernel

private def box36647_8_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram217_run16.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a98698548654805450626052))).map Grid.toRows)
private def box36647_8_gram217_run24 : Option (Grid 11) := box36647_8_gram217_run24Rows.map Grid.ofRows
private theorem box36647_8_gram217_run24_eq : (box36647_8_gram217_run16.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a985a681a6a98698548654805450626052)) = box36647_8_gram217_run24 := by decide +kernel

private def box36647_8_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram217_run24.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a9))).map Grid.toRows)
private def box36647_8_gram217_run32 : Option (Grid 11) := box36647_8_gram217_run32Rows.map Grid.ofRows
private theorem box36647_8_gram217_run32_eq : (box36647_8_gram217_run24.bind (run row36647Orientation.signs 8 0x40854065608450848654805460525042408140518120821082a9)) = box36647_8_gram217_run32 := by decide +kernel

private def box36647_8_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram217_run32.bind (run row36647Orientation.signs 5 0x40854065608450848654))).map Grid.toRows)
private def box36647_8_gram217_run40 : Option (Grid 11) := box36647_8_gram217_run40Rows.map Grid.ofRows
private theorem box36647_8_gram217_run40_eq : (box36647_8_gram217_run32.bind (run row36647Orientation.signs 5 0x40854065608450848654)) = box36647_8_gram217_run40 := by decide +kernel

private theorem box36647_8_gram217_run : box36647_8_gram216_left.bind (run row36647Orientation.signs 45 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251823082a985a621a6a265426595649854) = box36647_8_gram217_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251823082a985a621a6a265426595649854 box36647_8_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251 box36647_8_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052 box36647_8_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x40854065608450848654805460525042408140518120821082a985a681a6a98698548654805450626052 box36647_8_gram217_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x40854065608450848654805460525042408140518120821082a9 box36647_8_gram217_run32_eq (box36647_8_gram217_run40_eq)))))

def box36647_8_gram217 : Tree 11 := .close 45 0x40854065608450848654805460525042408140518120821082a985a681a6a986985486548054506260525061405185a680658654506261526052506185a6216561948654915486724251823082a985a621a6a265426595649854
private theorem box36647_8_gram217_checked : box36647_8_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram216_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram217_run (by decide +kernel)

private def box36647_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram216_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a9649154405185a6a465a26595646154506260525061))).map Grid.toRows)
private def box36647_8_gram218_run0 : Option (Grid 11) := box36647_8_gram218_run0Rows.map Grid.ofRows
private theorem box36647_8_gram218_run0_eq : (box36647_8_gram216_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a9649154405185a6a465a26595646154506260525061)) = box36647_8_gram218_run0 := by decide +kernel

private def box36647_8_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram218_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a96491544051))).map Grid.toRows)
private def box36647_8_gram218_run8 : Option (Grid 11) := box36647_8_gram218_run8Rows.map Grid.ofRows
private theorem box36647_8_gram218_run8_eq : (box36647_8_gram218_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a96491544051)) = box36647_8_gram218_run8 := by decide +kernel

private def box36647_8_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram218_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a99854))).map Grid.toRows)
private def box36647_8_gram218_run16 : Option (Grid 11) := box36647_8_gram218_run16Rows.map Grid.ofRows
private theorem box36647_8_gram218_run16_eq : (box36647_8_gram218_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6867250626052804182a99854)) = box36647_8_gram218_run16 := by decide +kernel

private def box36647_8_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram218_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_8_gram218_run24 : Option (Grid 11) := box36647_8_gram218_run24Rows.map Grid.ofRows
private theorem box36647_8_gram218_run24_eq : (box36647_8_gram218_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_8_gram218_run24 := by decide +kernel

private theorem box36647_8_gram218_run : box36647_8_gram216_right.bind (run row36647Orientation.signs 29 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a9649154405185a6a465a26595646154506260525061) = box36647_8_gram218_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a9649154405185a6a465a26595646154506260525061 box36647_8_gram218_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a96491544051 box36647_8_gram218_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a6867250626052804182a99854 box36647_8_gram218_run16_eq (box36647_8_gram218_run24_eq)))

private def box36647_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram218_run24 0 0 4 5 (15055219237018) false).map Grid.toRows)
private def box36647_8_gram218_left : Option (Grid 11) := box36647_8_gram218_leftRows.map Grid.ofRows
private theorem box36647_8_gram218_left_eq : splitChild? row36647Orientation.signs box36647_8_gram218_run24 0 0 4 5 (15055219237018) false = box36647_8_gram218_left := by decide +kernel

private def box36647_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram218_run24 0 0 4 5 (15055219237018) true).map Grid.toRows)
private def box36647_8_gram218_right : Option (Grid 11) := box36647_8_gram218_rightRows.map Grid.ofRows
private theorem box36647_8_gram218_right_eq : splitChild? row36647Orientation.signs box36647_8_gram218_run24 0 0 4 5 (15055219237018) true = box36647_8_gram218_right := by decide +kernel

private def box36647_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram218_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a9864265216561949854865491548154615480545062605240515041))).map Grid.toRows)
private def box36647_8_gram219_run0 : Option (Grid 11) := box36647_8_gram219_run0Rows.map Grid.ofRows
private theorem box36647_8_gram219_run0_eq : (box36647_8_gram218_left.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a9864265216561949854865491548154615480545062605240515041)) = box36647_8_gram219_run0 := by decide +kernel

private def box36647_8_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram219_run0.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a98642652165619498548654))).map Grid.toRows)
private def box36647_8_gram219_run8 : Option (Grid 11) := box36647_8_gram219_run8Rows.map Grid.ofRows
private theorem box36647_8_gram219_run8_eq : (box36647_8_gram219_run0.bind (run row36647Orientation.signs 8 0x10545042408140518120821082a981a6a98642652165619498548654)) = box36647_8_gram219_run8 := by decide +kernel

private def box36647_8_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram219_run8.bind (run row36647Orientation.signs 6 0x105450424081405181208210))).map Grid.toRows)
private def box36647_8_gram219_run16 : Option (Grid 11) := box36647_8_gram219_run16Rows.map Grid.ofRows
private theorem box36647_8_gram219_run16_eq : (box36647_8_gram219_run8.bind (run row36647Orientation.signs 6 0x105450424081405181208210)) = box36647_8_gram219_run16 := by decide +kernel

private theorem box36647_8_gram219_run : box36647_8_gram218_left.bind (run row36647Orientation.signs 22 0x10545042408140518120821082a981a6a9864265216561949854865491548154615480545062605240515041) = box36647_8_gram219_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x10545042408140518120821082a981a6a9864265216561949854865491548154615480545062605240515041 box36647_8_gram219_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x10545042408140518120821082a981a6a98642652165619498548654 box36647_8_gram219_run8_eq (box36647_8_gram219_run16_eq))

def box36647_8_gram219 : Tree 11 := .close 22 0x10545042408140518120821082a981a6a9864265216561949854865491548154615480545062605240515041
private theorem box36647_8_gram219_checked : box36647_8_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram218_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram219_run (by decide +kernel)

private def box36647_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram218_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408150618120821082a9819542652165619498549154815461548054))).map Grid.toRows)
private def box36647_8_gram220_run0 : Option (Grid 11) := box36647_8_gram220_run0Rows.map Grid.ofRows
private theorem box36647_8_gram220_run0_eq : (box36647_8_gram218_right.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408150618120821082a9819542652165619498549154815461548054)) = box36647_8_gram220_run0 := by decide +kernel

private def box36647_8_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram220_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408150618120821082a98195))).map Grid.toRows)
private def box36647_8_gram220_run8 : Option (Grid 11) := box36647_8_gram220_run8Rows.map Grid.ofRows
private theorem box36647_8_gram220_run8_eq : (box36647_8_gram220_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a084508460525042408150618120821082a98195)) = box36647_8_gram220_run8 := by decide +kernel

private def box36647_8_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram220_run8.bind (run row36647Orientation.signs 5 0x40a84085a065a0845084))).map Grid.toRows)
private def box36647_8_gram220_run16 : Option (Grid 11) := box36647_8_gram220_run16Rows.map Grid.ofRows
private theorem box36647_8_gram220_run16_eq : (box36647_8_gram220_run8.bind (run row36647Orientation.signs 5 0x40a84085a065a0845084)) = box36647_8_gram220_run16 := by decide +kernel

private theorem box36647_8_gram220_run : box36647_8_gram218_right.bind (run row36647Orientation.signs 21 0x40a84085a065a084508460525042408150618120821082a9819542652165619498549154815461548054) = box36647_8_gram220_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a84085a065a084508460525042408150618120821082a9819542652165619498549154815461548054 box36647_8_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84085a065a084508460525042408150618120821082a98195 box36647_8_gram220_run8_eq (box36647_8_gram220_run16_eq))

def box36647_8_gram220 : Tree 11 := .close 21 0x40a84085a065a084508460525042408150618120821082a9819542652165619498549154815461548054
private theorem box36647_8_gram220_checked : box36647_8_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram218_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram220_run (by decide +kernel)

def box36647_8_gram218 : Tree 11 := .split 29 0x85a6865485a6865485a6865485a6867250626052804182a9985485a681a621a686a56194a9649154405185a6a465a26595646154506260525061 4 5 (15055219237018) box36647_8_gram219 box36647_8_gram220
private theorem box36647_8_gram218_checked : box36647_8_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram216_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram218_run box36647_8_gram218_left_eq box36647_8_gram218_right_eq box36647_8_gram219_checked box36647_8_gram220_checked

def box36647_8_gram216 : Tree 11 := .split 13 0x85a6867282a9985485a6a96442a6a46561949154a49686949564 5 6 (160217974637284) box36647_8_gram217 box36647_8_gram218
private theorem box36647_8_gram216_checked : box36647_8_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram215_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram216_run box36647_8_gram216_left_eq box36647_8_gram216_right_eq box36647_8_gram217_checked box36647_8_gram218_checked

private def box36647_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram215_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_8_gram221_run0 : Option (Grid 11) := box36647_8_gram221_run0Rows.map Grid.ofRows
private theorem box36647_8_gram221_run0_eq : (box36647_8_gram215_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_8_gram221_run0 := by decide +kernel

private theorem box36647_8_gram221_run : box36647_8_gram215_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_8_gram221_run0 :=
  box36647_8_gram221_run0_eq

private def box36647_8_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram221_run0 0 0 5 6 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram221_left : Option (Grid 11) := box36647_8_gram221_leftRows.map Grid.ofRows
private theorem box36647_8_gram221_left_eq : splitChild? row36647Orientation.signs box36647_8_gram221_run0 0 0 5 6 (160217974637284) false = box36647_8_gram221_left := by decide +kernel

private def box36647_8_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram221_run0 0 0 5 6 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram221_right : Option (Grid 11) := box36647_8_gram221_rightRows.map Grid.ofRows
private theorem box36647_8_gram221_right_eq : splitChild? row36647Orientation.signs box36647_8_gram221_run0 0 0 5 6 (160217974637284) true = box36647_8_gram221_right := by decide +kernel

private def box36647_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram221_left.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194915461524251a4654265216595646152))).map Grid.toRows)
private def box36647_8_gram222_run0 : Option (Grid 11) := box36647_8_gram222_run0Rows.map Grid.ofRows
private theorem box36647_8_gram222_run0_eq : (box36647_8_gram221_left.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194915461524251a4654265216595646152)) = box36647_8_gram222_run0 := by decide +kernel

private def box36647_8_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram222_run0.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194))).map Grid.toRows)
private def box36647_8_gram222_run8 : Option (Grid 11) := box36647_8_gram222_run8Rows.map Grid.ofRows
private theorem box36647_8_gram222_run8_eq : (box36647_8_gram222_run0.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194)) = box36647_8_gram222_run8 := by decide +kernel

private def box36647_8_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram222_run8.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154))).map Grid.toRows)
private def box36647_8_gram222_run16 : Option (Grid 11) := box36647_8_gram222_run16Rows.map Grid.ofRows
private theorem box36647_8_gram222_run16_eq : (box36647_8_gram222_run8.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154)) = box36647_8_gram222_run16 := by decide +kernel

private def box36647_8_gram222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram222_run16.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120))).map Grid.toRows)
private def box36647_8_gram222_run24 : Option (Grid 11) := box36647_8_gram222_run24Rows.map Grid.ofRows
private theorem box36647_8_gram222_run24_eq : (box36647_8_gram222_run16.bind (run row36647Orientation.signs 8 0x4085406550848054605250424081405150218120)) = box36647_8_gram222_run24 := by decide +kernel

private def box36647_8_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram222_run24.bind (run row36647Orientation.signs 2 0x40854065))).map Grid.toRows)
private def box36647_8_gram222_run32 : Option (Grid 11) := box36647_8_gram222_run32Rows.map Grid.ofRows
private theorem box36647_8_gram222_run32_eq : (box36647_8_gram222_run24.bind (run row36647Orientation.signs 2 0x40854065)) = box36647_8_gram222_run32 := by decide +kernel

private theorem box36647_8_gram222_run : box36647_8_gram221_left.bind (run row36647Orientation.signs 34 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194915461524251a4654265216595646152) = box36647_8_gram222_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194915461524251a4654265216595646152 box36647_8_gram222_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194 box36647_8_gram222_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154 box36647_8_gram222_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4085406550848054605250424081405150218120 box36647_8_gram222_run24_eq (box36647_8_gram222_run32_eq))))

def box36647_8_gram222 : Tree 11 := .close 34 0x4085406550848054605250424081405150218120821085a681a6a1658065865482546154215450626052506185a6216586a46194915461524251a4654265216595646152
private theorem box36647_8_gram222_checked : box36647_8_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram221_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram222_run (by decide +kernel)

private def box36647_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram221_right.bind (run row36647Orientation.signs 8 0x85a680658654506285a686546052506185a686545062615285a6216586a46194a964915421a6a465a26542659564))).map Grid.toRows)
private def box36647_8_gram223_run0 : Option (Grid 11) := box36647_8_gram223_run0Rows.map Grid.ofRows
private theorem box36647_8_gram223_run0_eq : (box36647_8_gram221_right.bind (run row36647Orientation.signs 8 0x85a680658654506285a686546052506185a686545062615285a6216586a46194a964915421a6a465a26542659564)) = box36647_8_gram223_run0 := by decide +kernel

private def box36647_8_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram223_run0.bind (run row36647Orientation.signs 8 0x85a680658654506285a686546052506185a686545062615285a6216586a4))).map Grid.toRows)
private def box36647_8_gram223_run8 : Option (Grid 11) := box36647_8_gram223_run8Rows.map Grid.ofRows
private theorem box36647_8_gram223_run8_eq : (box36647_8_gram223_run0.bind (run row36647Orientation.signs 8 0x85a680658654506285a686546052506185a686545062615285a6216586a4)) = box36647_8_gram223_run8 := by decide +kernel

private def box36647_8_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram223_run8.bind (run row36647Orientation.signs 7 0x85a680658654506285a686546052))).map Grid.toRows)
private def box36647_8_gram223_run16 : Option (Grid 11) := box36647_8_gram223_run16Rows.map Grid.ofRows
private theorem box36647_8_gram223_run16_eq : (box36647_8_gram223_run8.bind (run row36647Orientation.signs 7 0x85a680658654506285a686546052)) = box36647_8_gram223_run16 := by decide +kernel

private theorem box36647_8_gram223_run : box36647_8_gram221_right.bind (run row36647Orientation.signs 23 0x85a680658654506285a686546052506185a686545062615285a6216586a46194a964915421a6a465a26542659564) = box36647_8_gram223_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a680658654506285a686546052506185a686545062615285a6216586a46194a964915421a6a465a26542659564 box36647_8_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a680658654506285a686546052506185a686545062615285a6216586a4 box36647_8_gram223_run8_eq (box36647_8_gram223_run16_eq))

private def box36647_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram223_run16 0 0 4 5 (15055219237018) false).map Grid.toRows)
private def box36647_8_gram223_left : Option (Grid 11) := box36647_8_gram223_leftRows.map Grid.ofRows
private theorem box36647_8_gram223_left_eq : splitChild? row36647Orientation.signs box36647_8_gram223_run16 0 0 4 5 (15055219237018) false = box36647_8_gram223_left := by decide +kernel

private def box36647_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram223_run16 0 0 4 5 (15055219237018) true).map Grid.toRows)
private def box36647_8_gram223_right : Option (Grid 11) := box36647_8_gram223_rightRows.map Grid.ofRows
private theorem box36647_8_gram223_right_eq : splitChild? row36647Orientation.signs box36647_8_gram223_run16 0 0 4 5 (15055219237018) true = box36647_8_gram223_right := by decide +kernel

private def box36647_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram223_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a642656194985486549154815480545062605240515041))).map Grid.toRows)
private def box36647_8_gram224_run0 : Option (Grid 11) := box36647_8_gram224_run0Rows.map Grid.ofRows
private theorem box36647_8_gram224_run0_eq : (box36647_8_gram223_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a642656194985486549154815480545062605240515041)) = box36647_8_gram224_run0 := by decide +kernel

private def box36647_8_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram224_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a6426561949854))).map Grid.toRows)
private def box36647_8_gram224_run8 : Option (Grid 11) := box36647_8_gram224_run8Rows.map Grid.ofRows
private theorem box36647_8_gram224_run8_eq : (box36647_8_gram224_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a981a6426561949854)) = box36647_8_gram224_run8 := by decide +kernel

private def box36647_8_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram224_run8.bind (run row36647Orientation.signs 2 0x10545042))).map Grid.toRows)
private def box36647_8_gram224_run16 : Option (Grid 11) := box36647_8_gram224_run16Rows.map Grid.ofRows
private theorem box36647_8_gram224_run16_eq : (box36647_8_gram224_run8.bind (run row36647Orientation.signs 2 0x10545042)) = box36647_8_gram224_run16 := by decide +kernel

private theorem box36647_8_gram224_run : box36647_8_gram223_left.bind (run row36647Orientation.signs 18 0x1054504240818120821082a981a642656194985486549154815480545062605240515041) = box36647_8_gram224_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x1054504240818120821082a981a642656194985486549154815480545062605240515041 box36647_8_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x1054504240818120821082a981a6426561949854 box36647_8_gram224_run8_eq (box36647_8_gram224_run16_eq))

def box36647_8_gram224 : Tree 11 := .close 18 0x1054504240818120821082a981a642656194985486549154815480545062605240515041
private theorem box36647_8_gram224_checked : box36647_8_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram223_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram224_run (by decide +kernel)

private def box36647_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram223_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6a08498548054a9614051a0215021915421544251))).map Grid.toRows)
private def box36647_8_gram225_run0 : Option (Grid 11) := box36647_8_gram225_run0Rows.map Grid.ofRows
private theorem box36647_8_gram225_run0_eq : (box36647_8_gram223_right.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6a08498548054a9614051a0215021915421544251)) = box36647_8_gram225_run0 := by decide +kernel

private def box36647_8_gram225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram225_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6a0849854))).map Grid.toRows)
private def box36647_8_gram225_run8 : Option (Grid 11) := box36647_8_gram225_run8Rows.map Grid.ofRows
private theorem box36647_8_gram225_run8_eq : (box36647_8_gram225_run0.bind (run row36647Orientation.signs 8 0x81408120821082a940a881a6a0849854)) = box36647_8_gram225_run8 := by decide +kernel

private theorem box36647_8_gram225_run : box36647_8_gram223_right.bind (run row36647Orientation.signs 16 0x81408120821082a940a881a6a08498548054a9614051a0215021915421544251) = box36647_8_gram225_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x81408120821082a940a881a6a08498548054a9614051a0215021915421544251 box36647_8_gram225_run0_eq (box36647_8_gram225_run8_eq)

def box36647_8_gram225 : Tree 11 := .close 16 0x81408120821082a940a881a6a08498548054a9614051a0215021915421544251
private theorem box36647_8_gram225_checked : box36647_8_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram225_run (by decide +kernel)

def box36647_8_gram223 : Tree 11 := .split 23 0x85a680658654506285a686546052506185a686545062615285a6216586a46194a964915421a6a465a26542659564 4 5 (15055219237018) box36647_8_gram224 box36647_8_gram225
private theorem box36647_8_gram223_checked : box36647_8_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram221_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram223_run box36647_8_gram223_left_eq box36647_8_gram223_right_eq box36647_8_gram224_checked box36647_8_gram225_checked

def box36647_8_gram221 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (160217974637284) box36647_8_gram222 box36647_8_gram223
private theorem box36647_8_gram221_checked : box36647_8_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram221_run box36647_8_gram221_left_eq box36647_8_gram221_right_eq box36647_8_gram222_checked box36647_8_gram223_checked

def box36647_8_gram215 : Tree 11 := .split 2 0x8154a052 4 6 (-185463671228635) box36647_8_gram216 box36647_8_gram221
private theorem box36647_8_gram215_checked : box36647_8_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram209_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram215_run box36647_8_gram215_left_eq box36647_8_gram215_right_eq box36647_8_gram216_checked box36647_8_gram221_checked

def box36647_8_gram209 : Tree 11 := .split 2 0x82a6a265 4 5 (8743795089181) box36647_8_gram210 box36647_8_gram215
private theorem box36647_8_gram209_checked : box36647_8_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram208_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram209_run box36647_8_gram209_left_eq box36647_8_gram209_right_eq box36647_8_gram210_checked box36647_8_gram215_checked

private def box36647_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram208_right.bind (run row36647Orientation.signs 6 0x405142965062a7526052a265))).map Grid.toRows)
private def box36647_8_gram226_run0 : Option (Grid 11) := box36647_8_gram226_run0Rows.map Grid.ofRows
private theorem box36647_8_gram226_run0_eq : (box36647_8_gram208_right.bind (run row36647Orientation.signs 6 0x405142965062a7526052a265)) = box36647_8_gram226_run0 := by decide +kernel

private theorem box36647_8_gram226_run : box36647_8_gram208_right.bind (run row36647Orientation.signs 6 0x405142965062a7526052a265) = box36647_8_gram226_run0 :=
  box36647_8_gram226_run0_eq

private def box36647_8_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram226_run0 0 0 5 6 (185463671228634) false).map Grid.toRows)
private def box36647_8_gram226_left : Option (Grid 11) := box36647_8_gram226_leftRows.map Grid.ofRows
private theorem box36647_8_gram226_left_eq : splitChild? row36647Orientation.signs box36647_8_gram226_run0 0 0 5 6 (185463671228634) false = box36647_8_gram226_left := by decide +kernel

private def box36647_8_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram226_run0 0 0 5 6 (185463671228634) true).map Grid.toRows)
private def box36647_8_gram226_right : Option (Grid 11) := box36647_8_gram226_rightRows.map Grid.ofRows
private theorem box36647_8_gram226_right_eq : splitChild? row36647Orientation.signs box36647_8_gram226_run0 0 0 5 6 (185463671228634) true = box36647_8_gram226_right := by decide +kernel

private def box36647_8_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram226_left.bind (run row36647Orientation.signs 8 0x85a642767496927676a5a75282a621a5a265))).map Grid.toRows)
private def box36647_8_gram227_run0 : Option (Grid 11) := box36647_8_gram227_run0Rows.map Grid.ofRows
private theorem box36647_8_gram227_run0_eq : (box36647_8_gram226_left.bind (run row36647Orientation.signs 8 0x85a642767496927676a5a75282a621a5a265)) = box36647_8_gram227_run0 := by decide +kernel

private def box36647_8_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram227_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_8_gram227_run8 : Option (Grid 11) := box36647_8_gram227_run8Rows.map Grid.ofRows
private theorem box36647_8_gram227_run8_eq : (box36647_8_gram227_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_8_gram227_run8 := by decide +kernel

private theorem box36647_8_gram227_run : box36647_8_gram226_left.bind (run row36647Orientation.signs 9 0x85a642767496927676a5a75282a621a5a265) = box36647_8_gram227_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a642767496927676a5a75282a621a5a265 box36647_8_gram227_run0_eq (box36647_8_gram227_run8_eq)

private def box36647_8_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram227_run8 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram227_left : Option (Grid 11) := box36647_8_gram227_leftRows.map Grid.ofRows
private theorem box36647_8_gram227_left_eq : splitChild? row36647Orientation.signs box36647_8_gram227_run8 0 0 4 5 (8743795089181) false = box36647_8_gram227_left := by decide +kernel

private def box36647_8_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram227_run8 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram227_right : Option (Grid 11) := box36647_8_gram227_rightRows.map Grid.ofRows
private theorem box36647_8_gram227_right_eq : splitChild? row36647Orientation.signs box36647_8_gram227_run8 0 0 4 5 (8743795089181) true = box36647_8_gram227_right := by decide +kernel

private def box36647_8_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram227_left.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a686a5a4659564915450626052a4515041))).map Grid.toRows)
private def box36647_8_gram228_run0 : Option (Grid 11) := box36647_8_gram228_run0Rows.map Grid.ofRows
private theorem box36647_8_gram228_run0_eq : (box36647_8_gram227_left.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a686a5a4659564915450626052a4515041)) = box36647_8_gram228_run0 := by decide +kernel

private def box36647_8_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram228_run0.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a6))).map Grid.toRows)
private def box36647_8_gram228_run8 : Option (Grid 11) := box36647_8_gram228_run8Rows.map Grid.ofRows
private theorem box36647_8_gram228_run8_eq : (box36647_8_gram228_run0.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a6)) = box36647_8_gram228_run8 := by decide +kernel

private def box36647_8_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram228_run8.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a6))).map Grid.toRows)
private def box36647_8_gram228_run16 : Option (Grid 11) := box36647_8_gram228_run16Rows.map Grid.ofRows
private theorem box36647_8_gram228_run16_eq : (box36647_8_gram228_run8.bind (run row36647Orientation.signs 8 0x98548154805485a686a585a686a585a686a585a6)) = box36647_8_gram228_run16 := by decide +kernel

private def box36647_8_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram228_run16.bind (run row36647Orientation.signs 2 0x98548154))).map Grid.toRows)
private def box36647_8_gram228_run24 : Option (Grid 11) := box36647_8_gram228_run24Rows.map Grid.ofRows
private theorem box36647_8_gram228_run24_eq : (box36647_8_gram228_run16.bind (run row36647Orientation.signs 2 0x98548154)) = box36647_8_gram228_run24 := by decide +kernel

private theorem box36647_8_gram228_run : box36647_8_gram227_left.bind (run row36647Orientation.signs 26 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a686a5a4659564915450626052a4515041) = box36647_8_gram228_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a686a5a4659564915450626052a4515041 box36647_8_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a6 box36647_8_gram228_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x98548154805485a686a585a686a585a686a585a6 box36647_8_gram228_run16_eq (box36647_8_gram228_run24_eq)))

private def box36647_8_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram228_run24 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram228_left : Option (Grid 11) := box36647_8_gram228_leftRows.map Grid.ofRows
private theorem box36647_8_gram228_left_eq : splitChild? row36647Orientation.signs box36647_8_gram228_run24 0 0 4 6 (-185463671228635) false = box36647_8_gram228_left := by decide +kernel

private def box36647_8_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram228_run24 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram228_right : Option (Grid 11) := box36647_8_gram228_rightRows.map Grid.ofRows
private theorem box36647_8_gram228_right_eq : splitChild? row36647Orientation.signs box36647_8_gram228_run24 0 0 4 6 (-185463671228635) true = box36647_8_gram228_right := by decide +kernel

private def box36647_8_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram228_left.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a982a992a681a6716586946194a9649564))).map Grid.toRows)
private def box36647_8_gram229_run0 : Option (Grid 11) := box36647_8_gram229_run0Rows.map Grid.ofRows
private theorem box36647_8_gram229_run0_eq : (box36647_8_gram228_left.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a982a992a681a6716586946194a9649564)) = box36647_8_gram229_run0 := by decide +kernel

private def box36647_8_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram229_run0.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a9))).map Grid.toRows)
private def box36647_8_gram229_run8 : Option (Grid 11) := box36647_8_gram229_run8Rows.map Grid.ofRows
private theorem box36647_8_gram229_run8_eq : (box36647_8_gram229_run0.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a9)) = box36647_8_gram229_run8 := by decide +kernel

private def box36647_8_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram229_run8.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854))).map Grid.toRows)
private def box36647_8_gram229_run16 : Option (Grid 11) := box36647_8_gram229_run16Rows.map Grid.ofRows
private theorem box36647_8_gram229_run16_eq : (box36647_8_gram229_run8.bind (run row36647Orientation.signs 8 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854)) = box36647_8_gram229_run16 := by decide +kernel

private def box36647_8_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram229_run16.bind (run row36647Orientation.signs 7 0xa382a372a342a3213280821082a9))).map Grid.toRows)
private def box36647_8_gram229_run24 : Option (Grid 11) := box36647_8_gram229_run24Rows.map Grid.ofRows
private theorem box36647_8_gram229_run24_eq : (box36647_8_gram229_run16.bind (run row36647Orientation.signs 7 0xa382a372a342a3213280821082a9)) = box36647_8_gram229_run24 := by decide +kernel

private theorem box36647_8_gram229_run : box36647_8_gram228_left.bind (run row36647Orientation.signs 31 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a982a992a681a6716586946194a9649564) = box36647_8_gram229_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a982a992a681a6716586946194a9649564 box36647_8_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a9 box36647_8_gram229_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854 box36647_8_gram229_run16_eq (box36647_8_gram229_run24_eq)))

def box36647_8_gram229 : Tree 11 := .close 31 0xa382a372a342a3213280821082a942a84398a29881a64296317661949854915480549382506260525061821085a982a992a681a6716586946194a9649564
private theorem box36647_8_gram229_checked : box36647_8_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram228_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram229_run (by decide +kernel)

private def box36647_8_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram228_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a981a66194a9648654915480548672821085a982a981a6a46542656194a9649564))).map Grid.toRows)
private def box36647_8_gram230_run0 : Option (Grid 11) := box36647_8_gram230_run0Rows.map Grid.ofRows
private theorem box36647_8_gram230_run0_eq : (box36647_8_gram228_right.bind (run row36647Orientation.signs 8 0x84a2a482821082a981a66194a9648654915480548672821085a982a981a6a46542656194a9649564)) = box36647_8_gram230_run0 := by decide +kernel

private def box36647_8_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram230_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a981a66194a96486549154805486728210))).map Grid.toRows)
private def box36647_8_gram230_run8 : Option (Grid 11) := box36647_8_gram230_run8Rows.map Grid.ofRows
private theorem box36647_8_gram230_run8_eq : (box36647_8_gram230_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a981a66194a96486549154805486728210)) = box36647_8_gram230_run8 := by decide +kernel

private def box36647_8_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram230_run8.bind (run row36647Orientation.signs 4 0x84a2a482821082a9))).map Grid.toRows)
private def box36647_8_gram230_run16 : Option (Grid 11) := box36647_8_gram230_run16Rows.map Grid.ofRows
private theorem box36647_8_gram230_run16_eq : (box36647_8_gram230_run8.bind (run row36647Orientation.signs 4 0x84a2a482821082a9)) = box36647_8_gram230_run16 := by decide +kernel

private theorem box36647_8_gram230_run : box36647_8_gram228_right.bind (run row36647Orientation.signs 20 0x84a2a482821082a981a66194a9648654915480548672821085a982a981a6a46542656194a9649564) = box36647_8_gram230_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x84a2a482821082a981a66194a9648654915480548672821085a982a981a6a46542656194a9649564 box36647_8_gram230_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x84a2a482821082a981a66194a96486549154805486728210 box36647_8_gram230_run8_eq (box36647_8_gram230_run16_eq))

def box36647_8_gram230 : Tree 11 := .close 20 0x84a2a482821082a981a66194a9648654915480548672821085a982a981a6a46542656194a9649564
private theorem box36647_8_gram230_checked : box36647_8_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram228_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram230_run (by decide +kernel)

def box36647_8_gram228 : Tree 11 := .split 26 0x98548154805485a686a585a686a585a686a585a686a585a686a5809598549054405185a686a5a4659564915450626052a4515041 4 6 (-185463671228635) box36647_8_gram229 box36647_8_gram230
private theorem box36647_8_gram228_checked : box36647_8_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram227_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram228_run box36647_8_gram228_left_eq box36647_8_gram228_right_eq box36647_8_gram229_checked box36647_8_gram230_checked

private def box36647_8_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram227_right.bind (run row36647Orientation.signs 8 0x85a686a59854905450626052405185a686a595645062605242515041))).map Grid.toRows)
private def box36647_8_gram231_run0 : Option (Grid 11) := box36647_8_gram231_run0Rows.map Grid.ofRows
private theorem box36647_8_gram231_run0_eq : (box36647_8_gram227_right.bind (run row36647Orientation.signs 8 0x85a686a59854905450626052405185a686a595645062605242515041)) = box36647_8_gram231_run0 := by decide +kernel

private def box36647_8_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram231_run0.bind (run row36647Orientation.signs 6 0x85a686a59854905450626052))).map Grid.toRows)
private def box36647_8_gram231_run8 : Option (Grid 11) := box36647_8_gram231_run8Rows.map Grid.ofRows
private theorem box36647_8_gram231_run8_eq : (box36647_8_gram231_run0.bind (run row36647Orientation.signs 6 0x85a686a59854905450626052)) = box36647_8_gram231_run8 := by decide +kernel

private theorem box36647_8_gram231_run : box36647_8_gram227_right.bind (run row36647Orientation.signs 14 0x85a686a59854905450626052405185a686a595645062605242515041) = box36647_8_gram231_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a686a59854905450626052405185a686a595645062605242515041 box36647_8_gram231_run0_eq (box36647_8_gram231_run8_eq)

private def box36647_8_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram231_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram231_left : Option (Grid 11) := box36647_8_gram231_leftRows.map Grid.ofRows
private theorem box36647_8_gram231_left_eq : splitChild? row36647Orientation.signs box36647_8_gram231_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram231_left := by decide +kernel

private def box36647_8_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram231_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram231_right : Option (Grid 11) := box36647_8_gram231_rightRows.map Grid.ofRows
private theorem box36647_8_gram231_right_eq : splitChild? row36647Orientation.signs box36647_8_gram231_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram231_right := by decide +kernel

private def box36647_8_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram231_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052506185a68095426586946194a9649564))).map Grid.toRows)
private def box36647_8_gram232_run0 : Option (Grid 11) := box36647_8_gram232_run0Rows.map Grid.ofRows
private theorem box36647_8_gram232_run0_eq : (box36647_8_gram231_left.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052506185a68095426586946194a9649564)) = box36647_8_gram232_run0 := by decide +kernel

private def box36647_8_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram232_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052))).map Grid.toRows)
private def box36647_8_gram232_run8 : Option (Grid 11) := box36647_8_gram232_run8Rows.map Grid.ofRows
private theorem box36647_8_gram232_run8_eq : (box36647_8_gram232_run0.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052)) = box36647_8_gram232_run8 := by decide +kernel

private def box36647_8_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram232_run8.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a96150614051))).map Grid.toRows)
private def box36647_8_gram232_run16 : Option (Grid 11) := box36647_8_gram232_run16Rows.map Grid.ofRows
private theorem box36647_8_gram232_run16_eq : (box36647_8_gram232_run8.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a9429698549254805450626052a96150614051)) = box36647_8_gram232_run16 := by decide +kernel

private def box36647_8_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram232_run16.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296))).map Grid.toRows)
private def box36647_8_gram232_run24 : Option (Grid 11) := box36647_8_gram232_run24Rows.map Grid.ofRows
private theorem box36647_8_gram232_run24_eq : (box36647_8_gram232_run16.bind (run row36647Orientation.signs 8 0x805450424081405185418120821082a981a94296)) = box36647_8_gram232_run24 := by decide +kernel

private def box36647_8_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram232_run24.bind (run row36647Orientation.signs 2 0x80545042))).map Grid.toRows)
private def box36647_8_gram232_run32 : Option (Grid 11) := box36647_8_gram232_run32Rows.map Grid.ofRows
private theorem box36647_8_gram232_run32_eq : (box36647_8_gram232_run24.bind (run row36647Orientation.signs 2 0x80545042)) = box36647_8_gram232_run32 := by decide +kernel

private theorem box36647_8_gram232_run : box36647_8_gram231_left.bind (run row36647Orientation.signs 34 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052506185a68095426586946194a9649564) = box36647_8_gram232_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052506185a68095426586946194a9649564 box36647_8_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052 box36647_8_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x805450424081405185418120821082a981a9429698549254805450626052a96150614051 box36647_8_gram232_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x805450424081405185418120821082a981a94296 box36647_8_gram232_run24_eq (box36647_8_gram232_run32_eq))))

def box36647_8_gram232 : Tree 11 := .close 34 0x805450424081405185418120821082a981a9429698549254805450626052a9615061405185a6429686a561949254915450626052506185a68095426586946194a9649564
private theorem box36647_8_gram232_checked : box36647_8_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram231_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram232_run (by decide +kernel)

private def box36647_8_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram231_right.bind (run row36647Orientation.signs 8 0x4296804185a981a9a96492549154a46542659564))).map Grid.toRows)
private def box36647_8_gram233_run0 : Option (Grid 11) := box36647_8_gram233_run0Rows.map Grid.ofRows
private theorem box36647_8_gram233_run0_eq : (box36647_8_gram231_right.bind (run row36647Orientation.signs 8 0x4296804185a981a9a96492549154a46542659564)) = box36647_8_gram233_run0 := by decide +kernel

private def box36647_8_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram233_run0.bind (run row36647Orientation.signs 2 0x42968041))).map Grid.toRows)
private def box36647_8_gram233_run8 : Option (Grid 11) := box36647_8_gram233_run8Rows.map Grid.ofRows
private theorem box36647_8_gram233_run8_eq : (box36647_8_gram233_run0.bind (run row36647Orientation.signs 2 0x42968041)) = box36647_8_gram233_run8 := by decide +kernel

private theorem box36647_8_gram233_run : box36647_8_gram231_right.bind (run row36647Orientation.signs 10 0x4296804185a981a9a96492549154a46542659564) = box36647_8_gram233_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x4296804185a981a9a96492549154a46542659564 box36647_8_gram233_run0_eq (box36647_8_gram233_run8_eq)

private def box36647_8_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram233_run8 0 0 4 5 (15055219237018) false).map Grid.toRows)
private def box36647_8_gram233_left : Option (Grid 11) := box36647_8_gram233_leftRows.map Grid.ofRows
private theorem box36647_8_gram233_left_eq : splitChild? row36647Orientation.signs box36647_8_gram233_run8 0 0 4 5 (15055219237018) false = box36647_8_gram233_left := by decide +kernel

private def box36647_8_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram233_run8 0 0 4 5 (15055219237018) true).map Grid.toRows)
private def box36647_8_gram233_right : Option (Grid 11) := box36647_8_gram233_rightRows.map Grid.ofRows
private theorem box36647_8_gram233_right_eq : splitChild? row36647Orientation.signs box36647_8_gram233_run8 0 0 4 5 (15055219237018) true = box36647_8_gram233_right := by decide +kernel

private def box36647_8_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram233_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a92165619498549154815480544051))).map Grid.toRows)
private def box36647_8_gram234_run0 : Option (Grid 11) := box36647_8_gram234_run0Rows.map Grid.ofRows
private theorem box36647_8_gram234_run0_eq : (box36647_8_gram233_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a92165619498549154815480544051)) = box36647_8_gram234_run0 := by decide +kernel

private def box36647_8_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram234_run0.bind (run row36647Orientation.signs 5 0x10545042408181208210))).map Grid.toRows)
private def box36647_8_gram234_run8 : Option (Grid 11) := box36647_8_gram234_run8Rows.map Grid.ofRows
private theorem box36647_8_gram234_run8_eq : (box36647_8_gram234_run0.bind (run row36647Orientation.signs 5 0x10545042408181208210)) = box36647_8_gram234_run8 := by decide +kernel

private theorem box36647_8_gram234_run : box36647_8_gram233_left.bind (run row36647Orientation.signs 13 0x1054504240818120821082a92165619498549154815480544051) = box36647_8_gram234_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x1054504240818120821082a92165619498549154815480544051 box36647_8_gram234_run0_eq (box36647_8_gram234_run8_eq)

def box36647_8_gram234 : Tree 11 := .close 13 0x1054504240818120821082a92165619498549154815480544051
private theorem box36647_8_gram234_checked : box36647_8_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram233_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram234_run (by decide +kernel)

private def box36647_8_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram233_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a942968195a964985492549154815480545062a452605242515041))).map Grid.toRows)
private def box36647_8_gram235_run0 : Option (Grid 11) := box36647_8_gram235_run0Rows.map Grid.ofRows
private theorem box36647_8_gram235_run0_eq : (box36647_8_gram233_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a942968195a964985492549154815480545062a452605242515041)) = box36647_8_gram235_run0 := by decide +kernel

private def box36647_8_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram235_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a942968195a96498549254))).map Grid.toRows)
private def box36647_8_gram235_run8 : Option (Grid 11) := box36647_8_gram235_run8Rows.map Grid.ofRows
private theorem box36647_8_gram235_run8_eq : (box36647_8_gram235_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a942968195a96498549254)) = box36647_8_gram235_run8 := by decide +kernel

private def box36647_8_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram235_run8.bind (run row36647Orientation.signs 4 0x5084504240818541))).map Grid.toRows)
private def box36647_8_gram235_run16 : Option (Grid 11) := box36647_8_gram235_run16Rows.map Grid.ofRows
private theorem box36647_8_gram235_run16_eq : (box36647_8_gram235_run8.bind (run row36647Orientation.signs 4 0x5084504240818541)) = box36647_8_gram235_run16 := by decide +kernel

private theorem box36647_8_gram235_run : box36647_8_gram233_right.bind (run row36647Orientation.signs 20 0x50845042408185418120821082a942968195a964985492549154815480545062a452605242515041) = box36647_8_gram235_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x50845042408185418120821082a942968195a964985492549154815480545062a452605242515041 box36647_8_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x50845042408185418120821082a942968195a96498549254 box36647_8_gram235_run8_eq (box36647_8_gram235_run16_eq))

def box36647_8_gram235 : Tree 11 := .close 20 0x50845042408185418120821082a942968195a964985492549154815480545062a452605242515041
private theorem box36647_8_gram235_checked : box36647_8_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram233_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram235_run (by decide +kernel)

def box36647_8_gram233 : Tree 11 := .split 10 0x4296804185a981a9a96492549154a46542659564 4 5 (15055219237018) box36647_8_gram234 box36647_8_gram235
private theorem box36647_8_gram233_checked : box36647_8_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram233_run box36647_8_gram233_left_eq box36647_8_gram233_right_eq box36647_8_gram234_checked box36647_8_gram235_checked

def box36647_8_gram231 : Tree 11 := .split 14 0x85a686a59854905450626052405185a686a595645062605242515041 4 6 (-185463671228635) box36647_8_gram232 box36647_8_gram233
private theorem box36647_8_gram231_checked : box36647_8_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram227_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram231_run box36647_8_gram231_left_eq box36647_8_gram231_right_eq box36647_8_gram232_checked box36647_8_gram233_checked

def box36647_8_gram227 : Tree 11 := .split 9 0x85a642767496927676a5a75282a621a5a265 4 5 (8743795089181) box36647_8_gram228 box36647_8_gram231
private theorem box36647_8_gram227_checked : box36647_8_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram226_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram227_run box36647_8_gram227_left_eq box36647_8_gram227_right_eq box36647_8_gram228_checked box36647_8_gram231_checked

private def box36647_8_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram226_right.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a682a6749676a5a7657465a26542657165))).map Grid.toRows)
private def box36647_8_gram236_run0 : Option (Grid 11) := box36647_8_gram236_run0Rows.map Grid.ofRows
private theorem box36647_8_gram236_run0_eq : (box36647_8_gram226_right.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a682a6749676a5a7657465a26542657165)) = box36647_8_gram236_run0 := by decide +kernel

private def box36647_8_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram236_run0.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a6))).map Grid.toRows)
private def box36647_8_gram236_run8 : Option (Grid 11) := box36647_8_gram236_run8Rows.map Grid.ofRows
private theorem box36647_8_gram236_run8_eq : (box36647_8_gram236_run0.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a6)) = box36647_8_gram236_run8 := by decide +kernel

private def box36647_8_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram236_run8.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496))).map Grid.toRows)
private def box36647_8_gram236_run16 : Option (Grid 11) := box36647_8_gram236_run16Rows.map Grid.ofRows
private theorem box36647_8_gram236_run16_eq : (box36647_8_gram236_run8.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496)) = box36647_8_gram236_run16 := by decide +kernel

private def box36647_8_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram236_run16.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a475))).map Grid.toRows)
private def box36647_8_gram236_run24 : Option (Grid 11) := box36647_8_gram236_run24Rows.map Grid.ofRows
private theorem box36647_8_gram236_run24_eq : (box36647_8_gram236_run16.bind (run row36647Orientation.signs 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a475)) = box36647_8_gram236_run24 := by decide +kernel

private def box36647_8_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram236_run24.bind (run row36647Orientation.signs 8 0xa982823082a98095a964985492545062))).map Grid.toRows)
private def box36647_8_gram236_run32 : Option (Grid 11) := box36647_8_gram236_run32Rows.map Grid.ofRows
private theorem box36647_8_gram236_run32_eq : (box36647_8_gram236_run24.bind (run row36647Orientation.signs 8 0xa982823082a98095a964985492545062)) = box36647_8_gram236_run32 := by decide +kernel

private theorem box36647_8_gram236_run : box36647_8_gram226_right.bind (run row36647Orientation.signs 40 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a682a6749676a5a7657465a26542657165) = box36647_8_gram236_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a682a6749676a5a7657465a26542657165 box36647_8_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a6 box36647_8_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496 box36647_8_gram236_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a475 box36647_8_gram236_run24_eq (box36647_8_gram236_run32_eq))))

def box36647_8_gram236 : Tree 11 := .close 40 0xa982823082a98095a96498549254506232a190a1a32185a64276317686a5a47561756372a0726072a062327085a67496957686a576a5a1756072a752704185a682a6749676a5a7657465a26542657165
private theorem box36647_8_gram236_checked : box36647_8_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram226_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram236_run (by decide +kernel)

def box36647_8_gram226 : Tree 11 := .split 6 0x405142965062a7526052a265 5 6 (185463671228634) box36647_8_gram227 box36647_8_gram236
private theorem box36647_8_gram226_checked : box36647_8_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram208_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram226_run box36647_8_gram226_left_eq box36647_8_gram226_right_eq box36647_8_gram227_checked box36647_8_gram236_checked

def box36647_8_gram208 : Tree 11 := .split 2 0x86946194 5 6 (172840822932959) box36647_8_gram209 box36647_8_gram226
theorem box36647_8_gram208_checked : box36647_8_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram207_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram208_run box36647_8_gram208_left_eq box36647_8_gram208_right_eq box36647_8_gram209_checked box36647_8_gram226_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
