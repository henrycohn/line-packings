module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_8_gram16_run : box27679_8_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram15_left

private def box27679_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram15_left 0 0 3 4 (88515363582460) false).map Grid.toRows)
private def box27679_8_gram16_left : Option (Grid 12) := box27679_8_gram16_leftRows.map Grid.ofRows
private theorem box27679_8_gram16_left_eq : splitChild? row27679Orientation.signs box27679_8_gram15_left 0 0 3 4 (88515363582460) false = box27679_8_gram16_left := by decide +kernel

private def box27679_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram15_left 0 0 3 4 (88515363582460) true).map Grid.toRows)
private def box27679_8_gram16_right : Option (Grid 12) := box27679_8_gram16_rightRows.map Grid.ofRows
private theorem box27679_8_gram16_right_eq : splitChild? row27679Orientation.signs box27679_8_gram15_left 0 0 3 4 (88515363582460) true = box27679_8_gram16_right := by decide +kernel

private def box27679_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram16_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431))).map Grid.toRows)
private def box27679_8_gram17_run0 : Option (Grid 12) := box27679_8_gram17_run0Rows.map Grid.ofRows
private theorem box27679_8_gram17_run0_eq : (box27679_8_gram16_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431)) = box27679_8_gram17_run0 := by decide +kernel

private theorem box27679_8_gram17_run : box27679_8_gram16_left.bind (run row27679Orientation.signs 8 0x319663b46194b384b364649391436431) = box27679_8_gram17_run0 :=
  box27679_8_gram17_run0_eq

def box27679_8_gram17 : Tree 12 := .close 8 0x319663b46194b384b364649391436431
private theorem box27679_8_gram17_checked : box27679_8_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram17_run (by decide +kernel)

private theorem box27679_8_gram18_run : box27679_8_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram16_right

private def box27679_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram16_right 0 0 1 7 (-80215738635087) false).map Grid.toRows)
private def box27679_8_gram18_left : Option (Grid 12) := box27679_8_gram18_leftRows.map Grid.ofRows
private theorem box27679_8_gram18_left_eq : splitChild? row27679Orientation.signs box27679_8_gram16_right 0 0 1 7 (-80215738635087) false = box27679_8_gram18_left := by decide +kernel

private def box27679_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram16_right 0 0 1 7 (-80215738635087) true).map Grid.toRows)
private def box27679_8_gram18_right : Option (Grid 12) := box27679_8_gram18_rightRows.map Grid.ofRows
private theorem box27679_8_gram18_right_eq : splitChild? row27679Orientation.signs box27679_8_gram16_right 0 0 1 7 (-80215738635087) true = box27679_8_gram18_right := by decide +kernel

private theorem box27679_8_gram19_run : box27679_8_gram18_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram18_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram18_left

private def box27679_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram18_left 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram19_left : Option (Grid 12) := box27679_8_gram19_leftRows.map Grid.ofRows
private theorem box27679_8_gram19_left_eq : splitChild? row27679Orientation.signs box27679_8_gram18_left 0 0 3 4 (107729635097420) false = box27679_8_gram19_left := by decide +kernel

private def box27679_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram18_left 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram19_right : Option (Grid 12) := box27679_8_gram19_rightRows.map Grid.ofRows
private theorem box27679_8_gram19_right_eq : splitChild? row27679Orientation.signs box27679_8_gram18_left 0 0 3 4 (107729635097420) true = box27679_8_gram19_right := by decide +kernel

private def box27679_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram19_left.bind (run row27679Orientation.signs 32 0xa7547583548375a1a4718471a45185a7a187a175a86581937563985398438643854354818471534186b963b985a7a897a695819375639843b6435471974195415341984063b9b384b364649354937563b64391438043854175417341643154314031))).map Grid.toRows)
private def box27679_8_gram20_run0 : Option (Grid 12) := box27679_8_gram20_run0Rows.map Grid.ofRows
private theorem box27679_8_gram20_run0_eq : (box27679_8_gram19_left.bind (run row27679Orientation.signs 32 0xa7547583548375a1a4718471a45185a7a187a175a86581937563985398438643854354818471534186b963b985a7a897a695819375639843b6435471974195415341984063b9b384b364649354937563b64391438043854175417341643154314031)) = box27679_8_gram20_run0 := by decide +kernel

private def box27679_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram20_run0.bind (run row27679Orientation.signs 17 0xa7547583548375a1a4718471a45185a7a187a175a865819375639853984386438543))).map Grid.toRows)
private def box27679_8_gram20_run32 : Option (Grid 12) := box27679_8_gram20_run32Rows.map Grid.ofRows
private theorem box27679_8_gram20_run32_eq : (box27679_8_gram20_run0.bind (run row27679Orientation.signs 17 0xa7547583548375a1a4718471a45185a7a187a175a865819375639853984386438543)) = box27679_8_gram20_run32 := by decide +kernel

private theorem box27679_8_gram20_run : box27679_8_gram19_left.bind (run row27679Orientation.signs 49 0xa7547583548375a1a4718471a45185a7a187a175a86581937563985398438643854354818471534186b963b985a7a897a695819375639843b6435471974195415341984063b9b384b364649354937563b64391438043854175417341643154314031) = box27679_8_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0xa7547583548375a1a4718471a45185a7a187a175a86581937563985398438643854354818471534186b963b985a7a897a695819375639843b6435471974195415341984063b9b384b364649354937563b64391438043854175417341643154314031 box27679_8_gram20_run0_eq (box27679_8_gram20_run32_eq)

def box27679_8_gram20 : Tree 12 := .close 49 0xa7547583548375a1a4718471a45185a7a187a175a86581937563985398438643854354818471534186b963b985a7a897a695819375639843b6435471974195415341984063b9b384b364649354937563b64391438043854175417341643154314031
private theorem box27679_8_gram20_checked : box27679_8_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram20_run (by decide +kernel)

private def box27679_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram19_right.bind (run row27679Orientation.signs 11 0x81939840b1938043b364807391439043734170414031))).map Grid.toRows)
private def box27679_8_gram21_run0 : Option (Grid 12) := box27679_8_gram21_run0Rows.map Grid.ofRows
private theorem box27679_8_gram21_run0_eq : (box27679_8_gram19_right.bind (run row27679Orientation.signs 11 0x81939840b1938043b364807391439043734170414031)) = box27679_8_gram21_run0 := by decide +kernel

private theorem box27679_8_gram21_run : box27679_8_gram19_right.bind (run row27679Orientation.signs 11 0x81939840b1938043b364807391439043734170414031) = box27679_8_gram21_run0 :=
  box27679_8_gram21_run0_eq

private def box27679_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram21_run0 0 0 1 7 (-89879856007920) false).map Grid.toRows)
private def box27679_8_gram21_left : Option (Grid 12) := box27679_8_gram21_leftRows.map Grid.ofRows
private theorem box27679_8_gram21_left_eq : splitChild? row27679Orientation.signs box27679_8_gram21_run0 0 0 1 7 (-89879856007920) false = box27679_8_gram21_left := by decide +kernel

private def box27679_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram21_run0 0 0 1 7 (-89879856007920) true).map Grid.toRows)
private def box27679_8_gram21_right : Option (Grid 12) := box27679_8_gram21_rightRows.map Grid.ofRows
private theorem box27679_8_gram21_right_eq : splitChild? row27679Orientation.signs box27679_8_gram21_run0 0 0 1 7 (-89879856007920) true = box27679_8_gram21_right := by decide +kernel

private def box27679_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram21_left.bind (run row27679Orientation.signs 32 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8a897a175b1848193827375639843a1328471547121303210a387819398435341984021303210a897a39721738073756384715471827132719741754173417041))).map Grid.toRows)
private def box27679_8_gram22_run0 : Option (Grid 12) := box27679_8_gram22_run0Rows.map Grid.ofRows
private theorem box27679_8_gram22_run0_eq : (box27679_8_gram21_left.bind (run row27679Orientation.signs 32 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8a897a175b1848193827375639843a1328471547121303210a387819398435341984021303210a897a39721738073756384715471827132719741754173417041)) = box27679_8_gram22_run0 := by decide +kernel

private def box27679_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram22_run0.bind (run row27679Orientation.signs 23 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8))).map Grid.toRows)
private def box27679_8_gram22_run32 : Option (Grid 12) := box27679_8_gram22_run32Rows.map Grid.ofRows
private theorem box27679_8_gram22_run32_eq : (box27679_8_gram22_run0.bind (run row27679Orientation.signs 23 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8)) = box27679_8_gram22_run32 := by decide +kernel

private theorem box27679_8_gram22_run : box27679_8_gram21_left.bind (run row27679Orientation.signs 55 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8a897a175b1848193827375639843a1328471547121303210a387819398435341984021303210a897a39721738073756384715471827132719741754173417041) = box27679_8_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8a897a175b1848193827375639843a1328471547121303210a387819398435341984021303210a897a39721738073756384715471827132719741754173417041 box27679_8_gram22_run0_eq (box27679_8_gram22_run32_eq)

def box27679_8_gram22 : Tree 12 := .close 55 0x8741843181a771a5a17575a38193984375818471a851854185a7a387a1878193984384715341a82121303210a1b8a897a175b1848193827375639843a1328471547121303210a387819398435341984021303210a897a39721738073756384715471827132719741754173417041
private theorem box27679_8_gram22_checked : box27679_8_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram22_run (by decide +kernel)

private def box27679_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram21_right.bind (run row27679Orientation.signs 32 0x71a5a17575818541754185baa18781939843b5435481847185baa8b781939843b543b7818471b384b18481939843847181939843984084718193984080438471))).map Grid.toRows)
private def box27679_8_gram23_run0 : Option (Grid 12) := box27679_8_gram23_run0Rows.map Grid.ofRows
private theorem box27679_8_gram23_run0_eq : (box27679_8_gram21_right.bind (run row27679Orientation.signs 32 0x71a5a17575818541754185baa18781939843b5435481847185baa8b781939843b543b7818471b384b18481939843847181939843984084718193984080438471)) = box27679_8_gram23_run0 := by decide +kernel

private theorem box27679_8_gram23_run : box27679_8_gram21_right.bind (run row27679Orientation.signs 32 0x71a5a17575818541754185baa18781939843b5435481847185baa8b781939843b543b7818471b384b18481939843847181939843984084718193984080438471) = box27679_8_gram23_run0 :=
  box27679_8_gram23_run0_eq

def box27679_8_gram23 : Tree 12 := .close 32 0x71a5a17575818541754185baa18781939843b5435481847185baa8b781939843b543b7818471b384b18481939843847181939843984084718193984080438471
private theorem box27679_8_gram23_checked : box27679_8_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram23_run (by decide +kernel)

def box27679_8_gram21 : Tree 12 := .split 11 0x81939840b1938043b364807391439043734170414031 1 7 (-89879856007920) box27679_8_gram22 box27679_8_gram23
private theorem box27679_8_gram21_checked : box27679_8_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram21_run box27679_8_gram21_left_eq box27679_8_gram21_right_eq box27679_8_gram22_checked box27679_8_gram23_checked

def box27679_8_gram19 : Tree 12 := .split 0 0x0 3 4 (107729635097420) box27679_8_gram20 box27679_8_gram21
private theorem box27679_8_gram19_checked : box27679_8_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram19_run box27679_8_gram19_left_eq box27679_8_gram19_right_eq box27679_8_gram20_checked box27679_8_gram21_checked

private theorem box27679_8_gram24_run : box27679_8_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram18_right

private def box27679_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram18_right 0 0 3 4 (107729635097420) false).map Grid.toRows)
private def box27679_8_gram24_left : Option (Grid 12) := box27679_8_gram24_leftRows.map Grid.ofRows
private theorem box27679_8_gram24_left_eq : splitChild? row27679Orientation.signs box27679_8_gram18_right 0 0 3 4 (107729635097420) false = box27679_8_gram24_left := by decide +kernel

private def box27679_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram18_right 0 0 3 4 (107729635097420) true).map Grid.toRows)
private def box27679_8_gram24_right : Option (Grid 12) := box27679_8_gram24_rightRows.map Grid.ofRows
private theorem box27679_8_gram24_right_eq : splitChild? row27679Orientation.signs box27679_8_gram18_right 0 0 3 4 (107729635097420) true = box27679_8_gram24_right := by decide +kernel

private def box27679_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram24_left.bind (run row27679Orientation.signs 32 0x706276816081705186b98193758398537581756185baa8b761946094b59364938543b78163b95493b19381939843b64395419840b384b364649391438043504385417341643154314031))).map Grid.toRows)
private def box27679_8_gram25_run0 : Option (Grid 12) := box27679_8_gram25_run0Rows.map Grid.ofRows
private theorem box27679_8_gram25_run0_eq : (box27679_8_gram24_left.bind (run row27679Orientation.signs 32 0x706276816081705186b98193758398537581756185baa8b761946094b59364938543b78163b95493b19381939843b64395419840b384b364649391438043504385417341643154314031)) = box27679_8_gram25_run0 := by decide +kernel

private def box27679_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram25_run0.bind (run row27679Orientation.signs 5 0x706276816081705186b9))).map Grid.toRows)
private def box27679_8_gram25_run32 : Option (Grid 12) := box27679_8_gram25_run32Rows.map Grid.ofRows
private theorem box27679_8_gram25_run32_eq : (box27679_8_gram25_run0.bind (run row27679Orientation.signs 5 0x706276816081705186b9)) = box27679_8_gram25_run32 := by decide +kernel

private theorem box27679_8_gram25_run : box27679_8_gram24_left.bind (run row27679Orientation.signs 37 0x706276816081705186b98193758398537581756185baa8b761946094b59364938543b78163b95493b19381939843b64395419840b384b364649391438043504385417341643154314031) = box27679_8_gram25_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x706276816081705186b98193758398537581756185baa8b761946094b59364938543b78163b95493b19381939843b64395419840b384b364649391438043504385417341643154314031 box27679_8_gram25_run0_eq (box27679_8_gram25_run32_eq)

def box27679_8_gram25 : Tree 12 := .close 37 0x706276816081705186b98193758398537581756185baa8b761946094b59364938543b78163b95493b19381939843b64395419840b384b364649391438043504385417341643154314031
private theorem box27679_8_gram25_checked : box27679_8_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram25_run (by decide +kernel)

private def box27679_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram24_right.bind (run row27679Orientation.signs 4 0xb384b18490434031))).map Grid.toRows)
private def box27679_8_gram26_run0 : Option (Grid 12) := box27679_8_gram26_run0Rows.map Grid.ofRows
private theorem box27679_8_gram26_run0_eq : (box27679_8_gram24_right.bind (run row27679Orientation.signs 4 0xb384b18490434031)) = box27679_8_gram26_run0 := by decide +kernel

private theorem box27679_8_gram26_run : box27679_8_gram24_right.bind (run row27679Orientation.signs 4 0xb384b18490434031) = box27679_8_gram26_run0 :=
  box27679_8_gram26_run0_eq

private def box27679_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram26_run0 0 0 1 7 (-70551621262255) false).map Grid.toRows)
private def box27679_8_gram26_left : Option (Grid 12) := box27679_8_gram26_leftRows.map Grid.ofRows
private theorem box27679_8_gram26_left_eq : splitChild? row27679Orientation.signs box27679_8_gram26_run0 0 0 1 7 (-70551621262255) false = box27679_8_gram26_left := by decide +kernel

private def box27679_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram26_run0 0 0 1 7 (-70551621262255) true).map Grid.toRows)
private def box27679_8_gram26_right : Option (Grid 12) := box27679_8_gram26_rightRows.map Grid.ofRows
private theorem box27679_8_gram26_right_eq : splitChild? row27679Orientation.signs box27679_8_gram26_run0 0 0 1 7 (-70551621262255) true = box27679_8_gram26_right := by decide +kernel

private def box27679_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram26_left.bind (run row27679Orientation.signs 6 0x984080438073754173417041))).map Grid.toRows)
private def box27679_8_gram27_run0 : Option (Grid 12) := box27679_8_gram27_run0Rows.map Grid.ofRows
private theorem box27679_8_gram27_run0_eq : (box27679_8_gram26_left.bind (run row27679Orientation.signs 6 0x984080438073754173417041)) = box27679_8_gram27_run0 := by decide +kernel

private theorem box27679_8_gram27_run : box27679_8_gram26_left.bind (run row27679Orientation.signs 6 0x984080438073754173417041) = box27679_8_gram27_run0 :=
  box27679_8_gram27_run0_eq

private def box27679_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram27_run0 0 0 3 4 (117336770854900) false).map Grid.toRows)
private def box27679_8_gram27_left : Option (Grid 12) := box27679_8_gram27_leftRows.map Grid.ofRows
private theorem box27679_8_gram27_left_eq : splitChild? row27679Orientation.signs box27679_8_gram27_run0 0 0 3 4 (117336770854900) false = box27679_8_gram27_left := by decide +kernel

private def box27679_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram27_run0 0 0 3 4 (117336770854900) true).map Grid.toRows)
private def box27679_8_gram27_right : Option (Grid 12) := box27679_8_gram27_rightRows.map Grid.ofRows
private theorem box27679_8_gram27_right_eq : splitChild? row27679Orientation.signs box27679_8_gram27_run0 0 0 3 4 (117336770854900) true = box27679_8_gram27_right := by decide +kernel

private def box27679_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram27_left.bind (run row27679Orientation.signs 32 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba86b9a8b761976094b384b084b593819375639843804350438691b7819571847154719741b3646493b193819376539843b643b543914375417341643154314031))).map Grid.toRows)
private def box27679_8_gram28_run0 : Option (Grid 12) := box27679_8_gram28_run0Rows.map Grid.ofRows
private theorem box27679_8_gram28_run0_eq : (box27679_8_gram27_left.bind (run row27679Orientation.signs 32 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba86b9a8b761976094b384b084b593819375639843804350438691b7819571847154719741b3646493b193819376539843b643b543914375417341643154314031)) = box27679_8_gram28_run0 := by decide +kernel

private def box27679_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram28_run0.bind (run row27679Orientation.signs 17 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba))).map Grid.toRows)
private def box27679_8_gram28_run32 : Option (Grid 12) := box27679_8_gram28_run32Rows.map Grid.ofRows
private theorem box27679_8_gram28_run32_eq : (box27679_8_gram28_run0.bind (run row27679Orientation.signs 17 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba)) = box27679_8_gram28_run32 := by decide +kernel

private theorem box27679_8_gram28_run : box27679_8_gram27_left.bind (run row27679Orientation.signs 49 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba86b9a8b761976094b384b084b593819375639843804350438691b7819571847154719741b3646493b193819376539843b643b543914375417341643154314031) = box27679_8_gram28_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba86b9a8b761976094b384b084b593819375639843804350438691b7819571847154719741b3646493b193819376539843b643b543914375417341643154314031 box27679_8_gram28_run0_eq (box27679_8_gram28_run32_eq)

def box27679_8_gram28 : Tree 12 := .close 49 0xb084b064b05464838073b643b54360727062768170816081508184715471805185ba86b9a8b761976094b384b084b593819375639843804350438691b7819571847154719741b3646493b193819376539843b643b543914375417341643154314031
private theorem box27679_8_gram28_checked : box27679_8_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram28_run (by decide +kernel)

private def box27679_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram27_right.bind (run row27679Orientation.signs 32 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba86b9a8b7a387a1878695859381939843b7818471a897a3976197b593b1938193984350439571847154719741b38481737653b643b54391439043734170414031))).map Grid.toRows)
private def box27679_8_gram29_run0 : Option (Grid 12) := box27679_8_gram29_run0Rows.map Grid.ofRows
private theorem box27679_8_gram29_run0_eq : (box27679_8_gram27_right.bind (run row27679Orientation.signs 32 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba86b9a8b7a387a1878695859381939843b7818471a897a3976197b593b1938193984350439571847154719741b38481737653b643b54391439043734170414031)) = box27679_8_gram29_run0 := by decide +kernel

private def box27679_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram29_run0.bind (run row27679Orientation.signs 32 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba))).map Grid.toRows)
private def box27679_8_gram29_run32 : Option (Grid 12) := box27679_8_gram29_run32Rows.map Grid.ofRows
private theorem box27679_8_gram29_run32_eq : (box27679_8_gram29_run0.bind (run row27679Orientation.signs 32 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba)) = box27679_8_gram29_run32 := by decide +kernel

private def box27679_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram29_run32.bind (run row27679Orientation.signs 26 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843))).map Grid.toRows)
private def box27679_8_gram29_run64 : Option (Grid 12) := box27679_8_gram29_run64Rows.map Grid.ofRows
private theorem box27679_8_gram29_run64_eq : (box27679_8_gram29_run32.bind (run row27679Orientation.signs 26 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843)) = box27679_8_gram29_run64 := by decide +kernel

private theorem box27679_8_gram29_run : box27679_8_gram27_right.bind (run row27679Orientation.signs 90 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba86b9a8b7a387a1878695859381939843b7818471a897a3976197b593b1938193984350439571847154719741b38481737653b643b54391439043734170414031) = box27679_8_gram29_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba86b9a8b7a387a1878695859381939843b7818471a897a3976197b593b1938193984350439571847154719741b38481737653b643b54391439043734170414031 box27679_8_gram29_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba box27679_8_gram29_run32_eq (box27679_8_gram29_run64_eq))

def box27679_8_gram29 : Tree 12 := .close 90 0x61406430613063b9b3a5a395b3846453b643607276816481548160819571847170515341a94085ba86b961978193985376539843b643b5437681758154815081a87195718471a451a051534185ba86b96197a387a187a087a175b584b38475a38193756398438543804376815481a871847185ba86b9a8b7a387a1878695859381939843b7818471a897a3976197b593b1938193984350439571847154719741b38481737653b643b54391439043734170414031
private theorem box27679_8_gram29_checked : box27679_8_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram29_run (by decide +kernel)

def box27679_8_gram27 : Tree 12 := .split 6 0x984080438073754173417041 3 4 (117336770854900) box27679_8_gram28 box27679_8_gram29
private theorem box27679_8_gram27_checked : box27679_8_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram27_run box27679_8_gram27_left_eq box27679_8_gram27_right_eq box27679_8_gram28_checked box27679_8_gram29_checked

private def box27679_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram26_right.bind (run row27679Orientation.signs 5 0x98408043807373417041))).map Grid.toRows)
private def box27679_8_gram30_run0 : Option (Grid 12) := box27679_8_gram30_run0Rows.map Grid.ofRows
private theorem box27679_8_gram30_run0_eq : (box27679_8_gram26_right.bind (run row27679Orientation.signs 5 0x98408043807373417041)) = box27679_8_gram30_run0 := by decide +kernel

private theorem box27679_8_gram30_run : box27679_8_gram26_right.bind (run row27679Orientation.signs 5 0x98408043807373417041) = box27679_8_gram30_run0 :=
  box27679_8_gram30_run0_eq

private def box27679_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram30_run0 0 0 3 4 (117336770854900) false).map Grid.toRows)
private def box27679_8_gram30_left : Option (Grid 12) := box27679_8_gram30_leftRows.map Grid.ofRows
private theorem box27679_8_gram30_left_eq : splitChild? row27679Orientation.signs box27679_8_gram30_run0 0 0 3 4 (117336770854900) false = box27679_8_gram30_left := by decide +kernel

private def box27679_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram30_run0 0 0 3 4 (117336770854900) true).map Grid.toRows)
private def box27679_8_gram30_right : Option (Grid 12) := box27679_8_gram30_rightRows.map Grid.ofRows
private theorem box27679_8_gram30_right_eq : splitChild? row27679Orientation.signs box27679_8_gram30_run0 0 0 3 4 (117336770854900) true = box27679_8_gram30_right := by decide +kernel

private def box27679_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram30_left.bind (run row27679Orientation.signs 32 0x706276817081608180516180861085ba86b9a8b7b59381939843804350436072b78176819571847197418631703186b9b193819361939843b643b54391437341))).map Grid.toRows)
private def box27679_8_gram31_run0 : Option (Grid 12) := box27679_8_gram31_run0Rows.map Grid.ofRows
private theorem box27679_8_gram31_run0_eq : (box27679_8_gram30_left.bind (run row27679Orientation.signs 32 0x706276817081608180516180861085ba86b9a8b7b59381939843804350436072b78176819571847197418631703186b9b193819361939843b643b54391437341)) = box27679_8_gram31_run0 := by decide +kernel

private theorem box27679_8_gram31_run : box27679_8_gram30_left.bind (run row27679Orientation.signs 32 0x706276817081608180516180861085ba86b9a8b7b59381939843804350436072b78176819571847197418631703186b9b193819361939843b643b54391437341) = box27679_8_gram31_run0 :=
  box27679_8_gram31_run0_eq

def box27679_8_gram31 : Tree 12 := .close 32 0x706276817081608180516180861085ba86b9a8b7b59381939843804350436072b78176819571847197418631703186b9b193819361939843b643b54391437341
private theorem box27679_8_gram31_checked : box27679_8_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram31_run (by decide +kernel)

private def box27679_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram30_right.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971a4718471a490a8b7a387a187a0878193984380435043b7818471a8b7a397a09781939843b781987195719741903170316493b1938193b7839143734170414031))).map Grid.toRows)
private def box27679_8_gram32_run0 : Option (Grid 12) := box27679_8_gram32_run0Rows.map Grid.ofRows
private theorem box27679_8_gram32_run0_eq : (box27679_8_gram30_right.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971a4718471a490a8b7a387a187a0878193984380435043b7818471a8b7a397a09781939843b781987195719741903170316493b1938193b7839143734170414031)) = box27679_8_gram32_run0 := by decide +kernel

private def box27679_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram32_run0.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971))).map Grid.toRows)
private def box27679_8_gram32_run32 : Option (Grid 12) := box27679_8_gram32_run32Rows.map Grid.ofRows
private theorem box27679_8_gram32_run32_eq : (box27679_8_gram32_run0.bind (run row27679Orientation.signs 32 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971)) = box27679_8_gram32_run32 := by decide +kernel

private def box27679_8_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram32_run32.bind (run row27679Orientation.signs 18 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843))).map Grid.toRows)
private def box27679_8_gram32_run64 : Option (Grid 12) := box27679_8_gram32_run64Rows.map Grid.ofRows
private theorem box27679_8_gram32_run64_eq : (box27679_8_gram32_run32.bind (run row27679Orientation.signs 18 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843)) = box27679_8_gram32_run64 := by decide +kernel

private theorem box27679_8_gram32_run : box27679_8_gram30_right.bind (run row27679Orientation.signs 82 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971a4718471a490a8b7a387a187a0878193984380435043b7818471a8b7a397a09781939843b781987195719741903170316493b1938193b7839143734170414031) = box27679_8_gram32_run64 :=
  run_from_eq row27679Orientation.signs 32 50 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971a4718471a490a8b7a387a187a0878193984380435043b7818471a8b7a397a09781939843b781987195719741903170316493b1938193b7839143734170414031 box27679_8_gram32_run0_eq (run_from_eq row27679Orientation.signs 32 18 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971 box27679_8_gram32_run32_eq (box27679_8_gram32_run64_eq))

def box27679_8_gram32 : Tree 12 := .close 82 0x4063645360727681548160817051534185ba86b984a761a5a6958695a175819398539843b6438043758154815081a8719571a49085ba84a7a187b3a575a38193a6539843a043a871b5718571a49084a7a387a087a395a095a175b18475a381939843a971a4718471a490a8b7a387a187a0878193984380435043b7818471a8b7a397a09781939843b781987195719741903170316493b1938193b7839143734170414031
private theorem box27679_8_gram32_checked : box27679_8_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram32_run (by decide +kernel)

def box27679_8_gram30 : Tree 12 := .split 5 0x98408043807373417041 3 4 (117336770854900) box27679_8_gram31 box27679_8_gram32
private theorem box27679_8_gram30_checked : box27679_8_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram30_run box27679_8_gram30_left_eq box27679_8_gram30_right_eq box27679_8_gram31_checked box27679_8_gram32_checked

def box27679_8_gram26 : Tree 12 := .split 4 0xb384b18490434031 1 7 (-70551621262255) box27679_8_gram27 box27679_8_gram30
private theorem box27679_8_gram26_checked : box27679_8_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram26_run box27679_8_gram26_left_eq box27679_8_gram26_right_eq box27679_8_gram27_checked box27679_8_gram30_checked

def box27679_8_gram24 : Tree 12 := .split 0 0x0 3 4 (107729635097420) box27679_8_gram25 box27679_8_gram26
private theorem box27679_8_gram24_checked : box27679_8_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram24_run box27679_8_gram24_left_eq box27679_8_gram24_right_eq box27679_8_gram25_checked box27679_8_gram26_checked

def box27679_8_gram18 : Tree 12 := .split 0 0x0 1 7 (-80215738635087) box27679_8_gram19 box27679_8_gram24
private theorem box27679_8_gram18_checked : box27679_8_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram18_run box27679_8_gram18_left_eq box27679_8_gram18_right_eq box27679_8_gram19_checked box27679_8_gram24_checked

def box27679_8_gram16 : Tree 12 := .split 0 0x0 3 4 (88515363582460) box27679_8_gram17 box27679_8_gram18
theorem box27679_8_gram16_checked : box27679_8_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram16_run box27679_8_gram16_left_eq box27679_8_gram16_right_eq box27679_8_gram17_checked box27679_8_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
