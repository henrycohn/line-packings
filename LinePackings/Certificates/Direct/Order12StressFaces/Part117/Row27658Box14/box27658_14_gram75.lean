module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box14.Bounds

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram61_right.bind (run row27658Orientation.signs 11 0x954040312130b3848073507343715071437032707310))).map Grid.toRows)
private def box27658_14_gram75_run0 : Option (Grid 12) := box27658_14_gram75_run0Rows.map Grid.ofRows
private theorem box27658_14_gram75_run0_eq : (box27658_14_gram61_right.bind (run row27658Orientation.signs 11 0x954040312130b3848073507343715071437032707310)) = box27658_14_gram75_run0 := by decide +kernel

private theorem box27658_14_gram75_run : box27658_14_gram61_right.bind (run row27658Orientation.signs 11 0x954040312130b3848073507343715071437032707310) = box27658_14_gram75_run0 :=
  box27658_14_gram75_run0_eq

private def box27658_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram75_run0 0 0 1 7 (-109433392908616) false).map Grid.toRows)
private def box27658_14_gram75_left : Option (Grid 12) := box27658_14_gram75_leftRows.map Grid.ofRows
private theorem box27658_14_gram75_left_eq : splitChild? row27658Orientation.signs box27658_14_gram75_run0 0 0 1 7 (-109433392908616) false = box27658_14_gram75_left := by decide +kernel

private def box27658_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram75_run0 0 0 1 7 (-109433392908616) true).map Grid.toRows)
private def box27658_14_gram75_right : Option (Grid 12) := box27658_14_gram75_rightRows.map Grid.ofRows
private theorem box27658_14_gram75_right_eq : splitChild? row27658Orientation.signs box27658_14_gram75_run0 0 0 1 7 (-109433392908616) true = box27658_14_gram75_right := by decide +kernel

private def box27658_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram75_left.bind (run row27658Orientation.signs 32 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b19391739740954091406573527350739053a3514051534150414031b290927097409540a175b384b0838273617321735073905376326132547143718271507153414031437032707310))).map Grid.toRows)
private def box27658_14_gram76_run0 : Option (Grid 12) := box27658_14_gram76_run0Rows.map Grid.ofRows
private theorem box27658_14_gram76_run0_eq : (box27658_14_gram75_left.bind (run row27658Orientation.signs 32 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b19391739740954091406573527350739053a3514051534150414031b290927097409540a175b384b0838273617321735073905376326132547143718271507153414031437032707310)) = box27658_14_gram76_run0 := by decide +kernel

private def box27658_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram76_run0.bind (run row27658Orientation.signs 32 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b1939173974095409140))).map Grid.toRows)
private def box27658_14_gram76_run32 : Option (Grid 12) := box27658_14_gram76_run32Rows.map Grid.ofRows
private theorem box27658_14_gram76_run32_eq : (box27658_14_gram76_run0.bind (run row27658Orientation.signs 32 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b1939173974095409140)) = box27658_14_gram76_run32 := by decide +kernel

private def box27658_14_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram76_run32.bind (run row27658Orientation.signs 16 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593))).map Grid.toRows)
private def box27658_14_gram76_run64 : Option (Grid 12) := box27658_14_gram76_run64Rows.map Grid.ofRows
private theorem box27658_14_gram76_run64_eq : (box27658_14_gram76_run32.bind (run row27658Orientation.signs 16 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593)) = box27658_14_gram76_run64 := by decide +kernel

private theorem box27658_14_gram76_run : box27658_14_gram75_left.bind (run row27658Orientation.signs 80 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b19391739740954091406573527350739053a3514051534150414031b290927097409540a175b384b0838273617321735073905376326132547143718271507153414031437032707310) = box27658_14_gram76_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b19391739740954091406573527350739053a3514051534150414031b290927097409540a175b384b0838273617321735073905376326132547143718271507153414031437032707310 box27658_14_gram76_run0_eq (run_from_eq row27658Orientation.signs 32 16 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b1939173974095409140 box27658_14_gram76_run32_eq (box27658_14_gram76_run64_eq))

private def box27658_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram76_run64 0 0 0 7 (87293187909477) false).map Grid.toRows)
private def box27658_14_gram76_left : Option (Grid 12) := box27658_14_gram76_leftRows.map Grid.ofRows
private theorem box27658_14_gram76_left_eq : splitChild? row27658Orientation.signs box27658_14_gram76_run64 0 0 0 7 (87293187909477) false = box27658_14_gram76_left := by decide +kernel

private def box27658_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram76_run64 0 0 0 7 (87293187909477) true).map Grid.toRows)
private def box27658_14_gram76_right : Option (Grid 12) := box27658_14_gram76_rightRows.map Grid.ofRows
private theorem box27658_14_gram76_right_eq : splitChild? row27658Orientation.signs box27658_14_gram76_run64 0 0 0 7 (87293187909477) true = box27658_14_gram76_right := by decide +kernel

private def box27658_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram76_left.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273507392539053a352763253414031b621a3219540213065ba6397b2a5a265a165b384b1936573827352739173617380735073763261324371b621327097407310))).map Grid.toRows)
private def box27658_14_gram77_run0 : Option (Grid 12) := box27658_14_gram77_run0Rows.map Grid.ofRows
private theorem box27658_14_gram77_run0_eq : (box27658_14_gram76_left.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273507392539053a352763253414031b621a3219540213065ba6397b2a5a265a165b384b1936573827352739173617380735073763261324371b621327097407310)) = box27658_14_gram77_run0 := by decide +kernel

private def box27658_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram77_run0.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273))).map Grid.toRows)
private def box27658_14_gram77_run32 : Option (Grid 12) := box27658_14_gram77_run32Rows.map Grid.ofRows
private theorem box27658_14_gram77_run32_eq : (box27658_14_gram77_run0.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273)) = box27658_14_gram77_run32 := by decide +kernel

private def box27658_14_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram77_run32.bind (run row27658Orientation.signs 3 0xb1a2b182a152))).map Grid.toRows)
private def box27658_14_gram77_run64 : Option (Grid 12) := box27658_14_gram77_run64Rows.map Grid.ofRows
private theorem box27658_14_gram77_run64_eq : (box27658_14_gram77_run32.bind (run row27658Orientation.signs 3 0xb1a2b182a152)) = box27658_14_gram77_run64 := by decide +kernel

private theorem box27658_14_gram77_run : box27658_14_gram76_left.bind (run row27658Orientation.signs 67 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273507392539053a352763253414031b621a3219540213065ba6397b2a5a265a165b384b1936573827352739173617380735073763261324371b621327097407310) = box27658_14_gram77_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273507392539053a352763253414031b621a3219540213065ba6397b2a5a265a165b384b1936573827352739173617380735073763261324371b621327097407310 box27658_14_gram77_run0_eq (run_from_eq row27658Orientation.signs 32 3 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273 box27658_14_gram77_run32_eq (box27658_14_gram77_run64_eq))

def box27658_14_gram77 : Tree 12 := .close 67 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a175a265b593b19365739173a763a75376539253a9527632b7409740954065baa3b96397a9b6b6a5a265b593b08365735273507392539053a352763253414031b621a3219540213065ba6397b2a5a265a165b384b1936573827352739173617380735073763261324371b621327097407310
private theorem box27658_14_gram77_checked : box27658_14_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram77_run (by decide +kernel)

private def box27658_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram76_right.bind (run row27658Orientation.signs 11 0x21b8b2a5a265b1846573827352738173763232707310))).map Grid.toRows)
private def box27658_14_gram78_run0 : Option (Grid 12) := box27658_14_gram78_run0Rows.map Grid.ofRows
private theorem box27658_14_gram78_run0_eq : (box27658_14_gram76_right.bind (run row27658Orientation.signs 11 0x21b8b2a5a265b1846573827352738173763232707310)) = box27658_14_gram78_run0 := by decide +kernel

private theorem box27658_14_gram78_run : box27658_14_gram76_right.bind (run row27658Orientation.signs 11 0x21b8b2a5a265b1846573827352738173763232707310) = box27658_14_gram78_run0 :=
  box27658_14_gram78_run0_eq

def box27658_14_gram78 : Tree 12 := .close 11 0x21b8b2a5a265b1846573827352738173763232707310
private theorem box27658_14_gram78_checked : box27658_14_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram78_run (by decide +kernel)

def box27658_14_gram76 : Tree 12 := .split 80 0x65bab296b6a5b62165bab296b6a5b62165bab296b6a5b62165bab296b6a5b593b1939173b6219740954065bab296b6a59053b281b621954065bab6a5b593b193917392539053b6219740954065bab6a59053b281b593b19391739740954091406573527350739053a3514051534150414031b290927097409540a175b384b0838273617321735073905376326132547143718271507153414031437032707310 0 7 (87293187909477) box27658_14_gram77 box27658_14_gram78
private theorem box27658_14_gram76_checked : box27658_14_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram76_run box27658_14_gram76_left_eq box27658_14_gram76_right_eq box27658_14_gram77_checked box27658_14_gram78_checked

private def box27658_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram75_right.bind (run row27658Orientation.signs 14 0xb290927097409540b08350739053534140319540b384547143715071))).map Grid.toRows)
private def box27658_14_gram79_run0 : Option (Grid 12) := box27658_14_gram79_run0Rows.map Grid.ofRows
private theorem box27658_14_gram79_run0_eq : (box27658_14_gram75_right.bind (run row27658Orientation.signs 14 0xb290927097409540b08350739053534140319540b384547143715071)) = box27658_14_gram79_run0 := by decide +kernel

private theorem box27658_14_gram79_run : box27658_14_gram75_right.bind (run row27658Orientation.signs 14 0xb290927097409540b08350739053534140319540b384547143715071) = box27658_14_gram79_run0 :=
  box27658_14_gram79_run0_eq

private def box27658_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram79_run0 0 0 0 7 (87293187909477) false).map Grid.toRows)
private def box27658_14_gram79_left : Option (Grid 12) := box27658_14_gram79_leftRows.map Grid.ofRows
private theorem box27658_14_gram79_left_eq : splitChild? row27658Orientation.signs box27658_14_gram79_run0 0 0 0 7 (87293187909477) false = box27658_14_gram79_left := by decide +kernel

private def box27658_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram79_run0 0 0 0 7 (87293187909477) true).map Grid.toRows)
private def box27658_14_gram79_right : Option (Grid 12) := box27658_14_gram79_rightRows.map Grid.ofRows
private theorem box27658_14_gram79_right_eq : splitChild? row27658Orientation.signs box27658_14_gram79_run0 0 0 0 7 (87293187909477) true = box27658_14_gram79_right := by decide +kernel

private def box27658_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram79_left.bind (run row27658Orientation.signs 14 0xb193917397409540917490539740534140319540b384437150717310))).map Grid.toRows)
private def box27658_14_gram80_run0 : Option (Grid 12) := box27658_14_gram80_run0Rows.map Grid.ofRows
private theorem box27658_14_gram80_run0_eq : (box27658_14_gram79_left.bind (run row27658Orientation.signs 14 0xb193917397409540917490539740534140319540b384437150717310)) = box27658_14_gram80_run0 := by decide +kernel

private theorem box27658_14_gram80_run : box27658_14_gram79_left.bind (run row27658Orientation.signs 14 0xb193917397409540917490539740534140319540b384437150717310) = box27658_14_gram80_run0 :=
  box27658_14_gram80_run0_eq

private def box27658_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram80_run0 0 0 1 7 (-106744891886953) false).map Grid.toRows)
private def box27658_14_gram80_left : Option (Grid 12) := box27658_14_gram80_leftRows.map Grid.ofRows
private theorem box27658_14_gram80_left_eq : splitChild? row27658Orientation.signs box27658_14_gram80_run0 0 0 1 7 (-106744891886953) false = box27658_14_gram80_left := by decide +kernel

private def box27658_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram80_run0 0 0 1 7 (-106744891886953) true).map Grid.toRows)
private def box27658_14_gram80_right : Option (Grid 12) := box27658_14_gram80_rightRows.map Grid.ofRows
private theorem box27658_14_gram80_right_eq : splitChild? row27658Orientation.signs box27658_14_gram80_run0 0 0 1 7 (-106744891886953) true = box27658_14_gram80_right := by decide +kernel

private def box27658_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram80_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b6219740954065bab296b6a59174b593b1939173925390536532b28153414031b62197409540b184b193917390536132b2818471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_14_gram81_run0 : Option (Grid 12) := box27658_14_gram81_run0Rows.map Grid.ofRows
private theorem box27658_14_gram81_run0_eq : (box27658_14_gram80_left.bind (run row27658Orientation.signs 32 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b6219740954065bab296b6a59174b593b1939173925390536532b28153414031b62197409540b184b193917390536132b2818471547143718271527150714071327021707310)) = box27658_14_gram81_run0 := by decide +kernel

private def box27658_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram81_run0.bind (run row27658Orientation.signs 19 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b62197409540))).map Grid.toRows)
private def box27658_14_gram81_run32 : Option (Grid 12) := box27658_14_gram81_run32Rows.map Grid.ofRows
private theorem box27658_14_gram81_run32_eq : (box27658_14_gram81_run0.bind (run row27658Orientation.signs 19 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b62197409540)) = box27658_14_gram81_run32 := by decide +kernel

private theorem box27658_14_gram81_run : box27658_14_gram80_left.bind (run row27658Orientation.signs 51 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b6219740954065bab296b6a59174b593b1939173925390536532b28153414031b62197409540b184b193917390536132b2818471547143718271527150714071327021707310) = box27658_14_gram81_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b6219740954065bab296b6a59174b593b1939173925390536532b28153414031b62197409540b184b193917390536132b2818471547143718271527150714071327021707310 box27658_14_gram81_run0_eq (box27658_14_gram81_run32_eq)

def box27658_14_gram81 : Tree 12 := .close 51 0x9563635265bab5a6b6a563956532b62165bab6a56395b593b19391736152b281b6219740954065bab296b6a59174b593b1939173925390536532b28153414031b62197409540b184b193917390536132b2818471547143718271527150714071327021707310
private theorem box27658_14_gram81_checked : box27658_14_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box27658_14_gram81_run (by decide +kernel)

private def box27658_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram80_right.bind (run row27658Orientation.signs 32 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065bab296b6a5b593b1939173925390536532b2815341b621974095409140b384b184b193917390536132b28184715471437182715271507140713270917021707310))).map Grid.toRows)
private def box27658_14_gram82_run0 : Option (Grid 12) := box27658_14_gram82_run0Rows.map Grid.ofRows
private theorem box27658_14_gram82_run0_eq : (box27658_14_gram80_right.bind (run row27658Orientation.signs 32 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065bab296b6a5b593b1939173925390536532b2815341b621974095409140b384b184b193917390536132b28184715471437182715271507140713270917021707310)) = box27658_14_gram82_run0 := by decide +kernel

private def box27658_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram82_run0.bind (run row27658Orientation.signs 20 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065ba))).map Grid.toRows)
private def box27658_14_gram82_run32 : Option (Grid 12) := box27658_14_gram82_run32Rows.map Grid.ofRows
private theorem box27658_14_gram82_run32_eq : (box27658_14_gram82_run0.bind (run row27658Orientation.signs 20 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065ba)) = box27658_14_gram82_run32 := by decide +kernel

private theorem box27658_14_gram82_run : box27658_14_gram80_right.bind (run row27658Orientation.signs 52 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065bab296b6a5b593b1939173925390536532b2815341b621974095409140b384b184b193917390536132b28184715471437182715271507140713270917021707310) = box27658_14_gram82_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065bab296b6a5b593b1939173925390536532b2815341b621974095409140b384b184b193917390536132b28184715471437182715271507140713270917021707310 box27658_14_gram82_run0_eq (box27658_14_gram82_run32_eq)

def box27658_14_gram82 : Tree 12 := .close 52 0xb2a5a265b5936593956363526532b281954065bab6a56395b593b19391739053b6219740954065bab296b6a5b593b1939173925390536532b2815341b621974095409140b384b184b193917390536132b28184715471437182715271507140713270917021707310
private theorem box27658_14_gram82_checked : box27658_14_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram82_run (by decide +kernel)

def box27658_14_gram80 : Tree 12 := .split 14 0xb193917397409540917490539740534140319540b384437150717310 1 7 (-106744891886953) box27658_14_gram81 box27658_14_gram82
private theorem box27658_14_gram80_checked : box27658_14_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box27658_14_gram80_run box27658_14_gram80_left_eq box27658_14_gram80_right_eq box27658_14_gram81_checked box27658_14_gram82_checked

private def box27658_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram79_right.bind (run row27658Orientation.signs 32 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695b593b193b08365735273917350739253905365326132b28153414031974095402130b384b1938273917361738073507390537632437150714031437032707310))).map Grid.toRows)
private def box27658_14_gram83_run0 : Option (Grid 12) := box27658_14_gram83_run0Rows.map Grid.ofRows
private theorem box27658_14_gram83_run0_eq : (box27658_14_gram79_right.bind (run row27658Orientation.signs 32 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695b593b193b08365735273917350739253905365326132b28153414031974095402130b384b1938273917361738073507390537632437150714031437032707310)) = box27658_14_gram83_run0 := by decide +kernel

private def box27658_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram83_run0.bind (run row27658Orientation.signs 32 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695))).map Grid.toRows)
private def box27658_14_gram83_run32 : Option (Grid 12) := box27658_14_gram83_run32Rows.map Grid.ofRows
private theorem box27658_14_gram83_run32_eq : (box27658_14_gram83_run0.bind (run row27658Orientation.signs 32 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695)) = box27658_14_gram83_run32 := by decide +kernel

private def box27658_14_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram83_run32.bind (run row27658Orientation.signs 21 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a952))).map Grid.toRows)
private def box27658_14_gram83_run64 : Option (Grid 12) := box27658_14_gram83_run64Rows.map Grid.ofRows
private theorem box27658_14_gram83_run64_eq : (box27658_14_gram83_run32.bind (run row27658Orientation.signs 21 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a952)) = box27658_14_gram83_run64 := by decide +kernel

private theorem box27658_14_gram83_run : box27658_14_gram79_right.bind (run row27658Orientation.signs 85 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695b593b193b08365735273917350739253905365326132b28153414031974095402130b384b1938273917361738073507390537632437150714031437032707310) = box27658_14_gram83_run64 :=
  run_from_eq row27658Orientation.signs 32 53 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695b593b193b08365735273917350739253905365326132b28153414031974095402130b384b1938273917361738073507390537632437150714031437032707310 box27658_14_gram83_run0_eq (run_from_eq row27658Orientation.signs 32 21 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695 box27658_14_gram83_run32_eq (box27658_14_gram83_run64_eq))

def box27658_14_gram83 : Tree 12 := .close 85 0xb253b5a2b281b1a7a796a296b7a5b2a5a175a763a263a953a7537653a352763265baa3b9a2966395a9526532b621b79065baa9b6b6a56395a265b5936152b6219740954065bab281b621b296b6a5b593b193917392539053b281b62197409540914065bab296b6a5b695b593b193b08365735273917350739253905365326132b28153414031974095402130b384b1938273917361738073507390537632437150714031437032707310
private theorem box27658_14_gram83_checked : box27658_14_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box27658_14_gram83_run (by decide +kernel)

def box27658_14_gram79 : Tree 12 := .split 14 0xb290927097409540b08350739053534140319540b384547143715071 0 7 (87293187909477) box27658_14_gram80 box27658_14_gram83
private theorem box27658_14_gram79_checked : box27658_14_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram79_run box27658_14_gram79_left_eq box27658_14_gram79_right_eq box27658_14_gram80_checked box27658_14_gram83_checked

def box27658_14_gram75 : Tree 12 := .split 11 0x954040312130b3848073507343715071437032707310 1 7 (-109433392908616) box27658_14_gram76 box27658_14_gram79
theorem box27658_14_gram75_checked : box27658_14_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box27658_14_gram75_run box27658_14_gram75_left_eq box27658_14_gram75_right_eq box27658_14_gram76_checked box27658_14_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
