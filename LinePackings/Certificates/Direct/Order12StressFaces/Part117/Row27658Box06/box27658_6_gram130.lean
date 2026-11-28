module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram129_left.bind (run row27658Orientation.signs 15 0x534140314350954097535341403143509540b08385715471437180715071))).map Grid.toRows)
private def box27658_6_gram130_run0 : Option (Grid 12) := box27658_6_gram130_run0Rows.map Grid.ofRows
private theorem box27658_6_gram130_run0_eq : (box27658_6_gram129_left.bind (run row27658Orientation.signs 15 0x534140314350954097535341403143509540b08385715471437180715071)) = box27658_6_gram130_run0 := by decide +kernel

private theorem box27658_6_gram130_run : box27658_6_gram129_left.bind (run row27658Orientation.signs 15 0x534140314350954097535341403143509540b08385715471437180715071) = box27658_6_gram130_run0 :=
  box27658_6_gram130_run0_eq

private def box27658_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram130_run0 0 0 0 7 (124691156340679) false).map Grid.toRows)
private def box27658_6_gram130_left : Option (Grid 12) := box27658_6_gram130_leftRows.map Grid.ofRows
private theorem box27658_6_gram130_left_eq : splitChild? row27658Orientation.signs box27658_6_gram130_run0 0 0 0 7 (124691156340679) false = box27658_6_gram130_left := by decide +kernel

private def box27658_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram130_run0 0 0 0 7 (124691156340679) true).map Grid.toRows)
private def box27658_6_gram130_right : Option (Grid 12) := box27658_6_gram130_rightRows.map Grid.ofRows
private theorem box27658_6_gram130_right_eq : splitChild? row27658Orientation.signs box27658_6_gram130_run0 0 0 0 7 (124691156340679) true = box27658_6_gram130_right := by decide +kernel

private def box27658_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram130_left.bind (run row27658Orientation.signs 4 0x8672763232707310))).map Grid.toRows)
private def box27658_6_gram131_run0 : Option (Grid 12) := box27658_6_gram131_run0Rows.map Grid.ofRows
private theorem box27658_6_gram131_run0_eq : (box27658_6_gram130_left.bind (run row27658Orientation.signs 4 0x8672763232707310)) = box27658_6_gram131_run0 := by decide +kernel

private theorem box27658_6_gram131_run : box27658_6_gram130_left.bind (run row27658Orientation.signs 4 0x8672763232707310) = box27658_6_gram131_run0 :=
  box27658_6_gram131_run0_eq

private def box27658_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram131_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27658_6_gram131_left : Option (Grid 12) := box27658_6_gram131_leftRows.map Grid.ofRows
private theorem box27658_6_gram131_left_eq : splitChild? row27658Orientation.signs box27658_6_gram131_run0 0 0 1 7 (-84108110911345) false = box27658_6_gram131_left := by decide +kernel

private def box27658_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram131_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27658_6_gram131_right : Option (Grid 12) := box27658_6_gram131_rightRows.map Grid.ofRows
private theorem box27658_6_gram131_right_eq : splitChild? row27658Orientation.signs box27658_6_gram131_run0 0 0 1 7 (-84108110911345) true = box27658_6_gram131_right := by decide +kernel

private def box27658_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram131_left.bind (run row27658Orientation.signs 32 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593905365325031b290954065bab184b084b593b193527392539053534150414031827095409140b384217390539143763284715471437182718071507132707310))).map Grid.toRows)
private def box27658_6_gram132_run0 : Option (Grid 12) := box27658_6_gram132_run0Rows.map Grid.ofRows
private theorem box27658_6_gram132_run0_eq : (box27658_6_gram131_left.bind (run row27658Orientation.signs 32 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593905365325031b290954065bab184b084b593b193527392539053534150414031827095409140b384217390539143763284715471437182718071507132707310)) = box27658_6_gram132_run0 := by decide +kernel

private def box27658_6_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram132_run0.bind (run row27658Orientation.signs 32 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593))).map Grid.toRows)
private def box27658_6_gram132_run32 : Option (Grid 12) := box27658_6_gram132_run32Rows.map Grid.ofRows
private theorem box27658_6_gram132_run32_eq : (box27658_6_gram132_run0.bind (run row27658Orientation.signs 32 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593)) = box27658_6_gram132_run32 := by decide +kernel

private def box27658_6_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram132_run32.bind (run row27658Orientation.signs 16 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270))).map Grid.toRows)
private def box27658_6_gram132_run64 : Option (Grid 12) := box27658_6_gram132_run64Rows.map Grid.ofRows
private theorem box27658_6_gram132_run64_eq : (box27658_6_gram132_run32.bind (run row27658Orientation.signs 16 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270)) = box27658_6_gram132_run64 := by decide +kernel

private theorem box27658_6_gram132_run : box27658_6_gram131_left.bind (run row27658Orientation.signs 80 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593905365325031b290954065bab184b084b593b193527392539053534150414031827095409140b384217390539143763284715471437182718071507132707310) = box27658_6_gram132_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593905365325031b290954065bab184b084b593b193527392539053534150414031827095409140b384217390539143763284715471437182718071507132707310 box27658_6_gram132_run0_eq (run_from_eq row27658Orientation.signs 32 16 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593 box27658_6_gram132_run32_eq (box27658_6_gram132_run64_eq))

def box27658_6_gram132 : Tree 12 := .close 80 0x21baa1b7b287b187a796a296b7a5a175b593a763a753b352a352b790a3909270a95097409540a3b9a9b6a296b6a5b2a5b695b5939053a062a052954065baa9b6a296b6a5b6959053605365baa9b6b6a5b695b59392709740954065bab695b593905365325031b290954065bab184b084b593b193527392539053534150414031827095409140b384217390539143763284715471437182718071507132707310
private theorem box27658_6_gram132_checked : box27658_6_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram131_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram132_run (by decide +kernel)

private def box27658_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram131_right.bind (run row27658Orientation.signs 13 0xb184b1939174974090535341403142509540b384847154714371))).map Grid.toRows)
private def box27658_6_gram133_run0 : Option (Grid 12) := box27658_6_gram133_run0Rows.map Grid.ofRows
private theorem box27658_6_gram133_run0_eq : (box27658_6_gram131_right.bind (run row27658Orientation.signs 13 0xb184b1939174974090535341403142509540b384847154714371)) = box27658_6_gram133_run0 := by decide +kernel

private theorem box27658_6_gram133_run : box27658_6_gram131_right.bind (run row27658Orientation.signs 13 0xb184b1939174974090535341403142509540b384847154714371) = box27658_6_gram133_run0 :=
  box27658_6_gram133_run0_eq

private def box27658_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram133_run0 0 0 0 7 (118878542548751) false).map Grid.toRows)
private def box27658_6_gram133_left : Option (Grid 12) := box27658_6_gram133_leftRows.map Grid.ofRows
private theorem box27658_6_gram133_left_eq : splitChild? row27658Orientation.signs box27658_6_gram133_run0 0 0 0 7 (118878542548751) false = box27658_6_gram133_left := by decide +kernel

private def box27658_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram133_run0 0 0 0 7 (118878542548751) true).map Grid.toRows)
private def box27658_6_gram133_right : Option (Grid 12) := box27658_6_gram133_rightRows.map Grid.ofRows
private theorem box27658_6_gram133_right_eq : splitChild? row27658Orientation.signs box27658_6_gram133_run0 0 0 0 7 (118878542548751) true = box27658_6_gram133_right := by decide +kernel

private def box27658_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram133_left.bind (run row27658Orientation.signs 11 0xb290927021744270b740b5409540b084807340717310))).map Grid.toRows)
private def box27658_6_gram134_run0 : Option (Grid 12) := box27658_6_gram134_run0Rows.map Grid.ofRows
private theorem box27658_6_gram134_run0_eq : (box27658_6_gram133_left.bind (run row27658Orientation.signs 11 0xb290927021744270b740b5409540b084807340717310)) = box27658_6_gram134_run0 := by decide +kernel

private theorem box27658_6_gram134_run : box27658_6_gram133_left.bind (run row27658Orientation.signs 11 0xb290927021744270b740b5409540b084807340717310) = box27658_6_gram134_run0 :=
  box27658_6_gram134_run0_eq

private def box27658_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram134_run0 0 0 1 7 (-81197019873829) false).map Grid.toRows)
private def box27658_6_gram134_left : Option (Grid 12) := box27658_6_gram134_leftRows.map Grid.ofRows
private theorem box27658_6_gram134_left_eq : splitChild? row27658Orientation.signs box27658_6_gram134_run0 0 0 1 7 (-81197019873829) false = box27658_6_gram134_left := by decide +kernel

private def box27658_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram134_run0 0 0 1 7 (-81197019873829) true).map Grid.toRows)
private def box27658_6_gram134_right : Option (Grid 12) := box27658_6_gram134_rightRows.map Grid.ofRows
private theorem box27658_6_gram134_right_eq : splitChild? row27658Orientation.signs box27658_6_gram134_run0 0 0 1 7 (-81197019873829) true = box27658_6_gram134_right := by decide +kernel

private def box27658_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram134_left.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065ba2174b593b6739053b781534142709540b384b184905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_6_gram135_run0 : Option (Grid 12) := box27658_6_gram135_run0Rows.map Grid.ofRows
private theorem box27658_6_gram135_run0_eq : (box27658_6_gram134_left.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065ba2174b593b6739053b781534142709540b384b184905376328471547143715071407132707310)) = box27658_6_gram135_run0 := by decide +kernel

private theorem box27658_6_gram135_run : box27658_6_gram134_left.bind (run row27658Orientation.signs 28 0x9653956263525271927021709740954065ba2174b593b6739053b781534142709540b384b184905376328471547143715071407132707310) = box27658_6_gram135_run0 :=
  box27658_6_gram135_run0_eq

def box27658_6_gram135 : Tree 12 := .close 28 0x9653956263525271927021709740954065ba2174b593b6739053b781534142709540b384b184905376328471547143715071407132707310
private theorem box27658_6_gram135_checked : box27658_6_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram134_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram135_run (by decide +kernel)

private def box27658_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram134_right.bind (run row27658Orientation.signs 30 0xb2a5a265b284b5936532847182715341b321954065bab2965074b6738173925390537632b781b2815471437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_6_gram136_run0 : Option (Grid 12) := box27658_6_gram136_run0Rows.map Grid.ofRows
private theorem box27658_6_gram136_run0_eq : (box27658_6_gram134_right.bind (run row27658Orientation.signs 30 0xb2a5a265b284b5936532847182715341b321954065bab2965074b6738173925390537632b781b2815471437182715271427150714071327021707310)) = box27658_6_gram136_run0 := by decide +kernel

private theorem box27658_6_gram136_run : box27658_6_gram134_right.bind (run row27658Orientation.signs 30 0xb2a5a265b284b5936532847182715341b321954065bab2965074b6738173925390537632b781b2815471437182715271427150714071327021707310) = box27658_6_gram136_run0 :=
  box27658_6_gram136_run0_eq

def box27658_6_gram136 : Tree 12 := .close 30 0xb2a5a265b284b5936532847182715341b321954065bab2965074b6738173925390537632b781b2815471437182715271427150714071327021707310
private theorem box27658_6_gram136_checked : box27658_6_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram136_run (by decide +kernel)

def box27658_6_gram134 : Tree 12 := .split 11 0xb290927021744270b740b5409540b084807340717310 1 7 (-81197019873829) box27658_6_gram135 box27658_6_gram136
private theorem box27658_6_gram134_checked : box27658_6_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram134_run box27658_6_gram134_left_eq box27658_6_gram134_right_eq box27658_6_gram135_checked box27658_6_gram136_checked

private def box27658_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram133_right.bind (run row27658Orientation.signs 32 0x65bab5a6b684b6838671647186b964b961b9b6a5917498709840974065bab695b59390536532954065bab695b5935273905365326132534140319540b3845273617390537632437180715071327021707310))).map Grid.toRows)
private def box27658_6_gram137_run0 : Option (Grid 12) := box27658_6_gram137_run0Rows.map Grid.ofRows
private theorem box27658_6_gram137_run0_eq : (box27658_6_gram133_right.bind (run row27658Orientation.signs 32 0x65bab5a6b684b6838671647186b964b961b9b6a5917498709840974065bab695b59390536532954065bab695b5935273905365326132534140319540b3845273617390537632437180715071327021707310)) = box27658_6_gram137_run0 := by decide +kernel

private def box27658_6_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram137_run0.bind (run row27658Orientation.signs 9 0x65bab5a6b684b6838671647186b964b961b9))).map Grid.toRows)
private def box27658_6_gram137_run32 : Option (Grid 12) := box27658_6_gram137_run32Rows.map Grid.ofRows
private theorem box27658_6_gram137_run32_eq : (box27658_6_gram137_run0.bind (run row27658Orientation.signs 9 0x65bab5a6b684b6838671647186b964b961b9)) = box27658_6_gram137_run32 := by decide +kernel

private theorem box27658_6_gram137_run : box27658_6_gram133_right.bind (run row27658Orientation.signs 41 0x65bab5a6b684b6838671647186b964b961b9b6a5917498709840974065bab695b59390536532954065bab695b5935273905365326132534140319540b3845273617390537632437180715071327021707310) = box27658_6_gram137_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x65bab5a6b684b6838671647186b964b961b9b6a5917498709840974065bab695b59390536532954065bab695b5935273905365326132534140319540b3845273617390537632437180715071327021707310 box27658_6_gram137_run0_eq (box27658_6_gram137_run32_eq)

def box27658_6_gram137 : Tree 12 := .close 41 0x65bab5a6b684b6838671647186b964b961b9b6a5917498709840974065bab695b59390536532954065bab695b5935273905365326132534140319540b3845273617390537632437180715071327021707310
private theorem box27658_6_gram137_checked : box27658_6_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram137_run (by decide +kernel)

def box27658_6_gram133 : Tree 12 := .split 13 0xb184b1939174974090535341403142509540b384847154714371 0 7 (118878542548751) box27658_6_gram134 box27658_6_gram137
private theorem box27658_6_gram133_checked : box27658_6_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram131_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram133_run box27658_6_gram133_left_eq box27658_6_gram133_right_eq box27658_6_gram134_checked box27658_6_gram137_checked

def box27658_6_gram131 : Tree 12 := .split 4 0x8672763232707310 1 7 (-84108110911345) box27658_6_gram132 box27658_6_gram133
private theorem box27658_6_gram131_checked : box27658_6_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram131_run box27658_6_gram131_left_eq box27658_6_gram131_right_eq box27658_6_gram132_checked box27658_6_gram133_checked

private def box27658_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram130_right.bind (run row27658Orientation.signs 32 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174985390536532b5909840b74097409540b084b283b083657352739053863286715341403182709540b38461739053867276324371827180715071327021707310))).map Grid.toRows)
private def box27658_6_gram138_run0 : Option (Grid 12) := box27658_6_gram138_run0Rows.map Grid.ofRows
private theorem box27658_6_gram138_run0_eq : (box27658_6_gram130_right.bind (run row27658Orientation.signs 32 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174985390536532b5909840b74097409540b084b283b083657352739053863286715341403182709540b38461739053867276324371827180715071327021707310)) = box27658_6_gram138_run0 := by decide +kernel

private def box27658_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram138_run0.bind (run row27658Orientation.signs 29 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174))).map Grid.toRows)
private def box27658_6_gram138_run32 : Option (Grid 12) := box27658_6_gram138_run32Rows.map Grid.ofRows
private theorem box27658_6_gram138_run32_eq : (box27658_6_gram138_run0.bind (run row27658Orientation.signs 29 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174)) = box27658_6_gram138_run32 := by decide +kernel

private theorem box27658_6_gram138_run : box27658_6_gram130_right.bind (run row27658Orientation.signs 61 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174985390536532b5909840b74097409540b084b283b083657352739053863286715341403182709540b38461739053867276324371827180715071327021707310) = box27658_6_gram138_run32 :=
  run_from_eq row27658Orientation.signs 32 29 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174985390536532b5909840b74097409540b084b283b083657352739053863286715341403182709540b38461739053867276324371827180715071327021707310 box27658_6_gram138_run0_eq (box27658_6_gram138_run32_eq)

def box27658_6_gram138 : Tree 12 := .close 61 0x865385b2b5a2b5625362b6526352b53282b1b28165ba86b9b5a6b176b6a5b2a5a265b193b6839853b59098409540914065ba86b9b6a5b6959174985390536532b5909840b74097409540b084b283b083657352739053863286715341403182709540b38461739053867276324371827180715071327021707310
private theorem box27658_6_gram138_checked : box27658_6_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram130_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram138_run (by decide +kernel)

def box27658_6_gram130 : Tree 12 := .split 15 0x534140314350954097535341403143509540b08385715471437180715071 0 7 (124691156340679) box27658_6_gram131 box27658_6_gram138
theorem box27658_6_gram130_checked : box27658_6_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram129_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram130_run box27658_6_gram130_left_eq box27658_6_gram130_right_eq box27658_6_gram131_checked box27658_6_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
