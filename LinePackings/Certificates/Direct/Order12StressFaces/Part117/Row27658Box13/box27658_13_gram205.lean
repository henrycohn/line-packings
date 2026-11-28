module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram181_right.bind (run row27658Orientation.signs 7 0xb084617386727632807132707310))).map Grid.toRows)
private def box27658_13_gram205_run0 : Option (Grid 12) := box27658_13_gram205_run0Rows.map Grid.ofRows
private theorem box27658_13_gram205_run0_eq : (box27658_13_gram181_right.bind (run row27658Orientation.signs 7 0xb084617386727632807132707310)) = box27658_13_gram205_run0 := by decide +kernel

private theorem box27658_13_gram205_run : box27658_13_gram181_right.bind (run row27658Orientation.signs 7 0xb084617386727632807132707310) = box27658_13_gram205_run0 :=
  box27658_13_gram205_run0_eq

private def box27658_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram205_run0 0 0 1 7 (-79641873762880) false).map Grid.toRows)
private def box27658_13_gram205_left : Option (Grid 12) := box27658_13_gram205_leftRows.map Grid.ofRows
private theorem box27658_13_gram205_left_eq : splitChild? row27658Orientation.signs box27658_13_gram205_run0 0 0 1 7 (-79641873762880) false = box27658_13_gram205_left := by decide +kernel

private def box27658_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram205_run0 0 0 1 7 (-79641873762880) true).map Grid.toRows)
private def box27658_13_gram205_right : Option (Grid 12) := box27658_13_gram205_rightRows.map Grid.ofRows
private theorem box27658_13_gram205_right_eq : splitChild? row27658Orientation.signs box27658_13_gram205_run0 0 0 1 7 (-79641873762880) true = box27658_13_gram205_right := by decide +kernel

private def box27658_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram205_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_13_gram206_run0 : Option (Grid 12) := box27658_13_gram206_run0Rows.map Grid.ofRows
private theorem box27658_13_gram206_run0_eq : (box27658_13_gram205_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_13_gram206_run0 := by decide +kernel

private theorem box27658_13_gram206_run : box27658_13_gram205_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_13_gram206_run0 :=
  box27658_13_gram206_run0_eq

def box27658_13_gram206 : Tree 12 := .close 1 0x7210
private theorem box27658_13_gram206_checked : box27658_13_gram206.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram205_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram206_run (by decide +kernel)

private def box27658_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram205_right.bind (run row27658Orientation.signs 18 0x65bab695b59095409053b74095408530b08390536532534140319540b384547143715071))).map Grid.toRows)
private def box27658_13_gram207_run0 : Option (Grid 12) := box27658_13_gram207_run0Rows.map Grid.ofRows
private theorem box27658_13_gram207_run0_eq : (box27658_13_gram205_right.bind (run row27658Orientation.signs 18 0x65bab695b59095409053b74095408530b08390536532534140319540b384547143715071)) = box27658_13_gram207_run0 := by decide +kernel

private theorem box27658_13_gram207_run : box27658_13_gram205_right.bind (run row27658Orientation.signs 18 0x65bab695b59095409053b74095408530b08390536532534140319540b384547143715071) = box27658_13_gram207_run0 :=
  box27658_13_gram207_run0_eq

private def box27658_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram207_run0 0 0 0 7 (129471910847531) false).map Grid.toRows)
private def box27658_13_gram207_left : Option (Grid 12) := box27658_13_gram207_leftRows.map Grid.ofRows
private theorem box27658_13_gram207_left_eq : splitChild? row27658Orientation.signs box27658_13_gram207_run0 0 0 0 7 (129471910847531) false = box27658_13_gram207_left := by decide +kernel

private def box27658_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram207_run0 0 0 0 7 (129471910847531) true).map Grid.toRows)
private def box27658_13_gram207_right : Option (Grid 12) := box27658_13_gram207_rightRows.map Grid.ofRows
private theorem box27658_13_gram207_right_eq : splitChild? row27658Orientation.signs box27658_13_gram207_run0 0 0 0 7 (129471910847531) true = box27658_13_gram207_right := by decide +kernel

private def box27658_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram207_left.bind (run row27658Orientation.signs 19 0xb1939540914065bab695b59352739053653253414031b3849174527376324371327097407310))).map Grid.toRows)
private def box27658_13_gram208_run0 : Option (Grid 12) := box27658_13_gram208_run0Rows.map Grid.ofRows
private theorem box27658_13_gram208_run0_eq : (box27658_13_gram207_left.bind (run row27658Orientation.signs 19 0xb1939540914065bab695b59352739053653253414031b3849174527376324371327097407310)) = box27658_13_gram208_run0 := by decide +kernel

private theorem box27658_13_gram208_run : box27658_13_gram207_left.bind (run row27658Orientation.signs 19 0xb1939540914065bab695b59352739053653253414031b3849174527376324371327097407310) = box27658_13_gram208_run0 :=
  box27658_13_gram208_run0_eq

private def box27658_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram208_run0 0 0 1 7 (-75544055821360) false).map Grid.toRows)
private def box27658_13_gram208_left : Option (Grid 12) := box27658_13_gram208_leftRows.map Grid.ofRows
private theorem box27658_13_gram208_left_eq : splitChild? row27658Orientation.signs box27658_13_gram208_run0 0 0 1 7 (-75544055821360) false = box27658_13_gram208_left := by decide +kernel

private def box27658_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram208_run0 0 0 1 7 (-75544055821360) true).map Grid.toRows)
private def box27658_13_gram208_right : Option (Grid 12) := box27658_13_gram208_rightRows.map Grid.ofRows
private theorem box27658_13_gram208_right_eq : splitChild? row27658Orientation.signs box27658_13_gram208_run0 0 0 1 7 (-75544055821360) true = box27658_13_gram208_right := by decide +kernel

private def box27658_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram208_left.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b69586756175b593b19385736573534186218270954065ba86b9b5a6b6a5b695b384b59398736573817321739853763285715471537143715071407132707310))).map Grid.toRows)
private def box27658_13_gram209_run0 : Option (Grid 12) := box27658_13_gram209_run0Rows.map Grid.ofRows
private theorem box27658_13_gram209_run0_eq : (box27658_13_gram208_left.bind (run row27658Orientation.signs 32 0xb186b17686b5b6a5b69586756175b593b19385736573534186218270954065ba86b9b5a6b6a5b695b384b59398736573817321739853763285715471537143715071407132707310)) = box27658_13_gram209_run0 := by decide +kernel

private def box27658_13_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram209_run0.bind (run row27658Orientation.signs 4 0xb186b17686b5b6a5))).map Grid.toRows)
private def box27658_13_gram209_run32 : Option (Grid 12) := box27658_13_gram209_run32Rows.map Grid.ofRows
private theorem box27658_13_gram209_run32_eq : (box27658_13_gram209_run0.bind (run row27658Orientation.signs 4 0xb186b17686b5b6a5)) = box27658_13_gram209_run32 := by decide +kernel

private theorem box27658_13_gram209_run : box27658_13_gram208_left.bind (run row27658Orientation.signs 36 0xb186b17686b5b6a5b69586756175b593b19385736573534186218270954065ba86b9b5a6b6a5b695b384b59398736573817321739853763285715471537143715071407132707310) = box27658_13_gram209_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0xb186b17686b5b6a5b69586756175b593b19385736573534186218270954065ba86b9b5a6b6a5b695b384b59398736573817321739853763285715471537143715071407132707310 box27658_13_gram209_run0_eq (box27658_13_gram209_run32_eq)

def box27658_13_gram209 : Tree 12 := .close 36 0xb186b17686b5b6a5b69586756175b593b19385736573534186218270954065ba86b9b5a6b6a5b695b384b59398736573817321739853763285715471537143715071407132707310
private theorem box27658_13_gram209_checked : box27658_13_gram209.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram209_run (by decide +kernel)

private def box27658_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram208_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174b593b19398539053653297409540914065bab6959174b593b0835273925390536532b7815341403197409540b384b18490536132857184715471437150712170))).map Grid.toRows)
private def box27658_13_gram210_run0 : Option (Grid 12) := box27658_13_gram210_run0Rows.map Grid.ofRows
private theorem box27658_13_gram210_run0_eq : (box27658_13_gram208_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174b593b19398539053653297409540914065bab6959174b593b0835273925390536532b7815341403197409540b384b18490536132857184715471437150712170)) = box27658_13_gram210_run0 := by decide +kernel

private def box27658_13_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram210_run0.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174))).map Grid.toRows)
private def box27658_13_gram210_run32 : Option (Grid 12) := box27658_13_gram210_run32Rows.map Grid.ofRows
private theorem box27658_13_gram210_run32_eq : (box27658_13_gram210_run0.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174)) = box27658_13_gram210_run32 := by decide +kernel

private def box27658_13_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram210_run32.bind (run row27658Orientation.signs 9 0xb186b1768176b6a5617586b4b593b193b683))).map Grid.toRows)
private def box27658_13_gram210_run64 : Option (Grid 12) := box27658_13_gram210_run64Rows.map Grid.ofRows
private theorem box27658_13_gram210_run64_eq : (box27658_13_gram210_run32.bind (run row27658Orientation.signs 9 0xb186b1768176b6a5617586b4b593b193b683)) = box27658_13_gram210_run64 := by decide +kernel

private theorem box27658_13_gram210_run : box27658_13_gram208_right.bind (run row27658Orientation.signs 73 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174b593b19398539053653297409540914065bab6959174b593b0835273925390536532b7815341403197409540b384b18490536132857184715471437150712170) = box27658_13_gram210_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174b593b19398539053653297409540914065bab6959174b593b0835273925390536532b7815341403197409540b384b18490536132857184715471437150712170 box27658_13_gram210_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174 box27658_13_gram210_run32_eq (box27658_13_gram210_run64_eq))

def box27658_13_gram210 : Tree 12 := .close 73 0xb186b1768176b6a5617586b4b593b193b6837653b35276326532613286b1b67186716471645165ba86b9b5a6b296b6a5639561759265b67165ba6175b593b193b671b590b490954065bab695987561759174b593b19398539053653297409540914065bab6959174b593b0835273925390536532b7815341403197409540b384b18490536132857184715471437150712170
private theorem box27658_13_gram210_checked : box27658_13_gram210.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram210_run (by decide +kernel)

def box27658_13_gram208 : Tree 12 := .split 19 0xb1939540914065bab695b59352739053653253414031b3849174527376324371327097407310 1 7 (-75544055821360) box27658_13_gram209 box27658_13_gram210
private theorem box27658_13_gram208_checked : box27658_13_gram208.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram208_run box27658_13_gram208_left_eq box27658_13_gram208_right_eq box27658_13_gram209_checked box27658_13_gram210_checked

private def box27658_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram207_right.bind (run row27658Orientation.signs 32 0xba65b693b593b683657395638652b352635253418270954065ba63b9b5a6b296b6a5b684b384b59386738573657384735273925390536472863276325371437182718071507140714231862182703270217071307310))).map Grid.toRows)
private def box27658_13_gram211_run0 : Option (Grid 12) := box27658_13_gram211_run0Rows.map Grid.ofRows
private theorem box27658_13_gram211_run0_eq : (box27658_13_gram207_right.bind (run row27658Orientation.signs 32 0xba65b693b593b683657395638652b352635253418270954065ba63b9b5a6b296b6a5b684b384b59386738573657384735273925390536472863276325371437182718071507140714231862182703270217071307310)) = box27658_13_gram211_run0 := by decide +kernel

private def box27658_13_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram211_run0.bind (run row27658Orientation.signs 11 0xba65b693b593b683657395638652b352635253418270))).map Grid.toRows)
private def box27658_13_gram211_run32 : Option (Grid 12) := box27658_13_gram211_run32Rows.map Grid.ofRows
private theorem box27658_13_gram211_run32_eq : (box27658_13_gram211_run0.bind (run row27658Orientation.signs 11 0xba65b693b593b683657395638652b352635253418270)) = box27658_13_gram211_run32 := by decide +kernel

private theorem box27658_13_gram211_run : box27658_13_gram207_right.bind (run row27658Orientation.signs 43 0xba65b693b593b683657395638652b352635253418270954065ba63b9b5a6b296b6a5b684b384b59386738573657384735273925390536472863276325371437182718071507140714231862182703270217071307310) = box27658_13_gram211_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0xba65b693b593b683657395638652b352635253418270954065ba63b9b5a6b296b6a5b684b384b59386738573657384735273925390536472863276325371437182718071507140714231862182703270217071307310 box27658_13_gram211_run0_eq (box27658_13_gram211_run32_eq)

def box27658_13_gram211 : Tree 12 := .close 43 0xba65b693b593b683657395638652b352635253418270954065ba63b9b5a6b296b6a5b684b384b59386738573657384735273925390536472863276325371437182718071507140714231862182703270217071307310
private theorem box27658_13_gram211_checked : box27658_13_gram211.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram207_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram211_run (by decide +kernel)

def box27658_13_gram207 : Tree 12 := .split 18 0x65bab695b59095409053b74095408530b08390536532534140319540b384547143715071 0 7 (129471910847531) box27658_13_gram208 box27658_13_gram211
private theorem box27658_13_gram207_checked : box27658_13_gram207.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram205_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram207_run box27658_13_gram207_left_eq box27658_13_gram207_right_eq box27658_13_gram208_checked box27658_13_gram211_checked

def box27658_13_gram205 : Tree 12 := .split 7 0xb084617386727632807132707310 1 7 (-79641873762880) box27658_13_gram206 box27658_13_gram207
theorem box27658_13_gram205_checked : box27658_13_gram205.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram181_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram205_run box27658_13_gram205_left_eq box27658_13_gram205_right_eq box27658_13_gram206_checked box27658_13_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
