module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

/-! # Gram checks for row 27758 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_0_gram36_run : box27758_0_gram18_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram18_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram18_right

private def box27758_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram18_right 0 0 4 6 (-64902393225976) false).map Grid.toRows)
private def box27758_0_gram36_left : Option (Grid 12) := box27758_0_gram36_leftRows.map Grid.ofRows
private theorem box27758_0_gram36_left_eq : splitChild? row27758Orientation.signs box27758_0_gram18_right 0 0 4 6 (-64902393225976) false = box27758_0_gram36_left := by decide +kernel

private def box27758_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram18_right 0 0 4 6 (-64902393225976) true).map Grid.toRows)
private def box27758_0_gram36_right : Option (Grid 12) := box27758_0_gram36_rightRows.map Grid.ofRows
private theorem box27758_0_gram36_right_eq : splitChild? row27758Orientation.signs box27758_0_gram18_right 0 0 4 6 (-64902393225976) true = box27758_0_gram36_right := by decide +kernel

private theorem box27758_0_gram37_run : box27758_0_gram36_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram36_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram36_left

private def box27758_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram36_left 0 0 1 9 (164228110272561) false).map Grid.toRows)
private def box27758_0_gram37_left : Option (Grid 12) := box27758_0_gram37_leftRows.map Grid.ofRows
private theorem box27758_0_gram37_left_eq : splitChild? row27758Orientation.signs box27758_0_gram36_left 0 0 1 9 (164228110272561) false = box27758_0_gram37_left := by decide +kernel

private def box27758_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram36_left 0 0 1 9 (164228110272561) true).map Grid.toRows)
private def box27758_0_gram37_right : Option (Grid 12) := box27758_0_gram37_rightRows.map Grid.ofRows
private theorem box27758_0_gram37_right_eq : splitChild? row27758Orientation.signs box27758_0_gram36_left 0 0 1 9 (164228110272561) true = box27758_0_gram37_right := by decide +kernel

private def box27758_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram37_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_0_gram38_run0 : Option (Grid 12) := box27758_0_gram38_run0Rows.map Grid.ofRows
private theorem box27758_0_gram38_run0_eq : (box27758_0_gram37_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_0_gram38_run0 := by decide +kernel

private theorem box27758_0_gram38_run : box27758_0_gram37_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_0_gram38_run0 :=
  box27758_0_gram38_run0_eq

private def box27758_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_run0 0 0 4 6 (-88111547529221) false).map Grid.toRows)
private def box27758_0_gram38_left : Option (Grid 12) := box27758_0_gram38_leftRows.map Grid.ofRows
private theorem box27758_0_gram38_left_eq : splitChild? row27758Orientation.signs box27758_0_gram38_run0 0 0 4 6 (-88111547529221) false = box27758_0_gram38_left := by decide +kernel

private def box27758_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_run0 0 0 4 6 (-88111547529221) true).map Grid.toRows)
private def box27758_0_gram38_right : Option (Grid 12) := box27758_0_gram38_rightRows.map Grid.ofRows
private theorem box27758_0_gram38_right_eq : splitChild? row27758Orientation.signs box27758_0_gram38_run0 0 0 4 6 (-88111547529221) true = box27758_0_gram38_right := by decide +kernel

private theorem box27758_0_gram39_run : box27758_0_gram38_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram38_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram38_left

private def box27758_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_left 0 0 1 9 (144263505886119) false).map Grid.toRows)
private def box27758_0_gram39_left : Option (Grid 12) := box27758_0_gram39_leftRows.map Grid.ofRows
private theorem box27758_0_gram39_left_eq : splitChild? row27758Orientation.signs box27758_0_gram38_left 0 0 1 9 (144263505886119) false = box27758_0_gram39_left := by decide +kernel

private def box27758_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_left 0 0 1 9 (144263505886119) true).map Grid.toRows)
private def box27758_0_gram39_right : Option (Grid 12) := box27758_0_gram39_rightRows.map Grid.ofRows
private theorem box27758_0_gram39_right_eq : splitChild? row27758Orientation.signs box27758_0_gram38_left 0 0 1 9 (144263505886119) true = box27758_0_gram39_right := by decide +kernel

private def box27758_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram39_left.bind (run row27758Orientation.signs 32 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a1657194657497648764826175417621218071949764826175907620829685418490927021606094976470627081534180314031762121607620609480434381708187414031659461948193864343918091509195419031))).map Grid.toRows)
private def box27758_0_gram40_run0 : Option (Grid 12) := box27758_0_gram40_run0Rows.map Grid.ofRows
private theorem box27758_0_gram40_run0_eq : (box27758_0_gram39_left.bind (run row27758Orientation.signs 32 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a1657194657497648764826175417621218071949764826175907620829685418490927021606094976470627081534180314031762121607620609480434381708187414031659461948193864343918091509195419031)) = box27758_0_gram40_run0 := by decide +kernel

private def box27758_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram40_run0.bind (run row27758Orientation.signs 31 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a16571946574976487648261754176212180719497648261))).map Grid.toRows)
private def box27758_0_gram40_run32 : Option (Grid 12) := box27758_0_gram40_run32Rows.map Grid.ofRows
private theorem box27758_0_gram40_run32_eq : (box27758_0_gram40_run0.bind (run row27758Orientation.signs 31 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a16571946574976487648261754176212180719497648261)) = box27758_0_gram40_run32 := by decide +kernel

private theorem box27758_0_gram40_run : box27758_0_gram39_left.bind (run row27758Orientation.signs 63 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a1657194657497648764826175417621218071949764826175907620829685418490927021606094976470627081534180314031762121607620609480434381708187414031659461948193864343918091509195419031) = box27758_0_gram40_run32 :=
  run_from_eq row27758Orientation.signs 32 31 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a1657194657497648764826175417621218071949764826175907620829685418490927021606094976470627081534180314031762121607620609480434381708187414031659461948193864343918091509195419031 box27758_0_gram40_run0_eq (box27758_0_gram40_run32_eq)

def box27758_0_gram40 : Tree 12 := .close 63 0x85bab5325261a82121803250b287a16565745274879142818271a26182618741754176212180a1657194657497648764826175417621218071949764826175907620829685418490927021606094976470627081534180314031762121607620609480434381708187414031659461948193864343918091509195419031
private theorem box27758_0_gram40_checked : box27758_0_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram40_run (by decide +kernel)

private def box27758_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram39_right.bind (run row27758Orientation.signs 32 0x85418490813085ba80b7a895b08550848764b0547054b593b0837062508185415341504176218490b980216085bab398a8956094b984b584758440818761854176218490b480216076206094b083b07270814081874180318490619481938043439195419031))).map Grid.toRows)
private def box27758_0_gram41_run0 : Option (Grid 12) := box27758_0_gram41_run0Rows.map Grid.ofRows
private theorem box27758_0_gram41_run0_eq : (box27758_0_gram39_right.bind (run row27758Orientation.signs 32 0x85418490813085ba80b7a895b08550848764b0547054b593b0837062508185415341504176218490b980216085bab398a8956094b984b584758440818761854176218490b480216076206094b083b07270814081874180318490619481938043439195419031)) = box27758_0_gram41_run0 := by decide +kernel

private def box27758_0_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram41_run0.bind (run row27758Orientation.signs 19 0x85418490813085ba80b7a895b08550848764b0547054b593b083706250818541534150417621))).map Grid.toRows)
private def box27758_0_gram41_run32 : Option (Grid 12) := box27758_0_gram41_run32Rows.map Grid.ofRows
private theorem box27758_0_gram41_run32_eq : (box27758_0_gram41_run0.bind (run row27758Orientation.signs 19 0x85418490813085ba80b7a895b08550848764b0547054b593b083706250818541534150417621)) = box27758_0_gram41_run32 := by decide +kernel

private theorem box27758_0_gram41_run : box27758_0_gram39_right.bind (run row27758Orientation.signs 51 0x85418490813085ba80b7a895b08550848764b0547054b593b0837062508185415341504176218490b980216085bab398a8956094b984b584758440818761854176218490b480216076206094b083b07270814081874180318490619481938043439195419031) = box27758_0_gram41_run32 :=
  run_from_eq row27758Orientation.signs 32 19 0x85418490813085ba80b7a895b08550848764b0547054b593b0837062508185415341504176218490b980216085bab398a8956094b984b584758440818761854176218490b480216076206094b083b07270814081874180318490619481938043439195419031 box27758_0_gram41_run0_eq (box27758_0_gram41_run32_eq)

def box27758_0_gram41 : Tree 12 := .close 51 0x85418490813085ba80b7a895b08550848764b0547054b593b0837062508185415341504176218490b980216085bab398a8956094b984b584758440818761854176218490b480216076206094b083b07270814081874180318490619481938043439195419031
private theorem box27758_0_gram41_checked : box27758_0_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram41_run (by decide +kernel)

def box27758_0_gram39 : Tree 12 := .split 0 0x0 1 9 (144263505886119) box27758_0_gram40 box27758_0_gram41
private theorem box27758_0_gram39_checked : box27758_0_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram39_run box27758_0_gram39_left_eq box27758_0_gram39_right_eq box27758_0_gram40_checked box27758_0_gram41_checked

private theorem box27758_0_gram42_run : box27758_0_gram38_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram38_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram38_right

private def box27758_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_right 0 0 1 9 (144263505886119) false).map Grid.toRows)
private def box27758_0_gram42_left : Option (Grid 12) := box27758_0_gram42_leftRows.map Grid.ofRows
private theorem box27758_0_gram42_left_eq : splitChild? row27758Orientation.signs box27758_0_gram38_right 0 0 1 9 (144263505886119) false = box27758_0_gram42_left := by decide +kernel

private def box27758_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram38_right 0 0 1 9 (144263505886119) true).map Grid.toRows)
private def box27758_0_gram42_right : Option (Grid 12) := box27758_0_gram42_rightRows.map Grid.ofRows
private theorem box27758_0_gram42_right_eq : splitChild? row27758Orientation.signs box27758_0_gram38_right 0 0 1 9 (144263505886119) true = box27758_0_gram42_right := by decide +kernel

private def box27758_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram42_left.bind (run row27758Orientation.signs 17 0x76207062849070815341803140316094804343818741403161948193439195419031))).map Grid.toRows)
private def box27758_0_gram43_run0 : Option (Grid 12) := box27758_0_gram43_run0Rows.map Grid.ofRows
private theorem box27758_0_gram43_run0_eq : (box27758_0_gram42_left.bind (run row27758Orientation.signs 17 0x76207062849070815341803140316094804343818741403161948193439195419031)) = box27758_0_gram43_run0 := by decide +kernel

private theorem box27758_0_gram43_run : box27758_0_gram42_left.bind (run row27758Orientation.signs 17 0x76207062849070815341803140316094804343818741403161948193439195419031) = box27758_0_gram43_run0 :=
  box27758_0_gram43_run0_eq

private def box27758_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram43_run0 0 0 4 6 (-76506970377599) false).map Grid.toRows)
private def box27758_0_gram43_left : Option (Grid 12) := box27758_0_gram43_leftRows.map Grid.ofRows
private theorem box27758_0_gram43_left_eq : splitChild? row27758Orientation.signs box27758_0_gram43_run0 0 0 4 6 (-76506970377599) false = box27758_0_gram43_left := by decide +kernel

private def box27758_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram43_run0 0 0 4 6 (-76506970377599) true).map Grid.toRows)
private def box27758_0_gram43_right : Option (Grid 12) := box27758_0_gram43_rightRows.map Grid.ofRows
private theorem box27758_0_gram43_right_eq : splitChild? row27758Orientation.signs box27758_0_gram43_run0 0 0 4 6 (-76506970377599) true = box27758_0_gram43_right := by decide +kernel

private def box27758_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram43_left.bind (run row27758Orientation.signs 22 0xa162a281827187412180a1657194657497648764826176212160829686947594719461946094976492644260))).map Grid.toRows)
private def box27758_0_gram44_run0 : Option (Grid 12) := box27758_0_gram44_run0Rows.map Grid.ofRows
private theorem box27758_0_gram44_run0_eq : (box27758_0_gram43_left.bind (run row27758Orientation.signs 22 0xa162a281827187412180a1657194657497648764826176212160829686947594719461946094976492644260)) = box27758_0_gram44_run0 := by decide +kernel

private theorem box27758_0_gram44_run : box27758_0_gram43_left.bind (run row27758Orientation.signs 22 0xa162a281827187412180a1657194657497648764826176212160829686947594719461946094976492644260) = box27758_0_gram44_run0 :=
  box27758_0_gram44_run0_eq

def box27758_0_gram44 : Tree 12 := .close 22 0xa162a281827187412180a1657194657497648764826176212160829686947594719461946094976492644260
private theorem box27758_0_gram44_checked : box27758_0_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram44_run (by decide +kernel)

private def box27758_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram43_right.bind (run row27758Orientation.signs 19 0x41a5a162a281827182612180a165659382616541216082966394619460946184926486414260))).map Grid.toRows)
private def box27758_0_gram45_run0 : Option (Grid 12) := box27758_0_gram45_run0Rows.map Grid.ofRows
private theorem box27758_0_gram45_run0_eq : (box27758_0_gram43_right.bind (run row27758Orientation.signs 19 0x41a5a162a281827182612180a165659382616541216082966394619460946184926486414260)) = box27758_0_gram45_run0 := by decide +kernel

private theorem box27758_0_gram45_run : box27758_0_gram43_right.bind (run row27758Orientation.signs 19 0x41a5a162a281827182612180a165659382616541216082966394619460946184926486414260) = box27758_0_gram45_run0 :=
  box27758_0_gram45_run0_eq

def box27758_0_gram45 : Tree 12 := .close 19 0x41a5a162a281827182612180a165659382616541216082966394619460946184926486414260
private theorem box27758_0_gram45_checked : box27758_0_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram45_run (by decide +kernel)

def box27758_0_gram43 : Tree 12 := .split 17 0x76207062849070815341803140316094804343818741403161948193439195419031 4 6 (-76506970377599) box27758_0_gram44 box27758_0_gram45
private theorem box27758_0_gram43_checked : box27758_0_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram43_run box27758_0_gram43_left_eq box27758_0_gram43_right_eq box27758_0_gram44_checked box27758_0_gram45_checked

private def box27758_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram42_right.bind (run row27758Orientation.signs 29 0x61a5a18282a1a2818271a261826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031))).map Grid.toRows)
private def box27758_0_gram46_run0 : Option (Grid 12) := box27758_0_gram46_run0Rows.map Grid.ofRows
private theorem box27758_0_gram46_run0_eq : (box27758_0_gram42_right.bind (run row27758Orientation.signs 29 0x61a5a18282a1a2818271a261826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031)) = box27758_0_gram46_run0 := by decide +kernel

private theorem box27758_0_gram46_run : box27758_0_gram42_right.bind (run row27758Orientation.signs 29 0x61a5a18282a1a2818271a261826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031) = box27758_0_gram46_run0 :=
  box27758_0_gram46_run0_eq

def box27758_0_gram46 : Tree 12 := .close 29 0x61a5a18282a1a2818271a261826121608230a1656094618460846593654343814081874186415341803184906394619481938043439195419031
private theorem box27758_0_gram46_checked : box27758_0_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram46_run (by decide +kernel)

def box27758_0_gram42 : Tree 12 := .split 0 0x0 1 9 (144263505886119) box27758_0_gram43 box27758_0_gram46
private theorem box27758_0_gram42_checked : box27758_0_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram42_run box27758_0_gram42_left_eq box27758_0_gram42_right_eq box27758_0_gram43_checked box27758_0_gram46_checked

def box27758_0_gram38 : Tree 12 := .split 4 0x4031438181934391 4 6 (-88111547529221) box27758_0_gram39 box27758_0_gram42
private theorem box27758_0_gram38_checked : box27758_0_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram38_run box27758_0_gram38_left_eq box27758_0_gram38_right_eq box27758_0_gram39_checked box27758_0_gram42_checked

private def box27758_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram37_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b398b984b480b07243814081704184908230b0834081803184906194819380938043439195419031))).map Grid.toRows)
private def box27758_0_gram47_run0 : Option (Grid 12) := box27758_0_gram47_run0Rows.map Grid.ofRows
private theorem box27758_0_gram47_run0_eq : (box27758_0_gram37_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b398b984b480b07243814081704184908230b0834081803184906194819380938043439195419031)) = box27758_0_gram47_run0 := by decide +kernel

private theorem box27758_0_gram47_run : box27758_0_gram37_right.bind (run row27758Orientation.signs 24 0xb398b984b480b083b398b984b480b07243814081704184908230b0834081803184906194819380938043439195419031) = box27758_0_gram47_run0 :=
  box27758_0_gram47_run0_eq

private def box27758_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram47_run0 0 0 4 6 (-88111547529221) false).map Grid.toRows)
private def box27758_0_gram47_left : Option (Grid 12) := box27758_0_gram47_leftRows.map Grid.ofRows
private theorem box27758_0_gram47_left_eq : splitChild? row27758Orientation.signs box27758_0_gram47_run0 0 0 4 6 (-88111547529221) false = box27758_0_gram47_left := by decide +kernel

private def box27758_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram47_run0 0 0 4 6 (-88111547529221) true).map Grid.toRows)
private def box27758_0_gram47_right : Option (Grid 12) := box27758_0_gram47_rightRows.map Grid.ofRows
private theorem box27758_0_gram47_right_eq : splitChild? row27758Orientation.signs box27758_0_gram47_run0 0 0 4 6 (-88111547529221) true = box27758_0_gram47_right := by decide +kernel

private def box27758_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram47_left.bind (run row27758Orientation.signs 5 0x53418640439661946094))).map Grid.toRows)
private def box27758_0_gram48_run0 : Option (Grid 12) := box27758_0_gram48_run0Rows.map Grid.ofRows
private theorem box27758_0_gram48_run0_eq : (box27758_0_gram47_left.bind (run row27758Orientation.signs 5 0x53418640439661946094)) = box27758_0_gram48_run0 := by decide +kernel

private theorem box27758_0_gram48_run : box27758_0_gram47_left.bind (run row27758Orientation.signs 5 0x53418640439661946094) = box27758_0_gram48_run0 :=
  box27758_0_gram48_run0_eq

private def box27758_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram48_run0 0 0 1 9 (184192714659003) false).map Grid.toRows)
private def box27758_0_gram48_left : Option (Grid 12) := box27758_0_gram48_leftRows.map Grid.ofRows
private theorem box27758_0_gram48_left_eq : splitChild? row27758Orientation.signs box27758_0_gram48_run0 0 0 1 9 (184192714659003) false = box27758_0_gram48_left := by decide +kernel

private def box27758_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram48_run0 0 0 1 9 (184192714659003) true).map Grid.toRows)
private def box27758_0_gram48_right : Option (Grid 12) := box27758_0_gram48_rightRows.map Grid.ofRows
private theorem box27758_0_gram48_right_eq : splitChild? row27758Orientation.signs box27758_0_gram48_run0 0 0 1 9 (184192714659003) true = box27758_0_gram48_right := by decide +kernel

private def box27758_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram48_left.bind (run row27758Orientation.signs 32 0x71b8b1a6b186b6a5a165b1846184b6748764b593659365434381534176218490b980b480864021303210b39863946094b9846184b083b07243817081408132618741864180318490b4802160609461848193809395419031))).map Grid.toRows)
private def box27758_0_gram49_run0 : Option (Grid 12) := box27758_0_gram49_run0Rows.map Grid.ofRows
private theorem box27758_0_gram49_run0_eq : (box27758_0_gram48_left.bind (run row27758Orientation.signs 32 0x71b8b1a6b186b6a5a165b1846184b6748764b593659365434381534176218490b980b480864021303210b39863946094b9846184b083b07243817081408132618741864180318490b4802160609461848193809395419031)) = box27758_0_gram49_run0 := by decide +kernel

private def box27758_0_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram49_run0.bind (run row27758Orientation.signs 12 0x71b8b1a6b186b6a5a165b1846184b6748764b59365936543))).map Grid.toRows)
private def box27758_0_gram49_run32 : Option (Grid 12) := box27758_0_gram49_run32Rows.map Grid.ofRows
private theorem box27758_0_gram49_run32_eq : (box27758_0_gram49_run0.bind (run row27758Orientation.signs 12 0x71b8b1a6b186b6a5a165b1846184b6748764b59365936543)) = box27758_0_gram49_run32 := by decide +kernel

private theorem box27758_0_gram49_run : box27758_0_gram48_left.bind (run row27758Orientation.signs 44 0x71b8b1a6b186b6a5a165b1846184b6748764b593659365434381534176218490b980b480864021303210b39863946094b9846184b083b07243817081408132618741864180318490b4802160609461848193809395419031) = box27758_0_gram49_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x71b8b1a6b186b6a5a165b1846184b6748764b593659365434381534176218490b980b480864021303210b39863946094b9846184b083b07243817081408132618741864180318490b4802160609461848193809395419031 box27758_0_gram49_run0_eq (box27758_0_gram49_run32_eq)

def box27758_0_gram49 : Tree 12 := .close 44 0x71b8b1a6b186b6a5a165b1846184b6748764b593659365434381534176218490b980b480864021303210b39863946094b9846184b083b07243817081408132618741864180318490b4802160609461848193809395419031
private theorem box27758_0_gram49_checked : box27758_0_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram49_run (by decide +kernel)

private def box27758_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram48_right.bind (run row27758Orientation.signs 22 0x109661a5a18282a1a281a261826121608640a165659461946094618460846593819380938643439195419031))).map Grid.toRows)
private def box27758_0_gram50_run0 : Option (Grid 12) := box27758_0_gram50_run0Rows.map Grid.ofRows
private theorem box27758_0_gram50_run0_eq : (box27758_0_gram48_right.bind (run row27758Orientation.signs 22 0x109661a5a18282a1a281a261826121608640a165659461946094618460846593819380938643439195419031)) = box27758_0_gram50_run0 := by decide +kernel

private theorem box27758_0_gram50_run : box27758_0_gram48_right.bind (run row27758Orientation.signs 22 0x109661a5a18282a1a281a261826121608640a165659461946094618460846593819380938643439195419031) = box27758_0_gram50_run0 :=
  box27758_0_gram50_run0_eq

def box27758_0_gram50 : Tree 12 := .close 22 0x109661a5a18282a1a281a261826121608640a165659461946094618460846593819380938643439195419031
private theorem box27758_0_gram50_checked : box27758_0_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram50_run (by decide +kernel)

def box27758_0_gram48 : Tree 12 := .split 5 0x53418640439661946094 1 9 (184192714659003) box27758_0_gram49 box27758_0_gram50
private theorem box27758_0_gram48_checked : box27758_0_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram48_run box27758_0_gram48_left_eq box27758_0_gram48_right_eq box27758_0_gram49_checked box27758_0_gram50_checked

private def box27758_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram47_right.bind (run row27758Orientation.signs 20 0x806286a182a1a861a261a8212180a165659382616541534121608640439663946194609461846084))).map Grid.toRows)
private def box27758_0_gram51_run0 : Option (Grid 12) := box27758_0_gram51_run0Rows.map Grid.ofRows
private theorem box27758_0_gram51_run0_eq : (box27758_0_gram47_right.bind (run row27758Orientation.signs 20 0x806286a182a1a861a261a8212180a165659382616541534121608640439663946194609461846084)) = box27758_0_gram51_run0 := by decide +kernel

private theorem box27758_0_gram51_run : box27758_0_gram47_right.bind (run row27758Orientation.signs 20 0x806286a182a1a861a261a8212180a165659382616541534121608640439663946194609461846084) = box27758_0_gram51_run0 :=
  box27758_0_gram51_run0_eq

def box27758_0_gram51 : Tree 12 := .close 20 0x806286a182a1a861a261a8212180a165659382616541534121608640439663946194609461846084
private theorem box27758_0_gram51_checked : box27758_0_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram51_run (by decide +kernel)

def box27758_0_gram47 : Tree 12 := .split 24 0xb398b984b480b083b398b984b480b07243814081704184908230b0834081803184906194819380938043439195419031 4 6 (-88111547529221) box27758_0_gram48 box27758_0_gram51
private theorem box27758_0_gram47_checked : box27758_0_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram47_run box27758_0_gram47_left_eq box27758_0_gram47_right_eq box27758_0_gram48_checked box27758_0_gram51_checked

def box27758_0_gram37 : Tree 12 := .split 0 0x0 1 9 (164228110272561) box27758_0_gram38 box27758_0_gram47
private theorem box27758_0_gram37_checked : box27758_0_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram37_run box27758_0_gram37_left_eq box27758_0_gram37_right_eq box27758_0_gram38_checked box27758_0_gram47_checked

private def box27758_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram36_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_0_gram52_run0 : Option (Grid 12) := box27758_0_gram52_run0Rows.map Grid.ofRows
private theorem box27758_0_gram52_run0_eq : (box27758_0_gram36_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_0_gram52_run0 := by decide +kernel

private theorem box27758_0_gram52_run : box27758_0_gram36_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_0_gram52_run0 :=
  box27758_0_gram52_run0_eq

private def box27758_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram52_run0 0 0 1 9 (163025506709001) false).map Grid.toRows)
private def box27758_0_gram52_left : Option (Grid 12) := box27758_0_gram52_leftRows.map Grid.ofRows
private theorem box27758_0_gram52_left_eq : splitChild? row27758Orientation.signs box27758_0_gram52_run0 0 0 1 9 (163025506709001) false = box27758_0_gram52_left := by decide +kernel

private def box27758_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram52_run0 0 0 1 9 (163025506709001) true).map Grid.toRows)
private def box27758_0_gram52_right : Option (Grid 12) := box27758_0_gram52_rightRows.map Grid.ofRows
private theorem box27758_0_gram52_right_eq : splitChild? row27758Orientation.signs box27758_0_gram52_run0 0 0 1 9 (163025506709001) true = box27758_0_gram52_right := by decide +kernel

private def box27758_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram52_left.bind (run row27758Orientation.signs 2 0x81934391))).map Grid.toRows)
private def box27758_0_gram53_run0 : Option (Grid 12) := box27758_0_gram53_run0Rows.map Grid.ofRows
private theorem box27758_0_gram53_run0_eq : (box27758_0_gram52_left.bind (run row27758Orientation.signs 2 0x81934391)) = box27758_0_gram53_run0 := by decide +kernel

private theorem box27758_0_gram53_run : box27758_0_gram52_left.bind (run row27758Orientation.signs 2 0x81934391) = box27758_0_gram53_run0 :=
  box27758_0_gram53_run0_eq

private def box27758_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram53_run0 0 0 4 6 (-41693238922731) false).map Grid.toRows)
private def box27758_0_gram53_left : Option (Grid 12) := box27758_0_gram53_leftRows.map Grid.ofRows
private theorem box27758_0_gram53_left_eq : splitChild? row27758Orientation.signs box27758_0_gram53_run0 0 0 4 6 (-41693238922731) false = box27758_0_gram53_left := by decide +kernel

private def box27758_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram53_run0 0 0 4 6 (-41693238922731) true).map Grid.toRows)
private def box27758_0_gram53_right : Option (Grid 12) := box27758_0_gram53_rightRows.map Grid.ofRows
private theorem box27758_0_gram53_right_eq : splitChild? row27758Orientation.signs box27758_0_gram53_run0 0 0 4 6 (-41693238922731) true = box27758_0_gram53_right := by decide +kernel

private def box27758_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram53_left.bind (run row27758Orientation.signs 15 0xa061a1656094618465938493a06286416541534160314396639461846194))).map Grid.toRows)
private def box27758_0_gram54_run0 : Option (Grid 12) := box27758_0_gram54_run0Rows.map Grid.ofRows
private theorem box27758_0_gram54_run0_eq : (box27758_0_gram53_left.bind (run row27758Orientation.signs 15 0xa061a1656094618465938493a06286416541534160314396639461846194)) = box27758_0_gram54_run0 := by decide +kernel

private theorem box27758_0_gram54_run : box27758_0_gram53_left.bind (run row27758Orientation.signs 15 0xa061a1656094618465938493a06286416541534160314396639461846194) = box27758_0_gram54_run0 :=
  box27758_0_gram54_run0_eq

private def box27758_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram54_run0 0 0 1 9 (143662204104339) false).map Grid.toRows)
private def box27758_0_gram54_left : Option (Grid 12) := box27758_0_gram54_leftRows.map Grid.ofRows
private theorem box27758_0_gram54_left_eq : splitChild? row27758Orientation.signs box27758_0_gram54_run0 0 0 1 9 (143662204104339) false = box27758_0_gram54_left := by decide +kernel

private def box27758_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram54_run0 0 0 1 9 (143662204104339) true).map Grid.toRows)
private def box27758_0_gram54_right : Option (Grid 12) := box27758_0_gram54_rightRows.map Grid.ofRows
private theorem box27758_0_gram54_right_eq : splitChild? row27758Orientation.signs box27758_0_gram54_run0 0 0 1 9 (143662204104339) true = box27758_0_gram54_right := by decide +kernel

private def box27758_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram54_left.bind (run row27758Orientation.signs 15 0x539885a6a89686938593659365435341a950439663944391509195419031))).map Grid.toRows)
private def box27758_0_gram55_run0 : Option (Grid 12) := box27758_0_gram55_run0Rows.map Grid.ofRows
private theorem box27758_0_gram55_run0_eq : (box27758_0_gram54_left.bind (run row27758Orientation.signs 15 0x539885a6a89686938593659365435341a950439663944391509195419031)) = box27758_0_gram55_run0 := by decide +kernel

private theorem box27758_0_gram55_run : box27758_0_gram54_left.bind (run row27758Orientation.signs 15 0x539885a6a89686938593659365435341a950439663944391509195419031) = box27758_0_gram55_run0 :=
  box27758_0_gram55_run0_eq

def box27758_0_gram55 : Tree 12 := .close 15 0x539885a6a89686938593659365435341a950439663944391509195419031
private theorem box27758_0_gram55_checked : box27758_0_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram55_run (by decide +kernel)

private def box27758_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram54_right.bind (run row27758Orientation.signs 7 0x1096618484938193914386914391))).map Grid.toRows)
private def box27758_0_gram56_run0 : Option (Grid 12) := box27758_0_gram56_run0Rows.map Grid.ofRows
private theorem box27758_0_gram56_run0_eq : (box27758_0_gram54_right.bind (run row27758Orientation.signs 7 0x1096618484938193914386914391)) = box27758_0_gram56_run0 := by decide +kernel

private theorem box27758_0_gram56_run : box27758_0_gram54_right.bind (run row27758Orientation.signs 7 0x1096618484938193914386914391) = box27758_0_gram56_run0 :=
  box27758_0_gram56_run0_eq

def box27758_0_gram56 : Tree 12 := .close 7 0x1096618484938193914386914391
private theorem box27758_0_gram56_checked : box27758_0_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram56_run (by decide +kernel)

def box27758_0_gram54 : Tree 12 := .split 15 0xa061a1656094618465938493a06286416541534160314396639461846194 1 9 (143662204104339) box27758_0_gram55 box27758_0_gram56
private theorem box27758_0_gram54_checked : box27758_0_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram54_run box27758_0_gram54_left_eq box27758_0_gram54_right_eq box27758_0_gram55_checked box27758_0_gram56_checked

private def box27758_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram53_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_0_gram57_run0 : Option (Grid 12) := box27758_0_gram57_run0Rows.map Grid.ofRows
private theorem box27758_0_gram57_run0_eq : (box27758_0_gram53_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_0_gram57_run0 := by decide +kernel

private theorem box27758_0_gram57_run : box27758_0_gram53_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_0_gram57_run0 :=
  box27758_0_gram57_run0_eq

def box27758_0_gram57 : Tree 12 := .close 2 0x94314396
private theorem box27758_0_gram57_checked : box27758_0_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram57_run (by decide +kernel)

def box27758_0_gram53 : Tree 12 := .split 2 0x81934391 4 6 (-41693238922731) box27758_0_gram54 box27758_0_gram57
private theorem box27758_0_gram53_checked : box27758_0_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram53_run box27758_0_gram53_left_eq box27758_0_gram53_right_eq box27758_0_gram54_checked box27758_0_gram57_checked

private def box27758_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram52_right.bind (run row27758Orientation.signs 2 0x91434391))).map Grid.toRows)
private def box27758_0_gram58_run0 : Option (Grid 12) := box27758_0_gram58_run0Rows.map Grid.ofRows
private theorem box27758_0_gram58_run0_eq : (box27758_0_gram52_right.bind (run row27758Orientation.signs 2 0x91434391)) = box27758_0_gram58_run0 := by decide +kernel

private theorem box27758_0_gram58_run : box27758_0_gram52_right.bind (run row27758Orientation.signs 2 0x91434391) = box27758_0_gram58_run0 :=
  box27758_0_gram58_run0_eq

def box27758_0_gram58 : Tree 12 := .close 2 0x91434391
private theorem box27758_0_gram58_checked : box27758_0_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram58_run (by decide +kernel)

def box27758_0_gram52 : Tree 12 := .split 1 0x4396 1 9 (163025506709001) box27758_0_gram53 box27758_0_gram58
private theorem box27758_0_gram52_checked : box27758_0_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram52_run box27758_0_gram52_left_eq box27758_0_gram52_right_eq box27758_0_gram53_checked box27758_0_gram58_checked

def box27758_0_gram36 : Tree 12 := .split 0 0x0 4 6 (-64902393225976) box27758_0_gram37 box27758_0_gram52
theorem box27758_0_gram36_checked : box27758_0_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram36_run box27758_0_gram36_left_eq box27758_0_gram36_right_eq box27758_0_gram37_checked box27758_0_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
