module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram457_right.bind (run row27686Orientation.signs 32 0xa27352732173a653635263203210437575a352732173605273a1a471537150312130321075a352a371a350a3a2735273a173217373a1a37153719541a931a03192302130321075a371a3a1732173a07354a173a1a37121303210))).map Grid.toRows)
private def box27686_15_gram475_run0 : Option (Grid 12) := box27686_15_gram475_run0Rows.map Grid.ofRows
private theorem box27686_15_gram475_run0_eq : (box27686_15_gram457_right.bind (run row27686Orientation.signs 32 0xa27352732173a653635263203210437575a352732173605273a1a471537150312130321075a352a371a350a3a2735273a173217373a1a37153719541a931a03192302130321075a371a3a1732173a07354a173a1a37121303210)) = box27686_15_gram475_run0 := by decide +kernel

private def box27686_15_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram475_run0.bind (run row27686Orientation.signs 13 0xa27352732173a653635263203210437575a352732173605273a1))).map Grid.toRows)
private def box27686_15_gram475_run32 : Option (Grid 12) := box27686_15_gram475_run32Rows.map Grid.ofRows
private theorem box27686_15_gram475_run32_eq : (box27686_15_gram475_run0.bind (run row27686Orientation.signs 13 0xa27352732173a653635263203210437575a352732173605273a1)) = box27686_15_gram475_run32 := by decide +kernel

private theorem box27686_15_gram475_run : box27686_15_gram457_right.bind (run row27686Orientation.signs 45 0xa27352732173a653635263203210437575a352732173605273a1a471537150312130321075a352a371a350a3a2735273a173217373a1a37153719541a931a03192302130321075a371a3a1732173a07354a173a1a37121303210) = box27686_15_gram475_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa27352732173a653635263203210437575a352732173605273a1a471537150312130321075a352a371a350a3a2735273a173217373a1a37153719541a931a03192302130321075a371a3a1732173a07354a173a1a37121303210 box27686_15_gram475_run0_eq (box27686_15_gram475_run32_eq)

private def box27686_15_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram475_run32 0 0 3 7 (-4588548483817) false).map Grid.toRows)
private def box27686_15_gram475_left : Option (Grid 12) := box27686_15_gram475_leftRows.map Grid.ofRows
private theorem box27686_15_gram475_left_eq : splitChild? row27686Orientation.signs box27686_15_gram475_run32 0 0 3 7 (-4588548483817) false = box27686_15_gram475_left := by decide +kernel

private def box27686_15_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram475_run32 0 0 3 7 (-4588548483817) true).map Grid.toRows)
private def box27686_15_gram475_right : Option (Grid 12) := box27686_15_gram475_rightRows.map Grid.ofRows
private theorem box27686_15_gram475_right_eq : splitChild? row27686Orientation.signs box27686_15_gram475_run32 0 0 3 7 (-4588548483817) true = box27686_15_gram475_right := by decide +kernel

private def box27686_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram475_left.bind (run row27686Orientation.signs 32 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a953954391436072703273a1a4715471a3715371437142714231a03176216021a9402130321061a575a371a3a1732173a073a65376a263527632a3715371703121303210))).map Grid.toRows)
private def box27686_15_gram476_run0 : Option (Grid 12) := box27686_15_gram476_run0Rows.map Grid.ofRows
private theorem box27686_15_gram476_run0_eq : (box27686_15_gram475_left.bind (run row27686Orientation.signs 32 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a953954391436072703273a1a4715471a3715371437142714231a03176216021a9402130321061a575a371a3a1732173a073a65376a263527632a3715371703121303210)) = box27686_15_gram476_run0 := by decide +kernel

private def box27686_15_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram476_run0.bind (run row27686Orientation.signs 32 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a9539543))).map Grid.toRows)
private def box27686_15_gram476_run32 : Option (Grid 12) := box27686_15_gram476_run32Rows.map Grid.ofRows
private theorem box27686_15_gram476_run32_eq : (box27686_15_gram476_run0.bind (run row27686Orientation.signs 32 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a9539543)) = box27686_15_gram476_run32 := by decide +kernel

private def box27686_15_gram476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram476_run32.bind (run row27686Orientation.signs 5 0x6094605490a350a36493))).map Grid.toRows)
private def box27686_15_gram476_run64 : Option (Grid 12) := box27686_15_gram476_run64Rows.map Grid.ofRows
private theorem box27686_15_gram476_run64_eq : (box27686_15_gram476_run32.bind (run row27686Orientation.signs 5 0x6094605490a350a36493)) = box27686_15_gram476_run64 := by decide +kernel

private theorem box27686_15_gram476_run : box27686_15_gram475_left.bind (run row27686Orientation.signs 69 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a953954391436072703273a1a4715471a3715371437142714231a03176216021a9402130321061a575a371a3a1732173a073a65376a263527632a3715371703121303210) = box27686_15_gram476_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a953954391436072703273a1a4715471a3715371437142714231a03176216021a9402130321061a575a371a3a1732173a073a65376a263527632a3715371703121303210 box27686_15_gram476_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a9539543 box27686_15_gram476_run32_eq (box27686_15_gram476_run64_eq))

def box27686_15_gram476 : Tree 12 := .close 69 0x6094605490a350a36493a073a9536492637260729562763264715471a031703150314031762192a06450a94021309610321064a56375617575a392a352a390a3a27321735073a953954391436072703273a1a4715471a3715371437142714231a03176216021a9402130321061a575a371a3a1732173a073a65376a263527632a3715371703121303210
private theorem box27686_15_gram476_checked : box27686_15_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram475_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram476_run (by decide +kernel)

private def box27686_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram475_right.bind (run row27686Orientation.signs 18 0x2130321061a5217376a24031a6212130321043a761a5a67587a3a273a173217321303210))).map Grid.toRows)
private def box27686_15_gram477_run0 : Option (Grid 12) := box27686_15_gram477_run0Rows.map Grid.ofRows
private theorem box27686_15_gram477_run0_eq : (box27686_15_gram475_right.bind (run row27686Orientation.signs 18 0x2130321061a5217376a24031a6212130321043a761a5a67587a3a273a173217321303210)) = box27686_15_gram477_run0 := by decide +kernel

private theorem box27686_15_gram477_run : box27686_15_gram475_right.bind (run row27686Orientation.signs 18 0x2130321061a5217376a24031a6212130321043a761a5a67587a3a273a173217321303210) = box27686_15_gram477_run0 :=
  box27686_15_gram477_run0_eq

private def box27686_15_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram477_run0 0 0 1 7 (-52819498334435) false).map Grid.toRows)
private def box27686_15_gram477_left : Option (Grid 12) := box27686_15_gram477_leftRows.map Grid.ofRows
private theorem box27686_15_gram477_left_eq : splitChild? row27686Orientation.signs box27686_15_gram477_run0 0 0 1 7 (-52819498334435) false = box27686_15_gram477_left := by decide +kernel

private def box27686_15_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram477_run0 0 0 1 7 (-52819498334435) true).map Grid.toRows)
private def box27686_15_gram477_right : Option (Grid 12) := box27686_15_gram477_rightRows.map Grid.ofRows
private theorem box27686_15_gram477_right_eq : splitChild? row27686Orientation.signs box27686_15_gram477_run0 0 0 1 7 (-52819498334435) true = box27686_15_gram477_right := by decide +kernel

private def box27686_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram477_left.bind (run row27686Orientation.signs 29 0x90a3a940961090a3a94060528273527391436072a47154715371a0315031403143a7617587a375a3a273a173a073a471a3715371437170317621))).map Grid.toRows)
private def box27686_15_gram478_run0 : Option (Grid 12) := box27686_15_gram478_run0Rows.map Grid.ofRows
private theorem box27686_15_gram478_run0_eq : (box27686_15_gram477_left.bind (run row27686Orientation.signs 29 0x90a3a940961090a3a94060528273527391436072a47154715371a0315031403143a7617587a375a3a273a173a073a471a3715371437170317621)) = box27686_15_gram478_run0 := by decide +kernel

private theorem box27686_15_gram478_run : box27686_15_gram477_left.bind (run row27686Orientation.signs 29 0x90a3a940961090a3a94060528273527391436072a47154715371a0315031403143a7617587a375a3a273a173a073a471a3715371437170317621) = box27686_15_gram478_run0 :=
  box27686_15_gram478_run0_eq

private def box27686_15_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram478_run0 0 0 1 10 (157189678518044) false).map Grid.toRows)
private def box27686_15_gram478_left : Option (Grid 12) := box27686_15_gram478_leftRows.map Grid.ofRows
private theorem box27686_15_gram478_left_eq : splitChild? row27686Orientation.signs box27686_15_gram478_run0 0 0 1 10 (157189678518044) false = box27686_15_gram478_left := by decide +kernel

private def box27686_15_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram478_run0 0 0 1 10 (157189678518044) true).map Grid.toRows)
private def box27686_15_gram478_right : Option (Grid 12) := box27686_15_gram478_rightRows.map Grid.ofRows
private theorem box27686_15_gram478_right_eq : splitChild? row27686Orientation.signs box27686_15_gram478_run0 0 0 1 10 (157189678518044) true = box27686_15_gram478_right := by decide +kernel

private def box27686_15_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram478_left.bind (run row27686Orientation.signs 32 0x7641649096b898b661a5609490a3a693649296526471a9409840954086b998b692a390a39562763284716451423140318621632192a0a9409840961084a743a761a580a350a3807387a182a1a471a031a621))).map Grid.toRows)
private def box27686_15_gram479_run0 : Option (Grid 12) := box27686_15_gram479_run0Rows.map Grid.ofRows
private theorem box27686_15_gram479_run0_eq : (box27686_15_gram478_left.bind (run row27686Orientation.signs 32 0x7641649096b898b661a5609490a3a693649296526471a9409840954086b998b692a390a39562763284716451423140318621632192a0a9409840961084a743a761a580a350a3807387a182a1a471a031a621)) = box27686_15_gram479_run0 := by decide +kernel

private def box27686_15_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram479_run0.bind (run row27686Orientation.signs 9 0x7641649096b898b661a5609490a3a6936492))).map Grid.toRows)
private def box27686_15_gram479_run32 : Option (Grid 12) := box27686_15_gram479_run32Rows.map Grid.ofRows
private theorem box27686_15_gram479_run32_eq : (box27686_15_gram479_run0.bind (run row27686Orientation.signs 9 0x7641649096b898b661a5609490a3a6936492)) = box27686_15_gram479_run32 := by decide +kernel

private theorem box27686_15_gram479_run : box27686_15_gram478_left.bind (run row27686Orientation.signs 41 0x7641649096b898b661a5609490a3a693649296526471a9409840954086b998b692a390a39562763284716451423140318621632192a0a9409840961084a743a761a580a350a3807387a182a1a471a031a621) = box27686_15_gram479_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x7641649096b898b661a5609490a3a693649296526471a9409840954086b998b692a390a39562763284716451423140318621632192a0a9409840961084a743a761a580a350a3807387a182a1a471a031a621 box27686_15_gram479_run0_eq (box27686_15_gram479_run32_eq)

def box27686_15_gram479 : Tree 12 := .close 41 0x7641649096b898b661a5609490a3a693649296526471a9409840954086b998b692a390a39562763284716451423140318621632192a0a9409840961084a743a761a580a350a3807387a182a1a471a031a621
private theorem box27686_15_gram479_checked : box27686_15_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram479_run (by decide +kernel)

private def box27686_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram478_right.bind (run row27686Orientation.signs 18 0x7653763273a15371321063b9b375b79497a375a371a321a3b783a173217387a173a1a371))).map Grid.toRows)
private def box27686_15_gram480_run0 : Option (Grid 12) := box27686_15_gram480_run0Rows.map Grid.ofRows
private theorem box27686_15_gram480_run0_eq : (box27686_15_gram478_right.bind (run row27686Orientation.signs 18 0x7653763273a15371321063b9b375b79497a375a371a321a3b783a173217387a173a1a371)) = box27686_15_gram480_run0 := by decide +kernel

private theorem box27686_15_gram480_run : box27686_15_gram478_right.bind (run row27686Orientation.signs 18 0x7653763273a15371321063b9b375b79497a375a371a321a3b783a173217387a173a1a371) = box27686_15_gram480_run0 :=
  box27686_15_gram480_run0_eq

def box27686_15_gram480 : Tree 12 := .close 18 0x7653763273a15371321063b9b375b79497a375a371a321a3b783a173217387a173a1a371
private theorem box27686_15_gram480_checked : box27686_15_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram480_run (by decide +kernel)

def box27686_15_gram478 : Tree 12 := .split 29 0x90a3a940961090a3a94060528273527391436072a47154715371a0315031403143a7617587a375a3a273a173a073a471a3715371437170317621 1 10 (157189678518044) box27686_15_gram479 box27686_15_gram480
private theorem box27686_15_gram478_checked : box27686_15_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram477_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram478_run box27686_15_gram478_left_eq box27686_15_gram478_right_eq box27686_15_gram479_checked box27686_15_gram480_checked

private def box27686_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram477_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a62176217321a94021309610321063b881a7b37563756175b79487a375a371a3b783a1732173a07391436072763287a18671a471a371637153714371973170317621))).map Grid.toRows)
private def box27686_15_gram481_run0 : Option (Grid 12) := box27686_15_gram481_run0Rows.map Grid.ofRows
private theorem box27686_15_gram481_run0_eq : (box27686_15_gram477_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a62176217321a94021309610321063b881a7b37563756175b79487a375a371a3b783a1732173a07391436072763287a18671a471a371637153714371973170317621)) = box27686_15_gram481_run0 := by decide +kernel

private def box27686_15_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram481_run0.bind (run row27686Orientation.signs 17 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a621))).map Grid.toRows)
private def box27686_15_gram481_run32 : Option (Grid 12) := box27686_15_gram481_run32Rows.map Grid.ofRows
private theorem box27686_15_gram481_run32_eq : (box27686_15_gram481_run0.bind (run row27686Orientation.signs 17 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a621)) = box27686_15_gram481_run32 := by decide +kernel

private theorem box27686_15_gram481_run : box27686_15_gram477_right.bind (run row27686Orientation.signs 49 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a62176217321a94021309610321063b881a7b37563756175b79487a375a371a3b783a1732173a07391436072763287a18671a471a371637153714371973170317621) = box27686_15_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a62176217321a94021309610321063b881a7b37563756175b79487a375a371a3b783a1732173a07391436072763287a18671a471a371637153714371973170317621 box27686_15_gram481_run0_eq (box27686_15_gram481_run32_eq)

def box27686_15_gram481 : Tree 12 := .close 49 0x81b6b1766175b79497a375a3b193b783a963b1627632713287a18671a3715371a62176217321a94021309610321063b881a7b37563756175b79487a375a371a3b783a1732173a07391436072763287a18671a471a371637153714371973170317621
private theorem box27686_15_gram481_checked : box27686_15_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram477_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram481_run (by decide +kernel)

def box27686_15_gram477 : Tree 12 := .split 18 0x2130321061a5217376a24031a6212130321043a761a5a67587a3a273a173217321303210 1 7 (-52819498334435) box27686_15_gram478 box27686_15_gram481
private theorem box27686_15_gram477_checked : box27686_15_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram475_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram477_run box27686_15_gram477_left_eq box27686_15_gram477_right_eq box27686_15_gram478_checked box27686_15_gram481_checked

def box27686_15_gram475 : Tree 12 := .split 45 0xa27352732173a653635263203210437575a352732173605273a1a471537150312130321075a352a371a350a3a2735273a173217373a1a37153719541a931a03192302130321075a371a3a1732173a07354a173a1a37121303210 3 7 (-4588548483817) box27686_15_gram476 box27686_15_gram477
theorem box27686_15_gram475_checked : box27686_15_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram457_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram475_run box27686_15_gram475_left_eq box27686_15_gram475_right_eq box27686_15_gram476_checked box27686_15_gram477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
