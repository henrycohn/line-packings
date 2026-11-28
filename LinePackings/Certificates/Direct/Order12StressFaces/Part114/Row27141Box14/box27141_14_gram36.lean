module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box14.Bounds

/-! # Gram checks for row 27141 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram35_left.bind (run row27141Orientation.signs 6 0x849363a490a460a493646341))).map Grid.toRows)
private def box27141_14_gram36_run0 : Option (Grid 12) := box27141_14_gram36_run0Rows.map Grid.ofRows
private theorem box27141_14_gram36_run0_eq : (box27141_14_gram35_left.bind (run row27141Orientation.signs 6 0x849363a490a460a493646341)) = box27141_14_gram36_run0 := by decide +kernel

private theorem box27141_14_gram36_run : box27141_14_gram35_left.bind (run row27141Orientation.signs 6 0x849363a490a460a493646341) = box27141_14_gram36_run0 :=
  box27141_14_gram36_run0_eq

private def box27141_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram36_run0 0 0 1 6 (132061714218579) false).map Grid.toRows)
private def box27141_14_gram36_left : Option (Grid 12) := box27141_14_gram36_leftRows.map Grid.ofRows
private theorem box27141_14_gram36_left_eq : splitChild? row27141Orientation.signs box27141_14_gram36_run0 0 0 1 6 (132061714218579) false = box27141_14_gram36_left := by decide +kernel

private def box27141_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram36_run0 0 0 1 6 (132061714218579) true).map Grid.toRows)
private def box27141_14_gram36_right : Option (Grid 12) := box27141_14_gram36_rightRows.map Grid.ofRows
private theorem box27141_14_gram36_right_eq : splitChild? row27141Orientation.signs box27141_14_gram36_run0 0 0 1 6 (132061714218579) true = box27141_14_gram36_right := by decide +kernel

private def box27141_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram36_left.bind (run row27141Orientation.signs 5 0x86948463869484638631))).map Grid.toRows)
private def box27141_14_gram37_run0 : Option (Grid 12) := box27141_14_gram37_run0Rows.map Grid.ofRows
private theorem box27141_14_gram37_run0_eq : (box27141_14_gram36_left.bind (run row27141Orientation.signs 5 0x86948463869484638631)) = box27141_14_gram37_run0 := by decide +kernel

private theorem box27141_14_gram37_run : box27141_14_gram36_left.bind (run row27141Orientation.signs 5 0x86948463869484638631) = box27141_14_gram37_run0 :=
  box27141_14_gram37_run0_eq

private def box27141_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram37_run0 0 0 4 6 (-75289923872194) false).map Grid.toRows)
private def box27141_14_gram37_left : Option (Grid 12) := box27141_14_gram37_leftRows.map Grid.ofRows
private theorem box27141_14_gram37_left_eq : splitChild? row27141Orientation.signs box27141_14_gram37_run0 0 0 4 6 (-75289923872194) false = box27141_14_gram37_left := by decide +kernel

private def box27141_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram37_run0 0 0 4 6 (-75289923872194) true).map Grid.toRows)
private def box27141_14_gram37_right : Option (Grid 12) := box27141_14_gram37_rightRows.map Grid.ofRows
private theorem box27141_14_gram37_right_eq : splitChild? row27141Orientation.signs box27141_14_gram37_run0 0 0 4 6 (-75289923872194) true = box27141_14_gram37_right := by decide +kernel

private def box27141_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram37_left.bind (run row27141Orientation.signs 32 0xa28782a6a8768694a8638463a2638632763232a082a7a2877386a863a26376328261862132a082a7a2878694a863846398b1a2618261a6518631216073a663a460a48694a364a1649164a064846363416041))).map Grid.toRows)
private def box27141_14_gram38_run0 : Option (Grid 12) := box27141_14_gram38_run0Rows.map Grid.ofRows
private theorem box27141_14_gram38_run0_eq : (box27141_14_gram37_left.bind (run row27141Orientation.signs 32 0xa28782a6a8768694a8638463a2638632763232a082a7a2877386a863a26376328261862132a082a7a2878694a863846398b1a2618261a6518631216073a663a460a48694a364a1649164a064846363416041)) = box27141_14_gram38_run0 := by decide +kernel

private def box27141_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram38_run0.bind (run row27141Orientation.signs 9 0xa28782a6a8768694a8638463a26386327632))).map Grid.toRows)
private def box27141_14_gram38_run32 : Option (Grid 12) := box27141_14_gram38_run32Rows.map Grid.ofRows
private theorem box27141_14_gram38_run32_eq : (box27141_14_gram38_run0.bind (run row27141Orientation.signs 9 0xa28782a6a8768694a8638463a26386327632)) = box27141_14_gram38_run32 := by decide +kernel

private theorem box27141_14_gram38_run : box27141_14_gram37_left.bind (run row27141Orientation.signs 41 0xa28782a6a8768694a8638463a2638632763232a082a7a2877386a863a26376328261862132a082a7a2878694a863846398b1a2618261a6518631216073a663a460a48694a364a1649164a064846363416041) = box27141_14_gram38_run32 :=
  run_from_eq row27141Orientation.signs 32 9 0xa28782a6a8768694a8638463a2638632763232a082a7a2877386a863a26376328261862132a082a7a2878694a863846398b1a2618261a6518631216073a663a460a48694a364a1649164a064846363416041 box27141_14_gram38_run0_eq (box27141_14_gram38_run32_eq)

def box27141_14_gram38 : Tree 12 := .close 41 0xa28782a6a8768694a8638463a2638632763232a082a7a2877386a863a26376328261862132a082a7a2878694a863846398b1a2618261a6518631216073a663a460a48694a364a1649164a064846363416041
private theorem box27141_14_gram38_checked : box27141_14_gram38.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram38_run (by decide +kernel)

private theorem box27141_14_gram39_run : box27141_14_gram37_right.bind (run row27141Orientation.signs 0 0x0) = box27141_14_gram37_right :=
  run_from_zero row27141Orientation.signs 0 box27141_14_gram37_right

private def box27141_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram37_right 0 0 1 6 (126542592252584) false).map Grid.toRows)
private def box27141_14_gram39_left : Option (Grid 12) := box27141_14_gram39_leftRows.map Grid.ofRows
private theorem box27141_14_gram39_left_eq : splitChild? row27141Orientation.signs box27141_14_gram37_right 0 0 1 6 (126542592252584) false = box27141_14_gram39_left := by decide +kernel

private def box27141_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram37_right 0 0 1 6 (126542592252584) true).map Grid.toRows)
private def box27141_14_gram39_right : Option (Grid 12) := box27141_14_gram39_rightRows.map Grid.ofRows
private theorem box27141_14_gram39_right_eq : splitChild? row27141Orientation.signs box27141_14_gram37_right 0 0 1 6 (126542592252584) true = box27141_14_gram39_right := by decide +kernel

private def box27141_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram39_left.bind (run row27141Orientation.signs 6 0x325050415461526150618631))).map Grid.toRows)
private def box27141_14_gram40_run0 : Option (Grid 12) := box27141_14_gram40_run0Rows.map Grid.ofRows
private theorem box27141_14_gram40_run0_eq : (box27141_14_gram39_left.bind (run row27141Orientation.signs 6 0x325050415461526150618631)) = box27141_14_gram40_run0 := by decide +kernel

private theorem box27141_14_gram40_run : box27141_14_gram39_left.bind (run row27141Orientation.signs 6 0x325050415461526150618631) = box27141_14_gram40_run0 :=
  box27141_14_gram40_run0_eq

private def box27141_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram40_run0 0 0 4 6 (-71967669471231) false).map Grid.toRows)
private def box27141_14_gram40_left : Option (Grid 12) := box27141_14_gram40_leftRows.map Grid.ofRows
private theorem box27141_14_gram40_left_eq : splitChild? row27141Orientation.signs box27141_14_gram40_run0 0 0 4 6 (-71967669471231) false = box27141_14_gram40_left := by decide +kernel

private def box27141_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_14_gram40_run0 0 0 4 6 (-71967669471231) true).map Grid.toRows)
private def box27141_14_gram40_right : Option (Grid 12) := box27141_14_gram40_rightRows.map Grid.ofRows
private theorem box27141_14_gram40_right_eq : splitChild? row27141Orientation.signs box27141_14_gram40_run0 0 0 4 6 (-71967669471231) true = box27141_14_gram40_right := by decide +kernel

private def box27141_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram40_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640a2878694a8638463a253914382613250864073a68694809493649064846398b1536152615061a6518631216063a460a48694a364a1649164a064846363416041))).map Grid.toRows)
private def box27141_14_gram41_run0 : Option (Grid 12) := box27141_14_gram41_run0Rows.map Grid.ofRows
private theorem box27141_14_gram41_run0_eq : (box27141_14_gram40_left.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640a2878694a8638463a253914382613250864073a68694809493649064846398b1536152615061a6518631216063a460a48694a364a1649164a064846363416041)) = box27141_14_gram41_run0 := by decide +kernel

private def box27141_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram41_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640))).map Grid.toRows)
private def box27141_14_gram41_run32 : Option (Grid 12) := box27141_14_gram41_run32Rows.map Grid.ofRows
private theorem box27141_14_gram41_run32_eq : (box27141_14_gram41_run0.bind (run row27141Orientation.signs 32 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640)) = box27141_14_gram41_run32 := by decide +kernel

private def box27141_14_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram41_run32.bind (run row27141Orientation.signs 16 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a287))).map Grid.toRows)
private def box27141_14_gram41_run64 : Option (Grid 12) := box27141_14_gram41_run64Rows.map Grid.ofRows
private theorem box27141_14_gram41_run64_eq : (box27141_14_gram41_run32.bind (run row27141Orientation.signs 16 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a287)) = box27141_14_gram41_run64 := by decide +kernel

private theorem box27141_14_gram41_run : box27141_14_gram40_left.bind (run row27141Orientation.signs 80 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640a2878694a8638463a253914382613250864073a68694809493649064846398b1536152615061a6518631216063a460a48694a364a1649164a064846363416041) = box27141_14_gram41_run64 :=
  run_from_eq row27141Orientation.signs 32 48 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640a2878694a8638463a253914382613250864073a68694809493649064846398b1536152615061a6518631216063a460a48694a364a1649164a064846363416041 box27141_14_gram41_run0_eq (run_from_eq row27141Orientation.signs 32 16 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640 box27141_14_gram41_run32_eq (box27141_14_gram41_run64_eq))

def box27141_14_gram41 : Tree 12 := .close 80 0x32a882a732a7a2877386a8768694a8638463a26376328261862132a082a7a28773a673868694a8638463a26376328261862132a082a7a28773868694a8638463a263763298b1862132a082a7a2877386b165a863a2637632b691826132a08640a2878694a8638463a253914382613250864073a68694809493649064846398b1536152615061a6518631216063a460a48694a364a1649164a064846363416041
private theorem box27141_14_gram41_checked : box27141_14_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27141_14_gram41_run (by decide +kernel)

private def box27141_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram40_right.bind (run row27141Orientation.signs 32 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287b2967386b1658694b6849264a8638463a653a2537632546182615261b490216042503250864073a6b06586948094a36490648463546352635361506163416041))).map Grid.toRows)
private def box27141_14_gram42_run0 : Option (Grid 12) := box27141_14_gram42_run0Rows.map Grid.ofRows
private theorem box27141_14_gram42_run0_eq : (box27141_14_gram40_right.bind (run row27141Orientation.signs 32 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287b2967386b1658694b6849264a8638463a653a2537632546182615261b490216042503250864073a6b06586948094a36490648463546352635361506163416041)) = box27141_14_gram42_run0 := by decide +kernel

private def box27141_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram42_run0.bind (run row27141Orientation.signs 22 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287))).map Grid.toRows)
private def box27141_14_gram42_run32 : Option (Grid 12) := box27141_14_gram42_run32Rows.map Grid.ofRows
private theorem box27141_14_gram42_run32_eq : (box27141_14_gram42_run0.bind (run row27141Orientation.signs 22 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287)) = box27141_14_gram42_run32 := by decide +kernel

private theorem box27141_14_gram42_run : box27141_14_gram40_right.bind (run row27141Orientation.signs 54 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287b2967386b1658694b6849264a8638463a653a2537632546182615261b490216042503250864073a6b06586948094a36490648463546352635361506163416041) = box27141_14_gram42_run32 :=
  run_from_eq row27141Orientation.signs 32 22 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287b2967386b1658694b6849264a8638463a653a2537632546182615261b490216042503250864073a6b06586948094a36490648463546352635361506163416041 box27141_14_gram42_run0_eq (box27141_14_gram42_run32_eq)

def box27141_14_gram42 : Tree 12 := .close 54 0xa28782a6a2969286a8768694a96498649264a8638463a65342538632763298b192b1b281b261534182a7a287b2967386b1658694b6849264a8638463a653a2537632546182615261b490216042503250864073a6b06586948094a36490648463546352635361506163416041
private theorem box27141_14_gram42_checked : box27141_14_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram42_run (by decide +kernel)

def box27141_14_gram40 : Tree 12 := .split 6 0x325050415461526150618631 4 6 (-71967669471231) box27141_14_gram41 box27141_14_gram42
private theorem box27141_14_gram40_checked : box27141_14_gram40.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram40_run box27141_14_gram40_left_eq box27141_14_gram40_right_eq box27141_14_gram41_checked box27141_14_gram42_checked

private def box27141_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram39_right.bind (run row27141Orientation.signs 25 0xa062a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a16491648463b69152615061634160418631))).map Grid.toRows)
private def box27141_14_gram43_run0 : Option (Grid 12) := box27141_14_gram43_run0Rows.map Grid.ofRows
private theorem box27141_14_gram43_run0_eq : (box27141_14_gram39_right.bind (run row27141Orientation.signs 25 0xa062a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a16491648463b69152615061634160418631)) = box27141_14_gram43_run0 := by decide +kernel

private theorem box27141_14_gram43_run : box27141_14_gram39_right.bind (run row27141Orientation.signs 25 0xa062a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a16491648463b69152615061634160418631) = box27141_14_gram43_run0 :=
  box27141_14_gram43_run0_eq

def box27141_14_gram43 : Tree 12 := .close 25 0xa062a287a8638261862182a78694a8638463a26398b1a65121603250b1658694a16491648463b69152615061634160418631
private theorem box27141_14_gram43_checked : box27141_14_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram43_run (by decide +kernel)

def box27141_14_gram39 : Tree 12 := .split 0 0x0 1 6 (126542592252584) box27141_14_gram40 box27141_14_gram43
private theorem box27141_14_gram39_checked : box27141_14_gram39.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27141_14_gram39_run box27141_14_gram39_left_eq box27141_14_gram39_right_eq box27141_14_gram40_checked box27141_14_gram43_checked

def box27141_14_gram37 : Tree 12 := .split 5 0x86948463869484638631 4 6 (-75289923872194) box27141_14_gram38 box27141_14_gram39
private theorem box27141_14_gram37_checked : box27141_14_gram37.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram37_run box27141_14_gram37_left_eq box27141_14_gram37_right_eq box27141_14_gram38_checked box27141_14_gram39_checked

private def box27141_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_14_gram36_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_14_gram44_run0 : Option (Grid 12) := box27141_14_gram44_run0Rows.map Grid.ofRows
private theorem box27141_14_gram44_run0_eq : (box27141_14_gram36_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_14_gram44_run0 := by decide +kernel

private theorem box27141_14_gram44_run : box27141_14_gram36_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_14_gram44_run0 :=
  box27141_14_gram44_run0_eq

def box27141_14_gram44 : Tree 12 := .close 1 0x6041
private theorem box27141_14_gram44_checked : box27141_14_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box27141_14_gram44_run (by decide +kernel)

def box27141_14_gram36 : Tree 12 := .split 6 0x849363a490a460a493646341 1 6 (132061714218579) box27141_14_gram37 box27141_14_gram44
theorem box27141_14_gram36_checked : box27141_14_gram36.checkToFrom row27141Orientation.signs (fun _ => false) box27141_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box27141_14_gram36_run box27141_14_gram36_left_eq box27141_14_gram36_right_eq box27141_14_gram37_checked box27141_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
