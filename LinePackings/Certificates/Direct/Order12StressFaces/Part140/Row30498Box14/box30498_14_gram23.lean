module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram15_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5))).map Grid.toRows)
private def box30498_14_gram23_run0 : Option (Grid 12) := box30498_14_gram23_run0Rows.map Grid.ofRows
private theorem box30498_14_gram23_run0_eq : (box30498_14_gram15_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5)) = box30498_14_gram23_run0 := by decide +kernel

private theorem box30498_14_gram23_run : box30498_14_gram15_right.bind (run row30498Orientation.signs 4 0xb7628762b2a582a5) = box30498_14_gram23_run0 :=
  box30498_14_gram23_run0_eq

private def box30498_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram23_run0 0 0 2 10 (-82842013571265) false).map Grid.toRows)
private def box30498_14_gram23_left : Option (Grid 12) := box30498_14_gram23_leftRows.map Grid.ofRows
private theorem box30498_14_gram23_left_eq : splitChild? row30498Orientation.signs box30498_14_gram23_run0 0 0 2 10 (-82842013571265) false = box30498_14_gram23_left := by decide +kernel

private def box30498_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram23_run0 0 0 2 10 (-82842013571265) true).map Grid.toRows)
private def box30498_14_gram23_right : Option (Grid 12) := box30498_14_gram23_rightRows.map Grid.ofRows
private theorem box30498_14_gram23_right_eq : splitChild? row30498Orientation.signs box30498_14_gram23_run0 0 0 2 10 (-82842013571265) true = box30498_14_gram23_right := by decide +kernel

private def box30498_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram23_left.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072))).map Grid.toRows)
private def box30498_14_gram24_run0 : Option (Grid 12) := box30498_14_gram24_run0Rows.map Grid.ofRows
private theorem box30498_14_gram24_run0_eq : (box30498_14_gram23_left.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072)) = box30498_14_gram24_run0 := by decide +kernel

private theorem box30498_14_gram24_run : box30498_14_gram23_left.bind (run row30498Orientation.signs 5 0x215087a276a250a2a072) = box30498_14_gram24_run0 :=
  box30498_14_gram24_run0_eq

private def box30498_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram24_run0 0 0 5 10 (54150337966434) false).map Grid.toRows)
private def box30498_14_gram24_left : Option (Grid 12) := box30498_14_gram24_leftRows.map Grid.ofRows
private theorem box30498_14_gram24_left_eq : splitChild? row30498Orientation.signs box30498_14_gram24_run0 0 0 5 10 (54150337966434) false = box30498_14_gram24_left := by decide +kernel

private def box30498_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram24_run0 0 0 5 10 (54150337966434) true).map Grid.toRows)
private def box30498_14_gram24_right : Option (Grid 12) := box30498_14_gram24_rightRows.map Grid.ofRows
private theorem box30498_14_gram24_right_eq : splitChild? row30498Orientation.signs box30498_14_gram24_run0 0 0 5 10 (54150337966434) true = box30498_14_gram24_right := by decide +kernel

private def box30498_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram24_left.bind (run row30498Orientation.signs 32 0x95b7b475b79474a5b475b794547174a5b475b794b475b794547174a5b475547174a55471b76174a571a5a185b17581735471b7613160712063a7a38787a5b76570a2a08260827562615282a521a5a18565a2a152))).map Grid.toRows)
private def box30498_14_gram25_run0 : Option (Grid 12) := box30498_14_gram25_run0Rows.map Grid.ofRows
private theorem box30498_14_gram25_run0_eq : (box30498_14_gram24_left.bind (run row30498Orientation.signs 32 0x95b7b475b79474a5b475b794547174a5b475b794b475b794547174a5b475547174a55471b76174a571a5a185b17581735471b7613160712063a7a38787a5b76570a2a08260827562615282a521a5a18565a2a152)) = box30498_14_gram25_run0 := by decide +kernel

private def box30498_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram25_run0.bind (run row30498Orientation.signs 10 0x95b7b475b79474a5b475b794547174a5b475b794))).map Grid.toRows)
private def box30498_14_gram25_run32 : Option (Grid 12) := box30498_14_gram25_run32Rows.map Grid.ofRows
private theorem box30498_14_gram25_run32_eq : (box30498_14_gram25_run0.bind (run row30498Orientation.signs 10 0x95b7b475b79474a5b475b794547174a5b475b794)) = box30498_14_gram25_run32 := by decide +kernel

private theorem box30498_14_gram25_run : box30498_14_gram24_left.bind (run row30498Orientation.signs 42 0x95b7b475b79474a5b475b794547174a5b475b794b475b794547174a5b475547174a55471b76174a571a5a185b17581735471b7613160712063a7a38787a5b76570a2a08260827562615282a521a5a18565a2a152) = box30498_14_gram25_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x95b7b475b79474a5b475b794547174a5b475b794b475b794547174a5b475547174a55471b76174a571a5a185b17581735471b7613160712063a7a38787a5b76570a2a08260827562615282a521a5a18565a2a152 box30498_14_gram25_run0_eq (box30498_14_gram25_run32_eq)

private def box30498_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram25_run32 0 0 2 10 (-88248378702521) false).map Grid.toRows)
private def box30498_14_gram25_left : Option (Grid 12) := box30498_14_gram25_leftRows.map Grid.ofRows
private theorem box30498_14_gram25_left_eq : splitChild? row30498Orientation.signs box30498_14_gram25_run32 0 0 2 10 (-88248378702521) false = box30498_14_gram25_left := by decide +kernel

private def box30498_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram25_run32 0 0 2 10 (-88248378702521) true).map Grid.toRows)
private def box30498_14_gram25_right : Option (Grid 12) := box30498_14_gram25_rightRows.map Grid.ofRows
private theorem box30498_14_gram25_right_eq : splitChild? row30498Orientation.signs box30498_14_gram25_run32 0 0 2 10 (-88248378702521) true = box30498_14_gram25_right := by decide +kernel

private def box30498_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram25_left.bind (run row30498Orientation.signs 19 0x97b5b7a5957475625471ba41712095b7b49774a5ba75b175b76576a275a265a270a2a082a152))).map Grid.toRows)
private def box30498_14_gram26_run0 : Option (Grid 12) := box30498_14_gram26_run0Rows.map Grid.ofRows
private theorem box30498_14_gram26_run0_eq : (box30498_14_gram25_left.bind (run row30498Orientation.signs 19 0x97b5b7a5957475625471ba41712095b7b49774a5ba75b175b76576a275a265a270a2a082a152)) = box30498_14_gram26_run0 := by decide +kernel

private theorem box30498_14_gram26_run : box30498_14_gram25_left.bind (run row30498Orientation.signs 19 0x97b5b7a5957475625471ba41712095b7b49774a5ba75b175b76576a275a265a270a2a082a152) = box30498_14_gram26_run0 :=
  box30498_14_gram26_run0_eq

def box30498_14_gram26 : Tree 12 := .close 19 0x97b5b7a5957475625471ba41712095b7b49774a5ba75b175b76576a275a265a270a2a082a152
private theorem box30498_14_gram26_checked : box30498_14_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram26_run (by decide +kernel)

private def box30498_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram25_right.bind (run row30498Orientation.signs 30 0x754171b954b7b497b7a574a5b175b76591a4b79475625471ba41712054b7b49774a521a5ba75a975b475b175b765b79476a275a265a270a2a1525471))).map Grid.toRows)
private def box30498_14_gram27_run0 : Option (Grid 12) := box30498_14_gram27_run0Rows.map Grid.ofRows
private theorem box30498_14_gram27_run0_eq : (box30498_14_gram25_right.bind (run row30498Orientation.signs 30 0x754171b954b7b497b7a574a5b175b76591a4b79475625471ba41712054b7b49774a521a5ba75a975b475b175b765b79476a275a265a270a2a1525471)) = box30498_14_gram27_run0 := by decide +kernel

private theorem box30498_14_gram27_run : box30498_14_gram25_right.bind (run row30498Orientation.signs 30 0x754171b954b7b497b7a574a5b175b76591a4b79475625471ba41712054b7b49774a521a5ba75a975b475b175b765b79476a275a265a270a2a1525471) = box30498_14_gram27_run0 :=
  box30498_14_gram27_run0_eq

def box30498_14_gram27 : Tree 12 := .close 30 0x754171b954b7b497b7a574a5b175b76591a4b79475625471ba41712054b7b49774a521a5ba75a975b475b175b765b79476a275a265a270a2a1525471
private theorem box30498_14_gram27_checked : box30498_14_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram27_run (by decide +kernel)

def box30498_14_gram25 : Tree 12 := .split 42 0x95b7b475b79474a5b475b794547174a5b475b794b475b794547174a5b475547174a55471b76174a571a5a185b17581735471b7613160712063a7a38787a5b76570a2a08260827562615282a521a5a18565a2a152 2 10 (-88248378702521) box30498_14_gram26 box30498_14_gram27
private theorem box30498_14_gram25_checked : box30498_14_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram25_run box30498_14_gram25_left_eq box30498_14_gram25_right_eq box30498_14_gram26_checked box30498_14_gram27_checked

private def box30498_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram24_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712074a521a5a1858173547131607120312063a7a38787a570a2a0827562615282a565a2))).map Grid.toRows)
private def box30498_14_gram28_run0 : Option (Grid 12) := box30498_14_gram28_run0Rows.map Grid.ofRows
private theorem box30498_14_gram28_run0_eq : (box30498_14_gram24_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712074a521a5a1858173547131607120312063a7a38787a570a2a0827562615282a565a2)) = box30498_14_gram28_run0 := by decide +kernel

private theorem box30498_14_gram28_run : box30498_14_gram24_right.bind (run row30498Orientation.signs 24 0x74a521a5a185817361525471712074a521a5a1858173547131607120312063a7a38787a570a2a0827562615282a565a2) = box30498_14_gram28_run0 :=
  box30498_14_gram28_run0_eq

private def box30498_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram28_run0 0 0 2 10 (-88248378702521) false).map Grid.toRows)
private def box30498_14_gram28_left : Option (Grid 12) := box30498_14_gram28_leftRows.map Grid.ofRows
private theorem box30498_14_gram28_left_eq : splitChild? row30498Orientation.signs box30498_14_gram28_run0 0 0 2 10 (-88248378702521) false = box30498_14_gram28_left := by decide +kernel

private def box30498_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram28_run0 0 0 2 10 (-88248378702521) true).map Grid.toRows)
private def box30498_14_gram28_right : Option (Grid 12) := box30498_14_gram28_rightRows.map Grid.ofRows
private theorem box30498_14_gram28_right_eq : splitChild? row30498Orientation.signs box30498_14_gram28_run0 0 0 2 10 (-88248378702521) true = box30498_14_gram28_right := by decide +kernel

private def box30498_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram28_left.bind (run row30498Orientation.signs 32 0xb97595a4b794b754547195b7b497549797a574a571a5a975b475b765a954a154b76275625471712095b754b7b49774a5b765b26576a275a265a270a2a0825471))).map Grid.toRows)
private def box30498_14_gram29_run0 : Option (Grid 12) := box30498_14_gram29_run0Rows.map Grid.ofRows
private theorem box30498_14_gram29_run0_eq : (box30498_14_gram28_left.bind (run row30498Orientation.signs 32 0xb97595a4b794b754547195b7b497549797a574a571a5a975b475b765a954a154b76275625471712095b754b7b49774a5b765b26576a275a265a270a2a0825471)) = box30498_14_gram29_run0 := by decide +kernel

private theorem box30498_14_gram29_run : box30498_14_gram28_left.bind (run row30498Orientation.signs 32 0xb97595a4b794b754547195b7b497549797a574a571a5a975b475b765a954a154b76275625471712095b754b7b49774a5b765b26576a275a265a270a2a0825471) = box30498_14_gram29_run0 :=
  box30498_14_gram29_run0_eq

def box30498_14_gram29 : Tree 12 := .close 32 0xb97595a4b794b754547195b7b497549797a574a571a5a975b475b765a954a154b76275625471712095b754b7b49774a5b765b26576a275a265a270a2a0825471
private theorem box30498_14_gram29_checked : box30498_14_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram29_run (by decide +kernel)

private def box30498_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram28_right.bind (run row30498Orientation.signs 32 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475b175b765a1b4a95470a2a082ba6275625471b761712095b754b7b49774a582a521a5a185a975b475b175b765b265817376a275a265a270a2a152547131607120))).map Grid.toRows)
private def box30498_14_gram30_run0 : Option (Grid 12) := box30498_14_gram30_run0Rows.map Grid.ofRows
private theorem box30498_14_gram30_run0_eq : (box30498_14_gram28_right.bind (run row30498Orientation.signs 32 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475b175b765a1b4a95470a2a082ba6275625471b761712095b754b7b49774a582a521a5a185a975b475b175b765b265817376a275a265a270a2a152547131607120)) = box30498_14_gram30_run0 := by decide +kernel

private def box30498_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram30_run0.bind (run row30498Orientation.signs 30 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475))).map Grid.toRows)
private def box30498_14_gram30_run32 : Option (Grid 12) := box30498_14_gram30_run32Rows.map Grid.ofRows
private theorem box30498_14_gram30_run32_eq : (box30498_14_gram30_run0.bind (run row30498Orientation.signs 30 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475)) = box30498_14_gram30_run32 := by decide +kernel

private theorem box30498_14_gram30_run : box30498_14_gram28_right.bind (run row30498Orientation.signs 62 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475b175b765a1b4a95470a2a082ba6275625471b761712095b754b7b49774a582a521a5a185a975b475b175b765b265817376a275a265a270a2a152547131607120) = box30498_14_gram30_run32 :=
  run_from_eq row30498Orientation.signs 32 30 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475b175b765a1b4a95470a2a082ba6275625471b761712095b754b7b49774a582a521a5a185a975b475b175b765b265817376a275a265a270a2a152547131607120 box30498_14_gram30_run0_eq (box30498_14_gram30_run32_eq)

def box30498_14_gram30 : Tree 12 := .close 62 0xb794b75474b1b791b4715471b74171b954b7b49774a571a5b795b1759175a1b471b491a4b79495745471712095b7b497549797a574a571a5a975b475b175b765a1b4a95470a2a082ba6275625471b761712095b754b7b49774a582a521a5a185a975b475b175b765b265817376a275a265a270a2a152547131607120
private theorem box30498_14_gram30_checked : box30498_14_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram30_run (by decide +kernel)

def box30498_14_gram28 : Tree 12 := .split 24 0x74a521a5a185817361525471712074a521a5a1858173547131607120312063a7a38787a570a2a0827562615282a565a2 2 10 (-88248378702521) box30498_14_gram29 box30498_14_gram30
private theorem box30498_14_gram28_checked : box30498_14_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram28_run box30498_14_gram28_left_eq box30498_14_gram28_right_eq box30498_14_gram29_checked box30498_14_gram30_checked

def box30498_14_gram24 : Tree 12 := .split 5 0x215087a276a250a2a072 5 10 (54150337966434) box30498_14_gram25 box30498_14_gram28
private theorem box30498_14_gram24_checked : box30498_14_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram24_run box30498_14_gram24_left_eq box30498_14_gram24_right_eq box30498_14_gram25_checked box30498_14_gram28_checked

private def box30498_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram23_right.bind (run row30498Orientation.signs 6 0x87a28762215076a250a2a072))).map Grid.toRows)
private def box30498_14_gram31_run0 : Option (Grid 12) := box30498_14_gram31_run0Rows.map Grid.ofRows
private theorem box30498_14_gram31_run0_eq : (box30498_14_gram23_right.bind (run row30498Orientation.signs 6 0x87a28762215076a250a2a072)) = box30498_14_gram31_run0 := by decide +kernel

private theorem box30498_14_gram31_run : box30498_14_gram23_right.bind (run row30498Orientation.signs 6 0x87a28762215076a250a2a072) = box30498_14_gram31_run0 :=
  box30498_14_gram31_run0_eq

private def box30498_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram31_run0 0 0 5 10 (54150337966434) false).map Grid.toRows)
private def box30498_14_gram31_left : Option (Grid 12) := box30498_14_gram31_leftRows.map Grid.ofRows
private theorem box30498_14_gram31_left_eq : splitChild? row30498Orientation.signs box30498_14_gram31_run0 0 0 5 10 (54150337966434) false = box30498_14_gram31_left := by decide +kernel

private def box30498_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram31_run0 0 0 5 10 (54150337966434) true).map Grid.toRows)
private def box30498_14_gram31_right : Option (Grid 12) := box30498_14_gram31_rightRows.map Grid.ofRows
private theorem box30498_14_gram31_right_eq : splitChild? row30498Orientation.signs box30498_14_gram31_run0 0 0 5 10 (54150337966434) true = box30498_14_gram31_right := by decide +kernel

private def box30498_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram31_left.bind (run row30498Orientation.signs 13 0xb76171a5a18581733160712063a787a570a2a3827562615265a2))).map Grid.toRows)
private def box30498_14_gram32_run0 : Option (Grid 12) := box30498_14_gram32_run0Rows.map Grid.ofRows
private theorem box30498_14_gram32_run0_eq : (box30498_14_gram31_left.bind (run row30498Orientation.signs 13 0xb76171a5a18581733160712063a787a570a2a3827562615265a2)) = box30498_14_gram32_run0 := by decide +kernel

private theorem box30498_14_gram32_run : box30498_14_gram31_left.bind (run row30498Orientation.signs 13 0xb76171a5a18581733160712063a787a570a2a3827562615265a2) = box30498_14_gram32_run0 :=
  box30498_14_gram32_run0_eq

private def box30498_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram32_run0 0 0 2 10 (-77435648440010) false).map Grid.toRows)
private def box30498_14_gram32_left : Option (Grid 12) := box30498_14_gram32_leftRows.map Grid.ofRows
private theorem box30498_14_gram32_left_eq : splitChild? row30498Orientation.signs box30498_14_gram32_run0 0 0 2 10 (-77435648440010) false = box30498_14_gram32_left := by decide +kernel

private def box30498_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram32_run0 0 0 2 10 (-77435648440010) true).map Grid.toRows)
private def box30498_14_gram32_right : Option (Grid 12) := box30498_14_gram32_rightRows.map Grid.ofRows
private theorem box30498_14_gram32_right_eq : splitChild? row30498Orientation.signs box30498_14_gram32_run0 0 0 2 10 (-77435648440010) true = box30498_14_gram32_right := by decide +kernel

private def box30498_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram32_left.bind (run row30498Orientation.signs 32 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7549774a521a5a185a975817370a2a382a0826082b762756261525471b76132a0712095b787a582a571a5b175b765b26576a275a265a270a2a382a082a072a152))).map Grid.toRows)
private def box30498_14_gram33_run0 : Option (Grid 12) := box30498_14_gram33_run0Rows.map Grid.ofRows
private theorem box30498_14_gram33_run0_eq : (box30498_14_gram32_left.bind (run row30498Orientation.signs 32 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7549774a521a5a185a975817370a2a382a0826082b762756261525471b76132a0712095b787a582a571a5b175b765b26576a275a265a270a2a382a082a072a152)) = box30498_14_gram33_run0 := by decide +kernel

private def box30498_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram33_run0.bind (run row30498Orientation.signs 32 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7))).map Grid.toRows)
private def box30498_14_gram33_run32 : Option (Grid 12) := box30498_14_gram33_run32Rows.map Grid.ofRows
private theorem box30498_14_gram33_run32_eq : (box30498_14_gram33_run0.bind (run row30498Orientation.signs 32 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7)) = box30498_14_gram33_run32 := by decide +kernel

private def box30498_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram33_run32.bind (run row30498Orientation.signs 1 0xb391))).map Grid.toRows)
private def box30498_14_gram33_run64 : Option (Grid 12) := box30498_14_gram33_run64Rows.map Grid.ofRows
private theorem box30498_14_gram33_run64_eq : (box30498_14_gram33_run32.bind (run row30498Orientation.signs 1 0xb391)) = box30498_14_gram33_run64 := by decide +kernel

private theorem box30498_14_gram33_run : box30498_14_gram32_left.bind (run row30498Orientation.signs 65 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7549774a521a5a185a975817370a2a382a0826082b762756261525471b76132a0712095b787a582a571a5b175b765b26576a275a265a270a2a382a082a072a152) = box30498_14_gram33_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7549774a521a5a185a975817370a2a382a0826082b762756261525471b76132a0712095b787a582a571a5b175b765b26576a275a265a270a2a382a082a072a152 box30498_14_gram33_run0_eq (run_from_eq row30498Orientation.signs 32 1 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7 box30498_14_gram33_run32_eq (box30498_14_gram33_run64_eq))

def box30498_14_gram33 : Tree 12 := .close 65 0xb391b371b74171b931b9b49774a571a5b795b175917591a4a19495745471b371316071b995b763a7549774a5a975b175917591a4a38261525471b76132a0712095b7549774a521a5a185a975817370a2a382a0826082b762756261525471b76132a0712095b787a582a571a5b175b765b26576a275a265a270a2a382a082a072a152
private theorem box30498_14_gram33_checked : box30498_14_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram33_run (by decide +kernel)

private def box30498_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram32_right.bind (run row30498Orientation.signs 32 0xb391b371b74171b9b49774a571a5b1759175a1b491a4316095b754b763a7b497a38774a571a5a975b475b175b765ba627562615254a1b76195b721a5b765b26576a265a2a152))).map Grid.toRows)
private def box30498_14_gram34_run0 : Option (Grid 12) := box30498_14_gram34_run0Rows.map Grid.ofRows
private theorem box30498_14_gram34_run0_eq : (box30498_14_gram32_right.bind (run row30498Orientation.signs 32 0xb391b371b74171b9b49774a571a5b1759175a1b491a4316095b754b763a7b497a38774a571a5a975b475b175b765ba627562615254a1b76195b721a5b765b26576a265a2a152)) = box30498_14_gram34_run0 := by decide +kernel

private def box30498_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram34_run0.bind (run row30498Orientation.signs 3 0xb391b371b741))).map Grid.toRows)
private def box30498_14_gram34_run32 : Option (Grid 12) := box30498_14_gram34_run32Rows.map Grid.ofRows
private theorem box30498_14_gram34_run32_eq : (box30498_14_gram34_run0.bind (run row30498Orientation.signs 3 0xb391b371b741)) = box30498_14_gram34_run32 := by decide +kernel

private theorem box30498_14_gram34_run : box30498_14_gram32_right.bind (run row30498Orientation.signs 35 0xb391b371b74171b9b49774a571a5b1759175a1b491a4316095b754b763a7b497a38774a571a5a975b475b175b765ba627562615254a1b76195b721a5b765b26576a265a2a152) = box30498_14_gram34_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0xb391b371b74171b9b49774a571a5b1759175a1b491a4316095b754b763a7b497a38774a571a5a975b475b175b765ba627562615254a1b76195b721a5b765b26576a265a2a152 box30498_14_gram34_run0_eq (box30498_14_gram34_run32_eq)

def box30498_14_gram34 : Tree 12 := .close 35 0xb391b371b74171b9b49774a571a5b1759175a1b491a4316095b754b763a7b497a38774a571a5a975b475b175b765ba627562615254a1b76195b721a5b765b26576a265a2a152
private theorem box30498_14_gram34_checked : box30498_14_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram34_run (by decide +kernel)

def box30498_14_gram32 : Tree 12 := .split 13 0xb76171a5a18581733160712063a787a570a2a3827562615265a2 2 10 (-77435648440010) box30498_14_gram33 box30498_14_gram34
private theorem box30498_14_gram32_checked : box30498_14_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram32_run box30498_14_gram32_left_eq box30498_14_gram32_right_eq box30498_14_gram33_checked box30498_14_gram34_checked

private def box30498_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram31_right.bind (run row30498Orientation.signs 12 0x21a5a18581733160712063a7a38787a570a27562615265a2))).map Grid.toRows)
private def box30498_14_gram35_run0 : Option (Grid 12) := box30498_14_gram35_run0Rows.map Grid.ofRows
private theorem box30498_14_gram35_run0_eq : (box30498_14_gram31_right.bind (run row30498Orientation.signs 12 0x21a5a18581733160712063a7a38787a570a27562615265a2)) = box30498_14_gram35_run0 := by decide +kernel

private theorem box30498_14_gram35_run : box30498_14_gram31_right.bind (run row30498Orientation.signs 12 0x21a5a18581733160712063a7a38787a570a27562615265a2) = box30498_14_gram35_run0 :=
  box30498_14_gram35_run0_eq

private def box30498_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram35_run0 0 0 2 10 (-77435648440010) false).map Grid.toRows)
private def box30498_14_gram35_left : Option (Grid 12) := box30498_14_gram35_leftRows.map Grid.ofRows
private theorem box30498_14_gram35_left_eq : splitChild? row30498Orientation.signs box30498_14_gram35_run0 0 0 2 10 (-77435648440010) false = box30498_14_gram35_left := by decide +kernel

private def box30498_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram35_run0 0 0 2 10 (-77435648440010) true).map Grid.toRows)
private def box30498_14_gram35_right : Option (Grid 12) := box30498_14_gram35_rightRows.map Grid.ofRows
private theorem box30498_14_gram35_right_eq : splitChild? row30498Orientation.signs box30498_14_gram35_run0 0 0 2 10 (-77435648440010) true = box30498_14_gram35_right := by decide +kernel

private def box30498_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram35_left.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b7549774a5a975b17591755471b761712095b7549774a521a5a185817370a2a082b762756261525471b761712095b787a582a5b175b765b26576a275a265a270a2a082))).map Grid.toRows)
private def box30498_14_gram36_run0 : Option (Grid 12) := box30498_14_gram36_run0Rows.map Grid.ofRows
private theorem box30498_14_gram36_run0_eq : (box30498_14_gram35_left.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b7549774a5a975b17591755471b761712095b7549774a521a5a185817370a2a082b762756261525471b761712095b787a582a5b175b765b26576a275a265a270a2a082)) = box30498_14_gram36_run0 := by decide +kernel

private def box30498_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram36_run0.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b75497))).map Grid.toRows)
private def box30498_14_gram36_run32 : Option (Grid 12) := box30498_14_gram36_run32Rows.map Grid.ofRows
private theorem box30498_14_gram36_run32_eq : (box30498_14_gram36_run0.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b75497)) = box30498_14_gram36_run32 := by decide +kernel

private def box30498_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram36_run32.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794))).map Grid.toRows)
private def box30498_14_gram36_run64 : Option (Grid 12) := box30498_14_gram36_run64Rows.map Grid.ofRows
private theorem box30498_14_gram36_run64_eq : (box30498_14_gram36_run32.bind (run row30498Orientation.signs 32 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794)) = box30498_14_gram36_run64 := by decide +kernel

private def box30498_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram36_run64.bind (run row30498Orientation.signs 27 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975))).map Grid.toRows)
private def box30498_14_gram36_run96 : Option (Grid 12) := box30498_14_gram36_run96Rows.map Grid.ofRows
private theorem box30498_14_gram36_run96_eq : (box30498_14_gram36_run64.bind (run row30498Orientation.signs 27 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975)) = box30498_14_gram36_run96 := by decide +kernel

private theorem box30498_14_gram36_run : box30498_14_gram35_left.bind (run row30498Orientation.signs 123 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b7549774a5a975b17591755471b761712095b7549774a521a5a185817370a2a082b762756261525471b761712095b787a582a5b175b765b26576a275a265a270a2a082) = box30498_14_gram36_run96 :=
  run_from_eq row30498Orientation.signs 32 91 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b7549774a5a975b17591755471b761712095b7549774a521a5a185817370a2a082b762756261525471b761712095b787a582a5b175b765b26576a275a265a270a2a082 box30498_14_gram36_run0_eq (run_from_eq row30498Orientation.signs 32 59 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b75497 box30498_14_gram36_run32_eq (run_from_eq row30498Orientation.signs 32 27 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794 box30498_14_gram36_run64_eq (box30498_14_gram36_run96_eq)))

private def box30498_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram36_run96 0 0 5 10 (58379000584388) false).map Grid.toRows)
private def box30498_14_gram36_left : Option (Grid 12) := box30498_14_gram36_leftRows.map Grid.ofRows
private theorem box30498_14_gram36_left_eq : splitChild? row30498Orientation.signs box30498_14_gram36_run96 0 0 5 10 (58379000584388) false = box30498_14_gram36_left := by decide +kernel

private def box30498_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_14_gram36_run96 0 0 5 10 (58379000584388) true).map Grid.toRows)
private def box30498_14_gram36_right : Option (Grid 12) := box30498_14_gram36_rightRows.map Grid.ofRows
private theorem box30498_14_gram36_right_eq : splitChild? row30498Orientation.signs box30498_14_gram36_run96 0 0 5 10 (58379000584388) true = box30498_14_gram36_right := by decide +kernel

private def box30498_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram36_left.bind (run row30498Orientation.signs 32 0xa976a9b596b576b5b7a5b79596a495a47562645254714251ba4171b995b754b7b49797a574a542a571a5ba75a975b175b76591a4b794a194a95475a265a2a15254714251))).map Grid.toRows)
private def box30498_14_gram37_run0 : Option (Grid 12) := box30498_14_gram37_run0Rows.map Grid.ofRows
private theorem box30498_14_gram37_run0_eq : (box30498_14_gram36_left.bind (run row30498Orientation.signs 32 0xa976a9b596b576b5b7a5b79596a495a47562645254714251ba4171b995b754b7b49797a574a542a571a5ba75a975b175b76591a4b794a194a95475a265a2a15254714251)) = box30498_14_gram37_run0 := by decide +kernel

private def box30498_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram37_run0.bind (run row30498Orientation.signs 2 0xa976a9b5))).map Grid.toRows)
private def box30498_14_gram37_run32 : Option (Grid 12) := box30498_14_gram37_run32Rows.map Grid.ofRows
private theorem box30498_14_gram37_run32_eq : (box30498_14_gram37_run0.bind (run row30498Orientation.signs 2 0xa976a9b5)) = box30498_14_gram37_run32 := by decide +kernel

private theorem box30498_14_gram37_run : box30498_14_gram36_left.bind (run row30498Orientation.signs 34 0xa976a9b596b576b5b7a5b79596a495a47562645254714251ba4171b995b754b7b49797a574a542a571a5ba75a975b175b76591a4b794a194a95475a265a2a15254714251) = box30498_14_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa976a9b596b576b5b7a5b79596a495a47562645254714251ba4171b995b754b7b49797a574a542a571a5ba75a975b175b76591a4b794a194a95475a265a2a15254714251 box30498_14_gram37_run0_eq (box30498_14_gram37_run32_eq)

def box30498_14_gram37 : Tree 12 := .close 34 0xa976a9b596b576b5b7a5b79596a495a47562645254714251ba4171b995b754b7b49797a574a542a571a5ba75a975b175b76591a4b794a194a95475a265a2a15254714251
private theorem box30498_14_gram37_checked : box30498_14_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram37_run (by decide +kernel)

private def box30498_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram36_right.bind (run row30498Orientation.signs 26 0x754171b954b7b49774a5b475b17591a4b762b791547171b954b7b49771a5a975b1759175b765b26591a4b794a19475a265a2a152))).map Grid.toRows)
private def box30498_14_gram38_run0 : Option (Grid 12) := box30498_14_gram38_run0Rows.map Grid.ofRows
private theorem box30498_14_gram38_run0_eq : (box30498_14_gram36_right.bind (run row30498Orientation.signs 26 0x754171b954b7b49774a5b475b17591a4b762b791547171b954b7b49771a5a975b1759175b765b26591a4b794a19475a265a2a152)) = box30498_14_gram38_run0 := by decide +kernel

private theorem box30498_14_gram38_run : box30498_14_gram36_right.bind (run row30498Orientation.signs 26 0x754171b954b7b49774a5b475b17591a4b762b791547171b954b7b49771a5a975b1759175b765b26591a4b794a19475a265a2a152) = box30498_14_gram38_run0 :=
  box30498_14_gram38_run0_eq

def box30498_14_gram38 : Tree 12 := .close 26 0x754171b954b7b49774a5b475b17591a4b762b791547171b954b7b49771a5a975b1759175b765b26591a4b794a19475a265a2a152
private theorem box30498_14_gram38_checked : box30498_14_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram38_run (by decide +kernel)

def box30498_14_gram36 : Tree 12 := .split 123 0x95b7549797a574a571a5a975b4759175b794a194a954547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5a975b4759175b794a194547195b7549774a571a5b4759175a1945471b76195b7549774a571a5a9759175a1945471b76195b7549774a5a975b17591755471b761712095b7549774a521a5a185817370a2a082b762756261525471b761712095b787a582a5b175b765b26576a275a265a270a2a082 5 10 (58379000584388) box30498_14_gram37 box30498_14_gram38
private theorem box30498_14_gram36_checked : box30498_14_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box30498_14_gram36_run box30498_14_gram36_left_eq box30498_14_gram36_right_eq box30498_14_gram37_checked box30498_14_gram38_checked

private def box30498_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram35_right.bind (run row30498Orientation.signs 32 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b17591758173a3825471b7613160712095b754b732a7b497a38787a574a5b17570a2a0826082b762756261525471b761712082a521a5b175b765b26576a265a270a2a152))).map Grid.toRows)
private def box30498_14_gram39_run0 : Option (Grid 12) := box30498_14_gram39_run0Rows.map Grid.ofRows
private theorem box30498_14_gram39_run0_eq : (box30498_14_gram35_right.bind (run row30498Orientation.signs 32 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b17591758173a3825471b7613160712095b754b732a7b497a38787a574a5b17570a2a0826082b762756261525471b761712082a521a5b175b765b26576a265a270a2a152)) = box30498_14_gram39_run0 := by decide +kernel

private def box30498_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram39_run0.bind (run row30498Orientation.signs 32 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b1759175))).map Grid.toRows)
private def box30498_14_gram39_run32 : Option (Grid 12) := box30498_14_gram39_run32Rows.map Grid.ofRows
private theorem box30498_14_gram39_run32_eq : (box30498_14_gram39_run0.bind (run row30498Orientation.signs 32 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b1759175)) = box30498_14_gram39_run32 := by decide +kernel

private def box30498_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram39_run32.bind (run row30498Orientation.signs 16 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b497))).map Grid.toRows)
private def box30498_14_gram39_run64 : Option (Grid 12) := box30498_14_gram39_run64Rows.map Grid.ofRows
private theorem box30498_14_gram39_run64_eq : (box30498_14_gram39_run32.bind (run row30498Orientation.signs 16 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b497)) = box30498_14_gram39_run64 := by decide +kernel

private theorem box30498_14_gram39_run : box30498_14_gram35_right.bind (run row30498Orientation.signs 80 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b17591758173a3825471b7613160712095b754b732a7b497a38787a574a5b17570a2a0826082b762756261525471b761712082a521a5b175b765b26576a265a270a2a152) = box30498_14_gram39_run64 :=
  run_from_eq row30498Orientation.signs 32 48 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b17591758173a3825471b7613160712095b754b732a7b497a38787a574a5b17570a2a0826082b762756261525471b761712082a521a5b175b765b26576a265a270a2a152 box30498_14_gram39_run0_eq (run_from_eq row30498Orientation.signs 32 16 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b1759175 box30498_14_gram39_run32_eq (box30498_14_gram39_run64_eq))

def box30498_14_gram39 : Tree 12 := .close 80 0xb175b1949174b754915471b3b391b4715471b371b741316071b995b754b7b49797a574a571a5b175917591a4a194a9546152b791547171b9549774a571a521a5a975b475917591a4a1945471712095b763a7549774a521a5a185a975b17591758173a3825471b7613160712095b754b732a7b497a38787a574a5b17570a2a0826082b762756261525471b761712082a521a5b175b765b26576a265a270a2a152
private theorem box30498_14_gram39_checked : box30498_14_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box30498_14_gram39_run (by decide +kernel)

def box30498_14_gram35 : Tree 12 := .split 12 0x21a5a18581733160712063a7a38787a570a27562615265a2 2 10 (-77435648440010) box30498_14_gram36 box30498_14_gram39
private theorem box30498_14_gram35_checked : box30498_14_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram35_run box30498_14_gram35_left_eq box30498_14_gram35_right_eq box30498_14_gram36_checked box30498_14_gram39_checked

def box30498_14_gram31 : Tree 12 := .split 6 0x87a28762215076a250a2a072 5 10 (54150337966434) box30498_14_gram32 box30498_14_gram35
private theorem box30498_14_gram31_checked : box30498_14_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram31_run box30498_14_gram31_left_eq box30498_14_gram31_right_eq box30498_14_gram32_checked box30498_14_gram35_checked

def box30498_14_gram23 : Tree 12 := .split 4 0xb7628762b2a582a5 2 10 (-82842013571265) box30498_14_gram24 box30498_14_gram31
theorem box30498_14_gram23_checked : box30498_14_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30498_14_gram23_run box30498_14_gram23_left_eq box30498_14_gram23_right_eq box30498_14_gram24_checked box30498_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
