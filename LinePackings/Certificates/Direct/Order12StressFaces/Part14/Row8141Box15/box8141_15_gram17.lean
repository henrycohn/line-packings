module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram16_left.bind (run row8141Orientation.signs 32 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b78164b17376b1b0719641b370b19861949864816496b7619476b1b0719641b19896b7619496b176b181b951b8b173b3706370b071b198b098b097809190419031))).map Grid.toRows)
private def box8141_15_gram17_run0 : Option (Grid 12) := box8141_15_gram17_run0Rows.map Grid.ofRows
private theorem box8141_15_gram17_run0_eq : (box8141_15_gram16_left.bind (run row8141Orientation.signs 32 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b78164b17376b1b0719641b370b19861949864816496b7619476b1b0719641b19896b7619496b176b181b951b8b173b3706370b071b198b098b097809190419031)) = box8141_15_gram17_run0 := by decide +kernel

private def box8141_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram17_run0.bind (run row8141Orientation.signs 20 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b7))).map Grid.toRows)
private def box8141_15_gram17_run32 : Option (Grid 12) := box8141_15_gram17_run32Rows.map Grid.ofRows
private theorem box8141_15_gram17_run32_eq : (box8141_15_gram17_run0.bind (run row8141Orientation.signs 20 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b7)) = box8141_15_gram17_run32 := by decide +kernel

private theorem box8141_15_gram17_run : box8141_15_gram16_left.bind (run row8141Orientation.signs 52 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b78164b17376b1b0719641b370b19861949864816496b7619476b1b0719641b19896b7619496b176b181b951b8b173b3706370b071b198b098b097809190419031) = box8141_15_gram17_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b78164b17376b1b0719641b370b19861949864816496b7619476b1b0719641b19896b7619496b176b181b951b8b173b3706370b071b198b098b097809190419031 box8141_15_gram17_run0_eq (box8141_15_gram17_run32_eq)

private def box8141_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram17_run32 0 0 1 7 (76309329737020) false).map Grid.toRows)
private def box8141_15_gram17_left : Option (Grid 12) := box8141_15_gram17_leftRows.map Grid.ofRows
private theorem box8141_15_gram17_left_eq : splitChild? row8141Orientation.signs box8141_15_gram17_run32 0 0 1 7 (76309329737020) false = box8141_15_gram17_left := by decide +kernel

private def box8141_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram17_run32 0 0 1 7 (76309329737020) true).map Grid.toRows)
private def box8141_15_gram17_right : Option (Grid 12) := box8141_15_gram17_rightRows.map Grid.ofRows
private theorem box8141_15_gram17_right_eq : splitChild? row8141Orientation.signs box8141_15_gram17_run32 0 0 1 7 (76309329737020) true = box8141_15_gram17_right := by decide +kernel

private def box8141_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram17_left.bind (run row8141Orientation.signs 32 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b864986487648364b173509276b1b4917491809140919671b371837163714371907140719041903176b996b791b7b1979286619496746174b17376b1749140717031b370))).map Grid.toRows)
private def box8141_15_gram18_run0 : Option (Grid 12) := box8141_15_gram18_run0Rows.map Grid.ofRows
private theorem box8141_15_gram18_run0_eq : (box8141_15_gram17_left.bind (run row8141Orientation.signs 32 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b864986487648364b173509276b1b4917491809140919671b371837163714371907140719041903176b996b791b7b1979286619496746174b17376b1749140717031b370)) = box8141_15_gram18_run0 := by decide +kernel

private def box8141_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram18_run0.bind (run row8141Orientation.signs 32 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b8649864))).map Grid.toRows)
private def box8141_15_gram18_run32 : Option (Grid 12) := box8141_15_gram18_run32Rows.map Grid.ofRows
private theorem box8141_15_gram18_run32_eq : (box8141_15_gram18_run0.bind (run row8141Orientation.signs 32 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b8649864)) = box8141_15_gram18_run32 := by decide +kernel

private def box8141_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram18_run32.bind (run row8141Orientation.signs 7 0x721021a7a18772b68196a1b5b2a5))).map Grid.toRows)
private def box8141_15_gram18_run64 : Option (Grid 12) := box8141_15_gram18_run64Rows.map Grid.ofRows
private theorem box8141_15_gram18_run64_eq : (box8141_15_gram18_run32.bind (run row8141Orientation.signs 7 0x721021a7a18772b68196a1b5b2a5)) = box8141_15_gram18_run64 := by decide +kernel

private theorem box8141_15_gram18_run : box8141_15_gram17_left.bind (run row8141Orientation.signs 71 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b864986487648364b173509276b1b4917491809140919671b371837163714371907140719041903176b996b791b7b1979286619496746174b17376b1749140717031b370) = box8141_15_gram18_run64 :=
  run_from_eq row8141Orientation.signs 32 39 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b864986487648364b173509276b1b4917491809140919671b371837163714371907140719041903176b996b791b7b1979286619496746174b17376b1749140717031b370 box8141_15_gram18_run0_eq (run_from_eq row8141Orientation.signs 32 7 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b8649864 box8141_15_gram18_run32_eq (box8141_15_gram18_run64_eq))

def box8141_15_gram18 : Tree 12 := .close 71 0x721021a7a18772b68196a1b5b2a5a295619487648164a1739263a243769143919671937163715190219092407240324076b974b9a9b874a8509896b793b763b791b7a487a38761946174b864986487648364b173509276b1b4917491809140919671b371837163714371907140719041903176b996b791b7b1979286619496746174b17376b1749140717031b370
private theorem box8141_15_gram18_checked : box8141_15_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram18_run (by decide +kernel)

private def box8141_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram17_right.bind (run row8141Orientation.signs 5 0xb173b471b37040717031))).map Grid.toRows)
private def box8141_15_gram19_run0 : Option (Grid 12) := box8141_15_gram19_run0Rows.map Grid.ofRows
private theorem box8141_15_gram19_run0_eq : (box8141_15_gram17_right.bind (run row8141Orientation.signs 5 0xb173b471b37040717031)) = box8141_15_gram19_run0 := by decide +kernel

private theorem box8141_15_gram19_run : box8141_15_gram17_right.bind (run row8141Orientation.signs 5 0xb173b471b37040717031) = box8141_15_gram19_run0 :=
  box8141_15_gram19_run0_eq

private def box8141_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram19_run0 0 0 1 9 (110898905313823) false).map Grid.toRows)
private def box8141_15_gram19_left : Option (Grid 12) := box8141_15_gram19_leftRows.map Grid.ofRows
private theorem box8141_15_gram19_left_eq : splitChild? row8141Orientation.signs box8141_15_gram19_run0 0 0 1 9 (110898905313823) false = box8141_15_gram19_left := by decide +kernel

private def box8141_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram19_run0 0 0 1 9 (110898905313823) true).map Grid.toRows)
private def box8141_15_gram19_right : Option (Grid 12) := box8141_15_gram19_rightRows.map Grid.ofRows
private theorem box8141_15_gram19_right_eq : splitChild? row8141Orientation.signs box8141_15_gram19_run0 0 0 1 9 (110898905313823) true = box8141_15_gram19_right := by decide +kernel

private def box8141_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram19_left.bind (run row8141Orientation.signs 29 0x60526591967151905198509896b760b7619461749864509296b176b18091b07192515190219051985098b1979286749190718071964190419031))).map Grid.toRows)
private def box8141_15_gram20_run0 : Option (Grid 12) := box8141_15_gram20_run0Rows.map Grid.ofRows
private theorem box8141_15_gram20_run0_eq : (box8141_15_gram19_left.bind (run row8141Orientation.signs 29 0x60526591967151905198509896b760b7619461749864509296b176b18091b07192515190219051985098b1979286749190718071964190419031)) = box8141_15_gram20_run0 := by decide +kernel

private theorem box8141_15_gram20_run : box8141_15_gram19_left.bind (run row8141Orientation.signs 29 0x60526591967151905198509896b760b7619461749864509296b176b18091b07192515190219051985098b1979286749190718071964190419031) = box8141_15_gram20_run0 :=
  box8141_15_gram20_run0_eq

def box8141_15_gram20 : Tree 12 := .close 29 0x60526591967151905198509896b760b7619461749864509296b176b18091b07192515190219051985098b1979286749190718071964190419031
private theorem box8141_15_gram20_checked : box8141_15_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram20_run (by decide +kernel)

private def box8141_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram19_right.bind (run row8141Orientation.signs 10 0x6194519896b776b16194a18496b7b19476b1b491))).map Grid.toRows)
private def box8141_15_gram21_run0 : Option (Grid 12) := box8141_15_gram21_run0Rows.map Grid.ofRows
private theorem box8141_15_gram21_run0_eq : (box8141_15_gram19_right.bind (run row8141Orientation.signs 10 0x6194519896b776b16194a18496b7b19476b1b491)) = box8141_15_gram21_run0 := by decide +kernel

private theorem box8141_15_gram21_run : box8141_15_gram19_right.bind (run row8141Orientation.signs 10 0x6194519896b776b16194a18496b7b19476b1b491) = box8141_15_gram21_run0 :=
  box8141_15_gram21_run0_eq

private def box8141_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram21_run0 0 0 1 7 (79625969578693) false).map Grid.toRows)
private def box8141_15_gram21_left : Option (Grid 12) := box8141_15_gram21_leftRows.map Grid.ofRows
private theorem box8141_15_gram21_left_eq : splitChild? row8141Orientation.signs box8141_15_gram21_run0 0 0 1 7 (79625969578693) false = box8141_15_gram21_left := by decide +kernel

private def box8141_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram21_run0 0 0 1 7 (79625969578693) true).map Grid.toRows)
private def box8141_15_gram21_right : Option (Grid 12) := box8141_15_gram21_rightRows.map Grid.ofRows
private theorem box8141_15_gram21_right_eq : splitChild? row8141Orientation.signs box8141_15_gram21_run0 0 0 1 7 (79625969578693) true = box8141_15_gram21_right := by decide +kernel

private def box8141_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram21_left.bind (run row8141Orientation.signs 32 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9a9b8a1b874a896b793b763b7a48772b6a1b561946174b86498648764816476b1b4919671b37143714071b26151ba76b996b7b19796746174b17376b174917031))).map Grid.toRows)
private def box8141_15_gram22_run0 : Option (Grid 12) := box8141_15_gram22_run0Rows.map Grid.ofRows
private theorem box8141_15_gram22_run0_eq : (box8141_15_gram21_left.bind (run row8141Orientation.signs 32 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9a9b8a1b874a896b793b763b7a48772b6a1b561946174b86498648764816476b1b4919671b37143714071b26151ba76b996b7b19796746174b17376b174917031)) = box8141_15_gram22_run0 := by decide +kernel

private def box8141_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram22_run0.bind (run row8141Orientation.signs 15 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9))).map Grid.toRows)
private def box8141_15_gram22_run32 : Option (Grid 12) := box8141_15_gram22_run32Rows.map Grid.ofRows
private theorem box8141_15_gram22_run32_eq : (box8141_15_gram22_run0.bind (run row8141Orientation.signs 15 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9)) = box8141_15_gram22_run32 := by decide +kernel

private theorem box8141_15_gram22_run : box8141_15_gram21_left.bind (run row8141Orientation.signs 47 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9a9b8a1b874a896b793b763b7a48772b6a1b561946174b86498648764816476b1b4919671b37143714071b26151ba76b996b7b19796746174b17376b174917031) = box8141_15_gram22_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9a9b8a1b874a896b793b763b7a48772b6a1b561946174b86498648764816476b1b4919671b37143714071b26151ba76b996b7b19796746174b17376b174917031 box8141_15_gram22_run0_eq (box8141_15_gram22_run32_eq)

def box8141_15_gram22 : Tree 12 := .close 47 0x329692a5a2956394a9749674926393716371a27121707240324076b974b9a9b8a1b874a896b793b763b7a48772b6a1b561946174b86498648764816476b1b4919671b37143714071b26151ba76b996b7b19796746174b17376b174917031
private theorem box8141_15_gram22_checked : box8141_15_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram22_run (by decide +kernel)

private def box8141_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram21_right.bind (run row8141Orientation.signs 15 0x5198a184986481649641619496b776b1904150b8b173b071907140717031))).map Grid.toRows)
private def box8141_15_gram23_run0 : Option (Grid 12) := box8141_15_gram23_run0Rows.map Grid.ofRows
private theorem box8141_15_gram23_run0_eq : (box8141_15_gram21_right.bind (run row8141Orientation.signs 15 0x5198a184986481649641619496b776b1904150b8b173b071907140717031)) = box8141_15_gram23_run0 := by decide +kernel

private theorem box8141_15_gram23_run : box8141_15_gram21_right.bind (run row8141Orientation.signs 15 0x5198a184986481649641619496b776b1904150b8b173b071907140717031) = box8141_15_gram23_run0 :=
  box8141_15_gram23_run0_eq

private def box8141_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram23_run0 0 0 1 9 (113265037048184) false).map Grid.toRows)
private def box8141_15_gram23_left : Option (Grid 12) := box8141_15_gram23_leftRows.map Grid.ofRows
private theorem box8141_15_gram23_left_eq : splitChild? row8141Orientation.signs box8141_15_gram23_run0 0 0 1 9 (113265037048184) false = box8141_15_gram23_left := by decide +kernel

private def box8141_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram23_run0 0 0 1 9 (113265037048184) true).map Grid.toRows)
private def box8141_15_gram23_right : Option (Grid 12) := box8141_15_gram23_rightRows.map Grid.ofRows
private theorem box8141_15_gram23_right_eq : splitChild? row8141Orientation.signs box8141_15_gram23_run0 0 0 1 9 (113265037048184) true = box8141_15_gram23_right := by decide +kernel

private def box8141_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram23_left.bind (run row8141Orientation.signs 25 0x712021a7a18772b6b2a5a1848764816476b1ba71a271219092407240a1b8b197a1b561946174749140919071904190315190))).map Grid.toRows)
private def box8141_15_gram24_run0 : Option (Grid 12) := box8141_15_gram24_run0Rows.map Grid.ofRows
private theorem box8141_15_gram24_run0_eq : (box8141_15_gram23_left.bind (run row8141Orientation.signs 25 0x712021a7a18772b6b2a5a1848764816476b1ba71a271219092407240a1b8b197a1b561946174749140919071904190315190)) = box8141_15_gram24_run0 := by decide +kernel

private theorem box8141_15_gram24_run : box8141_15_gram23_left.bind (run row8141Orientation.signs 25 0x712021a7a18772b6b2a5a1848764816476b1ba71a271219092407240a1b8b197a1b561946174749140919071904190315190) = box8141_15_gram24_run0 :=
  box8141_15_gram24_run0_eq

def box8141_15_gram24 : Tree 12 := .close 25 0x712021a7a18772b6b2a5a1848764816476b1ba71a271219092407240a1b8b197a1b561946174749140919071904190315190
private theorem box8141_15_gram24_checked : box8141_15_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram24_run (by decide +kernel)

private def box8141_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram23_right.bind (run row8141Orientation.signs 32 0x605265915091652151902170724051ba509896b7a18772b6b2a5619496746174607498648764506276b18091ba71a2719071407121406520a1b874a896b7a1b5617490746074876476b14071726151905198b197967474919071))).map Grid.toRows)
private def box8141_15_gram25_run0 : Option (Grid 12) := box8141_15_gram25_run0Rows.map Grid.ofRows
private theorem box8141_15_gram25_run0_eq : (box8141_15_gram23_right.bind (run row8141Orientation.signs 32 0x605265915091652151902170724051ba509896b7a18772b6b2a5619496746174607498648764506276b18091ba71a2719071407121406520a1b874a896b7a1b5617490746074876476b14071726151905198b197967474919071)) = box8141_15_gram25_run0 := by decide +kernel

private def box8141_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram25_run0.bind (run row8141Orientation.signs 13 0x605265915091652151902170724051ba509896b7a18772b6b2a5))).map Grid.toRows)
private def box8141_15_gram25_run32 : Option (Grid 12) := box8141_15_gram25_run32Rows.map Grid.ofRows
private theorem box8141_15_gram25_run32_eq : (box8141_15_gram25_run0.bind (run row8141Orientation.signs 13 0x605265915091652151902170724051ba509896b7a18772b6b2a5)) = box8141_15_gram25_run32 := by decide +kernel

private theorem box8141_15_gram25_run : box8141_15_gram23_right.bind (run row8141Orientation.signs 45 0x605265915091652151902170724051ba509896b7a18772b6b2a5619496746174607498648764506276b18091ba71a2719071407121406520a1b874a896b7a1b5617490746074876476b14071726151905198b197967474919071) = box8141_15_gram25_run32 :=
  run_from_eq row8141Orientation.signs 32 13 0x605265915091652151902170724051ba509896b7a18772b6b2a5619496746174607498648764506276b18091ba71a2719071407121406520a1b874a896b7a1b5617490746074876476b14071726151905198b197967474919071 box8141_15_gram25_run0_eq (box8141_15_gram25_run32_eq)

def box8141_15_gram25 : Tree 12 := .close 45 0x605265915091652151902170724051ba509896b7a18772b6b2a5619496746174607498648764506276b18091ba71a2719071407121406520a1b874a896b7a1b5617490746074876476b14071726151905198b197967474919071
private theorem box8141_15_gram25_checked : box8141_15_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram25_run (by decide +kernel)

def box8141_15_gram23 : Tree 12 := .split 15 0x5198a184986481649641619496b776b1904150b8b173b071907140717031 1 9 (113265037048184) box8141_15_gram24 box8141_15_gram25
private theorem box8141_15_gram23_checked : box8141_15_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram23_run box8141_15_gram23_left_eq box8141_15_gram23_right_eq box8141_15_gram24_checked box8141_15_gram25_checked

def box8141_15_gram21 : Tree 12 := .split 10 0x6194519896b776b16194a18496b7b19476b1b491 1 7 (79625969578693) box8141_15_gram22 box8141_15_gram23
private theorem box8141_15_gram21_checked : box8141_15_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram21_run box8141_15_gram21_left_eq box8141_15_gram21_right_eq box8141_15_gram22_checked box8141_15_gram23_checked

def box8141_15_gram19 : Tree 12 := .split 5 0xb173b471b37040717031 1 9 (110898905313823) box8141_15_gram20 box8141_15_gram21
private theorem box8141_15_gram19_checked : box8141_15_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram19_run box8141_15_gram19_left_eq box8141_15_gram19_right_eq box8141_15_gram20_checked box8141_15_gram21_checked

def box8141_15_gram17 : Tree 12 := .split 52 0xb19896b7b496619498648164b17376b1b071b370b19896b761949864b17376b1b071b370b19896b78164b17376b1b0719641b370b19861949864816496b7619476b1b0719641b19896b7619496b176b181b951b8b173b3706370b071b198b098b097809190419031 1 7 (76309329737020) box8141_15_gram18 box8141_15_gram19
theorem box8141_15_gram17_checked : box8141_15_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram17_run box8141_15_gram17_left_eq box8141_15_gram17_right_eq box8141_15_gram18_checked box8141_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
