module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram0_left.bind (run row27924Orientation.signs 14 0x32109283213032102130321050212130321021303210213082713271))).map Grid.toRows)
private def box27924_15_gram1_run0 : Option (Grid 12) := box27924_15_gram1_run0Rows.map Grid.ofRows
private theorem box27924_15_gram1_run0_eq : (box27924_15_gram0_left.bind (run row27924Orientation.signs 14 0x32109283213032102130321050212130321021303210213082713271)) = box27924_15_gram1_run0 := by decide +kernel

private theorem box27924_15_gram1_run : box27924_15_gram0_left.bind (run row27924Orientation.signs 14 0x32109283213032102130321050212130321021303210213082713271) = box27924_15_gram1_run0 :=
  box27924_15_gram1_run0_eq

private def box27924_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram1_run0 0 0 3 7 (67478349516528) false).map Grid.toRows)
private def box27924_15_gram1_left : Option (Grid 12) := box27924_15_gram1_leftRows.map Grid.ofRows
private theorem box27924_15_gram1_left_eq : splitChild? row27924Orientation.signs box27924_15_gram1_run0 0 0 3 7 (67478349516528) false = box27924_15_gram1_left := by decide +kernel

private def box27924_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram1_run0 0 0 3 7 (67478349516528) true).map Grid.toRows)
private def box27924_15_gram1_right : Option (Grid 12) := box27924_15_gram1_rightRows.map Grid.ofRows
private theorem box27924_15_gram1_right_eq : splitChild? row27924Orientation.signs box27924_15_gram1_run0 0 0 3 7 (67478349516528) true = box27924_15_gram1_right := by decide +kernel

private theorem box27924_15_gram2_run : box27924_15_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_15_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_15_gram1_left

private def box27924_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram1_left 0 0 1 7 (-143093612860552) false).map Grid.toRows)
private def box27924_15_gram2_left : Option (Grid 12) := box27924_15_gram2_leftRows.map Grid.ofRows
private theorem box27924_15_gram2_left_eq : splitChild? row27924Orientation.signs box27924_15_gram1_left 0 0 1 7 (-143093612860552) false = box27924_15_gram2_left := by decide +kernel

private def box27924_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram1_left 0 0 1 7 (-143093612860552) true).map Grid.toRows)
private def box27924_15_gram2_right : Option (Grid 12) := box27924_15_gram2_rightRows.map Grid.ofRows
private theorem box27924_15_gram2_right_eq : splitChild? row27924Orientation.signs box27924_15_gram1_left 0 0 1 7 (-143093612860552) true = box27924_15_gram2_right := by decide +kernel

private def box27924_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram2_left.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_15_gram3_run0 : Option (Grid 12) := box27924_15_gram3_run0Rows.map Grid.ofRows
private theorem box27924_15_gram3_run0_eq : (box27924_15_gram2_left.bind (run row27924Orientation.signs 1 0x3271)) = box27924_15_gram3_run0 := by decide +kernel

private theorem box27924_15_gram3_run : box27924_15_gram2_left.bind (run row27924Orientation.signs 1 0x3271) = box27924_15_gram3_run0 :=
  box27924_15_gram3_run0_eq

def box27924_15_gram3 : Tree 12 := .close 1 0x3271
private theorem box27924_15_gram3_checked : box27924_15_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram3_run (by decide +kernel)

private def box27924_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram2_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_15_gram4_run0 : Option (Grid 12) := box27924_15_gram4_run0Rows.map Grid.ofRows
private theorem box27924_15_gram4_run0_eq : (box27924_15_gram2_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_15_gram4_run0 := by decide +kernel

private theorem box27924_15_gram4_run : box27924_15_gram2_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_15_gram4_run0 :=
  box27924_15_gram4_run0_eq

private def box27924_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram4_run0 0 0 3 7 (48677360735065) false).map Grid.toRows)
private def box27924_15_gram4_left : Option (Grid 12) := box27924_15_gram4_leftRows.map Grid.ofRows
private theorem box27924_15_gram4_left_eq : splitChild? row27924Orientation.signs box27924_15_gram4_run0 0 0 3 7 (48677360735065) false = box27924_15_gram4_left := by decide +kernel

private def box27924_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram4_run0 0 0 3 7 (48677360735065) true).map Grid.toRows)
private def box27924_15_gram4_right : Option (Grid 12) := box27924_15_gram4_rightRows.map Grid.ofRows
private theorem box27924_15_gram4_right_eq : splitChild? row27924Orientation.signs box27924_15_gram4_run0 0 0 3 7 (48677360735065) true = box27924_15_gram4_right := by decide +kernel

private def box27924_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram4_left.bind (run row27924Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27924_15_gram5_run0 : Option (Grid 12) := box27924_15_gram5_run0Rows.map Grid.ofRows
private theorem box27924_15_gram5_run0_eq : (box27924_15_gram4_left.bind (run row27924Orientation.signs 1 0x4350)) = box27924_15_gram5_run0 := by decide +kernel

private theorem box27924_15_gram5_run : box27924_15_gram4_left.bind (run row27924Orientation.signs 1 0x4350) = box27924_15_gram5_run0 :=
  box27924_15_gram5_run0_eq

private def box27924_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram5_run0 0 0 1 7 (-127839878783311) false).map Grid.toRows)
private def box27924_15_gram5_left : Option (Grid 12) := box27924_15_gram5_leftRows.map Grid.ofRows
private theorem box27924_15_gram5_left_eq : splitChild? row27924Orientation.signs box27924_15_gram5_run0 0 0 1 7 (-127839878783311) false = box27924_15_gram5_left := by decide +kernel

private def box27924_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram5_run0 0 0 1 7 (-127839878783311) true).map Grid.toRows)
private def box27924_15_gram5_right : Option (Grid 12) := box27924_15_gram5_rightRows.map Grid.ofRows
private theorem box27924_15_gram5_right_eq : splitChild? row27924Orientation.signs box27924_15_gram5_run0 0 0 1 7 (-127839878783311) true = box27924_15_gram5_right := by decide +kernel

private def box27924_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram5_left.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b36352732153212130321065b3527365325321213063203210527360524251a54185415041423140315321435021303210b175527321735073b75386726352547153714371827132717031))).map Grid.toRows)
private def box27924_15_gram6_run0 : Option (Grid 12) := box27924_15_gram6_run0Rows.map Grid.ofRows
private theorem box27924_15_gram6_run0_eq : (box27924_15_gram5_left.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b36352732153212130321065b3527365325321213063203210527360524251a54185415041423140315321435021303210b175527321735073b75386726352547153714371827132717031)) = box27924_15_gram6_run0 := by decide +kernel

private def box27924_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram6_run0.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b363527321532121303210))).map Grid.toRows)
private def box27924_15_gram6_run32 : Option (Grid 12) := box27924_15_gram6_run32Rows.map Grid.ofRows
private theorem box27924_15_gram6_run32_eq : (box27924_15_gram6_run0.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b363527321532121303210)) = box27924_15_gram6_run32 := by decide +kernel

private def box27924_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram6_run32.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a28142514231862173214350))).map Grid.toRows)
private def box27924_15_gram6_run64 : Option (Grid 12) := box27924_15_gram6_run64Rows.map Grid.ofRows
private theorem box27924_15_gram6_run64_eq : (box27924_15_gram6_run32.bind (run row27924Orientation.signs 32 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a28142514231862173214350)) = box27924_15_gram6_run64 := by decide +kernel

private def box27924_15_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram6_run64.bind (run row27924Orientation.signs 8 0xb192b152913292a1b261a265a1746174))).map Grid.toRows)
private def box27924_15_gram6_run96 : Option (Grid 12) := box27924_15_gram6_run96Rows.map Grid.ofRows
private theorem box27924_15_gram6_run96_eq : (box27924_15_gram6_run64.bind (run row27924Orientation.signs 8 0xb192b152913292a1b261a265a1746174)) = box27924_15_gram6_run96 := by decide +kernel

private theorem box27924_15_gram6_run : box27924_15_gram5_left.bind (run row27924Orientation.signs 104 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b36352732153212130321065b3527365325321213063203210527360524251a54185415041423140315321435021303210b175527321735073b75386726352547153714371827132717031) = box27924_15_gram6_run96 :=
  run_from_eq row27924Orientation.signs 32 72 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b36352732153212130321065b3527365325321213063203210527360524251a54185415041423140315321435021303210b175527321735073b75386726352547153714371827132717031 box27924_15_gram6_run0_eq (run_from_eq row27924Orientation.signs 32 40 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b363527321532121303210 box27924_15_gram6_run32_eq (run_from_eq row27924Orientation.signs 32 8 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a28142514231862173214350 box27924_15_gram6_run64_eq (box27924_15_gram6_run96_eq)))

def box27924_15_gram6 : Tree 12 := .close 104 0xb192b152913292a1b261a265a174617465b3a7939783b253a192a352635261527642a5429132a281321064a8a586a186a26586a465b392835273a253a562645263526152a2814251423186217321435021303210a186a36586a4a58476b365b3a562645263526152a281862185217321532165b352735073b7536352615250212130321065b36352732153212130321065b3527365325321213063203210527360524251a54185415041423140315321435021303210b175527321735073b75386726352547153714371827132717031
private theorem box27924_15_gram6_checked : box27924_15_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram6_run (by decide +kernel)

private def box27924_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram5_right.bind (run row27924Orientation.signs 11 0x91536052a541534152735073b2535471537143717031))).map Grid.toRows)
private def box27924_15_gram7_run0 : Option (Grid 12) := box27924_15_gram7_run0Rows.map Grid.ofRows
private theorem box27924_15_gram7_run0_eq : (box27924_15_gram5_right.bind (run row27924Orientation.signs 11 0x91536052a541534152735073b2535471537143717031)) = box27924_15_gram7_run0 := by decide +kernel

private theorem box27924_15_gram7_run : box27924_15_gram5_right.bind (run row27924Orientation.signs 11 0x91536052a541534152735073b2535471537143717031) = box27924_15_gram7_run0 :=
  box27924_15_gram7_run0_eq

private def box27924_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram7_run0 0 0 3 7 (39276866344333) false).map Grid.toRows)
private def box27924_15_gram7_left : Option (Grid 12) := box27924_15_gram7_leftRows.map Grid.ofRows
private theorem box27924_15_gram7_left_eq : splitChild? row27924Orientation.signs box27924_15_gram7_run0 0 0 3 7 (39276866344333) false = box27924_15_gram7_left := by decide +kernel

private def box27924_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram7_run0 0 0 3 7 (39276866344333) true).map Grid.toRows)
private def box27924_15_gram7_right : Option (Grid 12) := box27924_15_gram7_rightRows.map Grid.ofRows
private theorem box27924_15_gram7_right_eq : splitChild? row27924Orientation.signs box27924_15_gram7_run0 0 0 3 7 (39276866344333) true = box27924_15_gram7_right := by decide +kernel

private def box27924_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram7_left.bind (run row27924Orientation.signs 32 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3b7536352b39765b3b7536352b39765b3b753635265b3635265b36320b397a584957385735273b75365b2635260525341b3979783b27352735073b75343717031))).map Grid.toRows)
private def box27924_15_gram8_run0 : Option (Grid 12) := box27924_15_gram8_run0Rows.map Grid.ofRows
private theorem box27924_15_gram8_run0_eq : (box27924_15_gram7_left.bind (run row27924Orientation.signs 32 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3b7536352b39765b3b7536352b39765b3b753635265b3635265b36320b397a584957385735273b75365b2635260525341b3979783b27352735073b75343717031)) = box27924_15_gram8_run0 := by decide +kernel

private def box27924_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram8_run0.bind (run row27924Orientation.signs 16 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3))).map Grid.toRows)
private def box27924_15_gram8_run32 : Option (Grid 12) := box27924_15_gram8_run32Rows.map Grid.ofRows
private theorem box27924_15_gram8_run32_eq : (box27924_15_gram8_run0.bind (run row27924Orientation.signs 16 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3)) = box27924_15_gram8_run32 := by decide +kernel

private theorem box27924_15_gram8_run : box27924_15_gram7_left.bind (run row27924Orientation.signs 48 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3b7536352b39765b3b7536352b39765b3b753635265b3635265b36320b397a584957385735273b75365b2635260525341b3979783b27352735073b75343717031) = box27924_15_gram8_run32 :=
  run_from_eq row27924Orientation.signs 32 16 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3b7536352b39765b3b7536352b39765b3b753635265b3635265b36320b397a584957385735273b75365b2635260525341b3979783b27352735073b75343717031 box27924_15_gram8_run0_eq (box27924_15_gram8_run32_eq)

private def box27924_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram8_run32 0 0 1 7 (-120213011744690) false).map Grid.toRows)
private def box27924_15_gram8_left : Option (Grid 12) := box27924_15_gram8_leftRows.map Grid.ofRows
private theorem box27924_15_gram8_left_eq : splitChild? row27924Orientation.signs box27924_15_gram8_run32 0 0 1 7 (-120213011744690) false = box27924_15_gram8_left := by decide +kernel

private def box27924_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram8_run32 0 0 1 7 (-120213011744690) true).map Grid.toRows)
private def box27924_15_gram8_right : Option (Grid 12) := box27924_15_gram8_rightRows.map Grid.ofRows
private theorem box27924_15_gram8_right_eq : splitChild? row27924Orientation.signs box27924_15_gram8_run32 0 0 1 7 (-120213011744690) true = box27924_15_gram8_right := by decide +kernel

private def box27924_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram8_left.bind (run row27924Orientation.signs 32 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265a584a17465b385735273b753a592a1928672a281534121303210a7b9a5b9a265ba84a58476b365b3847392735273917321737653b453ba436352547143713271))).map Grid.toRows)
private def box27924_15_gram9_run0 : Option (Grid 12) := box27924_15_gram9_run0Rows.map Grid.ofRows
private theorem box27924_15_gram9_run0_eq : (box27924_15_gram8_left.bind (run row27924Orientation.signs 32 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265a584a17465b385735273b753a592a1928672a281534121303210a7b9a5b9a265ba84a58476b365b3847392735273917321737653b453ba436352547143713271)) = box27924_15_gram9_run0 := by decide +kernel

private def box27924_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram9_run0.bind (run row27924Orientation.signs 19 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265))).map Grid.toRows)
private def box27924_15_gram9_run32 : Option (Grid 12) := box27924_15_gram9_run32Rows.map Grid.ofRows
private theorem box27924_15_gram9_run32_eq : (box27924_15_gram9_run0.bind (run row27924Orientation.signs 19 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265)) = box27924_15_gram9_run32 := by decide +kernel

private theorem box27924_15_gram9_run : box27924_15_gram8_left.bind (run row27924Orientation.signs 51 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265a584a17465b385735273b753a592a1928672a281534121303210a7b9a5b9a265ba84a58476b365b3847392735273917321737653b453ba436352547143713271) = box27924_15_gram9_run32 :=
  run_from_eq row27924Orientation.signs 32 19 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265a584a17465b385735273b753a592a1928672a281534121303210a7b9a5b9a265ba84a58476b365b3847392735273917321737653b453ba436352547143713271 box27924_15_gram9_run0_eq (box27924_15_gram9_run32_eq)

def box27924_15_gram9 : Tree 12 := .close 51 0x21a882a5a265a17465b3a7935273a562a3526352a281a54121303210b397a58686a563a5a265a584a17465b385735273b753a592a1928672a281534121303210a7b9a5b9a265ba84a58476b365b3847392735273917321737653b453ba436352547143713271
private theorem box27924_15_gram9_checked : box27924_15_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram9_run (by decide +kernel)

private def box27924_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram8_right.bind (run row27924Orientation.signs 32 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5a365a265ba84a584a17476b365b3b8739573857392735273b7537653b45363525341a04140313270a7b9a5b9ba84a18465b384739173b4536352547143717031))).map Grid.toRows)
private def box27924_15_gram10_run0 : Option (Grid 12) := box27924_15_gram10_run0Rows.map Grid.ofRows
private theorem box27924_15_gram10_run0_eq : (box27924_15_gram8_right.bind (run row27924Orientation.signs 32 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5a365a265ba84a584a17476b365b3b8739573857392735273b7537653b45363525341a04140313270a7b9a5b9ba84a18465b384739173b4536352547143717031)) = box27924_15_gram10_run0 := by decide +kernel

private def box27924_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram10_run0.bind (run row27924Orientation.signs 26 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5))).map Grid.toRows)
private def box27924_15_gram10_run32 : Option (Grid 12) := box27924_15_gram10_run32Rows.map Grid.ofRows
private theorem box27924_15_gram10_run32_eq : (box27924_15_gram10_run0.bind (run row27924Orientation.signs 26 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5)) = box27924_15_gram10_run32 := by decide +kernel

private theorem box27924_15_gram10_run : box27924_15_gram8_right.bind (run row27924Orientation.signs 58 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5a365a265ba84a584a17476b365b3b8739573857392735273b7537653b45363525341a04140313270a7b9a5b9ba84a18465b384739173b4536352547143717031) = box27924_15_gram10_run32 :=
  run_from_eq row27924Orientation.signs 32 26 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5a365a265ba84a584a17476b365b3b8739573857392735273b7537653b45363525341a04140313270a7b9a5b9ba84a18465b384739173b4536352547143717031 box27924_15_gram10_run0_eq (box27924_15_gram10_run32_eq)

def box27924_15_gram10 : Tree 12 := .close 58 0x21a9a265a574a17465b3a793a352635292a1a740a58686a563a5a265a17465b3a592a1928672a072635292a12130a7b9b39763a5a365a265ba84a584a17476b365b3b8739573857392735273b7537653b45363525341a04140313270a7b9a5b9ba84a18465b384739173b4536352547143717031
private theorem box27924_15_gram10_checked : box27924_15_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram10_run (by decide +kernel)

def box27924_15_gram8 : Tree 12 := .split 48 0xa2b665b3ba43635265b3b873b2736352b397b475a36565b3b7536352b39765b3b7536352b39765b3b7536352b39765b3b753635265b3635265b36320b397a584957385735273b75365b2635260525341b3979783b27352735073b75343717031 1 7 (-120213011744690) box27924_15_gram9 box27924_15_gram10
private theorem box27924_15_gram8_checked : box27924_15_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram8_run box27924_15_gram8_left_eq box27924_15_gram8_right_eq box27924_15_gram9_checked box27924_15_gram10_checked

private def box27924_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram7_right.bind (run row27924Orientation.signs 32 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a18465b38573b27392738273b753ba4363528130213032108597b397b47565b3957391738073b753705365b2502121306320b39797835273b7536352437132717031))).map Grid.toRows)
private def box27924_15_gram11_run0 : Option (Grid 12) := box27924_15_gram11_run0Rows.map Grid.ofRows
private theorem box27924_15_gram11_run0_eq : (box27924_15_gram7_right.bind (run row27924Orientation.signs 32 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a18465b38573b27392738273b753ba4363528130213032108597b397b47565b3957391738073b753705365b2502121306320b39797835273b7536352437132717031)) = box27924_15_gram11_run0 := by decide +kernel

private def box27924_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram11_run0.bind (run row27924Orientation.signs 20 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a184))).map Grid.toRows)
private def box27924_15_gram11_run32 : Option (Grid 12) := box27924_15_gram11_run32Rows.map Grid.ofRows
private theorem box27924_15_gram11_run32_eq : (box27924_15_gram11_run0.bind (run row27924Orientation.signs 20 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a184)) = box27924_15_gram11_run32 := by decide +kernel

private theorem box27924_15_gram11_run : box27924_15_gram7_right.bind (run row27924Orientation.signs 52 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a18465b38573b27392738273b753ba4363528130213032108597b397b47565b3957391738073b753705365b2502121306320b39797835273b7536352437132717031) = box27924_15_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 20 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a18465b38573b27392738273b753ba4363528130213032108597b397b47565b3957391738073b753705365b2502121306320b39797835273b7536352437132717031 box27924_15_gram11_run0_eq (box27924_15_gram11_run32_eq)

def box27924_15_gram11 : Tree 12 := .close 52 0x321021a9329792a5a265a584a18465b39273a5626352a542a29142513210b3975287a2b68175a18465b38573b27392738273b753ba4363528130213032108597b397b47565b3957391738073b753705365b2502121306320b39797835273b7536352437132717031
private theorem box27924_15_gram11_checked : box27924_15_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram11_run (by decide +kernel)

def box27924_15_gram7 : Tree 12 := .split 11 0x91536052a541534152735073b2535471537143717031 3 7 (39276866344333) box27924_15_gram8 box27924_15_gram11
private theorem box27924_15_gram7_checked : box27924_15_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram7_run box27924_15_gram7_left_eq box27924_15_gram7_right_eq box27924_15_gram8_checked box27924_15_gram11_checked

def box27924_15_gram5 : Tree 12 := .split 1 0x4350 1 7 (-127839878783311) box27924_15_gram6 box27924_15_gram7
private theorem box27924_15_gram5_checked : box27924_15_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram5_run box27924_15_gram5_left_eq box27924_15_gram5_right_eq box27924_15_gram6_checked box27924_15_gram7_checked

private def box27924_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b385738521532121306320321082735273817263526052213032108273527350738672653253212130632032108273527353212130321097832173605232717031))).map Grid.toRows)
private def box27924_15_gram12_run0 : Option (Grid 12) := box27924_15_gram12_run0Rows.map Grid.ofRows
private theorem box27924_15_gram12_run0_eq : (box27924_15_gram4_right.bind (run row27924Orientation.signs 32 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b385738521532121306320321082735273817263526052213032108273527350738672653253212130632032108273527353212130321097832173605232717031)) = box27924_15_gram12_run0 := by decide +kernel

private def box27924_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b3))).map Grid.toRows)
private def box27924_15_gram12_run32 : Option (Grid 12) := box27924_15_gram12_run32Rows.map Grid.ofRows
private theorem box27924_15_gram12_run32_eq : (box27924_15_gram12_run0.bind (run row27924Orientation.signs 32 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b3)) = box27924_15_gram12_run32 := by decide +kernel

private theorem box27924_15_gram12_run : box27924_15_gram4_right.bind (run row27924Orientation.signs 64 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b385738521532121306320321082735273817263526052213032108273527350738672653253212130632032108273527353212130321097832173605232717031) = box27924_15_gram12_run32 :=
  run_from_eq row27924Orientation.signs 32 32 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b385738521532121306320321082735273817263526052213032108273527350738672653253212130632032108273527353212130321097832173605232717031 box27924_15_gram12_run0_eq (box27924_15_gram12_run32_eq)

def box27924_15_gram12 : Tree 12 := .close 64 0xa174a793a1626152a281a341435061a8a18665b3635261528621321061a85287a186a18465b38573635261525471862165b363526152713253215021528765b385738521532121306320321082735273817263526052213032108273527350738672653253212130632032108273527353212130321097832173605232717031
private theorem box27924_15_gram12_checked : box27924_15_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram12_run (by decide +kernel)

def box27924_15_gram4 : Tree 12 := .split 1 0x5471 3 7 (48677360735065) box27924_15_gram5 box27924_15_gram12
private theorem box27924_15_gram4_checked : box27924_15_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram4_run box27924_15_gram4_left_eq box27924_15_gram4_right_eq box27924_15_gram5_checked box27924_15_gram12_checked

def box27924_15_gram2 : Tree 12 := .split 0 0x0 1 7 (-143093612860552) box27924_15_gram3 box27924_15_gram4
private theorem box27924_15_gram2_checked : box27924_15_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram2_run box27924_15_gram2_left_eq box27924_15_gram2_right_eq box27924_15_gram3_checked box27924_15_gram4_checked

private def box27924_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram1_right.bind (run row27924Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27924_15_gram13_run0 : Option (Grid 12) := box27924_15_gram13_run0Rows.map Grid.ofRows
private theorem box27924_15_gram13_run0_eq : (box27924_15_gram1_right.bind (run row27924Orientation.signs 4 0x3210217332717321)) = box27924_15_gram13_run0 := by decide +kernel

private theorem box27924_15_gram13_run : box27924_15_gram1_right.bind (run row27924Orientation.signs 4 0x3210217332717321) = box27924_15_gram13_run0 :=
  box27924_15_gram13_run0_eq

def box27924_15_gram13 : Tree 12 := .close 4 0x3210217332717321
private theorem box27924_15_gram13_checked : box27924_15_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram13_run (by decide +kernel)

def box27924_15_gram1 : Tree 12 := .split 14 0x32109283213032102130321050212130321021303210213082713271 3 7 (67478349516528) box27924_15_gram2 box27924_15_gram13
theorem box27924_15_gram1_checked : box27924_15_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram1_run box27924_15_gram1_left_eq box27924_15_gram1_right_eq box27924_15_gram2_checked box27924_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
