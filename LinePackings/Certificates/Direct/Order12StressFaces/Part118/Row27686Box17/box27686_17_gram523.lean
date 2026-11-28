module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram499_right.bind (run row27686Orientation.signs 32 0x5273213063203210437575a371a32173605254a173a1537150312130321075a352a350a3a2735273a17373a1a3715371954192302130321075a371a3a1732173a07354a173a1a471a371a931a031a32121303210))).map Grid.toRows)
private def box27686_17_gram523_run0 : Option (Grid 12) := box27686_17_gram523_run0Rows.map Grid.ofRows
private theorem box27686_17_gram523_run0_eq : (box27686_17_gram499_right.bind (run row27686Orientation.signs 32 0x5273213063203210437575a371a32173605254a173a1537150312130321075a352a350a3a2735273a17373a1a3715371954192302130321075a371a3a1732173a07354a173a1a471a371a931a031a32121303210)) = box27686_17_gram523_run0 := by decide +kernel

private def box27686_17_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram523_run0.bind (run row27686Orientation.signs 10 0x5273213063203210437575a371a32173605254a1))).map Grid.toRows)
private def box27686_17_gram523_run32 : Option (Grid 12) := box27686_17_gram523_run32Rows.map Grid.ofRows
private theorem box27686_17_gram523_run32_eq : (box27686_17_gram523_run0.bind (run row27686Orientation.signs 10 0x5273213063203210437575a371a32173605254a1)) = box27686_17_gram523_run32 := by decide +kernel

private theorem box27686_17_gram523_run : box27686_17_gram499_right.bind (run row27686Orientation.signs 42 0x5273213063203210437575a371a32173605254a173a1537150312130321075a352a350a3a2735273a17373a1a3715371954192302130321075a371a3a1732173a07354a173a1a471a371a931a031a32121303210) = box27686_17_gram523_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x5273213063203210437575a371a32173605254a173a1537150312130321075a352a350a3a2735273a17373a1a3715371954192302130321075a371a3a1732173a07354a173a1a471a371a931a031a32121303210 box27686_17_gram523_run0_eq (box27686_17_gram523_run32_eq)

private def box27686_17_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram523_run32 0 0 3 7 (-2898391540210) false).map Grid.toRows)
private def box27686_17_gram523_left : Option (Grid 12) := box27686_17_gram523_leftRows.map Grid.ofRows
private theorem box27686_17_gram523_left_eq : splitChild? row27686Orientation.signs box27686_17_gram523_run32 0 0 3 7 (-2898391540210) false = box27686_17_gram523_left := by decide +kernel

private def box27686_17_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram523_run32 0 0 3 7 (-2898391540210) true).map Grid.toRows)
private def box27686_17_gram523_right : Option (Grid 12) := box27686_17_gram523_rightRows.map Grid.ofRows
private theorem box27686_17_gram523_right_eq : splitChild? row27686Orientation.signs box27686_17_gram523_run32 0 0 3 7 (-2898391540210) true = box27686_17_gram523_right := by decide +kernel

private def box27686_17_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram523_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a953975395439143605273a1a4715471a37153714371a031703150314031a621a9402130321061a575a352a371a350a3a273a1732173a073a65363527032a37153714371703121303210))).map Grid.toRows)
private def box27686_17_gram524_run0 : Option (Grid 12) := box27686_17_gram524_run0Rows.map Grid.ofRows
private theorem box27686_17_gram524_run0_eq : (box27686_17_gram523_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a953975395439143605273a1a4715471a37153714371a031703150314031a621a9402130321061a575a352a371a350a3a273a1732173a073a65363527032a37153714371703121303210)) = box27686_17_gram524_run0 := by decide +kernel

private def box27686_17_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram524_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a9539753954391436052))).map Grid.toRows)
private def box27686_17_gram524_run32 : Option (Grid 12) := box27686_17_gram524_run32Rows.map Grid.ofRows
private theorem box27686_17_gram524_run32_eq : (box27686_17_gram524_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a9539753954391436052)) = box27686_17_gram524_run32 := by decide +kernel

private def box27686_17_gram524_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram524_run32.bind (run row27686Orientation.signs 2 0x529696a5))).map Grid.toRows)
private def box27686_17_gram524_run64 : Option (Grid 12) := box27686_17_gram524_run64Rows.map Grid.ofRows
private theorem box27686_17_gram524_run64_eq : (box27686_17_gram524_run32.bind (run row27686Orientation.signs 2 0x529696a5)) = box27686_17_gram524_run64 := by decide +kernel

private theorem box27686_17_gram524_run : box27686_17_gram523_left.bind (run row27686Orientation.signs 66 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a953975395439143605273a1a4715471a37153714371a031703150314031a621a9402130321061a575a352a371a350a3a273a1732173a073a65363527032a37153714371703121303210) = box27686_17_gram524_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a953975395439143605273a1a4715471a37153714371a031703150314031a621a9402130321061a575a352a371a350a3a273a1732173a073a65363527032a37153714371703121303210 box27686_17_gram524_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a9539753954391436052 box27686_17_gram524_run32_eq (box27686_17_gram524_run64_eq))

def box27686_17_gram524 : Tree 12 := .close 66 0x529696a5957492a3a69397539562965263525471a621632192a0a94095409610321061a5957475a352a390a350a3a2735273a1732173a0735073a953975395439143605273a1a4715471a37153714371a031703150314031a621a9402130321061a575a352a371a350a3a273a1732173a073a65363527032a37153714371703121303210
private theorem box27686_17_gram524_checked : box27686_17_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram524_run (by decide +kernel)

private def box27686_17_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram523_right.bind (run row27686Orientation.signs 22 0x91402130321061a52173a65363525371a03140312130321043a7a6755273a17321732130321075a3217376a2))).map Grid.toRows)
private def box27686_17_gram525_run0 : Option (Grid 12) := box27686_17_gram525_run0Rows.map Grid.ofRows
private theorem box27686_17_gram525_run0_eq : (box27686_17_gram523_right.bind (run row27686Orientation.signs 22 0x91402130321061a52173a65363525371a03140312130321043a7a6755273a17321732130321075a3217376a2)) = box27686_17_gram525_run0 := by decide +kernel

private theorem box27686_17_gram525_run : box27686_17_gram523_right.bind (run row27686Orientation.signs 22 0x91402130321061a52173a65363525371a03140312130321043a7a6755273a17321732130321075a3217376a2) = box27686_17_gram525_run0 :=
  box27686_17_gram525_run0_eq

private def box27686_17_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram525_run0 0 0 1 7 (-54368177626103) false).map Grid.toRows)
private def box27686_17_gram525_left : Option (Grid 12) := box27686_17_gram525_leftRows.map Grid.ofRows
private theorem box27686_17_gram525_left_eq : splitChild? row27686Orientation.signs box27686_17_gram525_run0 0 0 1 7 (-54368177626103) false = box27686_17_gram525_left := by decide +kernel

private def box27686_17_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram525_run0 0 0 1 7 (-54368177626103) true).map Grid.toRows)
private def box27686_17_gram525_right : Option (Grid 12) := box27686_17_gram525_rightRows.map Grid.ofRows
private theorem box27686_17_gram525_right_eq : splitChild? row27686Orientation.signs box27686_17_gram525_run0 0 0 1 7 (-54368177626103) true = box27686_17_gram525_right := by decide +kernel

private def box27686_17_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram525_left.bind (run row27686Orientation.signs 32 0x956292a390a36052a940961090a350314031a94043a761a58273527391436052a47154715371a03150314031a62143a787a375a3a273a173a073a471a3715371437170313210))).map Grid.toRows)
private def box27686_17_gram526_run0 : Option (Grid 12) := box27686_17_gram526_run0Rows.map Grid.ofRows
private theorem box27686_17_gram526_run0_eq : (box27686_17_gram525_left.bind (run row27686Orientation.signs 32 0x956292a390a36052a940961090a350314031a94043a761a58273527391436052a47154715371a03150314031a62143a787a375a3a273a173a073a471a3715371437170313210)) = box27686_17_gram526_run0 := by decide +kernel

private def box27686_17_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram526_run0.bind (run row27686Orientation.signs 3 0x956292a390a3))).map Grid.toRows)
private def box27686_17_gram526_run32 : Option (Grid 12) := box27686_17_gram526_run32Rows.map Grid.ofRows
private theorem box27686_17_gram526_run32_eq : (box27686_17_gram526_run0.bind (run row27686Orientation.signs 3 0x956292a390a3)) = box27686_17_gram526_run32 := by decide +kernel

private theorem box27686_17_gram526_run : box27686_17_gram525_left.bind (run row27686Orientation.signs 35 0x956292a390a36052a940961090a350314031a94043a761a58273527391436052a47154715371a03150314031a62143a787a375a3a273a173a073a471a3715371437170313210) = box27686_17_gram526_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x956292a390a36052a940961090a350314031a94043a761a58273527391436052a47154715371a03150314031a62143a787a375a3a273a173a073a471a3715371437170313210 box27686_17_gram526_run0_eq (box27686_17_gram526_run32_eq)

private def box27686_17_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram526_run32 0 0 1 10 (156947367165291) false).map Grid.toRows)
private def box27686_17_gram526_left : Option (Grid 12) := box27686_17_gram526_leftRows.map Grid.ofRows
private theorem box27686_17_gram526_left_eq : splitChild? row27686Orientation.signs box27686_17_gram526_run32 0 0 1 10 (156947367165291) false = box27686_17_gram526_left := by decide +kernel

private def box27686_17_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram526_run32 0 0 1 10 (156947367165291) true).map Grid.toRows)
private def box27686_17_gram526_right : Option (Grid 12) := box27686_17_gram526_rightRows.map Grid.ofRows
private theorem box27686_17_gram526_right_eq : splitChild? row27686Orientation.signs box27686_17_gram526_run32 0 0 1 10 (156947367165291) true = box27686_17_gram526_right := by decide +kernel

private def box27686_17_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram526_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6965286b996b898b692a3965292a0a9409840954086b998b692a390a39652847140318621632192a0a94098409540961084a743a761a580a350a3807387a182a1a471a031a621))).map Grid.toRows)
private def box27686_17_gram527_run0 : Option (Grid 12) := box27686_17_gram527_run0Rows.map Grid.ofRows
private theorem box27686_17_gram527_run0_eq : (box27686_17_gram526_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6965286b996b898b692a3965292a0a9409840954086b998b692a390a39652847140318621632192a0a94098409540961084a743a761a580a350a3807387a182a1a471a031a621)) = box27686_17_gram527_run0 := by decide +kernel

private def box27686_17_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram527_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6965286b996b8))).map Grid.toRows)
private def box27686_17_gram527_run32 : Option (Grid 12) := box27686_17_gram527_run32Rows.map Grid.ofRows
private theorem box27686_17_gram527_run32_eq : (box27686_17_gram527_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6965286b996b8)) = box27686_17_gram527_run32 := by decide +kernel

private theorem box27686_17_gram527_run : box27686_17_gram526_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6965286b996b898b692a3965292a0a9409840954086b998b692a390a39652847140318621632192a0a94098409540961084a743a761a580a350a3807387a182a1a471a031a621) = box27686_17_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6965286b996b898b692a3965292a0a9409840954086b998b692a390a39652847140318621632192a0a94098409540961084a743a761a580a350a3807387a182a1a471a031a621 box27686_17_gram527_run0_eq (box27686_17_gram527_run32_eq)

def box27686_17_gram527 : Tree 12 := .close 39 0x63b996b8b39898b6965286b996b898b692a3965292a0a9409840954086b998b692a390a39652847140318621632192a0a94098409540961084a743a761a580a350a3807387a182a1a471a031a621
private theorem box27686_17_gram527_checked : box27686_17_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram527_run (by decide +kernel)

private def box27686_17_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram526_right.bind (run row27686Orientation.signs 32 0x605460a350a3a6936493a073a953a6536453964395436492635264325471a371537143714231a031703140316321321063b943a7b375b79497a375a392a352a371a321a3b783a273527387a173a1a471a371))).map Grid.toRows)
private def box27686_17_gram528_run0 : Option (Grid 12) := box27686_17_gram528_run0Rows.map Grid.ofRows
private theorem box27686_17_gram528_run0_eq : (box27686_17_gram526_right.bind (run row27686Orientation.signs 32 0x605460a350a3a6936493a073a953a6536453964395436492635264325471a371537143714231a031703140316321321063b943a7b375b79497a375a392a352a371a321a3b783a273527387a173a1a471a371)) = box27686_17_gram528_run0 := by decide +kernel

private def box27686_17_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram528_run0.bind (run row27686Orientation.signs 9 0x605460a350a3a6936493a073a953a6536453))).map Grid.toRows)
private def box27686_17_gram528_run32 : Option (Grid 12) := box27686_17_gram528_run32Rows.map Grid.ofRows
private theorem box27686_17_gram528_run32_eq : (box27686_17_gram528_run0.bind (run row27686Orientation.signs 9 0x605460a350a3a6936493a073a953a6536453)) = box27686_17_gram528_run32 := by decide +kernel

private theorem box27686_17_gram528_run : box27686_17_gram526_right.bind (run row27686Orientation.signs 41 0x605460a350a3a6936493a073a953a6536453964395436492635264325471a371537143714231a031703140316321321063b943a7b375b79497a375a392a352a371a321a3b783a273527387a173a1a471a371) = box27686_17_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x605460a350a3a6936493a073a953a6536453964395436492635264325471a371537143714231a031703140316321321063b943a7b375b79497a375a392a352a371a321a3b783a273527387a173a1a471a371 box27686_17_gram528_run0_eq (box27686_17_gram528_run32_eq)

def box27686_17_gram528 : Tree 12 := .close 41 0x605460a350a3a6936493a073a953a6536453964395436492635264325471a371537143714231a031703140316321321063b943a7b375b79497a375a392a352a371a321a3b783a273527387a173a1a471a371
private theorem box27686_17_gram528_checked : box27686_17_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram528_run (by decide +kernel)

def box27686_17_gram526 : Tree 12 := .split 35 0x956292a390a36052a940961090a350314031a94043a761a58273527391436052a47154715371a03150314031a62143a787a375a3a273a173a073a471a3715371437170313210 1 10 (156947367165291) box27686_17_gram527 box27686_17_gram528
private theorem box27686_17_gram526_checked : box27686_17_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram526_run box27686_17_gram526_left_eq box27686_17_gram526_right_eq box27686_17_gram527_checked box27686_17_gram528_checked

private def box27686_17_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram525_right.bind (run row27686Orientation.signs 32 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b16276325371a0315031403176216021a9402130321043a781a7b37563756175b79487a375a380a3b783a1732173a073807387a1a471a37153714371973170317621))).map Grid.toRows)
private def box27686_17_gram529_run0 : Option (Grid 12) := box27686_17_gram529_run0Rows.map Grid.ofRows
private theorem box27686_17_gram529_run0_eq : (box27686_17_gram525_right.bind (run row27686Orientation.signs 32 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b16276325371a0315031403176216021a9402130321043a781a7b37563756175b79487a375a380a3b783a1732173a073807387a1a471a37153714371973170317621)) = box27686_17_gram529_run0 := by decide +kernel

private def box27686_17_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram529_run0.bind (run row27686Orientation.signs 25 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b162))).map Grid.toRows)
private def box27686_17_gram529_run32 : Option (Grid 12) := box27686_17_gram529_run32Rows.map Grid.ofRows
private theorem box27686_17_gram529_run32_eq : (box27686_17_gram529_run0.bind (run row27686Orientation.signs 25 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b162)) = box27686_17_gram529_run32 := by decide +kernel

private theorem box27686_17_gram529_run : box27686_17_gram525_right.bind (run row27686Orientation.signs 57 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b16276325371a0315031403176216021a9402130321043a781a7b37563756175b79487a375a380a3b783a1732173a073807387a1a471a37153714371973170317621) = box27686_17_gram529_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b16276325371a0315031403176216021a9402130321043a781a7b37563756175b79487a375a380a3b783a1732173a073807387a1a471a37153714371973170317621 box27686_17_gram529_run0_eq (box27686_17_gram529_run32_eq)

def box27686_17_gram529 : Tree 12 := .close 57 0xb753b562b781b2818271b761b261b7a0ba90a940213032106175b265b06590a350a3b193b083b5738273527391436072b16276325371a0315031403176216021a9402130321043a781a7b37563756175b79487a375a380a3b783a1732173a073807387a1a471a37153714371973170317621
private theorem box27686_17_gram529_checked : box27686_17_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram525_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram529_run (by decide +kernel)

def box27686_17_gram525 : Tree 12 := .split 22 0x91402130321061a52173a65363525371a03140312130321043a7a6755273a17321732130321075a3217376a2 1 7 (-54368177626103) box27686_17_gram526 box27686_17_gram529
private theorem box27686_17_gram525_checked : box27686_17_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram525_run box27686_17_gram525_left_eq box27686_17_gram525_right_eq box27686_17_gram526_checked box27686_17_gram529_checked

def box27686_17_gram523 : Tree 12 := .split 42 0x5273213063203210437575a371a32173605254a173a1537150312130321075a352a350a3a2735273a17373a1a3715371954192302130321075a371a3a1732173a07354a173a1a471a371a931a031a32121303210 3 7 (-2898391540210) box27686_17_gram524 box27686_17_gram525
theorem box27686_17_gram523_checked : box27686_17_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram523_run box27686_17_gram523_left_eq box27686_17_gram523_right_eq box27686_17_gram524_checked box27686_17_gram525_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
