module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2510_run : box27686_30_gram2494_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2494_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2494_right

private def box27686_30_gram2510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2494_right 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2510_left : Option (Grid 12) := box27686_30_gram2510_leftRows.map Grid.ofRows
private theorem box27686_30_gram2510_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2494_right 0 0 1 7 (-40828986136859) false = box27686_30_gram2510_left := by decide +kernel

private def box27686_30_gram2510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2494_right 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2510_right : Option (Grid 12) := box27686_30_gram2510_rightRows.map Grid.ofRows
private theorem box27686_30_gram2510_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2494_right 0 0 1 7 (-40828986136859) true = box27686_30_gram2510_right := by decide +kernel

private def box27686_30_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2510_left.bind (run row27686Orientation.signs 2 0x43a7a471))).map Grid.toRows)
private def box27686_30_gram2511_run0 : Option (Grid 12) := box27686_30_gram2511_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2511_run0_eq : (box27686_30_gram2510_left.bind (run row27686Orientation.signs 2 0x43a7a471)) = box27686_30_gram2511_run0 := by decide +kernel

private theorem box27686_30_gram2511_run : box27686_30_gram2510_left.bind (run row27686Orientation.signs 2 0x43a7a471) = box27686_30_gram2511_run0 :=
  box27686_30_gram2511_run0_eq

private def box27686_30_gram2511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2511_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2511_left : Option (Grid 12) := box27686_30_gram2511_leftRows.map Grid.ofRows
private theorem box27686_30_gram2511_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2511_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2511_left := by decide +kernel

private def box27686_30_gram2511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2511_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2511_right : Option (Grid 12) := box27686_30_gram2511_rightRows.map Grid.ofRows
private theorem box27686_30_gram2511_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2511_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2511_right := by decide +kernel

private def box27686_30_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2511_left.bind (run row27686Orientation.signs 24 0xa27382732130321021732130321021732130321095748173217354712130321087a375a32173a073a371537143717031))).map Grid.toRows)
private def box27686_30_gram2512_run0 : Option (Grid 12) := box27686_30_gram2512_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2512_run0_eq : (box27686_30_gram2511_left.bind (run row27686Orientation.signs 24 0xa27382732130321021732130321021732130321095748173217354712130321087a375a32173a073a371537143717031)) = box27686_30_gram2512_run0 := by decide +kernel

private theorem box27686_30_gram2512_run : box27686_30_gram2511_left.bind (run row27686Orientation.signs 24 0xa27382732130321021732130321021732130321095748173217354712130321087a375a32173a073a371537143717031) = box27686_30_gram2512_run0 :=
  box27686_30_gram2512_run0_eq

private def box27686_30_gram2512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2512_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2512_left : Option (Grid 12) := box27686_30_gram2512_leftRows.map Grid.ofRows
private theorem box27686_30_gram2512_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2512_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2512_left := by decide +kernel

private def box27686_30_gram2512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2512_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2512_right : Option (Grid 12) := box27686_30_gram2512_rightRows.map Grid.ofRows
private theorem box27686_30_gram2512_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2512_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2512_right := by decide +kernel

private def box27686_30_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2512_left.bind (run row27686Orientation.signs 32 0x61a5a621862161a5a62161a5a62161a5a62161a5a621a940914061a590a3a621a94090a387a1a940857361a5a97475a38173914387a153714031a62143a761a5817387a175a182a1a471a031a621))).map Grid.toRows)
private def box27686_30_gram2513_run0 : Option (Grid 12) := box27686_30_gram2513_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2513_run0_eq : (box27686_30_gram2512_left.bind (run row27686Orientation.signs 32 0x61a5a621862161a5a62161a5a62161a5a62161a5a621a940914061a590a3a621a94090a387a1a940857361a5a97475a38173914387a153714031a62143a761a5817387a175a182a1a471a031a621)) = box27686_30_gram2513_run0 := by decide +kernel

private def box27686_30_gram2513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2513_run0.bind (run row27686Orientation.signs 7 0x61a5a621862161a5a62161a5a621))).map Grid.toRows)
private def box27686_30_gram2513_run32 : Option (Grid 12) := box27686_30_gram2513_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2513_run32_eq : (box27686_30_gram2513_run0.bind (run row27686Orientation.signs 7 0x61a5a621862161a5a62161a5a621)) = box27686_30_gram2513_run32 := by decide +kernel

private theorem box27686_30_gram2513_run : box27686_30_gram2512_left.bind (run row27686Orientation.signs 39 0x61a5a621862161a5a62161a5a62161a5a62161a5a621a940914061a590a3a621a94090a387a1a940857361a5a97475a38173914387a153714031a62143a761a5817387a175a182a1a471a031a621) = box27686_30_gram2513_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a621862161a5a62161a5a62161a5a62161a5a621a940914061a590a3a621a94090a387a1a940857361a5a97475a38173914387a153714031a62143a761a5817387a175a182a1a471a031a621 box27686_30_gram2513_run0_eq (box27686_30_gram2513_run32_eq)

private def box27686_30_gram2513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2513_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2513_left : Option (Grid 12) := box27686_30_gram2513_leftRows.map Grid.ofRows
private theorem box27686_30_gram2513_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2513_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2513_left := by decide +kernel

private def box27686_30_gram2513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2513_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2513_right : Option (Grid 12) := box27686_30_gram2513_rightRows.map Grid.ofRows
private theorem box27686_30_gram2513_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2513_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2513_right := by decide +kernel

private def box27686_30_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2513_left.bind (run row27686Orientation.signs 32 0x7653536276325371321063b996b8b39898b675a3527321739671537197318621762198409140321086b984a798b661a587a390a381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621))).map Grid.toRows)
private def box27686_30_gram2514_run0 : Option (Grid 12) := box27686_30_gram2514_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2514_run0_eq : (box27686_30_gram2513_left.bind (run row27686Orientation.signs 32 0x7653536276325371321063b996b8b39898b675a3527321739671537197318621762198409140321086b984a798b661a587a390a381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621)) = box27686_30_gram2514_run0 := by decide +kernel

private def box27686_30_gram2514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2514_run0.bind (run row27686Orientation.signs 13 0x7653536276325371321063b996b8b39898b675a3527321739671))).map Grid.toRows)
private def box27686_30_gram2514_run32 : Option (Grid 12) := box27686_30_gram2514_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2514_run32_eq : (box27686_30_gram2514_run0.bind (run row27686Orientation.signs 13 0x7653536276325371321063b996b8b39898b675a3527321739671)) = box27686_30_gram2514_run32 := by decide +kernel

private theorem box27686_30_gram2514_run : box27686_30_gram2513_left.bind (run row27686Orientation.signs 45 0x7653536276325371321063b996b8b39898b675a3527321739671537197318621762198409140321086b984a798b661a587a390a381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621) = box27686_30_gram2514_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x7653536276325371321063b996b8b39898b675a3527321739671537197318621762198409140321086b984a798b661a587a390a381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621 box27686_30_gram2514_run0_eq (box27686_30_gram2514_run32_eq)

def box27686_30_gram2514 : Tree 12 := .close 45 0x7653536276325371321063b996b8b39898b675a3527321739671537197318621762198409140321086b984a798b661a587a390a381732173a073807398539543914375a196719571a4715471a3715371437197317031a6217621
private theorem box27686_30_gram2514_checked : box27686_30_gram2514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2513_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2514_run (by decide +kernel)

private def box27686_30_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2513_right.bind (run row27686Orientation.signs 32 0xb265b283b5738273b791b571b371b1766175b7945273b16282a197317621914021303210617587a375a390a3b193b7832173a073914387a1a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram2515_run0 : Option (Grid 12) := box27686_30_gram2515_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2515_run0_eq : (box27686_30_gram2513_right.bind (run row27686Orientation.signs 32 0xb265b283b5738273b791b571b371b1766175b7945273b16282a197317621914021303210617587a375a390a3b193b7832173a073914387a1a3715371437170317621)) = box27686_30_gram2515_run0 := by decide +kernel

private def box27686_30_gram2515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2515_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_30_gram2515_run32 : Option (Grid 12) := box27686_30_gram2515_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2515_run32_eq : (box27686_30_gram2515_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_30_gram2515_run32 := by decide +kernel

private theorem box27686_30_gram2515_run : box27686_30_gram2513_right.bind (run row27686Orientation.signs 33 0xb265b283b5738273b791b571b371b1766175b7945273b16282a197317621914021303210617587a375a390a3b193b7832173a073914387a1a3715371437170317621) = box27686_30_gram2515_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b283b5738273b791b571b371b1766175b7945273b16282a197317621914021303210617587a375a390a3b193b7832173a073914387a1a3715371437170317621 box27686_30_gram2515_run0_eq (box27686_30_gram2515_run32_eq)

def box27686_30_gram2515 : Tree 12 := .close 33 0xb265b283b5738273b791b571b371b1766175b7945273b16282a197317621914021303210617587a375a390a3b193b7832173a073914387a1a3715371437170317621
private theorem box27686_30_gram2515_checked : box27686_30_gram2515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2513_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2515_run (by decide +kernel)

def box27686_30_gram2513 : Tree 12 := .split 39 0x61a5a621862161a5a62161a5a62161a5a62161a5a621a940914061a590a3a621a94090a387a1a940857361a5a97475a38173914387a153714031a62143a761a5817387a175a182a1a471a031a621 1 7 (-46305293228487) box27686_30_gram2514 box27686_30_gram2515
private theorem box27686_30_gram2513_checked : box27686_30_gram2513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2512_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2513_run box27686_30_gram2513_left_eq box27686_30_gram2513_right_eq box27686_30_gram2514_checked box27686_30_gram2515_checked

private def box27686_30_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2512_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5b794b38475a390a380a3b1935273817350739753954391435371a0314031a621a940b3a884a743a761a5a97487a375a3a07387a175a154a1a471a371a031a621))).map Grid.toRows)
private def box27686_30_gram2516_run0 : Option (Grid 12) := box27686_30_gram2516_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2516_run0_eq : (box27686_30_gram2512_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5b794b38475a390a380a3b1935273817350739753954391435371a0314031a621a940b3a884a743a761a5a97487a375a3a07387a175a154a1a471a371a031a621)) = box27686_30_gram2516_run0 := by decide +kernel

private def box27686_30_gram2516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2516_run0.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5))).map Grid.toRows)
private def box27686_30_gram2516_run32 : Option (Grid 12) := box27686_30_gram2516_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2516_run32_eq : (box27686_30_gram2516_run0.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5)) = box27686_30_gram2516_run32 := by decide +kernel

private def box27686_30_gram2516_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2516_run32.bind (run row27686Orientation.signs 21 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a2738273))).map Grid.toRows)
private def box27686_30_gram2516_run64 : Option (Grid 12) := box27686_30_gram2516_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2516_run64_eq : (box27686_30_gram2516_run32.bind (run row27686Orientation.signs 21 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a2738273)) = box27686_30_gram2516_run64 := by decide +kernel

private theorem box27686_30_gram2516_run : box27686_30_gram2512_right.bind (run row27686Orientation.signs 85 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5b794b38475a390a380a3b1935273817350739753954391435371a0314031a621a940b3a884a743a761a5a97487a375a3a07387a175a154a1a471a371a031a621) = box27686_30_gram2516_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5b794b38475a390a380a3b1935273817350739753954391435371a0314031a621a940b3a884a743a761a5a97487a375a3a07387a175a154a1a471a371a031a621 box27686_30_gram2516_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5 box27686_30_gram2516_run32_eq (box27686_30_gram2516_run64_eq))

def box27686_30_gram2516 : Tree 12 := .close 85 0x21b6b176b265b593b193b283b7819571b3419731b490b492b162b2a861a5b265b06590a3b573a273827382a1b781a62192a032a0ba90a9409140b06590a3b193b083b573a2735273817380735073954360726052703287a1b7815371423150317621a9409540914061a5b794b38475a390a380a3b1935273817350739753954391435371a0314031a621a940b3a884a743a761a5a97487a375a3a07387a175a154a1a471a371a031a621
private theorem box27686_30_gram2516_checked : box27686_30_gram2516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2512_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2516_run (by decide +kernel)

def box27686_30_gram2512 : Tree 12 := .split 24 0xa27382732130321021732130321021732130321095748173217354712130321087a375a32173a073a371537143717031 1 10 (136536296550634) box27686_30_gram2513 box27686_30_gram2516
private theorem box27686_30_gram2512_checked : box27686_30_gram2512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2511_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2512_run box27686_30_gram2512_left_eq box27686_30_gram2512_right_eq box27686_30_gram2513_checked box27686_30_gram2516_checked

private def box27686_30_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2511_right.bind (run row27686Orientation.signs 3 0x217343717031))).map Grid.toRows)
private def box27686_30_gram2517_run0 : Option (Grid 12) := box27686_30_gram2517_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2517_run0_eq : (box27686_30_gram2511_right.bind (run row27686Orientation.signs 3 0x217343717031)) = box27686_30_gram2517_run0 := by decide +kernel

private theorem box27686_30_gram2517_run : box27686_30_gram2511_right.bind (run row27686Orientation.signs 3 0x217343717031) = box27686_30_gram2517_run0 :=
  box27686_30_gram2517_run0_eq

private def box27686_30_gram2517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2517_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2517_left : Option (Grid 12) := box27686_30_gram2517_leftRows.map Grid.ofRows
private theorem box27686_30_gram2517_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2517_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2517_left := by decide +kernel

private def box27686_30_gram2517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2517_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2517_right : Option (Grid 12) := box27686_30_gram2517_rightRows.map Grid.ofRows
private theorem box27686_30_gram2517_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2517_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2517_right := by decide +kernel

private def box27686_30_gram2518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2517_left.bind (run row27686Orientation.signs 21 0x914061a587a182a1a62161a582732173a621321061a521734031a621321061a587a3a2732173a3713210))).map Grid.toRows)
private def box27686_30_gram2518_run0 : Option (Grid 12) := box27686_30_gram2518_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2518_run0_eq : (box27686_30_gram2517_left.bind (run row27686Orientation.signs 21 0x914061a587a182a1a62161a582732173a621321061a521734031a621321061a587a3a2732173a3713210)) = box27686_30_gram2518_run0 := by decide +kernel

private theorem box27686_30_gram2518_run : box27686_30_gram2517_left.bind (run row27686Orientation.signs 21 0x914061a587a182a1a62161a582732173a621321061a521734031a621321061a587a3a2732173a3713210) = box27686_30_gram2518_run0 :=
  box27686_30_gram2518_run0_eq

private def box27686_30_gram2518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2518_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2518_left : Option (Grid 12) := box27686_30_gram2518_leftRows.map Grid.ofRows
private theorem box27686_30_gram2518_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2518_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2518_left := by decide +kernel

private def box27686_30_gram2518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2518_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2518_right : Option (Grid 12) := box27686_30_gram2518_rightRows.map Grid.ofRows
private theorem box27686_30_gram2518_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2518_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2518_right := by decide +kernel

private def box27686_30_gram2519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2518_left.bind (run row27686Orientation.signs 32 0x64906480645086b996b898b690a364939873867380736352605287a19671847154716371537197317621a9409840321084a787a380a3527381732173a07380735073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram2519_run0 : Option (Grid 12) := box27686_30_gram2519_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2519_run0_eq : (box27686_30_gram2518_left.bind (run row27686Orientation.signs 32 0x64906480645086b996b898b690a364939873867380736352605287a19671847154716371537197317621a9409840321084a787a380a3527381732173a07380735073914375a1a471a371537143717031)) = box27686_30_gram2519_run0 := by decide +kernel

private def box27686_30_gram2519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2519_run0.bind (run row27686Orientation.signs 8 0x64906480645086b996b898b690a36493))).map Grid.toRows)
private def box27686_30_gram2519_run32 : Option (Grid 12) := box27686_30_gram2519_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2519_run32_eq : (box27686_30_gram2519_run0.bind (run row27686Orientation.signs 8 0x64906480645086b996b898b690a36493)) = box27686_30_gram2519_run32 := by decide +kernel

private theorem box27686_30_gram2519_run : box27686_30_gram2518_left.bind (run row27686Orientation.signs 40 0x64906480645086b996b898b690a364939873867380736352605287a19671847154716371537197317621a9409840321084a787a380a3527381732173a07380735073914375a1a471a371537143717031) = box27686_30_gram2519_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x64906480645086b996b898b690a364939873867380736352605287a19671847154716371537197317621a9409840321084a787a380a3527381732173a07380735073914375a1a471a371537143717031 box27686_30_gram2519_run0_eq (box27686_30_gram2519_run32_eq)

def box27686_30_gram2519 : Tree 12 := .close 40 0x64906480645086b996b898b690a364939873867380736352605287a19671847154716371537197317621a9409840321084a787a380a3527381732173a07380735073914375a1a471a371537143717031
private theorem box27686_30_gram2519_checked : box27686_30_gram2519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2518_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2519_run (by decide +kernel)

private def box27686_30_gram2520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2518_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6985363529671862176219140321086b998b661a56175857382735273817321739853954387a182a196715471537197314031a62186217621213032106175957487a3857381732173914387a175a15471a3715371437197317621))).map Grid.toRows)
private def box27686_30_gram2520_run0 : Option (Grid 12) := box27686_30_gram2520_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2520_run0_eq : (box27686_30_gram2518_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6985363529671862176219140321086b998b661a56175857382735273817321739853954387a182a196715471537197314031a62186217621213032106175957487a3857381732173914387a175a15471a3715371437197317621)) = box27686_30_gram2520_run0 := by decide +kernel

private def box27686_30_gram2520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2520_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6985363529671862176219140321086b998b661a5617585738273))).map Grid.toRows)
private def box27686_30_gram2520_run32 : Option (Grid 12) := box27686_30_gram2520_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2520_run32_eq : (box27686_30_gram2520_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6985363529671862176219140321086b998b661a5617585738273)) = box27686_30_gram2520_run32 := by decide +kernel

private theorem box27686_30_gram2520_run : box27686_30_gram2518_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b6985363529671862176219140321086b998b661a56175857382735273817321739853954387a182a196715471537197314031a62186217621213032106175957487a3857381732173914387a175a15471a3715371437197317621) = box27686_30_gram2520_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b6985363529671862176219140321086b998b661a56175857382735273817321739853954387a182a196715471537197314031a62186217621213032106175957487a3857381732173914387a175a15471a3715371437197317621 box27686_30_gram2520_run0_eq (box27686_30_gram2520_run32_eq)

def box27686_30_gram2520 : Tree 12 := .close 49 0x63b996b8b39898b6985363529671862176219140321086b998b661a56175857382735273817321739853954387a182a196715471537197314031a62186217621213032106175957487a3857381732173914387a175a15471a3715371437197317621
private theorem box27686_30_gram2520_checked : box27686_30_gram2520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2518_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2520_run (by decide +kernel)

def box27686_30_gram2518 : Tree 12 := .split 21 0x914061a587a182a1a62161a582732173a621321061a521734031a621321061a587a3a2732173a3713210 1 7 (-46305293228487) box27686_30_gram2519 box27686_30_gram2520
private theorem box27686_30_gram2518_checked : box27686_30_gram2518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2517_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2518_run box27686_30_gram2518_left_eq box27686_30_gram2518_right_eq box27686_30_gram2519_checked box27686_30_gram2520_checked

private def box27686_30_gram2521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2517_right.bind (run row27686Orientation.signs 32 0x8621a94061a5b38490a387a164a16471a621a940914084a761a58573a27382738173217387a1a62132a061a5a273817391435371a0314031a621321043a761a5957487a3a2732173a07375a154a1a471a3713210))).map Grid.toRows)
private def box27686_30_gram2521_run0 : Option (Grid 12) := box27686_30_gram2521_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2521_run0_eq : (box27686_30_gram2517_right.bind (run row27686Orientation.signs 32 0x8621a94061a5b38490a387a164a16471a621a940914084a761a58573a27382738173217387a1a62132a061a5a273817391435371a0314031a621321043a761a5957487a3a2732173a07375a154a1a471a3713210)) = box27686_30_gram2521_run0 := by decide +kernel

private def box27686_30_gram2521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2521_run0.bind (run row27686Orientation.signs 10 0x8621a94061a5b38490a387a164a16471a621a940))).map Grid.toRows)
private def box27686_30_gram2521_run32 : Option (Grid 12) := box27686_30_gram2521_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2521_run32_eq : (box27686_30_gram2521_run0.bind (run row27686Orientation.signs 10 0x8621a94061a5b38490a387a164a16471a621a940)) = box27686_30_gram2521_run32 := by decide +kernel

private theorem box27686_30_gram2521_run : box27686_30_gram2517_right.bind (run row27686Orientation.signs 42 0x8621a94061a5b38490a387a164a16471a621a940914084a761a58573a27382738173217387a1a62132a061a5a273817391435371a0314031a621321043a761a5957487a3a2732173a07375a154a1a471a3713210) = box27686_30_gram2521_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8621a94061a5b38490a387a164a16471a621a940914084a761a58573a27382738173217387a1a62132a061a5a273817391435371a0314031a621321043a761a5957487a3a2732173a07375a154a1a471a3713210 box27686_30_gram2521_run0_eq (box27686_30_gram2521_run32_eq)

private def box27686_30_gram2521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2521_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2521_left : Option (Grid 12) := box27686_30_gram2521_leftRows.map Grid.ofRows
private theorem box27686_30_gram2521_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2521_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2521_left := by decide +kernel

private def box27686_30_gram2521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2521_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2521_right : Option (Grid 12) := box27686_30_gram2521_rightRows.map Grid.ofRows
private theorem box27686_30_gram2521_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2521_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2521_right := by decide +kernel

private def box27686_30_gram2522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2521_left.bind (run row27686Orientation.signs 32 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840914086b984a798b66475b794b38487a390a3b193a273527381732173a0738073507398539543914375a164a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_30_gram2522_run0 : Option (Grid 12) := box27686_30_gram2522_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2522_run0_eq : (box27686_30_gram2521_left.bind (run row27686Orientation.signs 32 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840914086b984a798b66475b794b38487a390a3b193a273527381732173a0738073507398539543914375a164a196719571a4715471a37153714371973170317621)) = box27686_30_gram2522_run0 := by decide +kernel

private def box27686_30_gram2522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2522_run0.bind (run row27686Orientation.signs 32 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840))).map Grid.toRows)
private def box27686_30_gram2522_run32 : Option (Grid 12) := box27686_30_gram2522_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2522_run32_eq : (box27686_30_gram2522_run0.bind (run row27686Orientation.signs 32 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840)) = box27686_30_gram2522_run32 := by decide +kernel

private def box27686_30_gram2522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2522_run32.bind (run row27686Orientation.signs 15 0x86b48493987397539562873296718471647182618621762192a032a0b490))).map Grid.toRows)
private def box27686_30_gram2522_run64 : Option (Grid 12) := box27686_30_gram2522_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2522_run64_eq : (box27686_30_gram2522_run32.bind (run row27686Orientation.signs 15 0x86b48493987397539562873296718471647182618621762192a032a0b490)) = box27686_30_gram2522_run64 := by decide +kernel

private theorem box27686_30_gram2522_run : box27686_30_gram2521_left.bind (run row27686Orientation.signs 79 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840914086b984a798b66475b794b38487a390a3b193a273527381732173a0738073507398539543914375a164a196719571a4715471a37153714371973170317621) = box27686_30_gram2522_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840914086b984a798b66475b794b38487a390a3b193a273527381732173a0738073507398539543914375a164a196719571a4715471a37153714371973170317621 box27686_30_gram2522_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840 box27686_30_gram2522_run32_eq (box27686_30_gram2522_run64_eq))

def box27686_30_gram2522 : Tree 12 := .close 79 0x86b48493987397539562873296718471647182618621762192a032a0b4906490984086b996b898b661a5b06590a3b083b573827381732173a0738073507360726052b78196715371a0517051973150314031a6218621762132a0a9409840914086b984a798b66475b794b38487a390a3b193a273527381732173a0738073507398539543914375a164a196719571a4715471a37153714371973170317621
private theorem box27686_30_gram2522_checked : box27686_30_gram2522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2521_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2522_run (by decide +kernel)

private def box27686_30_gram2523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2521_right.bind (run row27686Orientation.signs 32 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b7819671857154715371973150314031a62186217621b794b384957487a375a384a390a3b1938573527381732173507397539543914387a175a1a471a37153714371))).map Grid.toRows)
private def box27686_30_gram2523_run0 : Option (Grid 12) := box27686_30_gram2523_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2523_run0_eq : (box27686_30_gram2521_right.bind (run row27686Orientation.signs 32 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b7819671857154715371973150314031a62186217621b794b384957487a375a384a390a3b1938573527381732173507397539543914387a175a1a471a37153714371)) = box27686_30_gram2523_run0 := by decide +kernel

private def box27686_30_gram2523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2523_run0.bind (run row27686Orientation.signs 26 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b781))).map Grid.toRows)
private def box27686_30_gram2523_run32 : Option (Grid 12) := box27686_30_gram2523_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2523_run32_eq : (box27686_30_gram2523_run0.bind (run row27686Orientation.signs 26 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b781)) = box27686_30_gram2523_run32 := by decide +kernel

private theorem box27686_30_gram2523_run : box27686_30_gram2521_right.bind (run row27686Orientation.signs 58 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b7819671857154715371973150314031a62186217621b794b384957487a375a384a390a3b1938573527381732173507397539543914387a175a1a471a37153714371) = box27686_30_gram2523_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b7819671857154715371973150314031a62186217621b794b384957487a375a384a390a3b1938573527381732173507397539543914387a175a1a471a37153714371 box27686_30_gram2523_run0_eq (box27686_30_gram2523_run32_eq)

def box27686_30_gram2523 : Tree 12 := .close 58 0x2186826586b48573827352738621b4906490321086b984a798b661a564756175b065b083b573807350739853954360726052b7819671857154715371973150314031a62186217621b794b384957487a375a384a390a3b1938573527381732173507397539543914387a175a1a471a37153714371
private theorem box27686_30_gram2523_checked : box27686_30_gram2523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2521_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2523_run (by decide +kernel)

def box27686_30_gram2521 : Tree 12 := .split 42 0x8621a94061a5b38490a387a164a16471a621a940914084a761a58573a27382738173217387a1a62132a061a5a273817391435371a0314031a621321043a761a5957487a3a2732173a07375a154a1a471a3713210 1 7 (-46305293228487) box27686_30_gram2522 box27686_30_gram2523
private theorem box27686_30_gram2521_checked : box27686_30_gram2521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2517_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2521_run box27686_30_gram2521_left_eq box27686_30_gram2521_right_eq box27686_30_gram2522_checked box27686_30_gram2523_checked

def box27686_30_gram2517 : Tree 12 := .split 3 0x217343717031 1 10 (136536296550634) box27686_30_gram2518 box27686_30_gram2521
private theorem box27686_30_gram2517_checked : box27686_30_gram2517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2511_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2517_run box27686_30_gram2517_left_eq box27686_30_gram2517_right_eq box27686_30_gram2518_checked box27686_30_gram2521_checked

def box27686_30_gram2511 : Tree 12 := .split 2 0x43a7a471 3 7 (27674355206101) box27686_30_gram2512 box27686_30_gram2517
private theorem box27686_30_gram2511_checked : box27686_30_gram2511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2510_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2511_run box27686_30_gram2511_left_eq box27686_30_gram2511_right_eq box27686_30_gram2512_checked box27686_30_gram2517_checked

private def box27686_30_gram2524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2510_right.bind (run row27686Orientation.signs 32 0x61757621a940954091402130321061a5957475a390a3b193217397315031a621a9402130321061a5b38491435371a0314031a6212130321084a743a787a375a3a2732173a07387a1a4715471a37143717031))).map Grid.toRows)
private def box27686_30_gram2524_run0 : Option (Grid 12) := box27686_30_gram2524_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2524_run0_eq : (box27686_30_gram2510_right.bind (run row27686Orientation.signs 32 0x61757621a940954091402130321061a5957475a390a3b193217397315031a621a9402130321061a5b38491435371a0314031a6212130321084a743a787a375a3a2732173a07387a1a4715471a37143717031)) = box27686_30_gram2524_run0 := by decide +kernel

private def box27686_30_gram2524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2524_run0.bind (run row27686Orientation.signs 9 0x61757621a940954091402130321061a59574))).map Grid.toRows)
private def box27686_30_gram2524_run32 : Option (Grid 12) := box27686_30_gram2524_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2524_run32_eq : (box27686_30_gram2524_run0.bind (run row27686Orientation.signs 9 0x61757621a940954091402130321061a59574)) = box27686_30_gram2524_run32 := by decide +kernel

private theorem box27686_30_gram2524_run : box27686_30_gram2510_right.bind (run row27686Orientation.signs 41 0x61757621a940954091402130321061a5957475a390a3b193217397315031a621a9402130321061a5b38491435371a0314031a6212130321084a743a787a375a3a2732173a07387a1a4715471a37143717031) = box27686_30_gram2524_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61757621a940954091402130321061a5957475a390a3b193217397315031a621a9402130321061a5b38491435371a0314031a6212130321084a743a787a375a3a2732173a07387a1a4715471a37143717031 box27686_30_gram2524_run0_eq (box27686_30_gram2524_run32_eq)

private def box27686_30_gram2524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2524_run32 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2524_left : Option (Grid 12) := box27686_30_gram2524_leftRows.map Grid.ofRows
private theorem box27686_30_gram2524_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2524_run32 0 0 3 7 (27674355206101) false = box27686_30_gram2524_left := by decide +kernel

private def box27686_30_gram2524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2524_run32 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2524_right : Option (Grid 12) := box27686_30_gram2524_rightRows.map Grid.ofRows
private theorem box27686_30_gram2524_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2524_run32 0 0 3 7 (27674355206101) true = box27686_30_gram2524_right := by decide +kernel

private def box27686_30_gram2525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2524_left.bind (run row27686Orientation.signs 27 0xb265b593b2838273527382a1b571b371537195403210b1766175b79487a395a375a3b78321735073b16276327032a371637153719731))).map Grid.toRows)
private def box27686_30_gram2525_run0 : Option (Grid 12) := box27686_30_gram2525_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2525_run0_eq : (box27686_30_gram2524_left.bind (run row27686Orientation.signs 27 0xb265b593b2838273527382a1b571b371537195403210b1766175b79487a395a375a3b78321735073b16276327032a371637153719731)) = box27686_30_gram2525_run0 := by decide +kernel

private theorem box27686_30_gram2525_run : box27686_30_gram2524_left.bind (run row27686Orientation.signs 27 0xb265b593b2838273527382a1b571b371537195403210b1766175b79487a395a375a3b78321735073b16276327032a371637153719731) = box27686_30_gram2525_run0 :=
  box27686_30_gram2525_run0_eq

def box27686_30_gram2525 : Tree 12 := .close 27 0xb265b593b2838273527382a1b571b371537195403210b1766175b79487a395a375a3b78321735073b16276327032a371637153719731
private theorem box27686_30_gram2525_checked : box27686_30_gram2525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2524_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2525_run (by decide +kernel)

private def box27686_30_gram2526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2524_right.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283827352739543b571b371b1766175b7949143b162b78153719731a621762191402130321043a7617587a375a390a381732173a073a37143717031))).map Grid.toRows)
private def box27686_30_gram2526_run0 : Option (Grid 12) := box27686_30_gram2526_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2526_run0_eq : (box27686_30_gram2524_right.bind (run row27686Orientation.signs 32 0x21b661a5b265b593b193b283827352739543b571b371b1766175b7949143b162b78153719731a621762191402130321043a7617587a375a390a381732173a073a37143717031)) = box27686_30_gram2526_run0 := by decide +kernel

private def box27686_30_gram2526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2526_run0.bind (run row27686Orientation.signs 3 0x21b661a5b265))).map Grid.toRows)
private def box27686_30_gram2526_run32 : Option (Grid 12) := box27686_30_gram2526_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2526_run32_eq : (box27686_30_gram2526_run0.bind (run row27686Orientation.signs 3 0x21b661a5b265)) = box27686_30_gram2526_run32 := by decide +kernel

private theorem box27686_30_gram2526_run : box27686_30_gram2524_right.bind (run row27686Orientation.signs 35 0x21b661a5b265b593b193b283827352739543b571b371b1766175b7949143b162b78153719731a621762191402130321043a7617587a375a390a381732173a073a37143717031) = box27686_30_gram2526_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x21b661a5b265b593b193b283827352739543b571b371b1766175b7949143b162b78153719731a621762191402130321043a7617587a375a390a381732173a073a37143717031 box27686_30_gram2526_run0_eq (box27686_30_gram2526_run32_eq)

def box27686_30_gram2526 : Tree 12 := .close 35 0x21b661a5b265b593b193b283827352739543b571b371b1766175b7949143b162b78153719731a621762191402130321043a7617587a375a390a381732173a073a37143717031
private theorem box27686_30_gram2526_checked : box27686_30_gram2526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2524_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2526_run (by decide +kernel)

def box27686_30_gram2524 : Tree 12 := .split 41 0x61757621a940954091402130321061a5957475a390a3b193217397315031a621a9402130321061a5b38491435371a0314031a6212130321084a743a787a375a3a2732173a07387a1a4715471a37143717031 3 7 (27674355206101) box27686_30_gram2525 box27686_30_gram2526
private theorem box27686_30_gram2524_checked : box27686_30_gram2524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2510_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2524_run box27686_30_gram2524_left_eq box27686_30_gram2524_right_eq box27686_30_gram2525_checked box27686_30_gram2526_checked

def box27686_30_gram2510 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram2511 box27686_30_gram2524
theorem box27686_30_gram2510_checked : box27686_30_gram2510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2494_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2510_run box27686_30_gram2510_left_eq box27686_30_gram2510_right_eq box27686_30_gram2511_checked box27686_30_gram2524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
